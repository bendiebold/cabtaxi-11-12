// rsort.c : sort a file of 24-byte pair records by (n, s1, s2) and drop repeated records.
//        usage: rsort in.bin out.bin [CH]   ->   "records_in N records_out M"
// A file of at most CH records (default 2^24 = 403 MB) is sorted in memory.  A larger file is read in runs of CH
// records; each run is sorted, repeats dropped, and written to out.bin.runK; the runs are then merged into out.bin
// with repeats dropped, and the run files are removed.  The output is the same in both cases: the distinct records
// of the input in increasing order.  Memory stays near CH records whatever the size of the file.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef struct { uint64_t lo, hi; uint32_t s1, s2; } Rec;
static int cmp(const void*a,const void*b){ const Rec*x=a,*y=b;
  if(x->hi!=y->hi) return x->hi<y->hi?-1:1; if(x->lo!=y->lo) return x->lo<y->lo?-1:1;
  if(x->s1!=y->s1) return x->s1<y->s1?-1:1; if(x->s2!=y->s2) return x->s2<y->s2?-1:1; return 0; }
static size_t sort_unique(Rec*r,size_t n){ qsort(r,n,sizeof(Rec),cmp);
  size_t m=0; for(size_t i=0;i<n;i++){ if(m && cmp(&r[m-1],&r[i])==0) continue; r[m++]=r[i]; } return m; }
#define BUF 65536
typedef struct { FILE*f; Rec*b; size_t n, pos; int live; } Run;
static void fill(Run*r){ r->n=fread(r->b,sizeof(Rec),BUF,r->f); r->pos=0; if(r->n==0){ if(ferror(r->f)){ fprintf(stderr,"read error in a run\n"); exit(3); } r->live=0; } }
int main(int argc,char**argv){
  if(argc<3 || sizeof(Rec)!=24) return 2;
  size_t CH = argc>3 ? (size_t)strtoull(argv[3],NULL,10) : ((size_t)1<<24);
  if(CH<1) return 2;
  FILE*f=fopen(argv[1],"rb"); if(!f){ perror(argv[1]); return 2; }
  if(fseek(f,0,SEEK_END)){ perror("seek"); return 2; } long long sz=ftell(f); rewind(f);
  if(sz%24){ fprintf(stderr,"size is not a whole number of records\n"); return 4; }
  size_t n=(size_t)(sz/24), cap = n<CH ? n : CH;
  Rec*r=malloc(cap? cap*sizeof(Rec):1); if(!r){ fprintf(stderr,"out of memory\n"); return 5; }
  if(n<=CH){                                            /* the whole file in memory */
    if(n && fread(r,sizeof(Rec),n,f)!=n){ fprintf(stderr,"read error\n"); return 3; } fclose(f);
    size_t m=sort_unique(r,n);
    FILE*g=fopen(argv[2],"wb"); if(!g){ perror(argv[2]); return 2; }
    if(m && fwrite(r,sizeof(Rec),m,g)!=m){ fprintf(stderr,"write error\n"); return 3; }
    if(fclose(g)){ fprintf(stderr,"write error\n"); return 3; }
    printf("records_in %zu records_out %zu\n",n,m); return 0; }
  /* runs */
  size_t nruns=(n+CH-1)/CH, done=0; char name[4096];
  if(strlen(argv[2])>4000) return 2;
  for(size_t k=0;k<nruns;k++){
    size_t want = n-done<CH ? n-done : CH;
    if(fread(r,sizeof(Rec),want,f)!=want){ fprintf(stderr,"read error\n"); return 3; }
    size_t m=sort_unique(r,want); done+=want;
    snprintf(name,sizeof name,"%s.run%zu",argv[2],k);
    FILE*g=fopen(name,"wb"); if(!g){ perror(name); return 2; }
    if(m && fwrite(r,sizeof(Rec),m,g)!=m){ fprintf(stderr,"write error\n"); return 3; }
    if(fclose(g)){ fprintf(stderr,"write error\n"); return 3; } }
  fclose(f); free(r);
  if(done!=n){ fprintf(stderr,"record count mismatch\n"); return 3; }
  /* merge */
  Run*R=calloc(nruns,sizeof(Run)); if(!R){ fprintf(stderr,"out of memory\n"); return 5; }
  for(size_t k=0;k<nruns;k++){ snprintf(name,sizeof name,"%s.run%zu",argv[2],k);
    R[k].f=fopen(name,"rb"); if(!R[k].f){ perror(name); return 2; }
    R[k].b=malloc(BUF*sizeof(Rec)); if(!R[k].b){ fprintf(stderr,"out of memory\n"); return 5; }
    R[k].live=1; fill(&R[k]); }
  FILE*g=fopen(argv[2],"wb"); if(!g){ perror(argv[2]); return 2; }
  Rec*ob=malloc(BUF*sizeof(Rec)); if(!ob){ fprintf(stderr,"out of memory\n"); return 5; }
  size_t on=0, m=0; Rec last; int have=0;
  for(;;){
    long best=-1;
    for(size_t k=0;k<nruns;k++){ if(!R[k].live) continue; if(best<0 || cmp(&R[k].b[R[k].pos],&R[best].b[R[best].pos])<0) best=(long)k; }
    if(best<0) break;
    Rec x=R[best].b[R[best].pos++]; if(R[best].pos==R[best].n) fill(&R[best]);
    if(have && cmp(&last,&x)==0) continue;
    if(have && cmp(&last,&x)>0){ fprintf(stderr,"merge out of order\n"); return 6; }
    last=x; have=1; ob[on++]=x; m++;
    if(on==BUF){ if(fwrite(ob,sizeof(Rec),on,g)!=on){ fprintf(stderr,"write error\n"); return 3; } on=0; } }
  if(on && fwrite(ob,sizeof(Rec),on,g)!=on){ fprintf(stderr,"write error\n"); return 3; }
  if(fclose(g)){ fprintf(stderr,"write error\n"); return 3; }
  for(size_t k=0;k<nruns;k++){ fclose(R[k].f); snprintf(name,sizeof name,"%s.run%zu",argv[2],k); remove(name); }
  printf("records_in %zu records_out %zu\n",n,m); return 0; }
