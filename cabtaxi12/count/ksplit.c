// ksplit.c : stage A of the count.  Merge sorted files of 24-byte pair records and cut the merged stream into ranges of n.
//   usage: ksplit CUTS OUTDIR NAME LISTFILE [part]
//     CUTS      binary file of NB-1 cut points, each 16 bytes (u64 low, u64 high), strictly increasing, all above zero.
//               Range 0 holds n < c_0, range j holds c_{j-1} <= n < c_j, range NB-1 holds n >= c_{NB-2}.
//     LISTFILE  one input file per line.  Every input must be strictly increasing in (n, s1, s2) and hold no record with n = 0.
//     Output    OUTDIR/JJJJ/NAME.bin for every range JJJJ that has a record (the folders must exist): the records of that
//               range, increasing, without repeats.  Each file is written under a temporary name, forced to disk (fsync),
//               and only then given its name.  With the word "part" as fifth argument the files are instead left as
//               OUTDIR/JJJJ/NAME.bin.part, not forced to disk: the caller saves them all at once and renames them after.
//   prints  "input K records n sum1 s1 sum2 s2 xor x"       one line per input: the numbers fp.c gives for that file
//           "out J records n sum1 s1 sum2 s2 xor x"          one line per output file
//           "records_in N records_out M repeats R outputs F sum1 S1 sum2 S2 xor X"     X etc. over the records written
#define _GNU_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <unistd.h>
typedef struct { uint64_t lo, hi; uint32_t s1, s2; } Rec;
typedef struct { uint64_t lo, hi; } Cut;
static inline int cmp(const Rec*x,const Rec*y){
  if(x->hi!=y->hi) return x->hi<y->hi?-1:1;
  if(x->lo!=y->lo) return x->lo<y->lo?-1:1;
  if(x->s1!=y->s1) return x->s1<y->s1?-1:1;
  if(x->s2!=y->s2) return x->s2<y->s2?-1:1;
  return 0; }
static inline int below(const Rec*r,const Cut*c){ return r->hi<c->hi || (r->hi==c->hi && r->lo<c->lo); }
static inline uint64_t mix(uint64_t x){ x^=x>>30; x*=0xBF58476D1CE4E5B9ULL; x^=x>>27; x*=0x94D049BB133111EBULL; x^=x>>31; return x; }
#define OBUF 43690
static size_t BUF=4096;                                 /* records read at a time from one input; set in main from the number of inputs */
typedef struct { FILE*f; Rec*buf; size_t n, pos; Rec last; int have_last; unsigned long long cnt; uint64_t s1, s2, x; } In;
static char **names; static In*ins; static int *heap, hn;
static int fill(In*s){ s->n=fread(s->buf,sizeof(Rec),BUF,s->f); s->pos=0; if(ferror(s->f)){ fprintf(stderr,"read error\n"); exit(3); } return s->n>0; }
static inline const Rec* top(int k){ return &ins[k].buf[ins[k].pos]; }
static void sift(int i){ for(;;){ int l=2*i+1, r=l+1, m=i; if(l<hn && cmp(top(heap[l]),top(heap[m]))<0) m=l; if(r<hn && cmp(top(heap[r]),top(heap[m]))<0) m=r; if(m==i) return; int t=heap[i]; heap[i]=heap[m]; heap[m]=t; i=m; } }
static FILE*g=NULL; static char gname[4200], gtmp[4300]; static int gj=-1; static unsigned long long gcnt=0; static uint64_t gs1=0, gs2=0, gx=0; static int partmode=0;
static Rec ob[OBUF]; static size_t on=0;
static void flush_out(void){ if(on && fwrite(ob,sizeof(Rec),on,g)!=on){ fprintf(stderr,"write error\n"); exit(3); } on=0; }
static void close_out(void){
  if(!g) return;
  flush_out();
  if(partmode){ if(fclose(g)){ fprintf(stderr,"write error on %s\n",gtmp); exit(3); } }
  else { if(fflush(g) || fsync(fileno(g)) || fclose(g)){ fprintf(stderr,"write error on %s\n",gtmp); exit(3); }
         if(rename(gtmp,gname)){ perror("rename"); exit(3); } }
  printf("out %d records %llu sum1 %llu sum2 %llu xor %llu\n",gj,gcnt,(unsigned long long)gs1,(unsigned long long)gs2,(unsigned long long)gx);
  g=NULL; }
int main(int argc,char**argv){
  if(!(argc==5 || (argc==6 && !strcmp(argv[5],"part"))) || sizeof(Rec)!=24 || sizeof(Cut)!=16){ fprintf(stderr,"usage: ksplit CUTS OUTDIR NAME LISTFILE [part]\n"); return 2; }
  partmode=(argc==6);
  const char *outdir=argv[2], *oname=argv[3];
  FILE*cf=fopen(argv[1],"rb"); if(!cf){ perror(argv[1]); return 2; }
  fseek(cf,0,SEEK_END); long csz=ftell(cf); rewind(cf); if(csz%16){ fprintf(stderr,"cut file has a bad size\n"); return 2; }
  int nc=(int)(csz/16); Cut*cut=malloc((nc?nc:1)*sizeof(Cut)); if(nc && fread(cut,16,nc,cf)!=(size_t)nc){ fprintf(stderr,"cut file read error\n"); return 2; } fclose(cf);
  for(int i=0;i<nc;i++){ if((cut[i].lo==0&&cut[i].hi==0) || (i && !(cut[i-1].hi<cut[i].hi || (cut[i-1].hi==cut[i].hi && cut[i-1].lo<cut[i].lo)))){ fprintf(stderr,"cut points must be positive and strictly increasing\n"); return 2; } }
  if(nc+1>9999){ fprintf(stderr,"too many ranges\n"); return 2; }
  if(strlen(outdir)+strlen(oname)>4000) return 2;
  FILE*lf=fopen(argv[4],"r"); if(!lf){ perror(argv[4]); return 2; }
  int k=0, cap=1024; names=malloc(cap*sizeof(char*)); char line[4200];
  while(fgets(line,sizeof line,lf)){ size_t L=strlen(line); while(L&&(line[L-1]=='\n'||line[L-1]=='\r')) line[--L]=0; if(!L) continue;
    if(k==cap){ cap*=2; names=realloc(names,cap*sizeof(char*)); } names[k++]=strdup(line); }
  fclose(lf);
  ins=calloc(k?k:1,sizeof(In)); heap=malloc(sizeof(int)*(k?k:1)); hn=0;
  { size_t per=((size_t)3<<30)/((size_t)(k?k:1)*sizeof(Rec)); if(per>43690) per=43690; if(per<1024) per=1024; BUF=per; }     /* about 1 MB per input, 3 GB in all at most */
  for(int i=0;i<k;i++){ ins[i].f=fopen(names[i],"rb"); if(!ins[i].f){ perror(names[i]); return 2; }
    if(fseek(ins[i].f,0,SEEK_END)){ perror("seek"); return 2; } long sz=ftell(ins[i].f); rewind(ins[i].f);
    if(sz%24){ fprintf(stderr,"input %s: size is not a whole number of records\n",names[i]); return 4; }
    setvbuf(ins[i].f,NULL,_IONBF,0);
    ins[i].buf=malloc(sizeof(Rec)*BUF); if(!ins[i].buf) return 5;
    if(fill(&ins[i])) heap[hn++]=i; }
  for(int i=hn/2-1;i>=0;i--) sift(i);
  unsigned long long nin=0, nout=0, rep=0; uint64_t s1=0,s2=0,x=0; Rec last; int have=0; int j=0, nfiles=0;
  while(hn>0){
    int q=heap[0]; In*s=&ins[q]; Rec r=*top(q); nin++;
    if(r.lo==0 && r.hi==0){ fprintf(stderr,"input %s holds a record with n = 0 (record %llu of the file)\n",names[q],s->cnt+1); return 7; }
    if(s->have_last && cmp(&s->last,&r)>=0){ fprintf(stderr,"input %s is not strictly increasing (record %llu of the file)\n",names[q],s->cnt+1); return 6; }
    s->last=r; s->have_last=1;
    uint64_t a=mix(r.lo^0x9E3779B97F4A7C15ULL), b=mix(r.hi+0xD1B54A32D192ED03ULL), c=mix(((uint64_t)r.s1<<32)|r.s2);
    uint64_t h1=mix(a+2*b+3*c), h2=mix(a^(b<<1)^(c>>1)^0x632BE59BD9B4E019ULL);
    s->cnt++; s->s1+=h1; s->s2+=h2; s->x^=h1;
    if(!have || cmp(&last,&r)!=0){
      while(j<nc && !below(&r,&cut[j])) j++;                       /* j = range of this record */
      if(!g || gj!=j){ close_out(); gj=j; gcnt=0; gs1=gs2=gx=0; snprintf(gname,sizeof gname,"%s/%04d/%s.bin",outdir,j,oname); if(partmode) snprintf(gtmp,sizeof gtmp,"%s.part",gname); else snprintf(gtmp,sizeof gtmp,"%s.tmp%d",gname,(int)getpid());
        g=fopen(gtmp,"wb"); if(!g){ perror(gtmp); return 2; } nfiles++; }
      ob[on++]=r; if(on==OBUF) flush_out();
      gcnt++; gs1+=h1; gs2+=h2; gx^=h1; nout++; s1+=h1; s2+=h2; x^=h1; last=r; have=1; }
    else rep++;
    s->pos++; if(s->pos==s->n && !fill(s)){ heap[0]=heap[--hn]; }
    if(hn>0) sift(0);
  }
  close_out();
  for(int i=0;i<k;i++) fclose(ins[i].f);
  for(int i=0;i<k;i++) printf("input %d records %llu sum1 %llu sum2 %llu xor %llu\n",i,ins[i].cnt,(unsigned long long)ins[i].s1,(unsigned long long)ins[i].s2,(unsigned long long)ins[i].x);
  printf("records_in %llu records_out %llu repeats %llu outputs %d sum1 %llu sum2 %llu xor %llu\n",nin,nout,rep,nfiles,(unsigned long long)s1,(unsigned long long)s2,(unsigned long long)x);
  return 0; }
