// rmerge.c : merge sorted files of 24-byte pair records into one sorted stream without repeats.
//        usage: rmerge outprefix records_per_file in1.bin in2.bin ...
//        writes outprefix.000.bin, outprefix.001.bin, ... (each at most records_per_file records) and prints
//        "records_in N records_out M files F sum1 S1 sum2 S2 xor X"   (the fingerprint of fp.c over the output)
// Every input must be sorted by (n, s1, s2) (rsort.c); the program stops if one is not.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef struct { uint64_t lo, hi; uint32_t s1, s2; } Rec;
static inline int cmp(const Rec*x,const Rec*y){
  if(x->hi!=y->hi) return x->hi<y->hi?-1:1; if(x->lo!=y->lo) return x->lo<y->lo?-1:1;
  if(x->s1!=y->s1) return x->s1<y->s1?-1:1; if(x->s2!=y->s2) return x->s2<y->s2?-1:1; return 0; }
static inline uint64_t mix(uint64_t x){ x^=x>>30; x*=0xBF58476D1CE4E5B9ULL; x^=x>>27; x*=0x94D049BB133111EBULL; x^=x>>31; return x; }
#define BUF 8192
typedef struct { FILE*f; Rec*buf; size_t n, pos; Rec last; int have_last; } In;
static int fill(In*s){ s->n=fread(s->buf,sizeof(Rec),BUF,s->f); s->pos=0; if(ferror(s->f)){ fprintf(stderr,"read error\n"); exit(3); } return s->n>0; }
static In*ins; static int *heap, hn;
static inline const Rec* top(int k){ return &ins[k].buf[ins[k].pos]; }
static void sift(int i){ for(;;){ int l=2*i+1, r=l+1, m=i; if(l<hn && cmp(top(heap[l]),top(heap[m]))<0) m=l; if(r<hn && cmp(top(heap[r]),top(heap[m]))<0) m=r; if(m==i) return; int t=heap[i]; heap[i]=heap[m]; heap[m]=t; i=m; } }
int main(int argc,char**argv){
  if(argc<4 || sizeof(Rec)!=24) return 2;
  const char*pre=argv[1]; unsigned long long per=strtoull(argv[2],0,10); if(per<1) return 2;
  int k=argc-3; ins=calloc(k,sizeof(In)); heap=malloc(sizeof(int)*k); hn=0;
  for(int i=0;i<k;i++){ ins[i].f=fopen(argv[3+i],"rb"); if(!ins[i].f){ perror(argv[3+i]); return 2; } ins[i].buf=malloc(sizeof(Rec)*BUF); if(!ins[i].buf) return 5;
    setvbuf(ins[i].f,NULL,_IOFBF,1<<20); if(fill(&ins[i])) heap[hn++]=i; }
  for(int i=hn/2-1;i>=0;i--) sift(i);
  unsigned long long nin=0, nout=0, infile=0; int nf=0; FILE*g=NULL; char name[4096]; uint64_t s1=0,s2=0,x=0; Rec last; int have=0;
  static Rec ob[BUF]; size_t on=0;
  while(hn>0){
    int q=heap[0]; In*s=&ins[q]; Rec r=*top(q); nin++;
    if(s->have_last && cmp(&s->last,&r)>0){ fprintf(stderr,"input %s is not sorted\n",argv[3+q]); return 6; }
    s->last=r; s->have_last=1;
    if(!have || cmp(&last,&r)!=0){
      if(!g || infile==per){ if(g){ if(on && fwrite(ob,sizeof(Rec),on,g)!=on){ fprintf(stderr,"write error\n"); return 3; } on=0; if(fclose(g)){ fprintf(stderr,"write error\n"); return 3; } }
        snprintf(name,sizeof name,"%s.%03d.bin",pre,nf++); g=fopen(name,"wb"); if(!g){ perror(name); return 2; } infile=0; }
      ob[on++]=r; if(on==BUF){ if(fwrite(ob,sizeof(Rec),on,g)!=on){ fprintf(stderr,"write error\n"); return 3; } on=0; }
      infile++; nout++; last=r; have=1;
      uint64_t a=mix(r.lo^0x9E3779B97F4A7C15ULL), b=mix(r.hi+0xD1B54A32D192ED03ULL), c=mix(((uint64_t)r.s1<<32)|r.s2);
      uint64_t h1=mix(a+2*b+3*c), h2=mix(a^(b<<1)^(c>>1)^0x632BE59BD9B4E019ULL); s1+=h1; s2+=h2; x^=h1; }
    s->pos++; if(s->pos==s->n && !fill(s)){ heap[0]=heap[--hn]; }
    if(hn>0) sift(0);
  }
  if(g){ if(on && fwrite(ob,sizeof(Rec),on,g)!=on){ fprintf(stderr,"write error\n"); return 3; } if(fclose(g)){ fprintf(stderr,"write error\n"); return 3; } }
  for(int i=0;i<k;i++){ if(fread(&last,1,1,ins[i].f)!=0){ fprintf(stderr,"input %s has a partial record\n",argv[3+i]); return 4; } fclose(ins[i].f); }
  printf("records_in %llu records_out %llu files %d sum1 %llu sum2 %llu xor %llu\n",nin,nout,nf,(unsigned long long)s1,(unsigned long long)s2,(unsigned long long)x);
  return 0; }
