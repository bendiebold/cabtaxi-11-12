// pairs_bf.c : every pair of ways of every number up to X, by plain search, with counts by size, primitivity and sign.
//
//   n = x^3 + y^3 (x >= y, x + y > 0, y may be zero or negative).  s = x + y, t = x - y, 4 n = s (s^2 + 3 t^2), s = t mod 2.
//   The program lists every (s, t) with n <= X, window by window in n, sorts each window by n and takes every pair of
//   ways of the same n.  For a pair: g = gcd(x1, y1, x2, y2) (primitive if g = 1), the sign class = how many of the two
//   ways have a negative cube (0 = a taxicab pair), the height = max(x1, x2).
//
// usage: pairs_bf X W part parts edges.txt out.txt
//   X      the bound (decimal, below 2^62)
//   W      number of windows in n (each holds about the same number of ways)
//   part, parts   this process does the windows w with w % parts == part
//   edges.txt     one integer a line: bin k holds the n with edge[k] <= n < edge[k+1]
//   out.txt       lines "n k cls all prim" (pairs in bin k of sign class cls: all, and those with g = 1),
//                 "h k cls prim" (primitive pairs whose height lies in bin k), "w k ways numbers" (numbers in bin k with that many ways)
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
typedef unsigned long long ull; typedef unsigned __int128 u128;
static ull isq(ull v){ ull r=(ull)sqrtl((long double)v); while(r*r>v) r--; while((r+1)*(r+1)<=v) r++; return r; }
static ull gcd(ull a, ull b){ while(b){ ull t=a%b; a=b; b=t; } return a; }
static ull *E; static int NE;
static int bin_of(ull v){ int lo=0, hi=NE-1; if(v<E[0]) return -1; while(hi-lo>1){ int m=(lo+hi)/2; if(E[m]<=v) lo=m; else hi=m; } return (E[hi]<=v)?hi:lo; }
#define MAXB 600
static ull cn[MAXB][3][2], ch[MAXB][3], cw[MAXB][20];
static ull pairs_total, prim_total, numbers_total, ways_total;
typedef struct { ull n; unsigned s; } R;
static int cmpR(const void*a,const void*b){ const R*x=a,*y=b; if(x->n!=y->n) return x->n<y->n?-1:1; return x->s<y->s?-1:(x->s>y->s); }

static FILE*dump;
static void do_pair(ull n, ull s1, ull t1, ull s2, ull t2, int b){
  if(dump){ struct { uint64_t lo, hi; uint32_t a, c; } r; r.lo=n; r.hi=0; r.a=(uint32_t)(s1<s2?s1:s2); r.c=(uint32_t)(s1<s2?s2:s1); fwrite(&r,24,1,dump); }
  long long x1=(long long)(s1+t1)/2, y1=((long long)s1-(long long)t1)/2, x2=(long long)(s2+t2)/2, y2=((long long)s2-(long long)t2)/2;
  ull g=gcd(gcd((ull)x1,(ull)llabs(y1)),gcd((ull)x2,(ull)llabs(y2)));
  int cls=(y1<0)+(y2<0);
  cn[b][cls][0]++; pairs_total++;
  if(g==1){ cn[b][cls][1]++; prim_total++; ull H=(ull)(x1>x2?x1:x2); int hb=bin_of(H); if(hb>=0) ch[hb][cls]++; }
}

int main(int argc,char**argv){
  if(argc<7){ fprintf(stderr,"usage: pairs_bf X W part parts edges.txt out.txt\n"); return 2; }
  ull X=strtoull(argv[1],0,10); int W=atoi(argv[2]), part=atoi(argv[3]), parts=atoi(argv[4]);
  FILE*fe=fopen(argv[5],"r"); if(!fe){ perror("edges"); return 2; }
  E=malloc(sizeof(ull)*MAXB); NE=0; char line[128];
  while(fgets(line,sizeof line,fe) && NE<MAXB){ if(strlen(line)>20) break; E[NE++]=strtoull(line,0,10); }   /* edges above 2^63 are not needed here */
  fclose(fe);
  if(getenv("PAIRS_DUMP")){ dump=fopen(getenv("PAIRS_DUMP"),"wb"); if(!dump){ perror("dump"); return 2; } }   /* optional: every pair as a 24-byte record */
  ull smax=0; { long double c=cbrtl(4.0L*(long double)X); smax=(ull)c+2; while((u128)smax*smax*smax>(u128)4*X) smax--; }
  size_t cap=1<<20, cap2=0, capc=0; R*buf=malloc(cap*sizeof(R)), *buf2=NULL; unsigned*cnt=NULL;
  for(int w=part; w<W; w+=parts){
    /* window edges so that windows hold about the same number of ways: the count of ways up to n grows like n^(2/3) */
    ull lo=(ull)((long double)X*powl((long double)w/W,1.5L)), hi=(w==W-1)?X+1:(ull)((long double)X*powl((long double)(w+1)/W,1.5L));
    if(w==0) lo=1;
    size_t m=0;
    for(ull s=1; s<=smax; s++){
      u128 s3=(u128)s*s*s; if(s3>(u128)4*X) break;
      /* least t >= 0 with the parity of s and n >= lo */
      ull t; if((u128)4*lo<=s3) t=s&1; else { u128 v=((u128)4*lo-s3)/(3*(u128)s); t=isq((ull)v); if(t>0) t--; if((t&1)!=(s&1)) t++; }
      for(;;t+=2){
        u128 f=s3+3*(u128)s*t*t; ull n=(ull)(f/4);
        if(n>=hi) break;
        if(n<lo) continue;
        if(m==cap){ cap*=2; buf=realloc(buf,cap*sizeof(R)); if(!buf){ fprintf(stderr,"memory\n"); return 3; } }
        buf[m].n=n; buf[m].s=(unsigned)s; m++;
      }
    }
    /* sort by n: one counting pass into about m buckets by the high bits of n - lo, then insertion sort inside each bucket */
    if(m>1){
      ull span=hi-lo; int bits=0; while(bits<63 && (span>>bits)) bits++;
      int lb=0; while(((size_t)1<<lb)<m) lb++; if(lb>27) lb=27;
      int shift=bits>lb?bits-lb:0; size_t nb=(size_t)1<<(bits-shift>0?bits-shift:0);
      if(cap2<m){ cap2=m; buf2=realloc(buf2,cap2*sizeof(R)); }
      if(capc<nb+1){ capc=nb+1; cnt=realloc(cnt,capc*sizeof(unsigned)); }
      if(!buf2||!cnt){ fprintf(stderr,"memory\n"); return 3; }
      memset(cnt,0,(nb+1)*sizeof(unsigned));
      for(size_t i=0;i<m;i++) cnt[((buf[i].n-lo)>>shift)+1]++;
      for(size_t b=0;b<nb;b++) cnt[b+1]+=cnt[b];
      for(size_t i=0;i<m;i++){ size_t b=(buf[i].n-lo)>>shift; buf2[cnt[b]++]=buf[i]; }
      for(size_t i=1;i<m;i++){ R v=buf2[i]; size_t j=i; while(j>0 && (buf2[j-1].n>v.n || (buf2[j-1].n==v.n && buf2[j-1].s>v.s))){ buf2[j]=buf2[j-1]; j--; } buf2[j]=v; }
      R*tmp=buf; buf=buf2; buf2=tmp; size_t tc=cap; cap=cap2; cap2=tc;
    }
    ways_total+=m;
    for(size_t i=0;i<m;){
      size_t j=i+1; while(j<m && buf[j].n==buf[i].n) j++;
      if(j-i>=2){
        ull n=buf[i].n; int b=bin_of(n); if(b<0){ fprintf(stderr,"bin\n"); return 4; }
        int k=(int)(j-i); numbers_total++; cw[b][k<19?k:19]++;
        ull ts[64]; if(k>64){ fprintf(stderr,"too many ways\n"); return 5; }
        for(int a=0;a<k;a++){ ull s=buf[i+a].s; u128 v=((u128)4*n-(u128)s*s*s)/(3*(u128)s); ts[a]=isq((ull)v); if((u128)s*s*s+3*(u128)s*ts[a]*ts[a]!=(u128)4*n){ fprintf(stderr,"not a way\n"); return 6; } }
        for(int a=0;a<k;a++) for(int c=a+1;c<k;c++) do_pair(n,buf[i+a].s,ts[a],buf[i+c].s,ts[c],b);
      }
      i=j;
    }
  }
  if(dump) fclose(dump);
  FILE*fo=fopen(argv[6],"w"); if(!fo){ perror("out"); return 2; }
  fprintf(fo,"total X %llu W %d part %d parts %d ways %llu numbers %llu pairs %llu primitive_pairs %llu\n",X,W,part,parts,ways_total,numbers_total,pairs_total,prim_total);
  for(int b=0;b<NE;b++){
    for(int c=0;c<3;c++) if(cn[b][c][0]) fprintf(fo,"n %d %d %llu %llu\n",b,c,cn[b][c][0],cn[b][c][1]);
    for(int c=0;c<3;c++) if(ch[b][c]) fprintf(fo,"h %d %d %llu\n",b,c,ch[b][c]);
    for(int k=2;k<20;k++) if(cw[b][k]) fprintf(fo,"w %d %d %llu\n",b,k,cw[b][k]);
  }
  fclose(fo); return 0;
}
