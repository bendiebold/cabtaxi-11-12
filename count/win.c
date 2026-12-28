
// win.c : all pairs of ways x^3+y^3 = n with nhi-delta <= n <= nhi, by plain search over (s,t).  usage: win nhi delta outfile
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef __int128 i128; typedef unsigned long long ull; typedef long long ll; typedef long double ld;
typedef struct { ull key; ull t; unsigned s; } Rec;
static int cmp(const void*a,const void*b){ const Rec*x=a,*y=b; if(x->key<y->key) return -1; if(x->key>y->key) return 1; return x->s<y->s?-1:(x->s>y->s); }
static i128 parse128(const char*s){ i128 v=0; while(*s>='0'&&*s<='9'){ v=v*10+(*s-'0'); s++; } return v; }
static void pr128(FILE*f, i128 v){ char buf[64]; int i=62; buf[63]=0; if(v==0){fputs("0",f);return;} while(v>0){ buf[i--]='0'+(int)(v%10); v/=10; } fputs(buf+i+1,f); }
int main(int argc,char**argv){
  i128 nhi=parse128(argv[1]); ull delta=strtoull(argv[2],0,10); i128 nlo=nhi-(i128)delta; if(nlo<1) nlo=1;
  size_t cap=(size_t)1<<24, cnt=0; Rec*R=malloc(cap*sizeof(Rec)); if(!R) return 3;
  for(ll s=1; (i128)s*s*s<=4*nhi; s++){
    ld a=((ld)(4*nlo)/(ld)s-(ld)s*(ld)s)/3; if(a<0) a=0;
    ll t=(ll)floorl(sqrtl(a))-2; if(t<0) t=0; if((t&1)!=(s&1)) t++;
    for(;;t+=2){
      i128 n4=(i128)s*((i128)s*s+3*(i128)t*t);
      if(n4>4*nhi) break;
      if(n4>=4*nlo){ if(cnt==cap){ cap*=2; R=realloc(R,cap*sizeof(Rec)); if(!R) return 3; } R[cnt].key=(ull)(n4/4-nlo); R[cnt].t=(ull)t; R[cnt].s=(unsigned)s; cnt++; }
    }
  }
  qsort(R,cnt,sizeof(Rec),cmp);
  FILE*f=fopen(argv[3],"w"); size_t pairs=0, nums=0;
  for(size_t i=0;i<cnt;){ size_t j=i; while(j<cnt&&R[j].key==R[i].key) j++;
    if(j-i>=2){ nums++; for(size_t a=i;a<j;a++) for(size_t b=a+1;b<j;b++){ /* R sorted by s ascending: b has the larger sum */
        pr128(f,nlo+(i128)R[i].key); fprintf(f," %u %llu %u %llu\n",R[b].s,R[b].t,R[a].s,R[a].t); pairs++; } }
    i=j; }
  fclose(f);
  fprintf(stderr,"ways in window %zu, numbers with at least two ways %zu, pairs %zu\n",cnt,nums,pairs);
  return 0;
}
