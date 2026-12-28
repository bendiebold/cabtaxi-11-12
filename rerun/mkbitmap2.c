// mkbitmap2.c : a window of the table of norms.  usage: mkbitmap2 LO HI outfile     (LO a multiple of 8)
//   Bit (i - LO) of the output file is 1 exactly when LO <= i <= HI|7, i >= 1, and i is a norm x^2 - x y + y^2,
//   that is, when every prime p = 2 (mod 3) divides i to an even power.  With LO = 0 this is mkbitmap.c.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
typedef unsigned long long ull;
int main(int argc,char**argv){
  if(argc<4) return 2;
  ull LO=strtoull(argv[1],0,10), BMAX=strtoull(argv[2],0,10)|7ULL;
  if((LO&7)||LO>BMAX){ fprintf(stderr,"LO must be a multiple of 8 and at most HI\n"); return 2; }
  ull R=(ull)sqrtl((long double)BMAX)+2; while(R*R<=BMAX) R++;
  char *sv=calloc(R+1,1); unsigned *pr=malloc(sizeof(unsigned)*(R/2+16)); size_t np=0;
  for(ull i=2;i<=R;i++) if(!sv[i]){ pr[np++]=(unsigned)i; for(ull j=i*i;j<=R;j+=i) sv[j]=1; }
  FILE*f=fopen(argv[3],"wb"); if(!f){ perror("out"); return 2; }
  const ull SEG=1ULL<<20; ull *rem=malloc(SEG*sizeof(ull)); unsigned char *dead=malloc(SEG), *out=malloc(SEG/8);
  ull count=0;
  for(ull lo=LO; lo<=BMAX; lo+=SEG){
    ull hi=lo+SEG-1; if(hi>BMAX) hi=BMAX; ull len=hi-lo+1;
    for(ull i=0;i<len;i++){ rem[i]=lo+i; dead[i]=0; }
    for(size_t k=0;k<np;k++){ ull p=pr[k]; if(p*p>hi) break; ull m=((lo+p-1)/p)*p; if(m==0) m=p;
      int inert=(p%3==2);
      for(; m<=hi; m+=p){ ull r=rem[m-lo]; int e=0; do{ r/=p; e++; } while(r%p==0); rem[m-lo]=r; if(inert&&(e&1)) dead[m-lo]=1; } }
    memset(out,0,SEG/8);
    for(ull i=0;i<len;i++){ ull v=lo+i; if(v>=1 && !dead[i] && !(rem[i]>1 && rem[i]%3==2)){ out[i>>3]|=(unsigned char)(1u<<(i&7)); count++; } }
    if(fwrite(out,1,len/8,f)!=len/8){ fprintf(stderr,"write failed\n"); return 2; }
  }
  if(fclose(f)){ perror("close"); return 2; }
  printf("lo %llu hi %llu norms %llu\n",LO,BMAX,count);
  return 0;
}
