// fp.c : fingerprint of a file of 24-byte pair records that does not depend on their order.
//        usage: fp file   ->   "records N sum1 S1 sum2 S2 xor X"  (two sums modulo 2^64 and one xor of mixed record values)
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef struct { uint64_t lo, hi; uint32_t s1, s2; } Rec;
static inline uint64_t mix(uint64_t x){ x^=x>>30; x*=0xBF58476D1CE4E5B9ULL; x^=x>>27; x*=0x94D049BB133111EBULL; x^=x>>31; return x; }
int main(int argc,char**argv){
  if(argc<2 || sizeof(Rec)!=24) return 2;
  FILE*f=fopen(argv[1],"rb"); if(!f){ perror(argv[1]); return 2; }
  static Rec buf[1<<16]; size_t k; unsigned long long n=0; uint64_t s1=0,s2=0,x=0;
  while((k=fread(buf,sizeof(Rec),1<<16,f))>0){
    for(size_t i=0;i<k;i++){
      uint64_t a=mix(buf[i].lo^0x9E3779B97F4A7C15ULL), b=mix(buf[i].hi+0xD1B54A32D192ED03ULL), c=mix(((uint64_t)buf[i].s1<<32)|buf[i].s2);
      uint64_t h1=mix(a+2*b+3*c), h2=mix(a^(b<<1)^(c>>1)^0x632BE59BD9B4E019ULL);
      s1+=h1; s2+=h2; x^=h1; }
    n+=k; }
  if(ferror(f)){ fprintf(stderr,"read error\n"); return 3; }
  fseek(f,0,SEEK_END); if(ftell(f)%24){ fprintf(stderr,"size is not a whole number of records\n"); return 4; }
  fclose(f);
  printf("records %llu sum1 %llu sum2 %llu xor %llu\n",n,(unsigned long long)s1,(unsigned long long)s2,(unsigned long long)x);
  return 0;
}
