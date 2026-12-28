// fpipe.c : fingerprint of a stream of 24-byte pair records read from standard input (a pipe is fine: no seek).
//        usage: fpipe < records   ->   "records N sum1 S1 sum2 S2 xor X zero Z"
// The same order-free fingerprint as fp.c (two sums modulo 2^64 and one xor of mixed record values).
// Z counts records whose number n is zero (no valid record has n = 0).
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef struct { uint64_t lo, hi; uint32_t s1, s2; } Rec;
static inline uint64_t mix(uint64_t x){ x^=x>>30; x*=0xBF58476D1CE4E5B9ULL; x^=x>>27; x*=0x94D049BB133111EBULL; x^=x>>31; return x; }
int main(void){
  if(sizeof(Rec)!=24) return 2;
  static unsigned char raw[24*(1<<16)]; size_t have=0, k; unsigned long long n=0, zero=0; uint64_t s1=0,s2=0,x=0;
  while((k=fread(raw+have,1,sizeof(raw)-have,stdin))>0){
    have+=k; size_t m=have/24; const Rec*buf=(const Rec*)raw;
    for(size_t i=0;i<m;i++){
      uint64_t a=mix(buf[i].lo^0x9E3779B97F4A7C15ULL), b=mix(buf[i].hi+0xD1B54A32D192ED03ULL), c=mix(((uint64_t)buf[i].s1<<32)|buf[i].s2);
      uint64_t h1=mix(a+2*b+3*c), h2=mix(a^(b<<1)^(c>>1)^0x632BE59BD9B4E019ULL);
      s1+=h1; s2+=h2; x^=h1; if(buf[i].lo==0 && buf[i].hi==0) zero++; }
    n+=m; size_t rest=have-m*24; if(rest) memmove(raw,raw+m*24,rest); have=rest; }
  if(ferror(stdin)){ fprintf(stderr,"read error\n"); return 3; }
  if(have){ fprintf(stderr,"size is not a whole number of records\n"); return 4; }
  printf("records %llu sum1 %llu sum2 %llu xor %llu zero %llu\n",n,(unsigned long long)s1,(unsigned long long)s2,(unsigned long long)x,zero);
  return 0;
}
