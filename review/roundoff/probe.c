/* Optional arithmetic probe for an available image. No dataset or point scan. */
#include <fenv.h>
#include <float.h>
#include <stdio.h>
#include <math.h>
int main(void) {
  volatile long double one=1.L, ulp=0x1p-63L;
  volatile long double sum=one+ulp;
  volatile double half=2.5;
  volatile long double lhalf=-2.5L;
  int ok=FLT_RADIX==2 && DBL_MANT_DIG==53 && LDBL_MANT_DIG>=64 &&
         FLT_EVAL_METHOD==0 && fegetround()==FE_TONEAREST &&
         sum-one==ulp && nearbyint(half)==2.0 && roundl(lhalf)==-3.L;
  printf("radix %d, double %d bits, long double %d bits, eval method %d, nearest %d\n",
         FLT_RADIX,DBL_MANT_DIG,LDBL_MANT_DIG,FLT_EVAL_METHOD,fegetround()==FE_TONEAREST);
#if defined(__x86_64__) || defined(__i386__)
  unsigned short cw;
  unsigned mxcsr;
  __asm__ volatile ("fnstcw %0" : "=m"(cw));
  __asm__ volatile ("stmxcsr %0" : "=m"(mxcsr));
  printf("x87 control 0x%04x, MXCSR 0x%08x\n",(unsigned)cw,mxcsr);
  ok = ok && (cw & 0x0f00)==0x0300 && !(mxcsr & 0xe040);
#endif
  puts(ok?"PASS for the tested process only":"Investigate before relying on this environment");
  return !ok;
}
