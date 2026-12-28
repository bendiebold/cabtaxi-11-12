
// collate2.c : the grouping and vertex-cover filter of collate.c, in two steps that can each run as many processes at once.
//   collate2 split NB tmpdir tag listfile
//       reads the record files named in listfile (24-byte records: u64 n low, u64 n high, u32 s1, u32 s2, with s1 > s2)
//       and writes each record to tmpdir/b<bucket>_<tag>.bin, bucket = hash(n) mod NB.
//   collate2 merge THR NB tmpdir outprefix BLO BHI NTAGS
//       for every bucket b with BLO <= b < BHI: loads tmpdir/b<b>_<t>.bin for t = 000 .. NTAGS-1, sorts, removes duplicates,
//       groups by n.  For each n: graph on the sums seen, one edge per pair found; tau = (seen sums) - (largest pair-free set).
//       Writes outprefix.cand.txt "n seen pairs tau s..." for every n with tau >= THR, outprefix.w2in.txt "n s..." (the input
//       of ways2 for the same numbers), and statistics on stdout (the same lines as collate.c).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <math.h>
typedef unsigned __int128 u128; typedef unsigned long long ull;
typedef struct { ull lo, hi; unsigned s1, s2; } Rec;
static int cmp(const void*a,const void*b){ const Rec*x=a,*y=b;
  if(x->hi!=y->hi) return x->hi<y->hi?-1:1;
  if(x->lo!=y->lo) return x->lo<y->lo?-1:1;
  if(x->s1!=y->s1) return x->s1<y->s1?-1:1;
  if(x->s2!=y->s2) return x->s2<y->s2?-1:1;
  return 0; }
static u128 isqrt128(u128 v){ if(v==0) return 0; u128 r=(u128)sqrtl((long double)v); while(r*r>v) r--; while((r+1)*(r+1)<=v) r++; return r; }
static int is_way(u128 n, ull s){ if(s==0||n%s) return 0; u128 m=n/s, ss=(u128)s*s; if(4*m<ss) return 0; u128 w=4*m-ss; if(w%3) return 0; w/=3; u128 t=isqrt128(w); return t*t==w; }
static void pr128(FILE*f,u128 v){ char b[48]; int i=47; b[47]=0; if(!v){fputs("0",f);return;} while(v){ b[--i]='0'+(int)(v%10); v/=10; } fputs(b+i,f); }
static ull adjm[64];
static int mis(ull mask){ if(!mask) return 0; int v=__builtin_ctzll(mask); ull rest=mask&~(1ULL<<v);
  if(!(adjm[v]&mask)) return 1+mis(rest);
  int a=1+mis(rest&~adjm[v]), b=mis(rest); return a>b?a:b; }
static inline ull bucket_hash(ull lo, ull hi){ ull h=lo*0x9E3779B97F4A7C15ULL ^ (hi+0x632BE59BD9B4E019ULL)*0xD6E8FEB86659FD93ULL; h^=h>>32; return h; }

static int do_split(int NB, const char*tmp, const char*tag, const char*listfile){
  char path[4096];
  FILE **bk=malloc((size_t)NB*sizeof(FILE*)); if(!bk){ fprintf(stderr,"out of memory\n"); return 2; }
  for(int i=0;i<NB;i++){ snprintf(path,sizeof path,"%s/b%05d_%s.bin",tmp,i,tag); bk[i]=fopen(path,"wb"); if(!bk[i]){perror(path);return 2;} setvbuf(bk[i],NULL,_IOFBF,1<<16); }
  FILE*lf=fopen(listfile,"r"); if(!lf){perror("list");return 2;}
  size_t BL=1<<16; Rec*buf=malloc(BL*sizeof(Rec)); ull nread=0, nfiles=0; char line[4096];
  while(fgets(line,sizeof line,lf)){ size_t L=strlen(line); while(L&&(line[L-1]=='\n'||line[L-1]=='\r')) line[--L]=0; if(!L) continue;
    FILE*f=fopen(line,"rb"); if(!f){perror(line);return 2;} nfiles++;
    fseek(f,0,SEEK_END); long sz=ftell(f); rewind(f); if(sz%24){ fprintf(stderr,"%s: size is not a whole number of records\n",line); return 2; }
    size_t k;
    while((k=fread(buf,sizeof(Rec),BL,f))>0){ for(size_t i=0;i<k;i++){
        if(fwrite(&buf[i],sizeof(Rec),1,bk[bucket_hash(buf[i].lo,buf[i].hi)%(ull)NB])!=1){ fprintf(stderr,"bucket write failed\n"); return 2; } } nread+=k; }
    if(ferror(f)){ fprintf(stderr,"read error %s\n",line); return 2; }
    fclose(f); }
  fclose(lf);
  for(int i=0;i<NB;i++){ if(fclose(bk[i])){ perror("close bucket"); return 2; } }
  printf("records_read %llu files %llu\n",nread,nfiles);
  return 0;
}

static int do_merge(int THR, int NB, const char*tmp, const char*pre, int blo, int bhi, int ntags){
  char path[4096];
  snprintf(path,sizeof path,"%s.cand.txt",pre); FILE*fc=fopen(path,"w"); if(!fc){perror(path);return 2;}
  snprintf(path,sizeof path,"%s.w2in.txt",pre); FILE*fw=fopen(path,"w"); if(!fw){perror(path);return 2;}
  ull nread=0, nfiles=0, nuniq=0, nnum=0, ncand=0, nbad=0, nbig=0; static ull hp[66], hv[66], ht[66]; int maxv=0;
  for(int b=blo;b<bhi;b++){
    size_t n=0;
    for(int t=0;t<ntags;t++){ snprintf(path,sizeof path,"%s/b%05d_%03d.bin",tmp,b,t); FILE*f=fopen(path,"rb"); if(!f){perror(path);return 2;}
      fseek(f,0,SEEK_END); long sz=ftell(f); fclose(f); if(sz%24){ fprintf(stderr,"%s: size is not a whole number of records\n",path); return 2; } n+=(size_t)sz/24; }
    Rec*r=malloc((n?n:1)*sizeof(Rec)); if(!r){ fprintf(stderr,"out of memory\n"); return 2; }
    size_t got=0;
    for(int t=0;t<ntags;t++){ snprintf(path,sizeof path,"%s/b%05d_%03d.bin",tmp,b,t); FILE*f=fopen(path,"rb"); if(!f){perror(path);return 2;}
      size_t k; while(got<n && (k=fread(r+got,sizeof(Rec),n-got,f))>0) got+=k;
      if(ferror(f)){ fprintf(stderr,"read error %s\n",path); return 2; } fclose(f); nfiles++; }
    if(got!=n){ fprintf(stderr,"short read in bucket %d\n",b); return 2; }
    nread+=n;
    for(size_t i=0;i<n;i++){ if(bucket_hash(r[i].lo,r[i].hi)%(ull)NB!=(ull)b){ fprintf(stderr,"record in the wrong bucket %d\n",b); return 2; } }
    qsort(r,n,sizeof(Rec),cmp);
    size_t i=0;
    while(i<n){
      size_t j=i, w=i;
      while(j<n && r[j].hi==r[i].hi && r[j].lo==r[i].lo){ if(j==i || r[j].s1!=r[w-1].s1 || r[j].s2!=r[w-1].s2){ r[w++]=r[j]; } j++; }
      size_t g=w-i; nuniq+=g; nnum++;
      u128 nn=((u128)r[i].hi<<64)|r[i].lo;
      for(size_t k=i;k<w;k++){ if(!(r[k].s1>r[k].s2 && r[k].s2>=1 && is_way(nn,r[k].s1) && is_way(nn,r[k].s2))) nbad++; }
      unsigned vs[64]; int nvv=0, big=0;
      for(size_t k=i;k<w && !big;k++){ unsigned ss[2]={r[k].s1,r[k].s2}; for(int q=0;q<2;q++){ int found=0; for(int t=0;t<nvv;t++) if(vs[t]==ss[q]){found=1;break;} if(!found){ if(nvv==64){big=1;break;} vs[nvv++]=ss[q]; } } }
      int tau=-1;
      if(!big){
        if(nvv>maxv) maxv=nvv;
        hp[g<64?g:64]++; hv[nvv]++;
        if((long)g>=THR){                         /* tau cannot exceed the number of pairs */
          for(int t=0;t<nvv;t++) adjm[t]=0;
          for(size_t k=i;k<w;k++){ int a=-1,c=-1; for(int t=0;t<nvv;t++){ if(vs[t]==r[k].s1) a=t; if(vs[t]==r[k].s2) c=t; } adjm[a]|=1ULL<<c; adjm[c]|=1ULL<<a; }
          int al=mis(nvv==64?~0ULL:((1ULL<<nvv)-1)); tau=nvv-al; ht[tau<64?tau:64]++;
        }
      } else nbig++;
      if(big || tau>=THR){ ncand++; pr128(fc,nn); fprintf(fc," %d %zu %d",big?-1:nvv,g,tau); pr128(fw,nn);
        if(!big){ for(int a=0;a<nvv;a++) for(int c=a+1;c<nvv;c++) if(vs[c]<vs[a]){unsigned t=vs[a];vs[a]=vs[c];vs[c]=t;}
                  for(int t=0;t<nvv;t++){ fprintf(fc," %u",vs[t]); fprintf(fw," %u",vs[t]); } }
        fputc('\n',fc); fputc('\n',fw); }
      i=j;
    }
    free(r);
  }
  if(fclose(fc)){ perror("close cand"); return 2; } if(fclose(fw)){ perror("close w2in"); return 2; }
  printf("records_read %llu files %llu unique_records %llu numbers %llu candidates %llu bad_records %llu big_groups %llu max_seen_ways %d\n",nread,nfiles,nuniq,nnum,ncand,nbad,nbig,maxv);
  printf("pairs_per_number"); for(int k=1;k<=64;k++) if(hp[k]) printf(" %d:%llu",k,hp[k]); printf("\n");
  printf("seen_ways_per_number"); for(int k=1;k<=64;k++) if(hv[k]) printf(" %d:%llu",k,hv[k]); printf("\n");
  printf("tau_of_numbers_with_enough_pairs"); for(int k=0;k<=64;k++) if(ht[k]) printf(" %d:%llu",k,ht[k]); printf("\n");
  return 0;
}

int main(int argc,char**argv){
  if(sizeof(Rec)!=24){ fprintf(stderr,"bad record size\n"); return 2; }
  if(argc==6 && !strcmp(argv[1],"split")){ int NB=atoi(argv[2]); if(NB<1||NB>65536||strlen(argv[4])!=3){ fprintf(stderr,"bad setup\n"); return 2; }
    return do_split(NB,argv[3],argv[4],argv[5]); }
  if(argc==9 && !strcmp(argv[1],"merge")){ int THR=atoi(argv[2]), NB=atoi(argv[3]), blo=atoi(argv[6]), bhi=atoi(argv[7]), nt=atoi(argv[8]);
    if(NB<1||NB>65536||blo<0||bhi>NB||blo>=bhi||nt<1||nt>999){ fprintf(stderr,"bad setup\n"); return 2; }
    return do_merge(THR,NB,argv[4],argv[5],blo,bhi,nt); }
  fprintf(stderr,"usage: collate2 split NB tmpdir tag listfile | collate2 merge THR NB tmpdir outprefix BLO BHI NTAGS\n"); return 2;
}
