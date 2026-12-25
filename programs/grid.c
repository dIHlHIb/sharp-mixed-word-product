/* Exact finite-grid search at p=6. Compile with cc -O2 grid.c -o grid.
   Run ./grid [microseconds-to-pause-per-slice]. One thread. */
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <unistd.h>
typedef int64_t I;
typedef __int128 Wide;

static inline I R(I a) {
    uint64_t b = (uint64_t)llabs(a);
    if (b < 64) return a;
    int k = 58 - __builtin_clzll(b);
    uint64_t q = b >> k;
    I z = ((b + ((1ULL << k) >> 1) - 1 + (q & 1)) >> k) << k;
    return a < 0 ? -z : z;
}

static inline int ok(I h, I t) {
    return !t || (h && 64*llabs(t) < (1LL << (64-__builtin_clzll(llabs(h)))));
}

int main(int argc, char **argv) {
    int pause_us = argc>1 ? atoi(argv[1]) : 0;
    I best = -1, base = 1, hit[4]={0}, record[5]={0};
    /* x units 2^-12, y units 2^-18, product units 2^-30. Values
       and sums are < 2^35, scaled errors < 2^54. Cross products use Wide. */
    for (I x=4096; x<8192; x+=128) {
        for (I l=-64; l<=64; ++l) {
            if ((l && llabs(l)<32) || R(x+l)!=x) continue;
            for (I y=262144; y<524288; y+=8192) {
                I H=R(x*y), L=x*y-H, B=R(l*y), b=l*y-B;
                for (I m=-8064; m<=8064; m+=128) {
                    if (m && llabs(m)<4096) continue;
                    I A=R(x*m), a=x*m-A, w=R(A+B), d=A+B-w;
                    I v=R(L+w), t=L+w-v, C=R(l*m+d);
                    I end=m ? 126 : 0;
                    for (I n=-end; n<=end; n+=2) {
                        if (n && llabs(n)<64) continue;
                        I D=R(x*n+b), Z=R(D+a);
                        I j=R(C+Z), e4=C+Z-j;
                        I k=R(t+j), e3=t+j-k;
                        I i=R(v+k), e2=v+k-i;
                        I h=R(H+i), e1=H+i-h;
                        I out[4], r=R(e1+e2), f=e1+e2-r;
                        int len=0, mask=0;
                        if (f) { out[len++]=r; mask=2; } else f=r;
                        r=R(f+e3);
                        f=f+e3-r;
                        if (f) { out[len++]=r; ++mask; } else f=r;
                        out[len]=R(f+e4);
                        out[len+1]=f+e4-out[len];
                        ++hit[mask];
                        I den=(x+l)*(y+m+n);
                        I num=llabs(den-h-out[0]-out[1])*262144;
                        /* sqrt(u) = 1/8 */
                        if (8*num>=79*den || !ok(h,out[0]) || !ok(out[0],out[1])) {
                            printf("failed %lld %lld %lld %lld %lld\n",
                                (long long)x,(long long)l,(long long)y,(long long)m,(long long)n);
                            return 1;
                        }
                        if ((Wide)num*base>(Wide)best*den) {
                            best=num; base=den;
                            record[0]=x; record[1]=l; record[2]=y; record[3]=m; record[4]=n;
                        }
                    }
                }
            }
            if (pause_us>0) usleep(pause_us);
        }
    }
    printf("maximum %lld/%lld at", (long long)best, (long long)base);
    for (int k=0;k<5;k++) printf(" %lld", (long long)record[k]);
    printf("\nbranch counts");
    for (int k=0;k<4;k++) printf(" %lld", (long long)hit[k]);
    puts("");
    return 0;
}
