// Empirical primal score at q, with the q=1 exact expectation as a diagnostic.
#include <cmath>
#include <cstdio>
#include <vector>
#include <array>
#include <random>
#include <algorithm>
using namespace std;
double exitprob(const int *h,int i,int step){
    double a[132]={},b[132]={}; int H=h[i];
    a[H]=1; double p=0;
    double *u=a,*v=b;
    for(int j=i+step;;j+=step){
        p+=u[1]/2;
        if(h[j]<=0)break;
        for(int k=1;k<=h[j];k++) v[k]=(u[k-1]+u[k+1])/2;
        v[h[j]+1]=v[h[j]+2]=0;
        swap(u,v);
    }
    return p;
}
array<double,3> score(int H,double q,mt19937_64& rng){
    int h[260];for(int j=0;j<=2*H;j++)h[j]=min(j,2*H-j);
    int i=H; double z=1,zq=1, len=1;
    while(h[i]){
        double a=exitprob(h,i,1), b=exitprob(h,i,-1);
        z+=a*b; zq+=pow(a*b,q);++len;
        h[i]-=2;
        int d=rng()&1 ? 1 : -1;
        do i+=d;while(i+d>=0 && i+d<=2*H && h[i+d]>h[i]);
    }
    return {z,zq,len};
}
double c(int m){double z=1;for(int j=1;j<=m;j++)z*=(2.*j-1)/(2*j);return z;}
int main(int argc, char**argv){
    double q=argc>1?atof(argv[1]):1.22103;
    puts("n\ttrials\tV1\tsample1\tse1\tsampleq\tseq\tlength\theatq\tgauss\tlogscore");
    for(int n:{4,8,16,32,64,128}){
        int H=n/2-1,T= n<32?300000:n<64?150000:n<128?50000:16000;
        double z=0,zq=0,v=0,vq=0,l=0;
        #pragma omp parallel for reduction(+:z,zq,v,vq,l) schedule(dynamic)
        for(int t=0;t<T;t++){
           mt19937_64 rng(91724591+t);
           auto [x,y,k]=score(H,q,rng);z+=x;zq+=y;v+=x*x;vq+=y*y;l+=k;
        }
        z/=T;zq/=T;l/=T;
        double heat=2./3*(2*n-1)*c(n-1);
        printf("%d\t%d\t%.10g\t%.10g\t%.6g\t%.10g\t%.6g\t%.7g\t%.10g\t%.10g\t%.8g\n",n,T,.5+(2*H+1)*c(H)/2,z,sqrt(max(0.,(v/T-z*z)/(T-1))),zq,sqrt(max(0.,(vq/T-zq*zq)/(T-1))),l,1+pow(4,1-q)*(heat-1),pow(n,acos(1-1/q)/M_PI),log(zq)/log(n));fflush(stdout);
    }
}
