// Depth and discounted value for the pure sign game with erasures.
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <string>
using namespace std;
int main(int argc,char**argv){
 int n=argc>1?stoi(argv[1]):14;
 int T=argc>2?stoi(argv[2]):50;
 int D=argc>3?stoi(argv[3]):100;
 int price=argc>4?stoi(argv[4]):0;
 // state pivot i with no new mark yet; z all other positions carrying marks.
 // signs before i plus, after i minus. a value at this state includes max(stop, pay for another placement).
 int K=1<<(n-1);
 vector<int>P(n*K),F(n*K);
 for(int j=0;j<n;j++)for(int z=0;z<K;z++)P[j*K+z]=__builtin_popcount(z)*D;
 for(int t=0;t<T;t++){
  int changed=0,best=0;
  #pragma omp parallel for reduction(max:best,changed) schedule(static)
  for(int i=0;i<n;i++){
    int low=(1<<i)-1;
    for(int z=0;z<K;z++){
        int a=z&low,b=(z>>i)<<(i+1);
        int mine=__builtin_popcount(z)*D;
        int plus=mine+D,minus=mine+D;
        for(int j=0;j<i;j++){
           int l=(a&((1<<j)-1))|(b>>1);
           plus=max(plus,P[j*K+l]);
           minus=max(minus,P[j*K+l+(1<<(i-1))]);
        }
        for(int j=i+1;j<n;j++){
           int l=a+((b>>(j+1))<<j);
           minus=max(minus,P[j*K+l]);
           plus=max(plus,P[j*K+l+(1<<i)]);
        }
        // The chooser may discard a played sign if no newer pivot is used, but the
        // counterexample game may terminate after counting that sign.
        int val=max(mine,min(plus,minus)-price);
        F[i*K+z]=val;
        if(!z)best=max(best,val);
        changed=max(changed,val-P[i*K+z]);
    }
  }
  P.swap(F);
  printf("%d\t%d\t%d\t%d\t%d\t%d\n",n,D,price,t+1,best,changed);
  if(!changed)break;
 }
}
