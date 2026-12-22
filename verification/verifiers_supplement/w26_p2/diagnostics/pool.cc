// Numerical policy search. Each stored profile has an explicit finite valid tree.
// Memory at the largest n is bounded by the number of directional support tests.
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <random>
#include <algorithm>
#include <tuple>
#include <fstream>
#include <functional>
using namespace std;
constexpr int N=129;
double q=1.22103;
struct Profile{ double x[N],y[N],score; int i,depth,l,r; double alpha; };
struct Dir{int a,b,c,d;double w,u,v,t;};
double support(const Profile &p,const Dir&d){
    return p.score+d.w*p.x[d.a]+d.u*p.x[d.b]+d.v*p.y[d.c]+d.t*p.y[d.d];
}
Profile leaf(int n,int i){
    Profile t{};t.i=i;t.depth=1;
    for(int k=1;k<=n;k++){t.x[k]=i>k;t.y[k]=i<k;}
    return t;
}
Profile combine(int n,int i,const Profile& l,const Profile& r,double a){
    Profile t{};t.i=i;t.depth=1+max(l.depth,r.depth);
    for(int k=1;k<i;k++)t.x[k]=a*l.x[k]+(1-a)*r.x[k];
    for(int k=i+1;k<=n;k++)t.y[k]=a*l.y[k]+(1-a)*r.y[k];
    t.score=a*l.score+(1-a)*r.score+pow(a*(1-a)*l.y[i]*r.x[i],q);
    return t;
}
double phi(double a){return pow(a*(1-a),q);}
double weight(double diff,double f){
    if(f<=0)return diff>0?1:0;
    // choose the better endpoint or the unique inner local maximum
    double z=abs(diff)/f;
    if(z>1)return diff>0?1:0;
    double a=.5,b=(1+sqrt(1/(2*q-1)))/2;
    for(int i=0;i<30;i++){
        double m=(a+b)*.5;
        if(q*pow(m*(1-m),q-1)*(2*m-1)>z)b=m;else a=m;
    }
    if(phi(a)<(1-a)*z)a=1;
    return diff>0?a:1-a;
}
int main(int argc,char**argv){
    int n=argc>1?atoi(argv[1]):8;
    int count=argc>2?atoi(argv[2]):64;
    int iters=argc>3?atoi(argv[3]):30;
    if(argc>4)q=stod(argv[4]);
    vector<vector<Profile>> hist;
    vector<vector<Dir>> dir(n+1);mt19937_64 gen(326955);
    auto randd=[&](){return (gen()>>11)*0x1p-53;};
    auto rndweight=[&](){return pow(2.,-4+6*randd());};
    vector<Profile> ls;
    for(int i=1;i<=n;i++){
        ls.push_back(leaf(n,i));
        if(i==1||i==n) continue;
        dir[i].push_back({0,0,0,0,0,0,0,0});
        for(int k=1;k<count;k++){
           auto pick=[&](int m){return 1+int(pow(randd(),1.7)*m);};
           int a=i-pick(i-1),b=i-pick(i-1),c=i+pick(n-i),d=i+pick(n-i);
           double x=(k%5==0?0:rndweight()),y=(k%5==1?0:rndweight());
           dir[i].push_back({a,b,c,d,x,(k%3==0?rndweight():0),y,(k%3==0?rndweight():0)});
        }
    }
    vector<Profile> pool=ls;
    int prevdepth=1;
    double best=-1;int besth=0,bests=0;
    for(int step=0;step<iters;step++){
      if(argc>5)hist.push_back(pool);
      vector<vector<Profile>> next(n+1);
      #pragma omp parallel for schedule(dynamic)
      for(int i=2;i<n;i++){
        vector<tuple<double,double,int>> L,R;
        for(Dir d:dir[i]){
            double opt=-1;int lopt=0,ropt=0;double aopt=0;
            L.clear();R.clear();
            for(int idx=0;idx<(int)pool.size();idx++){
                auto&p=pool[idx]; if(p.i==i)continue;
                auto&S=p.i<i?L:R;
                double b=support(p,d);
                double h=(p.i<i?p.y[i]:p.x[i]);h=pow(h,q);
                bool good=true;
                for(auto&[v,u,k]:S)if(b<=v&&h<=u){good=false;break;}
                if(good){
                   int len=0;for(auto z:S)if(b<get<0>(z)||h<get<1>(z))S[len++]=z;
                   S.resize(len);S.emplace_back(b,h,idx);
                }
            }
            for(auto [v,u,k]:L)for(auto [w,t,j]:R){
                double a=weight(v-w,u*t);
                double z=a*v+(1-a)*w+phi(a)*u*t;
                if(z>opt){opt=z;lopt=k;ropt=j;aopt=a;}
            }
            Profile z=combine(n,i,pool[lopt],pool[ropt],aopt);
            z.l=lopt;z.r=ropt;z.alpha=aopt;
            bool unique=true;
            for(auto&w:next[i])if(abs(z.score-w.score)<1e-10 && abs(z.x[i-1]-w.x[i-1])+abs(z.y[i+1]-w.y[i+1])<1e-10){unique=false;break;}
            if(unique)next[i].push_back(z);
        }
      }
      pool=ls;
      for(int i=2;i<n;i++)for(auto&z:next[i]){
          pool.push_back(z);
          if(z.score>best){best=z.score;prevdepth=z.depth;besth=step+1;bests=pool.size()-1;}
      }
      printf("%d\t%d\t%zu\t%.14g\t%d\t%.9g\n",n,step+1,pool.size(),best+1,prevdepth,log1p(best)/log(n));fflush(stdout);
    }
    if(argc>5){
      hist.push_back(pool);
      ofstream f(argv[5]);
      int cnt=0;
      function<int(int,int)> dump = [&](int s,int t){
          auto& z=hist[s][t];
          int j=-1,k=-1;
          if(z.depth>1){j=dump(s-1,z.l);k=dump(s-1,z.r);}
          f<<z.i<<" "<<j<<" "<<k<<" "<<llround(z.alpha*100000000)<<"\n";
          return cnt++;
      };
      dump(besth,bests);
    }
}
