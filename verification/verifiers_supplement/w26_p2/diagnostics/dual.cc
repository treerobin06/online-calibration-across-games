// Fenchel iteration on a finite bill grid. Diagnostic, no float result is a certificate.
#include <cmath>
#include <cstdio>
#include <vector>
#include <string>
#include <algorithm>
#include <stdexcept>
#include <limits>
#include <fstream>
#include <omp.h>
using namespace std;
constexpr int CAP=48;
double q;
double phi(double p){return pow(p*(1-p),q);}
constexpr int tabsize=1<<17;
double tab[tabsize+1],cutoff;
void prepare(){
 double opt=(q-1)/(2*q-1);
 cutoff=phi(opt)/opt;
 for(int k=0;k<=tabsize;k++){
    double t=cutoff*k/tabsize;
    double a=opt,b=.5;
    for(int j=0;j<43;j++){
        double x=(a+b)*.5;
        if(q*pow(x*(1-x),q-1)*(1-2*x)>t)a=x;else b=x;
    }
    tab[k]=max(0.,phi(a)-t*a);
 }
}
inline double bonus(double l,double r,double prod){
  const double diff=abs(l-r);
  if(diff>=cutoff*prod)return max(l,r);
  double idx=diff/(prod*cutoff)*tabsize;
  int pos=min(tabsize-1,int(idx));
  return max(l,r)+prod*(tab[pos]+(tab[pos+1]-tab[pos])*(idx-pos));
}
struct V {double v,y;};
int vertices(double*price,const vector<double>&w,V*out){
   // lower convex hull of price versus reward coefficient.
   int h[CAP];int s=0;
   for(int i=0;i<(int)w.size();i++){
       while(s>=2){
         int a=h[s-2],b=h[s-1];
         if((price[b]-price[a])*(w[i]-w[b])<(price[i]-price[b])*(w[b]-w[a])-1e-15)break;
         s--;
       }
       h[s++]=i;
   }
   int n=0;
   for(int k=0;k<s;k++){
      int a=h[k];
      double x=k==s-1?1:min(1.,(price[h[k+1]]-price[a])/(w[h[k+1]]-w[a]));
      if(x<=0)continue;
      out[n++]={price[a]-w[a]*x,pow(x,q)};
      if(x>=1)break;
   }
   return n;
}
int main(int argc,char**argv){
  if(argc<6)throw invalid_argument("dual n q iters prefix b1 b2 ...");
  int n=stoi(argv[1]),m=n-2,steps=stoi(argv[3]); q=stod(argv[2]);
  string prefix=argv[4];prepare();
  vector<double> w(1,0);
  for(int i=5;i<argc;i++)w.push_back(stod(argv[i]));
  int B=w.size();
  if(B>=CAP || n>CAP || !is_sorted(w.begin(),w.end()))throw invalid_argument("inputs");
  vector<int> powb(1,1);
  for(int i=0;i<m-1;i++){
     if(powb.back()>50000000/m/B)throw invalid_argument("array too large");
     powb.push_back(powb.back()*B);
  }
  int sz=powb.back(),tot=m*sz;
  vector<double> F(tot),newF(tot),bill(sz);
  for(int i=1;i<sz;i++)bill[i]=bill[i/B]+w[i%B];
  for(int i=0;i<tot;i++)F[i]=bill[i%sz];
  printf("#n=%d q=%.9g grid=%d states=%d\n",n,q,B,tot);
  for(int t=1;t<=steps;t++){
    double err=0,err2=0;
    #pragma omp parallel for reduction(max:err,err2) schedule(static)
    for(int id=0;id<tot;id++){
      int i=id/sz,z=id%sz;
      // Left child j<i erases digits j,...,i-1 and shifts the remaining upper digits unchanged.
      // In the child's compressed list i is digit i-1. For a right child i is digit i.
      double l[CAP],r[CAP];
      double leftbill=bill[z%powb[i]],rightbill=bill[z/powb[i]];
      for(int a=0;a<B;a++){
         l[a]=rightbill+w[a]; // terminal at alphabet minimum
         r[a]=leftbill+w[a]; // terminal at alphabet maximum
      }
      if(i>0){
        int base=z/powb[i]*powb[i];
        for(int j=0;j<i;j++){
          int addr=sz*j+base+z%powb[j];
          for(int a=0;a<B;a++)l[a]=max(l[a],F[addr+a*powb[i-1]]);
        }
      }
      if(i<m-1){
        int base=z%powb[i];
        for(int j=i+1;j<m;j++){
          int addr=sz*j+base+z/powb[j]*powb[j];
          for(int a=0;a<B;a++)r[a]=max(r[a],F[addr+a*powb[i]]);
        }
      }
      V u[CAP],v[CAP];
      int na=vertices(l,w,u),nb=vertices(r,w,v);
      double ans=max({l[0],r[0],bill[z],F[id]});
      for(int a=0;a<na;a++)for(int b=0;b<nb;b++)
        ans=max(ans,bonus(u[a].v,v[b].v,u[a].y*v[b].y));
      newF[id]=ans;
      err=max(err,ans-F[id]);
      if(!z)err2=max(err2,ans-F[id]);
    }
    // Enforce domination under free moves before testing another insertion.
    if(t>=4){
      #pragma omp parallel for schedule(static)
      for(int id=0;id<tot;id++){
        int i=id/sz,z=id%sz;
        double a=newF[id];
        for(int j=0;j<i;j++)a=max(a,newF[sz*j+z/powb[i]*powb[i]+z%powb[j]]);
        for(int j=i+1;j<m;j++)a=max(a,newF[sz*j+z/powb[j]*powb[j]+z%powb[i]]);
        F[id]=a;
      }
    }else F.swap(newF);
    double score=0;
    for(int i=0;i<m;i++)score=max(score,F[i*sz]);
    if(t<=10 || !(t%10) || t==steps || !err){
       printf("%d\t%.15g\t%.8g\t%.8g\t%.8g\n",t,1+score,err,err2,*max_element(F.begin(),F.end()));fflush(stdout);
    }
    if(!err)break;
  }
  if(prefix!="-"){
    ofstream stream(prefix);
    stream.precision(17);stream<<n<<" "<<q<<" "<<B<<"\n";
    for(double z:w)stream<<z<<" ";
    stream<<"\n";
    for(double f:F)stream<<f<<"\n";
  }
}
