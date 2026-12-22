"""Scalar parts of the transport certificate. Used by verify_w26_p2."""
from transport_arithmetic import (F,Dy,I,check,zero,unit,ONE,PI,H,R,P,S,K0,A0,B0,
    KAPPA,expd,logd,sincosd,coshd,quadrature_error,factorial,fixed)

def lt(x,y,label):
    if type(x)!=Dy:x=I(x)
    if type(y)!=Dy:y=I(y)
    check(x.r<y.l,label+' '+repr(x)+' vs '+repr(y))

def sqrt(x):
    return I(x).sqrt()

def density(x):
    return expd(-x**2/2)/(2*PI).sqrt()

def wc():
    # Sections 13 through 15.
    e=I('.000004')
    u=I('1e-13')
    lt(I('.75')*(2/(PI*I('.05'))).sqrt(),'2.68','U Hessian')
    lt(sqrt('1.39')*I('.75')*I('2.31'),'2.1','physical derivative')
    lt(sqrt('1.39')*(1+u),'1.18','whitening')
    lt(I('1.18')*((1+R)/(1-R)).sqrt(),'1.42','separate lifts')
    lt(8*expd(-86*H)/(1-expd(-112*H))*2/(1-R),u,'periodic trace')
    # Two ends, two components, both the functions and derivatives.
    # Each end has geometric factor <2. L^2 in t costs 1/(2H).
    corr=2*2*2*(16*expd(-87*H))**2/(2*H)/((1-R)*H)
    lt(corr,'1e-24','alias norm')
    lt(corr/(2*H),'1e-24','alias synthesis')
    lt((2*expd(I(-24))).sqrt()+sqrt('1.39')+I('1e-12'),'1.20','padded synthesis')
    lt((1+u)*S,I('.735')**2,'variance row')
    lt((2*S).sqrt()+I('2.31')*sqrt('.528'),'2.73','Y input')
    lt(sqrt('1.89')+I('1.20')*sqrt('.528'),'2.26','tent input')
    lt(I('2.73')*I('2.26')/4+I('.75'),'2.4','W rms')
    lt(I('2.62')*I('2.31')*I('.75'),'4.56','total derivative')
    lt(I('2.62')*I('2.31')*I('.735')*I('2.68'),12,'derivative difference')
    lt(I('1.20')*I('2.73')/4,'.82','crossing field rms')
    lt(I('1.20')*I('.735')*I('.75'),'.67','crossing derivative rms')
    lt(I('.82')/(1-I('4.56')*e),'.83','inverse shift')
    lt(I('4.56')*I('.83'),'3.8','shift error')
    lt((I('.67')+12*e*I('.83'))/(1-I('4.56')*e),'.68','inverse derivative')
    lt(I('4.56')*I('.68')+12*I('.83'),14,'derivative error')
    lt((I('1.20')*I('.75')*I('2.31')+I('9.12'))/(1-I('4.56')*e),15,'operator shift')
    lt(15*e*I('4.56')+I('9.12'),10,'operator error')
    lt(I('.4')/PI,'.128','dimension limit')
    lt(16*expd(I(-24))*(1+sqrt('.528'))**2+I('1e-10'),'1e-8','exceptional intervals')
    err=(I('.83')**2+I('.68')**2/(1-15*e))/2
    err+=(sqrt('.128')+sqrt('.528'))*I('3.8')+sqrt('.128')*14
    err+=(I('3.8')**2+14**2)*e/20+I('1e-8')/e
    lt(err,12,'likelihood remainder')
    cap=I('2.4')*e+12*e**2+20*e*I('.264')
    lt(I('.264')+2*P*cap,P*I('.3126')*(1-I('1e-11')),'entropy cutoff')
    lt(I('.264')+cap,'.265','joint cost')
    lt(I('.991'),1-(1+2*P)*20*e/I('.0259'),'deficit after remainder')
    lt(12*(1+2*P),33,'quadratic coefficient')
    lt(I('3e-8'),I('.991')*I('.00004')-e*I('2.4')*(1+2*P)-33*e**2,'large deficit')
    lt((1+2*P)*I('.265')*I('1e-11')/(1-I('1e-11')),'1e-10','measure return')


def bands():
    a=I('.04');b=I('.20')
    t=I('.00004')
    lt('.846',P,'p lower')
    lt(P,'.847','p upper')
    lt('.153',P*R,'negative gap')
    for freq,gap,anti,cap in [(a,'.00120','.305','.591'),(b,'.0259','.280','.778')]:
        r=R/coshd(PI*freq)
        lt(gap,P*(R-r),'positive gap')
        lt(anti,P*(R+r),'negative gap')
        lt((I('.264')-freq*logd(I('.028'))/(2*PI))/I('.486'),cap,'square moment')
    lt('.75',P*R*(PI**2/2+PI**4*a**2/24)/coshd(PI*a),'low spectral loss')
    lt('.99',1/coshd(PI*a),'low ratio')
    lt((1+R)/2,I('.77')**2,'side high entropy')
    lt(I('1.39')*(1+R)/2,'.83','side B positive')
    lt(I('1.39')/2,'.70','side B negative')
    lt(I('1.39')*(I('.778')+I('.073')),I('1.10')**2,'joint B')
    lt(I('.83')*I('.778')+I('.70')*I('.073'),I('.85')**2,'projected B')
    lt(I('2.032')+I('.599'),2*I('1.32'),'single projected side')
    lt(A0*sqrt('.591'),'1.172','m rms')
    lt(B0*(a/PI).sqrt(),'.143','w rms')
    lt(B0*(2/I('.305')).sqrt(),'3.26','w error')
    lt(A0*(a**3/(3*PI)).sqrt(),'.00396','m prime')
    lt(B0*(a**3/(3*PI)).sqrt(),'.00331','w prime')
    lt(A0*(2/I('.75')).sqrt(),'2.49','m prime error')
    lt(B0*a*(2/I('.305')).sqrt(),'.14','w prime error')
    v=B0**2*a/PI
    z=I('.4')/v.sqrt()
    # Twice the one-sided excess second moment for a standard Gaussian.
    # Integrate the Gaussian density from zero using the exponential series.
    r=sum(((-1)**k*z**(2*k+1)/(2**k*factorial(k)*(2*k+1)) for k in range(34)),zero)
    tail=I('.5')-r/(2*PI).sqrt()
    lt(2*v*((1+z**2)*tail-z*density(z)),I('.0045')**2,'w excess')
    lt(((b/PI).sqrt()+(2*t/I('.280')).sqrt())**2,'.073','difference rms')
    lt(2/I('.00120')+2/(P*R),1680,'low deficit')
    lt(-logd(1-R**2)*a/(R*PI),'.00242','information determinant')
    lt('.01273',a/PI,'count')
    lt((2/I('.305')).sqrt(),'2.6','difference displacement')
    lt(2*(a/PI).sqrt()*I('2.6'),'.588','information slope')
    lt(A0**2*(I('.528')*2/I('.75')).sqrt(),'2.75','missing interval')
    lt(sqrt('1.08')+(I('2.032')*I('.528')).sqrt(),'2.08','whole reference')
    lt(sqrt('1.08')+(I('1.32')*I('.528')).sqrt(),'1.91','side reference')
    lt(I('1.18')*I('.75')*sqrt('2.032'),'1.4','high derivative')
    v=S+I('.05')-I('.1515')
    lt('.437',v,'convolution covariance')
    lt(I('.237')*5/(2*(2*v).sqrt()),'.68','middle Taylor')
    z=(5-I('2.68'))/sqrt('.38')
    lt(4*I('.38')*density(z)/z**3*I('.75')**2,I('.003')**2,'B excess')
    m=I('1.172')**2
    w=(I('.143')+I('3.26')*I('.00633'))**2
    for v,cap in zip((m,w,m*I('1.5')**2,w*I('.4')**2,w*I('1.5')**2),
                     ('1.374','.027','3.092','.00432','.061')):
        lt(v,cap,'clipped moments')
    for yy,xx,h,C,D in [(I('.57')*m+I('.8')*w,I('.244')*m+I('1.254')*w,I('.025'),'.72','.16'),
                         (I('.34')*(m+w),I('.30')*(m+w),I('.017'),'.55','.17')]:
        lt(I('.75')*yy.sqrt()+I('.66')*h,C,'spatial gradient')
        lt((xx+I('.032')).sqrt()/4,D,'height gradient')
    lt(I('2.08')+I('.66')*sqrt('.032'),'2.20','radial error')
    lt(I('.75')*sqrt(2)/(S+I('.05')-I('.032')),2,'third derivative')
    lt('.00004',I('.00633')**2,'pressure coverage')
    lt('2.295',A0**2,'lower normalization')
    lt(0,I('.528')-1680*t-I('.00242')+I('.99')*(I('.01273')-I('.588')*t.sqrt()),'energy sign')
    lt(I('.021')*I('2.295')*(I('.99')*I('.01273')-I('.00242')),'.01195','T/N sign')


def integration():
    # Kernel and Gaussian convolution quadratures.
    a=I('.27');b=I('.14')
    lt('.90',H*(H**2-b**2)/(H**2+a**2+b**2)**2,'complex K lower')
    lt(K0/(1-(b/H)**2),'4.4','complex K upper')
    lt(R/sincosd(PI*b)[1],'.21','complex r')
    lt(I('.59')**2,I('.9')*I('.79')/2,'amplitude below')
    lt(I('4.4')*I('1.21')/2,I('1.64')**2,'amplitude above')
    lt((expd((1-H+b)*logd(I(2)))+2)/((H-b)*(1-H-b)),30,'complex dual')
    lt(30*sqrt(2)*I('1.64')/I('.90'),100,'Fourier ellipse')
    lt(50*expd(24*H*logd(I(10)))/(1-H),'1e13','endpoint ratio')
    lt(expd(H*logd(I('1e-24'))),'3e-11','endpoint powers H')
    lt(expd((1-H)*logd(I('1e-24'))),'5e-14','endpoint powers dual')
    lt(-logd(I('1e-24')),56,'endpoint logarithm')
    lt(56**2//2,1800,'endpoint second order')
    lt(I(56)**3/6,35000,'endpoint third order')
    # For the 4000 bound use |u| near the imaginary axis, then |cosh u| >= sinh(|Re u|).
    lt(10*2*(I('2')**2+I('1.125')**2)/expd((2+2*H)*logd(sincosd(I('1.125'))[1])),4000,'angle ellipse near')
    lt(10*2*I('10.13')**2,4000,'angle ellipse far')
    lt(8*expd(I(-28))*(100+20+2),'1e-8','angle tail')
    # Scalar heat rule, spatial strip and analytic extensions.
    v=S+I('.05')
    t=I('1.334')
    u=1/(1-t*I('.032')/v)
    lt(u,'1.08','scalar inverse')
    lt(unit/3+t*(u-1),'.44','scalar exponent real part')
    lt(4*I('1.02')+I('2.5')*I('1.18'),'7.1','real X')
    lt(I('.44')*I('7.1')**2/(2*v),19,'scalar exponential')
    lt(expd(I(19)),'2e8','scalar maximum')
    lt(Dy(0,quadrature_error(32,3,10**18)),'3e-12','scalar quadrature')
    l=I('1.14')
    lt(1/sincosd(I('.5'))[1],l,'logistic strip')
    lt(H*expd(H*logd(H)-(H+1)*logd(H+1)+(H+1)*logd(l)),'.24','power imaginary part')
    lt(H*l**2/4,'.15','end power imaginary part')
    lt(((I('.12')*8+I('.24')*I('6.5'))**2+(I('.12')*8*KAPPA)**2).sqrt(),'2.8','imaginary X')
    lt(K0*(1+R),'4.61','two-arm variance')
    lt(expd(I('.04')),'1.041','complex phase')
    lt(expd(H*logd(I(2))),'1.36','power on strip')
    size=I('1.041')**2*((1+KAPPA**2)/4+(1+I('1.36')/2)**2+(KAPPA*I('1.36')/2)**2)
    lt(size*I('4.61')*I('.04')/PI,'.26','removed covariance on strip')
    lt(I('2.8')**2/(2*(v-I('.27'))),'12.4','convolution on strip')
    lt((v+I('.27'))+I('.27')**2/(v-I('.27')),'1.10','envelope variance')
    lt(I('1.10')/(v-I('.27'))*expd(I('12.4')),'9e5','envelope mass')
    lt(2*l**2*10**13/(expd(16*PI)-1),'4e-9','sinc discretization')
    lt(4000*expd(I(-28))/16/(expd(unit/8)-1),'2e-9','sinc tail')
    lt(expd((3*I('1.02'))**2/(2*(v-I('.032')))),5000,'m ellipse')
    lt(expd((I('1.875')*I('1.18'))**2/(2*(v-I('.032')))),100,'w ellipse')
    lt(I(8)*10**8/2**60+11*I(8)*10**6/2**50,'1e-7','interpolation tail')
    lt(110*(I('1e-8')+I('4e-9')+I('2e-9')+I('1e-10'))+I('1e-7')+I('2e-9'),'1e-4','compact margin')
    # The two fixed-point exponential evaluations and rounding allowances.
    lt(2*unit/(32**14*factorial(14)),'1e-31','compact exponential')
    lt(2*unit/(32**13*factorial(13)),'1e-28','sector exponential')
    lt(2*27*unit/(16**13*factorial(15)),'1e-25','sector H series')
    lt(I('2.01')**11*I('2e-24'),'1e-20','compact squaring')
    lt((I('1e-22')*10**8+I('.006')*I('1e-12'))*(449*32*6),'1e-8','compact fixed point')


def sector():
    f=I('1.694')
    v=S+I('.05')
    lt(v-I('.573'),'.0165','anisotropy plus')
    lt(I('.573')-v+I('.032'),'.0165','anisotropy minus')
    lt('.556',v-I('.032'),'convolution floor')
    lt(sqrt(2)*I('.0165')/(sqrt('.556')+sqrt('.573')),'.0157','square root coupling')
    lt(I('.75')*I('.0157'),'.012','function perturbation')
    lt(I('.75')*sqrt(2)*I('.0165')/I('.556'),'.032','gradient perturbation')
    lt(I('1.5')+I('3.6'),I('2.26')**2,'joint Q bottom')
    lt(2*I('1.1025'),I('1.49')**2,'side Q bottom')
    lt(I('.70')+1,I('1.304')**2,'joint Q top')
    lt(2*I('.4225'),I('.92')**2,'side Q top')
    lt(I('.80'),I('.90')**2,'joint P bottom')
    lt(I('.34'),I('.584')**2,'side P bottom')
    lt(I('.75')*sqrt('1.146'),'.81','isotropic scale Lipschitz')
    a=I('1.18');u=I('.82');b=I('.90');v=I('.584')
    c=I('1.304');w=I('.92');e=I('2.26');r=I('1.49')
    h=I('.025');l=I('.017')
    lt(I('.012')*(b+f*v),'.023','sector J slope')
    lt(I('.75')*(h+f*l),'.041','sector J constant')
    lt(I('.032')*(b*c+f*v*w),'.070','sector C constant')
    lt(I('.012')*(e+f*r)+I('.66')*(c*h+f*w*l),'.10','sector C slope')
    x=I('2.3');y=I('1.2')
    z=(x*I('4.1')).sqrt();t=(y*I('1.6')).sqrt()
    lt(I('1.5')*(b*a+f*v*u)+I('2.08')*(x*a**2+f*y*u**2),13,'angular curvature')
    lt(I('1.3')*(x+f*y),6,'radial curvature')
    lt(I('.75')*(e*a+c*b+f*(r*u+w*v))+I('2.08')*(z*a+f*t*u),17,'angular Lipschitz')
    lt(I('.81')*(e+f*r)+I('.95')*(z+f*t),10,'radial Lipschitz')


PARAMS=dict(H='.44206031590142',q='1.221030157951',epsilon='.000004',xi='.000000042',
            eta='.0000000295',tau='1e-10',low='.21685',high='.21735',step='.0005',
            pressure='3e-8',loss='1e-10')
def conclusion(parameters=PARAMS):
    h,q,e,xi,eta,tau,lo,hi,step,press,loss=(F(parameters[name]) for name in PARAMS)
    check(H.l==I(h).l and H.r==I(h).r and e==F('.000004'),'fixed process parameters')
    check(0<lo<hi<1 and q-step>1 and step>0 and 0<tau<1 and xi>0,'window parameters')
    check(loss>=F('1e-10') and press<=F('3e-8') and 0<eta<press-loss,'pointwise gain')
    lt(q/(2*q-1),P,'base power')
    check(((2*q-1)*lo-2*xi)*(1-tau)>F('.3126'),'rarity window')
    lt((2*P-1)*I(xi)+I(hi*(2*q-1)*tau)*(P-I('.5')),eta,'insertion gain')
    for y,k in [(step,lo),(-step,hi)]:
        x=h-xi-y*k
        check(0<x<F(1,2),'tail exponent range')
        lt(sincosd(PI*I(x))[1],1-1/(q+y),'Gaussian tail comparison')
    s0=2*(q-1)
    z=(s0-h+xi)/(2+hi)
    s=s0-2*z
    g=(1+s)/(2+s)
    check(0<z<step and 1+s/2==q-z and s==h-xi+hi*z,'interpolation')
    check(0<g<F('.5905097'),'strict numerical target')
    return z,s,g
