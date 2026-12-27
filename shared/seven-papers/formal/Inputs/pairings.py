"""Reconstruct both octic half points and all scalars from Mumford data.
No files from the project or outputs of other checks are inputs.
"""
import json
from pathlib import Path
from itertools import product
import sympy as S
from sympy import Poly as P, Rational as R, resultant as res
x,m,n,r,t = S.symbols('x m n r t')
f=x*(x**4-60*x**3+798*x**2-3852*x+297)
U1,V1=x**2-R(114,25)*x+R(9,25), -228*(89*x-9)/125
U2,V2=x**2-R(105,4)*x+R(9,4), -237*(85*x-9)/8
U3,V3=x**2-22*x-11,304*x
U4,V4=x**2-30*x-3,360*x+72
def ordp(a,p):
    a=R(a)
    if not a:return 10**6
    def v(num):
        num=int(abs(num));k=0
        while num%p==0:num//=p;k+=1
        return k
    return v(a.p)-v(a.q)
def mod(a,p):
    a=R(a)
    return int(a.p)*pow(int(a.q),-1,p)%p
def chi(a,p):
    return int(S.legendre_symbol(mod(a,p),p))
def sq(a,p):
    v=ordp(a,p)
    return v%2==0 and (mod(a/R(p)**v,8)==1 if p==2 else chi(a/R(p)**v,p)==1)
def hil(a,b,p):
    u,v=ordp(a,p),ordp(b,p)
    return int((-1)**((u*v*((p-1)//2))%2)*chi(a/R(p)**u,p)**(v%2)*chi(b/R(p)**v,p)**(u%2))
def norm(U,h):return S.expand(res(U,h,x))
def val0(u):return u.subs(x,0)
def Hensel(h,r0,p):
    u,v=ordp(h.subs(m,r0),p),ordp(h.diff(m).subs(m,r0),p)
    assert u>2*v
    return [u,v]
def stable(g,r0,p,w):
    z=g.subs(m,r0)
    e=min(ordp(c,p) for c in P(g,m).all_coeffs()[:-1])
    v=ordp(z,p)
    assert w+e>v
    return [e,v,mod(z/R(p)**v,p)]
def half(A,U,V,octics):
    F=P.from_list(octics,m,domain='QQ')
    assert F.is_irreducible
    def red(y):
        a,b=S.fraction(S.cancel(y))
        return (P(a,m,domain='QQ')*P(b,m,domain='QQ').invert(F)%F).as_expr()
    h=V+U*(m*x+n)
    G=P(S.cancel((h*h+A*f)/U),x)
    u=G.nth(3)/(2*m*m)
    v=(G.nth(2)/(m*m)-u**2)/2
    l=S.cancel(G.nth(1)-2*m*m*u*v).as_numer_denom()[0]
    k=S.cancel(G.nth(0)-m*m*v**2).as_numer_denom()[0]
    L=next(P(g,n) for g in S.subresultants(l,k,n) if P(g,n).degree()==1)
    nn=red(-L.nth(0)/L.nth(1))
    u,v=red(u.subs(n,nn)),red(v.subs(n,nn))
    W=x**2+u*x+v
    h=S.expand(h.subs(n,nn))
    assert all(red(c)==0 for c in P(h**2+A*f-m**2*U*W**2,x).all_coeffs())
    assert all(red(c)!=0 for c in (m,v,val0(h),u*u-4*v,norm(W,U),norm(W,h),norm(W,f)))
    return F.as_expr(),red,nn,W,h
def scalar(red,W,h,U,V,a,b,z0,z1):
    T=red(norm(W,U)/val0(W)**2)
    assert T
    kap=z0**2-a*b*z1**2
    den=red(a*val0(h)**2*T)
    h1,h2=red(norm(U,h)),norm(U,V)
    k0=red((b*h2+a*h1)/den)
    k1=red(-(norm(U,h+V)-h1-h2)/den)
    assert red(k0**2-a*b*k1**2-kap)==0
    C=red((2+2*(z0*k0-a*b*z1*k1)/kap)/T)
    assert C
    return C
def fieldnorm(F,g):
    return res(F,g,m)/P(F,m).LC()**P(g,m).degree()
def seed(F,cs,p):
    assert S.isprime(p) and p%8==1 and mod(P(F,m).LC(),p)
    dd=mod(S.discriminant(F,m),p)
    ns=[mod(fieldnorm(F,g),p) for g in cs]
    assert dd and all(ns)
    def vec(g):return [mod(c,p) for c in P(g,m).all_coeffs()]
    def val(cs,a):
        y=0
        for c in cs:y=(y*a+c)%p
        return y
    co=vec(F)
    roots=[a for a in range(p) if not val(co,a)]
    dat=[[a,val(vec(F.diff(m)),a),*[val(vec(g),a) for g in cs]] for a in roots]
    assert len(dat)==2 and all(row[1] for row in dat)
    assert any(all(chi(y,p)==-1 for y in row[2:]) for row in dat)
    assert [chi(a,p) for a in (3,11,-71)]==[-1,1,-1]
    for v in (2,3,5,11,13,19,71):
        assert sq(-79*p,v) or sq(-247*p,v)
    assert sq(p,79) and chi(-247*p,79)==-1
    return {'disc':dd,'norms':ns,'roots_derivative_and_values':dat}
def cochains():
    # Ordered exponents of z and its conjugate, as functions on two bits.
    def eps(g,h):
        a,b=g
        return (a*(1-b)*h[1],a*b*h[1])
    def add(g,h):return tuple(i^j for i,j in zip(g,h))
    for g,h,k in product(list(product(range(2),repeat=2)),repeat=3):
        a,b=g
        e=a*(h[0]-h[1])*k[1]
        z=eps(h,k)[::-1] if a^b else eps(h,k)
        assert all(i-j+u-v==e for i,j,u,v in zip(z,eps(add(g,h),k),eps(g,add(h,k)),eps(g,h)))
        assert a*(1-2*b)-(a^b)==-b
def check():
    cochains()
    for U,V,A in ((U1,V1,19),(U2,V2,1027),(U3,V3,19),(U4,V4,19)):
        assert not S.rem(V**2+A*f,U,x)
        assert val0(U) and S.discriminant(U,x) and norm(U,f)
    assert [norm(U,W)/val0(U)**2 for U,W in [(U1,U2),(U1,U3),(U2,U4)]]==[-108,R(713728,81),R(1024,9)]
    F,red,nn,W,h=half(19,U1,V1,[149361408,11711831040,-295798809600,2920565088000,2359532100000,-16515100200000,-9458561000000,-2117716250000,152719921875])
    C=scalar(red,W,h,U2,V2/13,-79,-247,R(255,32),R(3,32))
    L=red(norm(U3,h+V3))
    assert red(norm(U3,W)) and L
    out={'n19':str(nn),'positive_C':str(C),'negative_L':str(L)}
    for p,cs in [(3617,[C]),(85121,[C,L])]:
        out[p]=seed(F,cs,p)
    assert out[3617]==dict(disc=3530,norms=[2670],roots_derivative_and_values=[[1100,1592,1497],[2289,455,1474]])
    assert [row[2:] for row in out[85121]['roots_derivative_and_values'] if row[0]==48048]==[[32170,68256]]
    assert all(sq(85121,p) for p in (2,5,11,17,19,41))
    assert all(not sq(85121,p) for p in (3,71))
    assert Hensel(F,1626,79)==[2,0] and stable(C,1626,79,2)[:2]==[0,1]
    assert Hensel(F,0,3)==[1,0] and stable(L,0,3,1)[1]==-2
    a,b=R(5647,100000),R(5648,100000)
    assert F.subs(m,a)>0>F.subs(m,b)
    lo=hi=0
    for c in P(C,m).all_coeffs():
        z=[i*j+c for i in (lo,hi) for j in (a,b)]
        lo,hi=min(z),max(z)
    assert -R(1,1000)<lo<=hi<-R(7,10000)
    out['real_interval_C']=[str(lo),str(hi)]
    for A,U,V,Q,hh,lead in [(19,U1,V1,U3,V1+U1*(x+2),1),(1027,U2,V2,U4,V2+U2*(-6*x-R(85,2)),36)]:
        G=S.cancel((hh**2+A*f)/(lead*U))
        assert val0(G) and val0(hh) and S.discriminant(G,x) and all(norm(G,k) for k in (U,Q,hh,f))
        if A==19:
            g1,g2=x**2+9*x+7,x**2+35*x-19
            assert all(mod(c,71)==0 for c in P(G-g1*g2,x).all_coeffs())
            assert all(P(g,x,modulus=71).is_irreducible for g in (g1,g2))
            assert norm(U3,hh+V3)==-R(9936764928,15625) and ordp(norm(U3,hh+V3),71)==0
        else:
            _,aa,bb,cc,dd=P(G,x).all_coeffs()
            Z=64*t
            T=(4*bb-aa**2+Z)/4
            eq=531441*t**3-36157671*t**2+749520135*t-4981112929
            assert S.cancel((Z*(T**2-4*dd)-(aa*T-2*cc)**2)/eq).is_Rational
            assert Hensel(eq.subs(t,m),-3,2)==[9,2] and mod(-R(3,13),8)==1
            N=S.rem(norm(U4,hh+r*V4),19*r**2-1027,r,domain=S.QQ)
            assert N==-262656*r-10621440 and Hensel(19*m**2-1027,1,2)==[4,1]
            assert ordp(N.subs(r,1),2)==10 and ordp(N.diff(r),2)==9 and ordp(R(32,3),2)==5
    F2,red2,n2,W2,h2=half(1027,U2,V2,[2644083,72795024,788254416,5575559616,-21068617440,-195764093184,971752258816,-3150905752576,4018401956608])
    C2=scalar(red2,W2,h2,U4,V4,R(1,13),R(79,19),R(32,3),0)
    out['n1027']=str(n2)
    out['minus79_C']=str(C2)
    for p in (3,5,11,71,79):
        assert sq(R(1,13),p) or sq(R(79,19),p)
    for p,v0,c in [(13,6,12),(19,-2,18)]:
        assert Hensel(F2,v0,p)==[1,0]
        assert stable(C2,v0,p,1)[1:]==[1,c]
        assert hil(R(79,19),C2.subs(m,v0),p)==-1
    out['nonzero_places_at_seeds']={'-79':[2,13,19],'-1617299':[85121],'127766621':[79,'infinity',85121],'5429117':[79,'infinity',3617]}
    return out
if __name__=='__main__':
    if not __debug__: raise RuntimeError('Run without -O')
    data=check()
    Path(__file__).with_suffix('.json').write_text(json.dumps(data,indent=2),encoding='utf8')
    print(data[3617],data[85121],data['nonzero_places_at_seeds'])
