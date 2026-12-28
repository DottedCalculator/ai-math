"""Rational bounds for the estimates on the height side of the comparison."""
from math import isqrt, comb, factorial, ceil, gcd, prod
from fractions import Fraction as F
from functools import lru_cache
def _chain_log_upper(x):
    """Outward log bound by a positive atanh series after dyadic reduction."""
    x = F(x)
    if not 1 <= x < 256:
        raise ArithmeticError('log argument')
    k = 0
    while x >= 2:
        x /= 2
        k += 1
    z = (x-1)/(x+1)
    n = 16
    a = sum(2*z**(2*j+1)/(2*j+1) for j in range(n))
    a += 2*z**(2*n+1)/(2*n+1)/(1-z*z) + k*F('.693147181')
    return F(-((-10**9*a.numerator)//a.denominator), 10**9)


@lru_cache(None)
def _chain_discs():
    discs = []
    for k in range(1,100):
        rho = F(k,100)
        t = (1-rho**2)/(2*(1+rho**2))
        if not (0 < t < F(1,2) and (1+2*t)/(1-2*t) == 1/rho**2):
            raise ArithmeticError('disc radius')
        discs.append((_chain_log_upper(1/t), _chain_log_upper(1/rho)))
    return tuple(discs)


def _chain_sqrt_up(x):
    """Ceiling rounded to 1e-9 by integer square comparisons."""
    from math import isqrt
    x = F(x)
    if x < 0:
        raise ArithmeticError(('negative square', x))
    n = isqrt((x.numerator*10**18)//x.denominator)
    if n*n*x.denominator < x.numerator*10**18:
        n += 1
    return F(n, 10**9)


@lru_cache(None)
def _chain_price(u,w):
    """Compare the two admissible radii around the stationary point."""
    lo,hi = 0,100
    a = 4*u.numerator*w.denominator*10000
    b = w.numerator*u.denominator
    while hi-lo > 1:
        mid = (hi+lo)//2
        if a*mid**2 < b*(10**8-mid**4):
            lo = mid
        else:
            hi = mid
    return min((u*_chain_discs()[k-1][0]+w*_chain_discs()[k-1][1])/2
               for k in (lo,hi) if 1 <= k <= 99)


@lru_cache(None)
def _chain_rec(j,h,Q,chain=True):
    """Uniform bound over the marginal norm parameter."""
    u = (2*Q+2*h+24)*F('.693148')+F('.36')
    gamma = F('.84')
    eta = F(1,2) if chain else F(1)
    def bound(left,right):
        def L2(N,J):
            if not (0 <= N <= 100):
                raise ArithmeticError(('norm argument',N))
            gap = max(0,N**2-F('1.6424')*J)
            return gamma**2+2*right*_chain_sqrt_up(gap)+N**2
        V = _chain_price(u,gamma**2)
        N = _chain_sqrt_up(gamma**2-left**2)
        c = F('.30')
        residual=[F(1)]
        T = J = F(1)
        if not chain and j > 1:
            for d in range(1,j):
                y = N
                C = V
                for i in range(4 if d == j-1 else 3):
                    J = d if i == 0 else 2*d+1 if i == 1 else 0
                    q = L2(2*y,J)
                    C = 2*C + _chain_price(u,q+4*y*y)
                    y = _chain_sqrt_up(q)
                    if d == j-1 and i == 2 and j <= 3:
                        B3 = C/7
                if d == j-1:
                    if not (16*N < 200 and y <= 101):
                        raise ArithmeticError(('final norm',N,y))
                    return min(B3,C/15) if j <= 3 else C/15
                K = d * F('.694')
                loss = max(0,8*N-7*K/N)**2
                if not (8*N < 200 and y <= 101):
                    raise ArithmeticError(('rotation norm',N,y))
                N = _chain_sqrt_up(3*(q-loss)/49)
                V = C/7
        for d in range(1,j):
            if chain and (sum((d-i)*w*w for i,w in enumerate(residual)) != J
                          or max(residual) > 1):
                raise ArithmeticError(('amplitudes',j,residual,J))
            J1 = 2*d+1+4*(J-d)
            U2 = L2(2*N,J)
            pair = 2*V+_chain_price(u,U2+4*N**2)
            U = _chain_sqrt_up(U2)
            Z2 = L2(2*U,J1)
            balanced = (2*pair+_chain_price(u,Z2+4*U**2))/3
            K = F('.694')*T*(F('1.5') if chain and d>1 else F(1))
            loss = max(0,4*N-3*K/N)**2
            W = _chain_sqrt_up(F(2,9)*(Z2-eta*loss))
            a = F(1,j-d) if chain else F(1,3)
            lam = (3*a-1)/2
            V = lam*pair+(1-lam)*balanced
            N = lam*U+(1-lam)*W
            c = F('.30')+(1+a)*c
            T = 1+(1+a)*T if chain else F(d+1)
            J = d+1+d*a*a+(1+a)**2*(J-d) if chain else F(d+1)
            residual=[F(1),a]+[(1+a)*b for b in residual[1:]]
        if chain and not (residual==[F(1)]*j and T==J==F(j*(j+1),2)
                          and c==F('.30')*j*(j+1)/2):
            raise ArithmeticError(('residual',j,residual,c))
        return V
    if j == 1:
        return bound(F(0),F('.38'))
    return max(bound(F(k,100),F(k+1,100)) for k in range(38))


@lru_cache(None)
def shell_chain(z,b0,chain=True,refine=0):
    """Return ((rational R_j,width),...) at depths 1 through 4."""
    if not (20 <= z <= 147 and 1 <= b0 <= 2400 and refine in range(4) and z+refine<=147):
        raise ArithmeticError(('range',z,b0))
    h = 2*z
    values = []
    for j in range(1,5):
        Q = max(16*j,b0-10+refine,(j-1)*(h+1)-(0,7,8,8)[j-1])
        if not (max(16*j,(j-1)*(h+1)-(0,7,8,8)[j-1],b0-10+refine,12*j) <= Q <= 2412 and Q//4 >= 4):
            raise ArithmeticError(('input exponents',z,b0,j,Q))
        values.append((_chain_rec(j,h,Q,chain),Q))
    return tuple(values)



def need(x, name):
    if not x:
        raise ArithmeticError(name)

def p(b):
    return F(2)**b


def flag_prices():
    """Use one exponent for every approximate order flag."""
    def need(b,name):
        if not b: raise ArithmeticError(name)
    sigma,eps,carry=122,80,86
    Q=329000000000
    priceQ=329000000000
    copies=(12,5,2,1)
    flag_exp=88
    need(9*38*(1+sigma*F('1.10'))*2**(2*flag_exp)<F('.99')**2*3**sigma,
         'carry at the real flag')
    need(F('.99')*F(2)**(-flag_exp)+F(2)**(-83)<F(2)**(-eps),
         'split flag with the carry')
    need(7+3+1+1==copies[0] and sum(d*n for d,n in enumerate(copies,1))==32,
         'distinct chains in each block')
    d0=54
    Bp=22799
    m,Bl,rho,span,g,gam=240,82620,69600,46,61224,97800
    need(m>0 and 2*rho*span%m==0,'integral label count')
    m,Bl,rho,span,g,Bp,gam=map(F,(m,Bl,rho,span,g,Bp,gam))
    a=F('1.26187')
    theta=m/(100001-Bl)
    Bstar=Bp+g+m/4+3
    need(3/a+4*theta>F(6,5) and
         Bstar-g-m/4+3/a-4*(1+theta)-F(6,5)>Bp,'upper total')
    need(F('.025')<8*theta and 8*(1+theta)+F('.05')<9,'row margin')
    need(F('.032')*m/4 < 2,'alternation')
    need(99998>Bp+g-2,'upper alpha for support')
    # Window counts for the two reflected steps and both order lists.
    P=lambda x:9*x**4/(98*gam**3)
    f=lambda x:(P(Bstar+m+4)-P(x+4))/m
    fstar=(P(100005)-P(100005-m))/m
    cmin=f(Bl)
    need(cmin>F('.392')>fstar>0 and Bl<Bstar+m,'count range')
    def up(x): return F(1+int(1000*x),1000)
    c=F('1.630')
    need(max(cmin+1/m,f(Bl-6))<F('1.6295')<c,'insertion counts')
    cr=F(2,5)
    need(F(18,49)*(100005/gam)**3<cr,'common length of both lists')
    # The uniform finite-grid errors fit in the strict gaps between
    # the limiting counts divided by M*theta and their rounded upper bounds.
    p,t=F('.72'),F('5.552')
    r=span*t/4
    stride=ceil(2*(Bp-19300)/m)
    rd=stride*m*t/(8*rho)
    shifts=1+ceil(rho*span/m)
    E=sum(j*n for j,n in enumerate(copies,1))
    tspan,below,above,var,ex=13,27,60,33,F('12.3')
    ell=below+above
    need(E*F('1.01')**2*(1+theta**2)<var,'variance')
    need(span/2+4*tspan*theta+(g+m/4+theta*99999)/rho<below,'order cutoff')
    need(99999/(4*rho)<F('.7') and 2*tspan*2*F('1.01')+5<83,'level cutoff')
    x2=16*ex**2/var
    ln2=F('.694')
    need(F(80**2,2*var)>130*ln2 and F(above**2,2*var)>74*ln2 and
         x2/2>52*ln2 and 2*r*F('1.01')**2*F('1.45')*F('.4')/x2<2,
         'Gaussian tails')
    need(2*r*26*F('1.01')**2*F(2)**(-130)
         +2*p*26*F('1.01')**2*10*F(2)**(-74)
         +2*F(2)**(-52)<F(2)**(-41),'tail sum')
    need(stride==30 and shifts==13341 and E==32 and
         Bstar==84086,'numerical label data')
    need(Bl-6>82580 and -81+(-g+m/4-theta*82580+3)/rho < -80,
         'first intersection')
    cpair=up(max(r+rd,ell*p))
    aw=F(3)
    BW=ceil((3*rho*(r+ell*p+(aw-1)*cpair)/4+3667)/aw)
    BD=ceil(cpair*rho/2+F('2.2')/cr)
    B0=ceil(4*rho*cpair)
    B1=ceil(2*rho*cpair/3)
    BO=ceil(F('1.01')*(5*r*rho/6+2*shifts*p/(cmin*theta)))
    B=2*10**7
    need(max(BW,BD,B0,B1,BO)<=B and B>=2**21,'common penalty')
    need(cpair==F('63.920') and (BW,BD,B0,B1,BO)==(4426530,2224422,17795328,2965888,4605508),'grid constants')
    need(F('4.4')/F('.0012')<3667,'support square')
    xb=(200,200,240,320)
    us=(3641,683,1397419,1598509118371,935456572546074016847971)
    from math import prod
    need(9*prod(us)==2**165+1 and 3**4<2**7,'alphabet bounds')
    need(all(3**(2*(sigma+d))-1+sum(v**(2*d)-1 for v in us)<12*2**(2*bits)
             for d,bits in enumerate(xb,1)),'alphabet variances')
    def rows(z,side,chain=True,refine=3):
        bs=(side,)*4 if isinstance(side,int) else side
        return tuple(shell_chain(z,j,chain=chain,refine=refine)[i] for i,j in enumerate(bs))
    need(81*38*(1+sigma*F('1.10'))*2**(2*carry)<3**sigma,'carry')
    need(101*B*priceQ*F(2)**(-2*carry)<F(1,4) and
         101*B*2*c*F(2)**(-2*carry)<F(2)**(-60),'carry prices')
    counts=tuple(a-b for a,b in zip(copies,copies[1:]+(0,)))
    C={'band':(F('2.675'),23),'complement':(F('1.170'),11),'ramp':(F('1.763'),11),'constant':(F('3.450'),33)}
    factors=tuple(map(F,('.35','.58','.79','1')))
    v=F(1,4)
    z=37
    rounded=[list(map(F,s.split())) for s in (
        '50.494 190.180 526.823 1125.521',
        '50.494 234.774 735.051 1774.265',
        '135.707 416.137 1002.497 2257.334')]
    for vals,(side,chain) in zip(rounded,[(7,False),(7,True),(xb,True)]):
        need(all(a<x for (a,width),x in zip(rows(z,side,chain),vals)),'digit table')

    def term(g,side,u,single=None,penalty=B):
        H,D=C[g]
        coeff=rounded[0 if single is not None else (1 if side==7 else 2)]
        return sum(n*u*(H*a+penalty*u*(f*D)**2*priceQ*F(2)**(-2*z))
                   for i,(n,f,a) in enumerate(zip(
                     counts if single is None else copies,factors,coeff))
                   if single is None or i==single)
    slopes=[F(i,202) for i in (25,85,213,485)]
    w=sum(l*term('ramp',7,1/l,i) for i,l in enumerate(slopes))/4
    pos=term('ramp',7,v)
    r0=term('complement',7,v)
    r1=(term('complement',7,v,penalty=F('1.01')*B)
        +term('constant',xb,v,penalty=F('1.01')*B)+F(1,4))
    order=term('band',xb,v)
    opp=sum(term('complement',side,v,penalty=0) for side in (7,xb))
    out=tuple(ceil(100*p) for p in (w,pos,r0,r1,order,opp))
    need(out==(164683,157221,104339,575141,365021,263990),'decimal price table')
    charges=tuple(ceil(p) for p in (w,pos,r0,r1,order,opp))
    need(charges==(1647,1573,1044,5752,3651,2640),'order prices')
    w,pos,r0,r1,order,opp=charges
    # Reuse z and 4*w_1 in both support tests.
    need(250*F('4.4')<2*B and 250*F('1.388')*16<8*B and
         2*F(250,249)<F('2.01'),'support penalties')
    need(16*order<B*Q and 2*p*Q*F(2)**(-eps)*13+p*Q*F(2)**(-2*eps)<2,
         'order norm and support error')
    J=5416
    need(F('.316')*F('2.01')**2*pos*(4*order+1)<J**2,'support product')
    need(F('1.388')**2*32+F('1.10')**2*32<101 and
         F('1.10')**2*32<F('6.23')**2 and F('10.05')**2>101 and
         F('10.05')+F('6.23')+8<25,'norms')
    need(2*sum(n*(11*v*f)**2 for n,f in zip(counts,factors))<F('7.5')**2,
         'opposite error at the same precision')
    allowance=450
    need(25*Q*F('7.5')<=allowance*2**z and 3*p*Q*F(2)**(-eps)<3,
         'direct comparison at the opposite')
    need(32<F(6)**2 and p*Q*F(2)**(-eps)<1 and a/4<F('.316'),'support norms')
    need(3667*Q*(F('7.5')/2**z)**2<1,'opposite square')
    lists=ceil(3*w+pos+r0+cr*(2*pos+r1)+2*c*order)
    need(lists==23020,'cost of the lists')
    print("Rounded prices",charges,"list total",lists)
    return lists, J+3, opp+allowance+4


def tower_per_chain(rec=None):
    def need(x,l):
        if not x:
            raise ArithmeticError(l)

    def bits(n):
        return (n-1).bit_length()
    e=F(1,2**31)
    u2,u3,l2=F('.693148'),F('1.098613'),F('.693147')
    @lru_cache(None)
    def ln(n):
        return F(bits(n**64),64)*u2
    def root(x):
        x=F(x)
        y=F(isqrt((x.numerator<<96)//x.denominator)+1,2**48)
        need(y*y>x,'square root')
        return y
    if rec is None:
        rec=_chain_rec
    unit=(520,1890,4830,9710)
    factor=(F(".35"),F(".58"),F(".79"),F(1))
    for j in range(1,5):
        q=max(60,(j-1)*295)
        z=rec(j,294,q,False)
        need(F('2.675')*z+40*factor[j-1]<unit[j-1] and
             F('1.170')*z+22*factor[j-1]<unit[j-1],'weighted flags')
    need(3**4<2**7,'fresh variables')
    # First input bounds from the contact polynomials in the local comparison.
    # The relative and quadratic interpolants are traces.
    # Coefficients for the final primitive labels are integral traces at epsilon.
    @lru_cache(None)
    def trace_term(j,l,e,k):
        return sum(comb(l,a)*comb(j,k-a)*(-1)**(j+l-k)*
                   (2 if (e+l-a-(j-k+a))%3==0 else -1)
                   for a in range(l+1) if 0<=k-a<=j)

    @lru_cache(None)
    def quadratic_term(j,l,k):
        return abs(sum((-1)**(l-a)*comb(l,a)*comb(j,k-a)
                       for a in range(l+1) if 0<=k-a<=j))
    def ceil_bits(x):
        x=F(x)
        n=max(0,x.numerator.bit_length()-x.denominator.bit_length())
        if x>2**n:
            n+=1
        need(x<=2**n,'outward bit bound')
        return n
    final=(1,2,3,3)
    # Each group lists the initial exponent and relative indices, the
    # lower cutoff for nontrivial denominators, their exponents and M.
    anchor=135
    rows=(
         (anchor, "5555", 3, 3, 4, (15,6,3,2,1,1,1)),
         (anchor, "6666", 3, 2, 2, (31,13,7,4,3,2,1)),
         (anchor, "7777", 3, 2, 2, (48,20,11,7,4,2,1)),
         (anchor, "7777", 3, 2, 3, (65,27,15,9,5,3,2)),
    )
    ordinary,slope=260,147
    before=((561,15),(1037,27),(1516,39),(1992,52))
    after=(59,105,150,195)
    terminal=(114,279,424,525)
    # Only multiplication is needed. The entries need not be prime.
    factors=(3641,683,1397419,1598509118371,935456572546074016847971)
    q0=1
    for f in factors:
        q0*=f
    need(9*q0==2**165+1 and gcd(q0,6)==1,'residue product')
    need(3**(122*20)*q0**32<3**5710 and (5710+2*32+2*17)*u3<80**2,
         'residue entropy')
    for j in range(1,5):
        sizes=[3**(122+j)]+[f**j for f in factors]
        a=(200,200,240,320)[j-1]
        need(max(factors)<2**80 and 3**126+5*2**(80*j)<min(2**324,2**(165*j+45)),
             'binary expansion of the scalar entry')
        need(sum(n*n-1 for n in sizes)<12*4**a,
             'alphabet variance')
    need(4*(324+8)<2**12 and 324+8*81<1024, 'number of coefficients')
    @lru_cache(None)
    def ordinary_points():
        labels=sorted((a*a+a*b+b*b,b,a) for b in range(1,21)
                      for a in range(-20,21) if gcd(a,b)==1)
        return tuple((a,b) for _,b,a in labels)

    @lru_cache(None)
    def final_marks(H):
        labels=ordinary_points()[:H]
        W=max(max(abs(a),b) for a,b in labels)
        need(len(labels)==H and 3<=W<=20,'primitive labels')
        LP=LT=LD=F(0)
        for i,(a,b) in enumerate(labels):
            LT+=ln(a*a+a*b+b*b)/2
            LD+=ln(b)
            LP+=sum(ln(abs(a*q-b*p)) for p,q in labels[:i])
        return W,LP,LT,LD

    @lru_cache(None)
    def generated_radii(M,N,denominator):
        def power(N,z,c):
            x,y=1,0
            a,b=z
            for r in range(N):
                # ei = -epsilon, ei^2=ei-1 or i^2=-1
                x,y=x*a-y*b,x*b+y*a+c*y*b
            return x,y
        if M==1:
            return ((1,1,1,0),) if denominator else ((4,1,2,0),)
        vals=[]
        for t in range(1 if denominator else 4,100):
            def choices(c):
                ok=[]; points=[]
                for a in range(1,11):
                    for b in range(11):
                        if a*a+c*a*b+b*b!=t: continue
                        x,y=power(N,(a,b),c)
                        if all(M*M*((x-u)**2+c*(x-u)*(y-v)+(y-v)**2)>=4*t**(N-1)
                               for u,v in points):
                            ok.append((t,c,a,b))
                            points.append((x,y))
                return ok
            v=choices(1)
            if N%4==0:
                u=choices(0)
                if len(u)>len(v):
                    v=u
            vals.extend(v)
            if len(vals)>=M: break
        return tuple(vals[:M])
    @lru_cache(None)
    def square_radii(M,N,denominator):
        U=tuple(t[0] for t in generated_radii(M,N,denominator))
        need(len(U)==M and U[0]==(1 if denominator else 4),"circle labels")
        return U
    def group(j):
        degexp=90
        start,cp,imin,a0,div,counts=rows[j-1]
        B=440+258*(j-1)
        mult=1
        V0=j*mult
        D=mult*sum(j-k for k in range(j))
        L=mult*sum(range(j))
        L2=mult*sum(k*k for k in range(j))
        R1=mult*sum(k*(j-k) for k in range(j))
        Sb,Sh=root(D)+e,root(D*u3/4)+e
        Hn,A,steps=F(1),F(0),0
        s=slope
        refine=3 if j>2 else 0
        shift=12
        lift=s-shift
        rate=F("1.170")*rec(j,2*lift,max(60,(j-1)*(2*lift+1)),False)
        charge=10*(rate//10+1)
        need(20<=lift<=144,"choice of comparison scale")
        Ab,Ah,Eextra=F(1),F(0),F(0)
        trace=[]
        def step(H,d,targets=0,N=0,M=0,a=0,weighted=False):
            nonlocal Hn,A,steps,Ab,Ah,Eextra
            V=F(9*j,4)*u3*(V0*d*d-2*L*d+L2)
            gamma=root(V)/H
            need(gamma<2 and d>=1 and H>4*d+5 and H<=2**171,'dimension')
            Hn*=F(H,H-3*d)
            steps+=1
            if targets:
                v=max(H,targets)
                def eb(S,G):
                    low=G*F("1.098612")/u3
                    Z=root(S*S+V/(H*H)-2*low/H+64*e)
                    need(Z+e<10,'multiple fibres')
                    return (32*e*ln(H)+S*S/2*ln(64*v)+
                            H*Z**2/(2*targets)*(ln(v//targets)+F(1,63))+
                            V/(H*v))
            else:
                need(H==N*M and H<2**21 and a<1024,'circles')
                Q=1<<(a-int(weighted))
                if N==2:
                    need(a==0 and not weighted,'final step')
                    W,LP,LT,LD=final_marks(H)
                    r=F(1,2*W*W)
                    R=2*W*W
                    rho=F('1.732')*(F('.866')-r)/(F('.866')+r)
                    need(1<rho<F('1.732')*F(R-1,R+1),'projective chart')
                    def eb(S,G):
                        low=G*F("1.098612")/u3
                        Z=root(S*S+V/(H*H)-2*low/H+64*e)
                        need(Z+e<10,'last fibre bound')
                        lower=S*S*F("1.098612")/u3+V*F("1.098612")/u3/(H*H)-2*G/H-128*e
                        need(lower>0,'fibre lower')
                        return (64*e*LP/H+S*S*ln(2*W*W)/2+Z*S*LT+S*gamma*LD+
                            H*lower*(1-rho)/(1+rho)+V/(2*H)*ln(R))
                else:
                    U=square_radii(M,N,bool(a))
                    W=1+isqrt(U[-1]-1)
                    need(H>=4*W,'disjoint radii')
                    LP=H*ln(N)/2
                    LT=F(0)
                    for r,t in enumerate(U):
                        LP+=(F(N*(N-1),2)+N*N*r)*ln(t)/2
                        LP+=N*sum(min(u2,F(w,t)**min(N//2,16)) for w in U[:r])
                        LT+=N*ln(t)/2+F(1,(Q*Q*t)**min(N//2,16))
                    radius=F((1 if a else 2)*H-1,H)
                    rho=radius-F(1,Q*Q)/radius
                    need(rho>0 and ((rho<1)==bool(a)),'circular chart')
                    def eb(S,G):
                        low=G*F("1.098612")/u3
                        Z=S+gamma if weighted else root(S*S+V/(H*H)-2*low/H+64*e)
                        need(Z+e<10,'fibre bound')
                        if a:
                            tariff=H*Z*Z/2*(1-rho)/rho
                        else:
                            lower=S*S*F("1.098612")/u3+V*F("1.098612")/u3/(H*H)-2*G/H-128*e
                            need(lower>0,'fibre lower')
                            tariff=H*lower*(1-rho)/(1+rho)
                        return (64*e*LP/H+S*S*ln(H)/2+Z*(S*LT+(2*e*N/(Q-1) if a else 0))+
                            tariff+V/(2*H)*ln(W+1)+
                            a*u2*(G+V/(2*H)+64*e*H))
            def charged(S,G):
                cost=eb(S,G)
                need(cost>2,'positive step cost after radial term')
                return cost
            G=F(3,2)*(D*d-R1)
            if weighted:
                need(25<=a<=64 and d<=128 and H>=2**12 and
                     F(H,H-d)<F('1.01'),'weighted step range')
                X=2**a
                mass=X//8
                # The prime product, using binomial coefficients at X and
                # successive halvings to bound the primes below X/3.
                need((X-a-1)*l2-(F(2*X,3)+a+1)*u2-root(X)*a*u2>mass,
                     'prime product')
                C=unit[j-1]*(V0*d-L)
                need(V0<=9 and C<2**26 and C*F(1,2**147)<F(1,2**121),
                     'weighted price')
                need(4*(6*d+1)*F(1,2**121)<F(1,2**50),'pairing approximation')
                eps=F(C,mass)+4*d*root(F(2*C,mass))+F(1,2**50)
                Gw=D*d-R1+root(2*eps)*(Sb+gamma)
                Ab*=F(H,H-d)
                Ah*=F(H,H-3*d)
                A+=Ab*(charged(Sb,Gw)+F(C,H))+Ah*charged(Sh,G*u3/2)
                Eextra+=Ab*F(C,H)*F(2)**(s-147)
            elif targets and steps>1:
                Ab*=F(H,H-d)
                Ah*=F(H,H-3*d)
                C=charge*(V0*d-L)
                gap=12*factor[j-1]*F(V0*d-L)*F(2)**(-lift)
                need((root(j*(V0*d*d-2*L*d+L2))+gap)**2<V*F("1.098612")/u3
                     and d<2**170,"norm at infinity")
                need(F(C,H)<2**15 and 12*factor[j-1]*F(V0*d-L,H)*F(2)**(-lift)<e/32,"relative charge")
                A+=Ab*(charged(Sb,F(D*d-R1))+F(C,H))+Ah*charged(Sh,G*u3/2)
                Eextra+=Ab*12*factor[j-1]*F(V0*d-L,H)*F(2)**(s-lift)
            else:
                Ah=(Ab+Ah)*F(H,H-3*d)-Ab
                A+=Ab*charged(Sb,G)+Ah*charged(Sh,G*u3/2)

        m=start
        need(m==anchor,'dyadic anchor')
        need((1<<m)>3*2**degexp and m<=ordinary,'first anchors')
        # Use the original Taylor rows in every chain. A divided
        # derivative of order r has an extra factor 2**(r*degexp).
        step(2**(m-1),2**degexp,2**ordinary)
        # Enlarge the lower weight at exponent 135 to cover the preliminary
        # pairs. Their height increment is accounted for separately.
        Ah=F(1,1024)
        Hn=1+Ah
        vector=[B+r*degexp for r in range(j)]
        for index in cp:
            h=(m+int(index)+1)//2
            c=int(index)-int(j==3)
            b=m-h
            n=2**b
            need(1<=b<=b+c<=h,'relative degree')
            step(2**(b+c),j*n-1,n)
            size=sum(2**(v+l)*n**(j-l) for l,v in enumerate(vector))
            vector=[bits(size*comb(j*n-1,r)) for r in range(j)]
            B=max(vector)
            m=h
        trace.append(B)
        target_bits=39
        power=(B+target_bits-1)//target_bits
        d=power+j-1
        a=40
        need(B<=(a-1)*power and (B,power)==before[j-1], 'compression')
        N=3<<m
        step(N,d,N=N,M=1,a=a,weighted=True)
        X=2**a
        def new_bound(r):
            v=2*X**r*sum(comb(l,r)*(1+X)**(l-r) for l in range(r,j))
            v+=sum(comb(j,l)*X**l*(comb(power+l,r+1)-comb(l,r+1)) for l in range(j+1))
            return bits((3<<(m-1))*v)
        vector=[new_bound(r) for r in range(j)]
        B=max(vector)
        trace.append((B,a,power))
        need(B==after[j-1], 'rational output')
        for i in range(m-1,-1,-1):
            N=(3<<i) if i else 2
            M=counts[i] if i<len(counts) else 1
            a=a0+(i-imin)//div if i>=imin else 0
            d=2*j-1
            step(N*M,d,N=N,M=M,a=a)
            if not i:
                W=final_marks(2*M)[0]
                attained=0
                for p,q in ordinary_points()[:2*M]:
                    for r in range(j):
                        bound=sum(max(abs(sum(trace_term(j,l,u,k)*comb(k,r)
                              *p**(k-r)*q**(d-k) for k in range(r,j+l+1)))
                              for u in range(3)) for l in range(j))
                        attained=max(attained,bound)
                        need(bound<=2**final[j-1]*W**d,'homogeneous values')
                need(W==(6,8,11,12)[j-1] and final[j-1]==(1,2,3,3)[j-1],
                     'displayed marks and exponents')
                need(attained==(11,1632,439372,127925959)[j-1],
                     'displayed primitive maxima')
                B+=final[j-1]+bits(W**d)
            else:
                W=square_radii(M,N,bool(a))[-1]
                Y=2**a*F(isqrt(2**20*W-1)+1,2**10)
                need(Y**2>=2**(2*a)*W and Y>=2,'radial bound')
                vector=[ceil_bits((2 if M>1 else 1)*sum(
                      2**v*max(sum(quadratic_term(j,l,k)*comb(k,r)*Y**(k-r)
                        for k in range(r,j+l+1) if k%2==p) for p in (0,1))
                      for l,v in enumerate(vector))) for r in range(j)]
                B=max(vector)
        trace.append(B)
        need(B==terminal[j-1], 'final exponent')
        b=B+14
        need(len(trace)==3 and b<=900 and steps<=21 and Hn<F('7'),'terminal')
        s=slope
        def up10(t):
            return -((-t.numerator)//(10*t.denominator))*10
        Q=max(60,b-10+refine,(j-1)*(2*lift+1))
        z=rec(j,2*lift,Q,True)
        need(max(60,b-10+refine,(j-1)*(2*lift+1))<=Q<=2412,'chain width')
        P=mult*up10(F("2.612")*z)
        J=mult*up10(F("1.142")*z)
        b_limits=(128,293,438,539)
        need(z<F(("193.909","829.842","2472.914","5681.466")[j-1]),"terminal chain cost")
        p_limits=(510,2170,6460,14840)
        j_limits=(230,950,2830,6490)
        need(b==b_limits[j-1],'displayed bit bound')
        need(P==p_limits[j-1] and J==j_limits[j-1],
             'terminal prices')
        T=Ab*(P+2)+Ah*(J+1)
        Tdist=(Ab*(18 if refine else 38)+Ah*(9 if refine else 18))*factor[j-1]*2**shift
        H=2**(start-1)
        d=2**degexp
        c=F(j-1,3)
        v=mult*sum((j-k)*(k-c)**2 for k in range(j))
        error=F(3,2)*root(u3*v)*F(2**s,H-3*d)
        need(Ab+Ah<=Hn,"propagation")
        return Hn,A,T,trace,error+Eextra,Tdist

    price=(1900,10630,33870,79550)
    error=(83000,171000,166000,210000)
    weights=(12,5,2,1)
    records=[group(j) for j in range(1,5)]
    for idx,(h,a,t,b,x,tdist) in enumerate(records):
        need(h<F(('2.4','3.1','4.3','3.6')[idx]),'propagation factor')
        need(a+t<price[idx],'chain height')
        need(tdist+x+F(1,2**100)<error[idx],'chain distance')
        need(error[idx]<2**19 and slope>=50,'input errors')
    cap=sum(m*w for m,w in zip(weights,price))
    err=sum(m*w for m,w in zip(weights,error))
    need(cap==223240<223860 and err==2393000<2400000,'combined costs')
    preliminary_pairs()
    results=(223860,2400000,slope)
    need(7*18*F(1,2**44)<e/8,'lower profile error')
    need(1024+20*8*81+256<2**14,'terminal coordinates')
    # The intermediate information truncations can be as fine as needed.
    need(F(9,4)*640*F('1.099')<2**11 and
         2**(42-11-19)-5>2*(2000+18+11-21)*F('.694'),
         'normalised second moments and final truncation')
    need(22-512<-480 and 147-1998<-540 and 500*p(-990)<p(-247),
         'truncation after recovery')
    return results


def preliminary_pairs():
    """The product and sums for an arbitrary number ell of preliminary pairs."""
    hi=F('.694')
    need(324+8*81<2**10 and 440+3*258+3*90+10 < 2048 and 400<2048,
         'initial values at each label')
    need((256+1)*16<=2**13 and
         260*260**3*2**13+4*81*comb(259,3)<2**47 and
         4*2**4*comb(7,3)*p(17*7)<p(131) and
         p(47)*p(131)+4*81*comb(7,3)*p(17*7)<p(182),
         'coefficients of the two polynomials')
    need(32+186 < 2**10 and 32*2+186 == 250 < 440 and
         8*2+1==17 and 23<=134, 'induction on the rows')
    e=p(-31)
    need(32*e*hi*135+8*hi*267+25+1 < 2000,
         'first comparison for nu greater than one')
    # H >= 2^23, Q >= 2^17; the two contours may be tangent.
    H=p(23)
    V=F(9,4)*4**2*F('1.099')*259**2
    need(H>4*259+5 and V/H < 1 and 10<F('3.17')**2
         and F('3.17')+2*e+F(1,2**11)<4, 'norms of input and target')
    need(8/(1-1/H-p(-17))<9 and (32*e+8)*hi+10 < 32 and 16+9<32
         and F(3,2)+F(1,2)==2, 'pairs, radii and denominator')
    # The index t_i is at least h in a central interval, and repeated at
    # most four times. Its reciprocal sum is at most 4/(1-1/2) = 8.
    need(1/(1-3*p(-44)-3*(259+7)*8/H) < 1+p(-10)<F('1.01'),
         'common initial weight for the lower profile')
    # sum(2^(t_i-i)) <= sum_{i>=0} 2^-ceil(i/2) = 3.
    need(2*8+1==17 and 8*2*3+18==66 and 23+1==24 and H/2**17==64,
         'coefficients in the uniform series bounds')
    need(F('1.01')*(20*(4000+64*(24+64)+64*e*66*H)+
         2*49*17*(259+7))<p(20), 'height per unit of nu-1')


def two_radii(K, d0, logK, hi):
    """Upper bound after division by K in the height bound, for the fixed polygon."""
    N, r = 64*K, p(-328)
    b, D = 2**18, 2**24*d0
    radius = max(328, 12+logK)
    return (F('7.01')**2/128*(6+logK+radius)*hi+
            328*hi*(6*d0)**2/(2*K)+7+
            (200*r*p(50)*K**2+N*b*D*(4*r+1/N)+D*b*hi)/K)


def local_joint(rec=None, tower=None):
    if rec is None:
        rec = shell_chain
    if tower is None:
        tower = tower_per_chain(_chain_rec)

    def need(ok,label):
        if not ok:
            raise ArithmeticError(label)

    def p(n):
        return F(2)**n

    def logs(x):
        z=F(x-1,x+1)
        a=2*sum(z**(2*i+1)/(2*i+1) for i in range(31))
        return a,a+2*z**63/(63*(1-z*z))

    lower,upper=logs(2)
    l3,u3=logs(3)
    lo,hi=F('.693147'),F('.693148')
    need(lo<lower<upper<hi and F('1.098612')<l3<u3<F('1.098613'),
         'log bounds')
    rows=(12,5,2,1)
    E=sum(j*r for j,r in enumerate(rows,1))
    T=sum(comb(j,2)*r for j,r in enumerate(rows,1))
    need((E,T,E-sum(rows))==(32,17,12),'chain dimensions')
    # All positive rows have the same information weight.
    closs=sum(n*comb(j+1,3) for j,n in enumerate(rows,1))
    for j in range(1,len(rows)+1):
        require_loss=sum((j-l)*(j+1-2*l) for l in range(1,j))
        need(require_loss==comb(j+1,3),'positive row cost')
    need(closs==23 and T==17,'joint loss and projection')
    for delta in range(1,4):
        for l in range(1,delta+1):
            a=[(-1)**r*comb(delta-r,l-r) for r in range(l+1)]
            need(sum(map(abs,a))<=6,'integral moments')
            need(sum(a[r]*comb(delta,r) for r in range(l+1))==0,'moments')
            need(all(a[r]*(l-r)+a[r+1]*(delta-r)==0 for r in range(l)),
                 'common derivative')
    levels=rec(101,371,False)
    total=sum(n*(F('2.675')*v+40) for n,(v,Q) in zip(rows,levels))
    need(total<65000 and total/p(101)<p(-84),'local witnesses')
    need(E*u3<F('5.93')**2 and 2*T*u3<F('6.12')**2 and
         E+T<F('7.01')**2 and E<F('5.66')**2,'norms')
    need((5710+2*E+2*T)*u3<80**2 and 3*8*8*20*6<2**16,
         'joint and product factors')
    # One radius for every profile, using the truncation estimate with C = 2^18.
    need(F(9,4)*640*u3<p(11) and E+T<=640 and (E+2*T)*u3<73,
         'information norms before truncation')
    C,V,a = p(18),p(11),p(21)
    need(C*V/a <= p(8) and a*a/(2*C*V) >= 4096 and 16+5-4096 < -4000,
         'common truncation error')
    need(2*a<=p(22) and 4*a<=p(24) and p(22-512)<p(-480),
         'truncation radii and envelope term')
    import check_polynomials
    check_polynomials.check()
    k0=p(35)
    # One interpolation for the two contacts and the full height.
    L,loc,ce,err,radius,w,w3,eq=165,60,30,80,328,115,75,68
    k1,Rexp,Kexp,Hexp,dex=p(42),125,254,134,53
    cbits=0
    xc,approx,quad,small,goal=170,450,1180,1,57086
    height2,t2,s2=tower
    need(tower==(223860,2400000,147),'tower costs')
    My,neg=10**14,F('.499')
    R,K,H=p(Rexp),p(Kexp),p(Hexp)
    R3=F((int(k1)+eq-1)//eq)
    q=2**L+1
    d=F(28*10**9)
    M=p(90)-3*d*d-5*d-30
    need(q%6==3 and L*hi+p(-L)<w and eq*u3<w3 and
         d<=p(dex) and H>3*R,'degrees')
    slack=F(1,200000)
    low=F(31,32)-slack
    high=F(33,32)
    need(low*k0/L-8>p(25) and low*k0*lo/w-1>p(25) and
         low*k0/L-7>k0/650 and low*k0*lo/w-1>k0/650 and
         k0>2*650**2 and 2*high*k0/L+3<k0,'kernel degree')
    loss=(7*L*hi+w)/k0
    s=(2-slack)*lower-loss
    need(low*lower-loss>F('.67') and high*upper<F('.72') and
         F('1.098')<l3<u3+w3/k0<F('1.10') and 8*upper<F('5.552'),'weights')
    need(s>F('1.38629') and s>F('1.26185')*(u3+w3/k0) and
         2*upper<F('1.26186')*l3,'slope')
    need((high-low)*upper+loss<F('.032')*s,'alternation')
    for delta in range(4):
        need(1+sum(4*(2*d)**r*(q+1)**r for r in range(delta+1))
             <p(cbits)*(q+1)**(delta+1),'Cauchy constants')
    # Per string, 2^25 < length < d-4, including the one-string range.
    # When nu>1, k/nu lies in [2^41,2^42).
    need(high*k1/L+1<d-4 and low*p(41)/L-8>p(25) and 2**25>650*3,
         'lengths and degree of the product')
    need(1+F(8,2**25)<F('1.01') and 1+F(7,2**25)<F('1.01') and
         2+F(7,2**25)<3,'cosine frequencies')
    need(d<p(35) and p(35-39)<=F(1,16) and 40+3<120 and
         1+sum(4*(2*d)**r for r in range(4))<p(L-40),
         'inverse product, Bernoulli inequality and Taylor envelope')
    need(3+(Hexp+1)*hi/2<110 and 48*d*d*110<p(90) and
         d*(4+55*hi)<p(60) and p(-60)<16/(d+16),
         'derivatives, number of remainders and truncation')
    need(2**12>4*(324+8) and 2**12*F(3,16)==768 and
         320*hi<768, 'common multiplier')
    need((q+1)**4<F('1.01')*p(4*L) and
         sum(F(1,factorial(i)) for i in range(7))<3,'coefficient bounds')
    for i,factor in enumerate((6,6,48,480)):
        need(factor==max(6,2**i*max(comb(i,k) for k in range(i+1))*comb(2*i,i)),
             'binomial factors')
    need(3**234<2**371 and 3**89<2**142 and 3**68<2**108,'original coefficients')
    need(p(24)*(K+32*R+2*d)<p(25)*K,'input jumps')
    need(F('7.01')+24*R/K<F('7.1'),'fibres')
    need(Kexp+12<radius and radius<2*L,'ordinary and special radii')
    # Divide by nu.  log2(N/r_z) <= 588 nu, d_i/nu <= 2^53.
    arch=two_radii(K,p(53),Kexp,hi)
    leading=F('7.01')**2*588*hi/128
    need(leading<157 and arch-leading-7<1 and arch<xc,
         'two radii and Vandermonde product')
    need(100*K*p(1-2*L)<1,'weight changes')
    need(F(32,63)*w*K*(t2*p(-s2)+p(-380))**2<307<approx,'squared errors')
    need(15*w*(p(-290)*R+2*p(53)*p(-err))<small and
         10**6*(2*R+2*d)/K<1,'other distances and heights')
    # The loss per digit is min(h,r) for 0 <= r < j.
    # It is constant once h reaches the largest digit index.
    cost3=tuple(sum(n*sum(min(h,r) for r in range(j))
                    for j,n in enumerate(rows,1)) for h in range(1,len(rows)+1))
    need(cost3==(12,16,17,17) and cost3[-1]==T and
         68*R3>=k1 and 13*R>6*(k1+1),'Gauss terms')
    need(F('1.5')*(F('5.93')+F('6.12'))+12*d/R+
         2*R3*w3*F('5.66')/(R*L*lo)<F('18.1'),'combined linear coefficient')
    need(F('.001')*K*L*lo>My*k1/4,'combined projection')
    need(F('18.1')**2*w*R**2/(4*neg*K)<quad,'combined square')
    need(xc+closs*w+approx+quad+T*u3+20*small+height2<4*goal,'combined direct cost')
    return goal



def local():
    chain=tower_per_chain()
    small=local_joint(tower=chain)
    q=329000000000
    need(q<p(41) and q*p(-21)<223860<p(20) and
         223860+170+450+3<224500, 'rescaling the common height')
    need((2-F(1,200000))*F('.693147')-((7*165*F('.694')+115)/q)>F('1.38629'),
         'rounded sum of contact coefficients')
    need((2*F('.693147')-(7*165*F('.694')+115)/q)/
         (F('1.098613')+75/F(q))>F('1.26185') and
         2*F('.693148')/F('1.098612')<F('1.26187'),'ratio')
    need(F(23,2**65)+F(3,2)*(F('6.12')+F('5.93'))<F('18.1'),
         'coefficient of the distance')
    need(10**14<4*F('.001')*p(194),'coefficient of the square')
    need(F('18.1')**2*115/(16*4*F('.499'))<1180,'maximum')
    need(224500+23*115+17*F('1.1')+1180<4*57086,'final local price')
    print("Ordinary marks",chain[:2],"local price",small)
    return small


if __name__=="__main__":
    flag_prices()
    local()
