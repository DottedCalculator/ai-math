"""Exact rational computations for the two bounds on the order integral."""
from fractions import Fraction as F
from math import comb, factorial, ceil


class Poly(tuple):
    """Ascending coefficients, including a single zero in the zero case."""

    def __new__(cls, *a):
        b = list(map(F, a)) or [F(0)]
        while len(b) > 1 and not b[-1]:
            b.pop()
        return tuple.__new__(cls, b)

    def __add__(self, other):
        v = poly(other)
        a = [F(0)] * max(len(v), len(self))
        for p in (self, v):
            for i, x in enumerate(p):
                a[i] += x
        return Poly(*a)

    __radd__ = __add__

    def __neg__(self):
        return Poly(*(-x for x in self))

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        v = poly(other)
        a = [F(0)] * (len(v) + len(self) - 1)
        for i, x in enumerate(self):
            for j, y in enumerate(v):
                a[i+j] += x*y
        return Poly(*a)

    __rmul__ = __mul__

    def __truediv__(self, n):
        return self * F(1, n)

    def __pow__(self, n):
        assert n >= 0
        r = Poly(1)
        for _ in range(n):
            r = r*self
        return r

    def __call__(self, x):
        v = F(0)
        for c in reversed(self):
            v = x*v + c
        return v

    def derivative(self):
        return Poly(*(j*self[j] for j in range(1, len(self))))

    def integral(self):
        return sum(x/(j+1) for j, x in enumerate(self))


def poly(x):
    return x if isinstance(x, Poly) else Poly(x)


def bernstein(f, a, b, n=12):
    """Degree-n Bernstein coefficients on [a,b], checked by reconstruction."""
    g = f(a+(b-a)*t)
    assert len(g) <= n+1
    z = [sum(g[i]*F(comb(j, i), comb(n, i))
             for i in range(min(j+1, len(g)))) for j in range(n+1)]
    assert g == sum(x*comb(n, j)*t**j*(1-t)**(n-j) for j, x in enumerate(z))
    return z


t = Poly(0, 1)

N, H, g, rho, d = 100000, 22810, 61224, 69600, 97800
A, B, Q = 19300, 22799, 329000000000
p, ap, am = F('1.26184'), F('1.26187'), F('1.26185')
R=B-1346*t**3
T=R+g+9
b,c=N-17000*t,N-55000*t
x0,x1=22800,22952
scale=F('.998399')*F('1.38629')*Q*F(27,49)*F(rho,d)**3

def degrees():
    assert T(1)-60==82626 and b(1)-T(1)-60==254
    assert 17000>3*1346 and N>55000>17000 and c(1)>H>B+9
    assert R(1)>A and p*A>x1>x0>B and 120*26680==46*rho
    G=N**4-(T-60)**4-(T+60)**4-H**4-(N-c)**4-4*c*(N-b)**3
    U=G+(T-60-c)**4+(T+60-c)**4
    u=F(3,10)
    assert 55000>3*1346 and T(u)-60>c(u)
    for f,l,r in ((G,0,u),(U,u,1)):
        coeffs=bernstein(f,l,r)
        print('Bernstein lower bound x 10^15',min(coeffs)//10**15)
        assert min(coeffs)>(2 if l==0 else 10)*10**15

def tangents():
    def arctan(n, k):
        return sum(F((-1)**j, (2*j+1)*n**(2*j+1)) for j in range(k+1))
    assert F('3.14159') < 16*arctan(5, 5)-4*arctan(239, 2)
    assert 16*arctan(5, 6)-4*arctan(239, 1) < F('3.14160')
    M,L,K=Poly(1),Poly(0),Poly(0)
    for a,b,h,r,dj in zip((7693,6495,4703,2657),(1560,2275,3290,4798),
            (162867,252312,398941,564188),(12,5,2,1),(0,0,17000,55000)):
        low,high = F(h,10**6),F(h+3,10**6)
        assert low**2*r*F('3.14160') < 1 < high**2*r*F('3.14159')
        u=F(N, rho)-F(4*dj,5*rho)
        v=u*u/(4*r)
        assert 0<v<1 and N-dj>B
        assert 1-high*(u*(1-v/3+v*v/10)+F(4*dj,5*rho)*(1-v+v*v/2))>F(a,10000)
        assert low*(1-v+v*v/2-v**3/6)>F(b,10000)
        term=F(a,10000)+F(b,10000)*dj*t/rho
        M,L,K=M*term,L*term+M*F(b,10000),K*term+L*F(b,10000)
    return M,L,K

def moment(n,y):
    return ((p*y-x0)**(n+2)-(p*y-x1)**(n+2))/(factorial(n+2)*rho**(n+1)*p*(p-1)**n*(x1-x0))

def sums():
    z=[]
    for n,P in enumerate(tangents(),4):
        F1=moment(n,R)
        assert len(P)==3
        J=P(0)*moment(n,B)-P(1)*moment(n,A)+(P.derivative()*F1).integral()
        assert J==P(1)*(moment(n,R(1))-moment(n,A))-(P*F1.derivative()).integral()
        z.append(int(scale*J))
    assert 4**2*32*(1+F(240,17381)**2)<(23-F(23000,rho))**2
    tailprob=F('.000068')
    assert F('.8')<4*tailprob*sum(F(8)**j/factorial(j) for j in range(18))
    tail=ceil(scale*tailprob*(moment(4,B)-moment(4,A)))
    overlap=ceil(scale*7*(B-A)*(N+1-d)**4/(24*rho**5))
    print('Rank floors, normal tail, overlaps and net',z,tail,overlap,sum(z)-tail-overlap)
    assert z==[80086,8702,283] and (tail,overlap)==(38,1327)
    return sum(z)-tail-overlap


def overlaps():
    # The condition on the first coordinate gives |sum n_i| <= 3.
    # The other three give |7n_i - 3 sum n_i| <= 6, hence |n_i| <= 2.
    from itertools import product
    assert 6*(N+1)<7*d
    seen=set()
    for n in product(range(-2,3), repeat=3):
        m=sum(n)
        v=[2*m]+[7*x-3*m for x in n]
        length=sum(max(0,y) for y in v)
        if 0<length*d<6*(N+1):
            assert length==6
            seen.add(n)
    want=set(product((0,1),repeat=3))-{(0,0,0)}
    assert seen==want|{tuple(-j for j in n) for n in want}
    assert len(seen)==14
    # Absolute row sums of A_0 B_0', multiplied by 12.
    A0=((1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1))
    rows=[tuple(7*c-sum(r) for c in r) for r in A0]
    assert rows==[(4,4,4),(8,-6,-6),(-6,8,-6),(-6,-6,8)]
    assert max(sum(map(abs,v)) for v in rows)<=20


def upper():
    from check_heights import flag_prices, local
    lists,close,opposite=flag_prices()
    contact=local()
    assert (lists,close,opposite,contact)==(23020,5419,3094,57086)
    # Varying the origin y over the entire interval.
    for y in (0,120):
        assert x0+F(19,15)*y-F(1,2)-99998+am*(g-2-y)>54
    assert B+g-2<100052
    w=F('.2281')
    assert (ap*(B+g-2)-100052)/(N*(ap-1))<w
    delta=F(N,d)**3*F(9*N,392*54)*w**4
    print('Residual coefficient below',str(ceil(delta*10**8))+'/100000000')
    assert delta<F('.124')
    tau=F('1.066')
    assert (ap+3)/4<tau
    assert F(1,8)-F('.1243')-F('.000225')>F('.0001')
    assert tau*F('4.4')/(2*10**14)<F('.0001')
    offset=lists+4+(close+3*opposite)*F(1,4)
    assert offset==F('26699.25')
    bound=offset+tau*contact+Q*(F(83,2**80)+F(1,2**40)+128*tau/10**14)
    print('Upper bound rounds up to',ceil(bound))
    assert bound<87570
    return bound


if __name__=='__main__':
    if not __debug__:
        raise SystemExit("Run Python without -O so that all assertions are enabled.")
    degrees()
    overlaps()
    lower_bound=sums()
    upper_bound=upper()
    assert lower_bound>87700>87570>upper_bound
    print('All numerical comparisons in this script passed.')
