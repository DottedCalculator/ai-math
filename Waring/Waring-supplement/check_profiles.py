"""Exact checks for the interval constructions in Appendix J."""
from fractions import Fraction as F
from math import ceil, factorial
from pathlib import Path
import re


def require(condition, *why):
    if not condition:
        raise ArithmeticError(why)


a, b, eta = F(1,2), F(3,2), F(1,4096)
G,C,d=F(9,4),F(31,8),F(31,26)
l,r=a+eta,b-eta
tau, delta = F('88.7228'), F('88.7228')/2**43
step,pad=F(2)**-14,F('.00001')
q=F('1.03861')


def S(t):
    return C-G*t


nodes=sorted({l,d,S(r)} | {a*q**i if i<=14 else b/q**(29-i) for i in range(30)})
# Height, maximum width, packing, distance and the two end masses.
numbers = {
    'T': ('2.56','3','3.50','1.90','1.51','.53'),
    'R': ('1.69','1.60','2.30','1.55','1.01','.06'),
    'H': ('1.12','3','3.50','1.90','.55','.51'),
    'D': ('1.145','3','5.25','2.32','.05','1.01'),
    'E': ('4','3','2.30','1.55','.5','.5')
}


def read_table():
    tex=Path(__file__).with_name('Waring.tex').read_text('utf-8')
    tex=tex.split('% profiles-data-begin')[1].split('% profiles-data-end')[0]
    rows={j:[{} for _ in range(32)] for j in 'TRHD'}
    last=0
    for line in tex.splitlines():
        if not re.match(r'^\d*\s*&',line):
            continue
        require(line.endswith('\\\\'),line)
        i,*cells=line[:-2].split('&')
        if i.strip():
            last+=1
            require(int(i)==last,i,last)
        require(len(cells)==4 and last>0,'row')
        for name,cell in zip('TRHD',cells):
            item=rows[name][last-1]
            if not cell.strip():
                continue
            for val in cell.strip().split(r'\;'):
                w,key=re.fullmatch(r'(\d+)(?:_\{(-?[1-6])\})?',val).groups()
                j=int(key or '0')
                require(j not in item,'entry',last,name,j)
                item[j]=F(int(w),9000)
    require(last==32 and len(nodes)==33,'cells')
    return rows



def printed_bounds(name, labels, columns):
    """Read a summary table in Appendix J directly from the manuscript."""
    tex = Path(__file__).with_name('Waring.tex').read_text('utf-8')
    start, stop = (f'% profiles-{name}-{end}' for end in ('begin', 'end'))
    require(tex.count(start) == tex.count(stop) == 1, name, 'table markers')
    table = tex.split(start)[1].split(stop)[0]
    bounds = {}
    for line in table.splitlines():
        if not re.match(r'^\s*[A-Z]\s*&', line):
            continue
        tag, *values = line.strip().removesuffix(r'\\').split('&')
        tag = tag.strip()
        require(tag in labels and tag not in bounds and len(values) == columns,
                'summary row', name, tag)
        if name == 'outside':
            count, cut, above, below = values
            require(cut.startswith('(') and cut.endswith(')'), name, cut)
            lower, upper = cut[1:-1].split(',')
            bounds[tag] = int(count), F(lower), F(upper), F(above), F(below)
        else:
            bounds[tag] = tuple(map(F, values))
    require(set(bounds) == set(labels), 'summary labels', name)
    return bounds


def geometry(name,rows,K):
    pieces=[]
    H=-a if name in 'HT' else F(0)
    require(S(d)==d and S(b)==a and S(r)>l,'split')
    def add(kind,T,u,v,w):
        require(u<v and 0<=w<5,kind,T,u,v,w)
        if not w:
            return
        if kind=='+':
            require(b<=T<F('2.472') and (T==b or T>F('1.56')),'right')
            lo,hi=b*u/T,b*v/T
            s,t,der=(3*u+T)/4,(3*v+T)/4,F(3,4)
        elif kind=='-':
            require(F('.30')<T<=a and (T==a or T<F('.47')),'left')
            lo,hi=b*T/v,b*T/u
            s,t,der=(3*T+u)/4,(3*T+v)/4,F(1,4)
        else:
            require(kind=='D' and u==d and v==r and w==1,'split piece')
            lo,hi=b*S(v)/v,b*S(u)/u
            s,t,der=(3*S(v)+v)/4,d,(3*G-1)/4
            require(F('.75')<s<t==d,'split range')
        level=2*(3*lo-b)/(3*lo+b)
        require(F('.39')<s<t<=2 and a<lo<hi<=b and level>F(1,3000),'geometry')
        require(4*der*t/T<15 and 4*t*t/(3*T)<=2,'derivatives')
        parts=ceil(t*t*w/(der*K*F('.87')))
        pieces.append((kind,T,u,v,w,lo,hi,s,t,parts,level))
    if name=='D':
        add('D',C,d,r,F(1))
    for entries,u,v in zip(rows,nodes,nodes[1:]):
        base=entries.get(0,F(0))
        H+=base*(v-u)
        right=left=base
        if name in 'RT' and l<=u:
            right+=1
        if name=='D' and v<=d:
            left+=1
            if S(r)<=u:
                left+=1/G
        for j,weight in entries.items():
            if j>0:
                right-=weight
                add('+',b*q**(2*j),u,v,weight)
            elif j<0:
                left-=weight
                add('-',a*q**(2*j),u,v,weight)
        add('+',b,u,v,right)
        add('-',a,u,v,left)
    return pieces,H


def leakage(name,pieces,H):
    eps = F(1,160)
    events = {eps:[0,0,0,0], a:[0,0,0,0]}
    def segment(u,v,M,T):
        x,y = max(u,eps),min(v,a)
        if x>=y:
            return
        lo,hi = events.setdefault(x,[0,0,0,0]),events.setdefault(y,[0,0,0,0])
        lo[0] += M
        lo[1] += T
        hi[2] += M
        hi[3] += T
    total = high = small = F(0)
    for kind,B,u,v,w,*tail in pieces:
        total += w*(v-u)
        if kind=='+' and B>b:
            high += w*(v-u)
        if kind=='D':
            t=F('1.49')
            require(2*(3*S(t)-t)*69>3*S(t)+t,'low level')
            small+=r-t
        elif tail[-1]<=F(1,69):
            small += w*(v-u)
        for i in range(1,199,2):
            rr,h = F(2*i+1,3),2*i-1
            if kind=='+':
                if i==1:
                    continue
                segment(u/rr,min(v/rr,B/h),w*rr,-w*u)
                segment(v/rr,B/h,0,w*(v-u))
            elif kind=='-':
                if i==1 and B==a:
                    continue
                segment(B/rr,u/h,0,w*(v-u))
                segment(max(u/h,B/rr),v/h,-w*h,w*v)
            elif kind=='D':
                x = B/(rr+G*h)
                segment(S(v)/rr,min(x,S(u)/rr),w*rr/G,w*(v-B/G))
                segment(S(u)/rr,x,0,w*(v-u))
                segment(x,u/h,0,w*(v-u))
                segment(max(x,u/h),v/h,-w*h,w*v)
    M = T = top = F(0)
    for x in sorted(events):
        slope,const,ds,dc = events[x]
        top = max(top,M*x+T)
        M += slope-ds
        T += const-dc
        top = max(top,M*x+T)
    require((M,T)==(0,0) and total<3 and small<F('.054'), 'sum')
    require(3*F('.30')/135>eps and F('2.472')/397<eps and max(top,high,small)<H<1, 'outside')

    return high,top

def angles(pieces,K,W,A,B0):
    cuts = sorted(set(nodes)|{x for e in pieces for x in e[5:7]})
    kmax = wmax = F(0)
    for x,y in zip(cuts,cuts[1:]):
        active = [e for e in pieces if e[5]<(x+y)/2<e[6]]
        require(y-x<F('.056') and sum(e[0]=='D' for e in active)<=1, 'mesh')
        for z in (x,y):
            charge = width = F(0)
            for kind,B,_,_,w,*_ in active:
                if kind=='+':
                    t = B*z/b
                    alpha,den = (3*t+B)/4,F(3,4)
                elif kind=='-':
                    t = b*B/z
                    alpha,den = (3*B+t)/4,F(1,4)
                else:
                    t = b*C/(z+b*G)
                    alpha,den = (3*S(t)+t)/4,(3*G-1)/4
                charge += 4*alpha**3*w/(3*B)
                width += alpha**2*w/(den*K)
            rem = F('.0004') if any(e[0]=='D' for e in active) else 0
            kmax,wmax = max(kmax,charge+rem),max(wmax,width+rem)
    require(kmax<K and wmax+F('.001')<W, 'charge or width',kmax,wmax)
    for tag,value,cap in [('+',b,A),('-',a,B0)]:
        require(sum((v-u)*w for kind,B,u,v,w,*_ in pieces
                    if kind==tag and B==value)<cap, 'end mass')
    return kmax,wmax


def quadrature(ranges,G0,F0):
    nmin = tau-F(2)**-30
    count = len0 = len2 = F(0)
    for u,v,m in ranges:
        x = u*(1-delta)
        log = (v/x-x/v)/2
        count += m*(F(2)**-40+16*log/nmin)
        len0 += m*(log+step)
        len2 += m*((x**-2-v**-2)/2+step*x**-2)
    require(F('1.019')*G0<F0**2,'packing constant')
    require(count<F('.39') and len2/G0+36*F(2)**-27*len0/step<1-F(2)**-600,'grid')
    length = F('88.72284')+F('1.64')
    require((1+F(2)**-34)**2*G0*length<F0**2*(1-delta)**2*nmin,'distance')
    require((1+F(2)**-34)*length<F('1.019')*(1-delta)*nmin,'height')
    return count,len0,len2


def constants():
    require(all(nodes[i]<nodes[i+1] and nodes[i+1]-nodes[i]<F('.056')
                for i in range(32)) and nodes[0]==a and nodes[-1]==b,'mesh')
    require(sum(F('1.64')**i/factorial(i) for i in range(9))>2/(F('.39')*(1-delta)),
            'log range')
    for j,qj in enumerate(map(F,('.35','.58','.79','1')),1):
        E = F('.34')*j*(j+1)/2+F(6*j+2,256)
        require(2*E*F('.87')+F('.077')*j*F('.87')**2*tau/16<(qj*F('2.82'))**2,
                'strips')
    require((3*G-1)*b*C/(2*(a+b*G)**3)<F('.30') and
            4*d*d*F('.30')/C<1 and 2*d*F('.30')/((3*G-1)/4)<1
            and F('.056')**2/8<F('.0004'),'curvature')
    require(110*4*delta<pad and F('.39')*(1-delta)>F(3000,2**14),'support')
    require(F('.50001')+3/(1-5*delta)<F('3.501'),'end area')
    require(80*100+10<8100
            and 10*F('1.1')*(8100*tau/16/F(2)**20)**2<F('.25')**2,'moving')
    omega = 1/(2*(F(15,14)-F('.7')))
    charge = 4*omega*(F('1.19')**3/r+F('.65')**3/a)/3
    width = omega*(F('1.19')**2/3+F('.65')**2)
    require(charge < 4 and width < 2
            and omega*F('1.19')**2/3<F('.87') and omega*F('.65')**2<F('.87'),
            'end correction')
    return charge, width


def main():
    end_bounds = constants()
    data = read_table()
    outside = printed_bounds('outside', 'TRHD', 4)
    widths = printed_bounds('widths', 'TRHDE', 5)
    height = {}
    for name,values in numbers.items():
        K,W,G0,F0,v,w = map(F,values)
        if name=='E':
            charge, width = end_bounds
            ranges = [(F('.55'),F('.65'),1),(F('.89'),F('1.19'),1)]
        else:
            pieces,H = geometry(name,data[name],K)
            require(sum(e[4] for e in pieces)<100,'sum densities')
            results = (H,)+leakage(name,pieces,H)+angles(pieces,K,W,v,w)
            count, lo, hi, above, below = outside[name]
            _, high, low, charge, width = results
            require(len(pieces) == count and lo < H < hi and
                    high < above and low < below,
                    'printed cut and exterior bounds', name)
            print(name,len(pieces),'cut, high, low, charge, width',
                  *(round(float(z),8) for z in results))
            ranges = [e[7:10] for e in pieces]
        sums = quadrature(ranges,G0,F0)
        for index, (actual, bound) in enumerate(zip((charge, width) + sums, widths[name]), 1):
            require(actual < bound, 'printed width or multiplicity bound', name, index)
        print(name,'count, L0, L2',*(round(float(z),8) for z in sums))
        height[name] = F('1.019')*(K+pad)
        caps = (38,)*4 if name=='E' else (22,16,13,11) if name=='D' else (19,15,12,11)
        if name=='T': caps=(37,25,20,17)
        if name=='H': caps=(17,12,9,8)
        for f,cap in zip((1,2,4,8),caps):
            transfer = F('2.82')*F0*(K+pad)+F('.25')/f**2
            if name in ('T','R','D'):
                transfer += 2*eta*38
            slack = cap-transfer-F('.01')
            require(slack>0 and slack**2*f*f>F('55.5')*(W+F('.501'))*(v*v+w*w),
                    'distance',name,f)
    require(height['E']<F('4.1'),'correction')
    for name in ('T','R','D'):
        height[name] += 2*eta*height['E']
    require(height['R']<F('1.763') and height['D']<F('1.170')
            and height['H']<F('1.142') and height['T']<F('2.612'),
            'height')
    print('All profile bounds verified, including both printed summary tables.')


if __name__=='__main__':
    main()
