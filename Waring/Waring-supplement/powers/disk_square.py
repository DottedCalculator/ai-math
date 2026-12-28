"""Out-of-core square. The operator on a row of the outer DIF is an
independent smaller transform, pointwise square, and inverse transform.
Keep the forward and inverse cross-row stages in vertical strips.
"""
import ctypes as ct
import os
from exact_power import Ring, geometry, schedule, require

def read_slot(f,x,n):
    limbs=(n+7)//8
    require(0<n and limbs<=x.alloc,'input capacity')
    if n%8:
        ct.memset(x.digits+8*(limbs-1),0,8)
    require(f.readinto((ct.c_ubyte*n).from_address(x.digits))==n,'short slot read')
    while limbs and not ct.c_uint64.from_address(x.digits+8*(limbs-1)).value:
        limbs-=1
    x.size=limbs

def write_slot(f,x,n):
    require(0<n<=8*x.alloc and x.size>=0,'output capacity')
    if 8*x.size<n:
        ct.memset(x.digits+8*x.size,0,n-8*x.size)
    require(f.write((ct.c_ubyte*n).from_address(x.digits))==n,'short slot write')

def silent(msg):
    pass

def diskstep(g,src,dest,factor,workers,pool,log=print,force=None,groups=None,
             strip=None,ram=3200<<20):
    require(factor in (1,3) and 1<=workers<=96,'square parameters')
    size=src.stat().st_size
    N,h,K=geometry(size,force or 2*geometry(size)[0])
    L=h//8
    M=(size+L-1)//L
    width=K//8+8
    B=groups or 2
    if not groups:
        while (N//B)*(width+16)>ram:
            B*=2
    require(2<=B<=N//2 and not B&(B-1),'row count')
    m=N//B
    require(1<=M<=N//2,'source digit count')
    span=strip or min(m,ram//(B*(width+16)))
    require(1<=span<=m,'strip width')
    log('Blocked transform N=%d h=%d K=%d, %d rows of %d, strip %d'%(N,h,K,B,m,span))
    cache=dest.with_suffix('.fft')
    require(cache!=src and cache!=dest,'scratch path')
    # The separate writer lock protects scratch left by an interrupted stage.
    if cache.exists():
        cache.unlink()
    with cache.open('xb'):
        pass
    try:
        with g.cells(max(m,span*B),K+192) as data, g.cells(1,K+192) as (mod,), \
             g.cells(3*workers,K+256) as temp, g.cells(B,K+256) as carries:
            ring=Ring(g,mod,K)
            levels=B.bit_length()-1

            def cross(j0,w,inverse):
                for depth in (range(1,levels+1) if inverse else range(levels,0,-1)):
                    rows=1<<(depth-1)
                    scale=K//(m*rows)
                    def pairs(u,first,last):
                        buf=temp[3*u:3*u+3]
                        for i in range(first,last):
                            p,j=divmod(i,w)
                            a=p%rows
                            lo=(2*p-a)*w+j
                            ring.butterfly(data[lo],data[lo+w*rows],
                                           (a*m+j0+j)*scale,buf,inverse)
                    schedule(pool,B*w//2,workers,pairs)

            def transfer(j0,w,out):
                def copy(u,first,last):
                    with cache.open('r+b' if out else 'rb',buffering=0) as f:
                        for r in range(first,last):
                            f.seek((r*m+j0)*width)
                            for x in data[r*w:(r+1)*w]:
                                if out:
                                    write_slot(f,x,width)
                                else:
                                    read_slot(f,x,width)
                                    require(g.cmp(x,mod)<0,'invalid stored residue')
                schedule(pool,B,workers,copy)

            for j0 in range(0,m,span):
                w=min(m-j0,span)
                def load(u,first,last):
                    with src.open('rb',buffering=0) as f:
                        for r in range(first,last):
                            start=r*m+j0
                            if start<M:
                                f.seek(start*L)
                            for j in range(w):
                                x=data[r*w+j]
                                if start+j<M:
                                    read_slot(f,x,min(L,size-(start+j)*L))
                                else:
                                    x.size=0
                schedule(pool,B,workers,load)
                cross(j0,w,False)
                transfer(j0,w,True)
                if j0+w==m or (j0+w)*4//m>j0*4//m:
                    log('Forward columns %d/%d'%(j0+w,m))
            require(cache.stat().st_size==N*width,'transform length on disk')

            for r in range(B):
                def rowio(u,first,last):
                    with cache.open('r+b',buffering=0) as f:
                        f.seek((r*m+first)*width)
                        for x in data[first:last]:
                            if reading:
                                read_slot(f,x,width)
                                require(g.cmp(x,mod)<0,'invalid stored residue')
                            else:
                                write_slot(f,x,width)
                reading=True
                schedule(pool,m,workers,rowio)
                ring.convolution(data[:m],workers,pool,silent,complete=False)
                reading=False
                schedule(pool,m,workers,rowio)
                if (r+1)*8//B>r*8//B:
                    log('Transformed rows %d/%d'%(r+1,B))

            with dest.open('xb'):
                pass
            for j0 in range(0,m,span):
                w=min(m-j0,span)
                transfer(j0,w,False)
                cross(j0,w,True)
                def normalize(u,first,last):
                    hi=temp[3*u]
                    for x in data[first:last]:
                        ring.twiddle(x,x,-levels,hi)
                schedule(pool,B*w,workers,normalize)
                def output(u,first,last):
                    t=temp[3*u]
                    with dest.open('r+b',buffering=0) as f:
                        for r in range(first,last):
                            c=carries[r]
                            f.seek((r*m+j0)*L)
                            for j in range(w):
                                i=r*m+j0+j
                                x=data[r*w+j]
                                if x.size:
                                    terms=min(M,i+1,2*M-1-i)
                                    require(terms>0 and x.size>0,'outside support')
                                    g.fdiv_q_2exp(t,x,2*h)
                                    require(t.size==0 or (t.size==1 and
                                            ct.c_uint64.from_address(t.digits).value<terms),
                                            'coefficient exceeds convolution bound')
                                if factor==3:
                                    g.mul_ui(x,x,3)
                                g.add(c,c,x)
                                write_slot(f,c,L)
                                g.fdiv_q_2exp(c,c,h)
                schedule(pool,B,workers,output)
                if j0+w==m or (j0+w)*4//m>j0*4//m:
                    log('Checked inverse columns %d/%d'%(j0+w,m))
            require(dest.stat().st_size==N*L,'unmerged output length')
            with dest.open('r+b',buffering=0) as f:
                # Add each spill to the low digits of the row on its right.
                t=temp[0]
                for r in range(1,B):
                    c=carries[r-1]
                    for i in range(r*m,(r+1)*m):
                        if not c.size:
                            break
                        f.seek(i*L)
                        read_slot(f,t,L)
                        g.add(c,c,t)
                        f.seek(i*L)
                        write_slot(f,c,L)
                        g.fdiv_q_2exp(c,c,h)
                    g.add(carries[r],carries[r],c)
                extra=g.get(carries[-1])
                end=N*L
                if extra:
                    f.seek(end)
                    require(f.write(extra)==len(extra),'final spill')
                    end+=len(extra)
                else:
                    while end:
                        n=min(1<<20,end)
                        f.seek(end-n)
                        block=f.read(n)
                        require(len(block)==n,'short tail read')
                        end-=n
                        tail=block.rstrip(b'\0')
                        if tail:
                            end+=len(tail)
                            break
                    require(end>0,'zero result')
                    f.truncate(end)
                f.flush()
                os.fsync(f.fileno())
            log('Blocked square wrote %d bytes'%end)
    finally:
        cache.unlink()
