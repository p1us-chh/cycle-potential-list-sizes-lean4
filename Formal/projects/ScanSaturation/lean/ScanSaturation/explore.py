"""Finite independent checks for the radius at which quadratic saturation occurs.

All scans are evaluated directly from the kernel. Distinct loads are enumerated
for the small orders. SMT checks use rational linear constraints throughout.
"""
from itertools import combinations_with_replacement, product
from math import gcd
from random import Random
import z3 as Z

def profiles(n,k):
    for loc in combinations_with_replacement(range(n),k):
        yield tuple(loc.count(i) for i in range(n))

def scan(x):
    """Raw reading times 2n, by direct convolution."""
    n=len(x)
    return tuple(sum(x[i]*((i-j)%n)*((j-i)%n)for i in range(n))for j in range(n))

def spread(u):return max(u)-min(u)
def lap(v,i): return 2*v[i]-v[(i+1)%len(v)]-v[i-1]
def law(b,z,D,w):
    """D is an integer common denominator, z is scaled by D and w = 2eD."""
    n=len(z)
    assert D%(2*n)==0
    r=[u*(D//(2*n))-v for u,v in zip(scan(b),z)]
    F=[n*(r[i]-r[(i+1)%n])//D for i in range(n)]
    good=all(n*b[i]+F[i]-F[i-1]>=n for i in range(n))
    for i in range(n):
        for j in range(i):
            for a in range(n):
                if (r[i]-r[j]+(i-j)*a*(D//n))%D<D-w:return False
                if (r[j]-r[i]+(j-i)*a*(D//n))%D<D-w:return False
    return good

def raw_test():
    rnd=Random(42177)
    counts=[0,0]
    for n in range(3,7):
        D=2*n*n
        for k in (n-1,n,n+1,n+2):
            X=list(profiles(n,k))
            rows=[tuple(s*n for s in scan(x))for x in X]
            for t in range(48):
                if t<12:
                    y=[k-(n-1)]+[1]*(n-1)
                    z=[u*n-i*(t+1)for i,u in enumerate(scan(y))]
                elif t<36:
                    z=[u+rnd.randrange(-n,n+1)for u in rows[rnd.randrange(len(X))]]
                else:
                    z=[rnd.randrange(-3*D,3*D)for _ in range(n)]
                w=D-(t%4+1)
                cnt=sum(spread([v-u for v,u in zip(s,z)])<=w for s in rows)
                assert cnt<=n*n
                for b in (X[0],X[-1],X[rnd.randrange(len(X))]):
                    assert law(b,z,D,w)==(cnt==n*n),(n,k,b,z,w,cnt)
                counts[cnt==n*n]+=1
    print('Full load enumeration, nonsaturated and saturated data:',counts)

def pp(n):
    p=next(i for i in range(2,n+1) if n%i==0)
    while n%p==0:n//=p
    return p if n==1 else 0

def grid(n,m):
    return all(gcd(m*n,1+a*m)<=m for a in range(n))
def family(n,m):
    D=m*n
    b=[2]+[1]*(n-1)
    obs=[m*s-2*i for i,s in enumerate(scan(b))]   # 2D times readings
    seen=set()
    for a in range(n):
        for j in range(n):
            r=[( (1+a*m)*(i-j))%D for i in range(n)]
            r[j]=D
            v=[t-i for i,t in enumerate(r)]
            assert all(lap(v,i)%D==0 for i in range(n))
            x=tuple(b[i]-lap(v,i)//D for i in range(n))
            assert min(x)>=0 and sum(x)==n+1 and x not in seen
            seen.add(x)
            w=[m*s-t for s,t in zip(scan(x),obs)]
            assert spread(w)<=2*(D-1)
            assert w.index(max(w))==j
    assert len(seen)==n*n
    return len(seen)

def independent(n,K,e,strict=False):
    rows=[scan(x)for x in profiles(n,K)]
    z=[Z.Real('z'+str(i))for i in range(n)]
    f=[Z.Bool('f'+str(i))for i in range(len(rows))]
    Q=Z.Solver()
    for i,u in enumerate(rows):
        c=Z.Real('w'+str(i))
        for j,t in enumerate(u):
            w=t+c-z[j]
            cond=Z.And(-e<w,w<e) if strict else Z.And(-e<=w,w<=e)
            Q.add(Z.Implies(f[i],cond))
    Q.add(Z.PbGe([(a,1) for a in f],n*n))
    return Q.check()
def main():
    assert __debug__
    raw_test()
    rates=[(n,next(m for m in range(1,n+1) if grid(n,m)))for n in range(3,31)]
    print('Admissible grid sizes, first available m:',rates)
    assert all((not pp(n)) or m==pp(n) for n,m in rates)
    print('Direct witnesses at minimal mass:',sum(family(n,m) for n,m in rates))
    for n in (3,4):
        r=Z.Q(n*pp(n)-1,pp(n))
        assert independent(n,n+1,r,True)==Z.unsat
        assert independent(n,n+1,r)==Z.sat
        assert independent(n,n,n,True)==Z.unsat
        print('SMT precision and budget cutoffs verified at',n)
    print('PASS')
if __name__=='__main__':main()
