"""Exact integer experiments for the subcritical cycle list and projection bounds."""
from itertools import combinations_with_replacement, product
from math import gcd, lcm
from random import Random

def phi(d):
    return sum(gcd(i,d)==1 for i in range(d))

def profiles(n,k):
    for s in combinations_with_replacement(range(n),k):
        yield tuple(s.count(i) for i in range(n))

def scan(x):
    """Direct scan scaled by 2n."""
    n=len(x)
    return tuple(sum(x[j]*((i-j)%n)*((j-i)%n)for j in range(n))for i in range(n))

def width(w):return max(w)-min(w)

def projection_test(v):
    """Check the full second moment and count missing intervals directly."""
    n=len(v)
    rows=[]
    for a in range(n):
        u=[0]*n
        for i,x in enumerate(v):u[(x+a*i)%n]+=1
        rows.append(u)
    for b in range(1,n+1):
        empty=err=0
        for u in rows:
            # c(t) counts i,s,r with 0 <= s,r < b and v_i+ai=t+s-r.
            left=[sum(u[(t+j)%n]for j in range(b))for t in range(n)]
            for t in range(n):
                c=sum(left[(t-j)%n]for j in range(b))
                if not c:empty+=1
                err+=(c-b*b)**2
        assert empty*b**4<=err
        assert 2*err<=n**3*b*b,(v,b,empty,err)
    return n

def projections():
    N=0
    for n in range(1,7):
        for tail in product(range(n),repeat=n-1):
            N+=projection_test((0,)+tail)
    rnd=Random(4467299)
    for n in [7,8,9,11,12,16,23,24,30,36,42]:
        for trial in range(4):
            v=tuple(rnd.randrange(n)for i in range(n))
            N+=projection_test(v)
    print('Checked exact projection energies for',N,'(graph, radius) pairs.')

def mass_tests():
    rng=Random(5521)
    cases=0
    for n in range(3,8):
        b=scan((1,)*n)
        qlist=[n//gcd(a,n)for a in range(n)]
        for k in [n,n+1]:
            X=[scan(x)for x in profiles(n,k)]
            for D in range(1,n+3):
                assert sum(q for q in qlist if q<=D)==sum(q*phi(q)for q in range(1,D+1)if n%q==0)
                z=b if k==n else scan(tuple([2]+[1]*(n-1)))
                c=sum(width([u-t for u,t in zip(y,z)])*D<=2*n*(D-1)for y in X)
                assert c==sum(q for q in qlist if q<=D)
                cases+=1
            for _ in range(18):
                z=[u+rng.randrange(-n,n+1)for u in rng.choice(X)]
                d=rng.randrange(2,4*n)
                t=rng.randrange(1,d+1)
                c=sum(width([u-j for u,j in zip(y,z)])*d<=2*n*(d-t)for y in X)
                assert 2*c*t**3<=27*d**3
                cases+=1
    print('Checked by enumerating all fixed-mass loads:',cases,'lists.')

def examples():
    total=0
    for D in range(1,7):
        n=lcm(3,*range(1,D+1))
        z=scan((1,)*n)
        seen=set()
        for a in range(n):
            q=n//gcd(a,n)
            if q>D:continue
            for p in range(q):
                v=[-((p-i)*a%n) for i in range(n)]
                L=[2*v[i]-v[i-1]-v[(i+1)%n] for i in range(n)]
                assert all(h%n==0 for h in L)
                x=tuple(1-h//n for h in L)
                assert sum(x)==n and min(x)>=0 and x not in seen
                y=scan(x)
                assert width([u-t for u,t in zip(y,z)])*D<=2*n*(D-1)
                seen.add(x)
        assert len(seen)==sum(i*phi(i)for i in range(1,D+1))
        print('Simultaneous witnesses for D =',D,'on order',n,':',len(seen))
        total+=len(seen)
    s=0
    for d in range(1,1001):
        s+=d*phi(d)
        assert d**3<=36*s
    print('Direct scan witnesses:',total,'and 1000 exact totient prefix checks.')

if __name__=='__main__':
    assert __debug__
    mass_tests()
    examples()
    projections()
    print('PASS')
