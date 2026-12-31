"""Exact small cycle tests. The primary oracle evaluates all scan coordinates
by the direct quadratic kernel. Every asserted inequality is integral or rational.
"""
from itertools import combinations_with_replacement, combinations
from math import gcd
import z3 as z

def profiles(n,K):
    for loc in combinations_with_replacement(range(n),K):
        yield tuple(loc.count(i) for i in range(n))

def scan(x):
    """2 n times the uncorrected scan, from its definition."""
    n=len(x)
    return tuple(sum(x[i] * ((i-j)%n) * ((j-i)%n) for i in range(n)) for j in range(n))

def lap(v,i):
    return 2*v[i]-v[i-1]-v[(i+1)%len(v)]
def width(v):return max(v)-min(v)
def labels(n):
    for a in range(n):
        for s in range(1,1<<n):
            top=[i for i in range(n) if s>>i&1]
            if all((i-top[0])*a%n==0 for i in top):
                yield a,top
def cap(n):
    return sum(n//gcd(n,a)*((1<<gcd(n,a))-1) for a in range(n))

def witnesses(n,critical):
    """Check explicit loads and one common observation for each law."""
    b=[2]*n if critical else [2]+[1]*(n-1)
    w=[0]*n if critical else list(range(n))
    data=[h*n-2*t for h,t in zip(scan(b),w)] # 2 n^2 times z
    options=labels(n) if critical else ((a,[i])for a in range(n)for i in range(n))
    seen=set()
    for a,top in options:
        p=top[0]
        Q=[(w[i]-w[p]+n*(i-p)*a)%(n*n) for i in range(n)]
        if critical:
            for i in top: Q[i]=n*n
        else:
            Q[p]=n*n
        U=[u-v for u,v in zip(Q,w)]
        q=[lap(U,i) for i in range(n)]
        assert all(v%(n*n)==0 for v in q)
        x=tuple(c-v//(n*n) for c,v in zip(b,q))
        assert min(x)>=0 and sum(x)==sum(b) and x not in seen
        seen.add(x)
        residual=[s*n-t for s,t in zip(scan(x),data)]
        assert width(residual)<=2*(n*n if critical else n*n-1)
        assert [i for i,t in enumerate(residual) if t==max(residual)]==top
        assert sum(i*(x[i]-b[i])for i in range(n))%n==a
    assert len(seen)==(cap(n) if critical else n*n)
    if n<=6:
        exhaustive={x for x in profiles(n,sum(b)) if width([s*n-t for s,t in zip(scan(x),data)])<=2*(n*n if critical else n*n-1)}
        assert seen==exhaustive
    return len(seen)

def brute(n,k,r,m,expected):
    """Independent SMT over all nonnegative integer loads of mass k.
    Data and all candidate offsets are real variables, with no discretization.
    """
    rows=[scan(x)for x in profiles(n,k)]
    zt=[z.Real(f'y{j}') for j in range(n)]
    solver=z.Solver()
    flags=[]
    for j,u in enumerate(rows):
        f=z.Bool(f'f{j}')
        flags.append((f,1))
        c=z.Real(f'c{j}')
        for i,a in enumerate(u):
            v=a+c-zt[i]
            ok=z.And(-n<v,v<n) if r is None else z.And(-r<=v,v<=r)
            solver.add(z.Implies(f,ok))
    solver.add(z.PbGe(flags,m))
    ans=solver.check()
    assert ans==(z.sat if expected else z.unsat),(n,k,m,r,ans)


def second(n):
  b=(1,)+(2,)*(n-1)
  y=scan(b)
  ok=0
  for a,top in labels(n):
    u=[(n if i in top else a*(i-top[0])%n) for i in range(n)]
    x=[b[i]-lap(u,i)//n for i in range(n)]
    assert (min(x)<0)==(a==0 and 0 in top and 1 not in top and n-1 not in top)
    ok+=int(min(x)>=0)
  assert ok==cap(n)-2**(n-3)
  if n<=6:
    ct=sum(width([s-h for s,h in zip(scan(x),y)])<=2*n for x in profiles(n,sum(b)))
    assert ok==ct
  return ok

def main():
    assert __debug__
    tests=[1,5,13,29,51,107,169,341,607,1185,2157,4451,8347]
    assert [cap(n) for n in range(1,14)]==tests
    assert [sum(1 for _ in labels(n)) for n in range(1,14)]==tests
    print('Counts from incidence and divisor sums:',tests)
    c0=sum(witnesses(n,False) for n in range(3,22))
    c1=sum(witnesses(n,True) for n in range(3,13))
    print('Direct scan witnesses below and at the boundary:',c0,c1)
    print('Exact second levels',[second(n) for n in range(3,14)])
    count=0
    for n in (3,4):
        for k,r,m,yes in ((n,None,n*n,False),(n+1,None,n*n,True),
                          (2*n-1,n,cap(n),False),(2*n,n,cap(n),True),
                          (2*n,n,cap(n)+1,False)):
            brute(n,k,r,m,yes)
            count+=1
            print(n,k,r,m,'SAT' if yes else 'UNSAT',flush=True)
    print('Direct common-offset SMT tests',count)
    print('PASS')
if __name__=='__main__':main()
