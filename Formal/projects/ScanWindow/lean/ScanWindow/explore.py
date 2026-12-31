"""Integer checks for cyclic projection windows and mixed-order saturation."""
from math import gcd
from itertools import combinations

def factors(n):
    out=[]
    p=2
    while n>1:
        if n%p:p+=1;continue
        out.append(p)
        n//=p
    return out[::-1]

def grid(n):
    """Ordinary mixed-radix expansion with decreasing primes."""
    f=factors(n)
    q=f[0]
    y=[]
    for i in range(n):
        s=i
        digits=[]
        for p in f:
            digits.append(s%p)
            s//=p
        t=0
        for p,u in reversed(list(zip(f,digits[1:]))):
            t=t*p+u
        y.append(q*t+digits[0])
    return q,y

def profile(n,q,v):
    F=[(v[i]-v[(i+1)%n])//q for i in range(n)]
    b=[1+int(F[i]<-1)+int(F[i-1]>-1)for i in range(n)]
    assert sum(b)<=n+n//q
    assert all(n*b[i]+F[i]-F[i-1]>=n for i in range(n))
    b[0]+=n+n//q-sum(b)
    return b

def scan(x):
    n=len(x)
    return [sum(x[i]*((i-j)%n)*((j-i)%n)for i in range(n))for j in range(n)]

def kernels(n,q,v,b):
    """Construct all n^2 loads. The unit of the raw residual is 1/(2nq)."""
    z=[q*u-2*t for u,t in zip(scan(b),v)]
    P=n*q
    signatures=set()
    for a in range(n):
        for j in range(n):
            r=[-((v[j]-v[i]+q*a*(j-i))%P) for i in range(n)]
            t=[x-y for x,y in zip(r,v)]
            L=[2*t[i]-t[i-1]-t[(i+1)%n]for i in range(n)]
            assert all(h%P==0 for h in L)
            x=tuple(u-h//P for u,h in zip(b,L))
            assert min(x)>=0 and sum(x)==sum(b)
            assert x not in signatures
            signatures.add(x)
            w=[q*u-j for u,j in zip(scan(x),z)]
            assert max(w)-min(w)<=2*(P-1)
            assert w.index(max(w))==j
    assert len(signatures)==n*n
    return len(signatures)

def max_compatible(n):
    """Each admissible pair of rows must fail congruence at its common divisor.
    Translate one row to (0,0). Branch over all remaining cliques by bitsets.
    """
    edges=lambda i,x,j,y:i!=j and (x-y)%gcd(n,i-j)!=0
    V=[(i,x)for i in range(n)for x in range(n)if edges(i,x,0,0)]
    adj=[sum(1<<j for j,u in enumerate(V)if edges(*u,*v))for v in V]
    best=1
    def branch(P,k):
        nonlocal best
        best=max(best,k)
        while P and k+P.bit_count()>best:
            bit=P&-P
            P^=bit
            branch(P&adj[bit.bit_length()-1],k+1)
    branch((1<<len(V))-1,1)
    return best

def main():
    assert __debug__
    count=0
    checks=0
    for n in range(2,121):
        q,y=grid(n)
        b=profile(n,q,y)
        for i,j in combinations(range(n),2):
            assert (y[i]-y[j])%(q*gcd(n,i-j))!=0
            checks+=1
        assert all(0<=t<n*q for t in y)
        if n<17:
            cap=max_compatible(n)
            assert n//q==cap
            print('Order',n,'exact window capacity',cap,flush=True)
        if 3<=n<=30:
            count+=kernels(n,q,y,b)
    print('Checked',checks,'pair constraints through order 120.')
    print('Direct simultaneous kernel witnesses:',count)
    print('PASS')

if __name__=='__main__':main()
