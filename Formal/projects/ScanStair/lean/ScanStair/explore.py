"""Exact tests for smoothing a mixed-radix placement."""
from math import gcd,prod
from fractions import Fraction
def primes(n):
    f=[]
    i=2
    while n>1:
        if not n%i:f.append(i);n//=i
        else:i+=1
    return f[::-1]
def word(n):
    ps=primes(n)
    q=max(ps)
    h=[i//q for i in range(n)]
    s=[0]*n
    T=0
    count=0
    for j in range(1,len(ps)):
        p,P=ps[j],ps[j-1]
        if p==P:continue
        W=prod(ps[:j]); L=W*p; c=(W//P)*(P-p)
        M=W if (L%2==0 and T%2) else L
        T+=2-M
        assert L%2 or T%2==0
        count+=1
        G=0
        for i in range(n):
            G+=M*(i//M)
            h[i]+=c*(i//L)-G
            s[i]+=(M*((i+1)//M)-c*((i+1)%L==0))
    y=[(h[i]*q+i%q)%(n*q) for i in range(n)]
    R=[((y[i]-y[(i+1)%n])//q+1)%n for i in range(n)]
    assert all(R[i]==s[i]%n for i in range(n-1))
    assert all(s[i]<=s[i+1] for i in range(n-1))
    assert R[-1]==(s[-1]+n//ps[-1])%n
    assert count+1==len(set(ps))
    return y,R
def run(n):
    y,r=word(n)
    q=primes(n)[0]
    d=sum(r[i]<r[i-1] for i in range(n))
    F=[(y[i]-y[(i+1)%n])//q for i in range(n)]
    R=[f%n for f in F]
    cost=[1+(R[i]<R[i-1])+F[i-1]//n-F[i]//n for i in range(n)]
    assert min(cost)>=0 and sum(cost)==n+d
    assert all(n*cost[i]+F[i]-F[i-1]>=n for i in range(n))
    assert 1<=d<=len(set(primes(n)))
    assert all((y[i]-y[j])%(q*gcd(i-j,n)) for i in range(n) for j in range(i))
    if n<50:assert min((y[i]-y[j]+q*(i-j)*a)%(n*q) for i in range(n) for j in range(n) if i!=j for a in range(n))==1
    return d
def samples():
    return ([n+len(set(primes(n))) for n in range(2,37)],
            [n+run(n) for n in range(2,37)],
            [min(n for n in range(2,1000) if len(set(primes(n)))==t) for t in range(1,5)],
            [n for n in range(3,89) if run(n)>1])
if __name__=='__main__':
    for n in [*range(3,301),420,630,660,840,900,1050,1260,1890,2310,3003]:
        d=run(n)
        if n in [6,12,24,30,36,60,84,105,210,231,270] or n>300:
            q=primes(n)[0]
            print(n,primes(n),"cost",n+d,"cap",n+len(set(primes(n))),"radius",Fraction(n*q-1,2*n*q))
    print(samples())

