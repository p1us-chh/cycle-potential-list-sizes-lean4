"""Finite mixed-order precision optimization. Integer residues only."""
from fractions import Fraction as Q
from math import gcd,comb
from collections import Counter
def largest(n):
    return max(d for d in range(2,n+1) if n%d==0 and all(d%p for p in range(2,d)))
def fractions(n):
    q=largest(n)
    return sorted(set(Q(p,d) for d in range(1,n+1) for p in range(1,d//q+1)),reverse=True)
def mass(n,d,y):
    F=[(y[i]-y[(i+1)%n])//d for i in range(n)]
    R=[x%n for x in F]
    cost=[1+(R[i]<R[i-1])+F[i-1]//n-F[i]//n for i in range(n)]
    assert min(cost)>=0 and sum(cost)==n+sum(R[i]<R[i-1] for i in range(n))
    assert all(n*cost[i]+F[i]-F[i-1]>=n>n*(cost[i]-1)+F[i]-F[i-1] for i in range(n))
    return sum(cost)
def tested(n,d,p,y):
    return all((u-v)%(d*gcd(n,i-j))>=p for i,u in enumerate(y) for j,v in enumerate(y) if i!=j)
def gaps(n,d,y):
    return min((u-v+d*a*(i-j))%(n*d) for i,u in enumerate(y) for j,v in enumerate(y) if i!=j for a in range(n))
def count(n,d,p,bound=10**6):
    # Translation and shear fix Y[0]=0 and 0<Y[1]<d.
    y=[0]
    out=Counter()
    nodes=0
    def run():
        nonlocal nodes
        nodes+=1
        if nodes>bound:raise OverflowError
        i=len(y)
        if i==n:
            out[mass(n,d,y)]+=1
            return
        for v in range(d if i==1 else n*d):
            if all(p<=(v-u)%(d*gcd(n,i-j))<=d*gcd(n,i-j)-p for j,u in enumerate(y)):
                y.append(v);run();y.pop()
    run()
    return out
def samples():
    return ([len(fractions(n)) for n in range(2,32)],
            [n*largest(n) for n in range(2,31)],
            [comb(2*n-1,n-1)-1 for n in range(2,16)])
def check():
    for n in range(2,7):
        print(n,largest(n),fractions(n),count(n,largest(n),1))
    # Mixed orders beyond the immediately available guarantees.
    examples=[
      (12,3,[0,11,9,7,4,11,5,9,0,4,7,10]),
      (24,3,[0,23,21,20,18,16,15,8,0,17,9,20,7,17,3,14,0,10,21,2,6,11,15,19]),
      (36,3,[0,35,34,34,33,32,32,31,30,30,23,10,31,12,29,11,28,9,27,8,25,7,24,5,23,4,21,3,20,1,19,0,8,17,25,33])]
    for n,q,h in examples:
        y=[a*q+i%q for i,a in enumerate(h)]
        assert q==largest(n) and len(y)==n
        assert tested(n,q,1,y) and gaps(n,q,y)==1 and mass(n,q,y)==n+1
        print(n,q,'sharp radius',Q(n*q-1,2*n*q),'mass',n+1)
    print(samples())
if __name__=='__main__':check()
