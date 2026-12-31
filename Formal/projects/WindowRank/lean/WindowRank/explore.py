"""Cross-colour orthogonality. Exhaustive Boolean tests, an algebraic check
of the specialization, and exact integer examples of the interval bound."""
from itertools import product,combinations
from collections import Counter
from math import prod,gcd
import sympy as S
import z3
def words(d):
    return list(product(*(range(p) for p in d)))
def feasible(d,g):
    symbols=words(d)
    n=len(symbols)
    ops=[(c,s,b) for c in range(g) for s in symbols for b in symbols]
    flags=[z3.Bool(f'a{k}') for k in range(len(ops))]
    test=z3.Solver()
    test.set(timeout=90000)
    for i,(c,s,x) in enumerate(ops):
        for j,(t,y,z) in enumerate(ops[:i]):
            if (c==t and s==y) or (c!=t and not any(a==b and u!=v for a,b,u,v in zip(s,y,x,z))):
                test.add(z3.Or(z3.Not(flags[i]),z3.Not(flags[j])))
    # Any row can be sent to row zero by renaming colours, settings and outcomes.
    test.add(z3.PbGe([(x,1) for x in flags],n+1))
    test.add(flags[0])
    ret=test.check()
    print('oversized',d,g,ret,flush=True)
    assert ret==z3.unsat
    return ret
def build(n):
    primes=sorted(S.factorint(n).items(),reverse=True)
    q=primes[0][0]
    ds=[p for p,r in primes for _ in range(r)]
    def phase(i):
        out=[];powers=Counter()
        for p in ds:
            out.append(i//p**powers[p]%p)
            powers[p]+=1
        b=out[1:]+[0];j=0
        B=0
        for p,r in primes:
            part=sum(b[j+k]*p**k for k in range(r))
            scale=n//p**r
            B+=part*scale*pow(scale,-1,p**r)
            j+=r
        return q*(B%n)+out[0]
    return q,[phase(i) for i in range(n)]
def check(n):
    q,Y=build(n)
    assert all((Y[i]-Y[j])%(q*gcd(i-j,n)) for i,j in combinations(range(n),2))
    # Floor increments and integer budget of this construction
    F=[(Y[i]-Y[(i+1)%n])//q for i in range(n)]
    b=[max(0,1-(F[i]-F[i-1])//n) for i in range(n)]
    assert all(n*b[i]+F[i]-F[i-1]>=n for i in range(n))
    windows=[sum(z%q==r for z in Y) for r in range(q)]
    assert min(windows)==max(windows)==n//q
    return sum(b)
def house():
    for d in range(2,15):
        w=S.ones(d,d)
        for i in range(d):w[i,i]=S.I*S.sqrt(d-1)
        assert w.det()!=0
        for i in range(d):
            v=w[:,i]
            assert v.dot(v)==0 and all(t!=0 for t in v)
            f=v*v.T
            assert f*f==S.zeros(d)
        for t in [0,-2,1,6]:
            v=S.ones(d,1);v[0,0]=t*S.sqrt(d-1)
            m=v.dot(v)*S.eye(d)-2*v*v.T
            assert m.T*m==v.dot(v)**2*S.eye(d)
    print('Householder cross-products and specialization, dimensions 2 through 14',flush=True)
if __name__=='__main__':
    print('Costs 2..30',[check(n) for n in range(2,31)],flush=True)
    for n in range(31,181):check(n)
    print('All grids and window cardinalities verified up to 180',flush=True)
    house()
    for d,k in [((),2),((2,),3),((3,),3),((4,),2),((2,2),2),((2,2),3),((2,3),2)]:
        feasible(d,k)
