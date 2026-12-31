"""Partial observation of graph Poisson profiles. Exact arithmetic with SymPy and Z3.

The independent optimization ranges over two free profiles and a common data vector.
No optimal estimator or grounded solution is supplied to the optimizer.
"""
from random import Random
from itertools import combinations
from sympy import Matrix, zeros, ones, Rational as Q
import z3 as Z

def grounded(L, sites, pi):
    hidden = [i for i in range(L.rows) if i not in sites]
    t = zeros(L.rows, 1)
    if hidden:
        col = L.extract(hidden,hidden).inv() * pi.extract(hidden,[0])
        for i,r in zip(hidden,col):
            t[i] = r
    return t, pi-L*t

def LP(L, S, pi, rho, K, eps):
    n = L.rows
    cv = lambda a: Z.RealVal(str(a))
    z = [Z.Real('z'+str(i)) for i in range(n)]
    v = [Z.Real('v'+str(i)) for i in range(n)]
    d = [Z.Real('d'+str(i)) for i in range(n)]
    solver = Z.Optimize()
    for r in [z,v]:
        for i in range(n):
            solver.add(sum(cv(L[i,j])*r[j] for j in range(n)) <= cv(K*rho[i]))
            if i in S:
                solver.add(d[i]-r[i] <= cv(eps), r[i]-d[i] <= cv(eps))
    objective = sum(cv(pi[i])*(v[i]-z[i]) for i in range(n))
    opt = solver.maximize(objective)
    assert solver.check()==Z.sat
    return Q(str(solver.upper(opt)))

def check(L, S, pi, rho, K, eps, independent=True):
    n = L.rows
    t,w = grounded(L,S,pi)
    H = max(t)
    assert min(w)>=0 and sum(w)==1 and min(t)>=0
    assert all((t[i] if i in S else w[i])==0 for i in range(n))
    p = list(t).index(H)
    pt = zeros(n,1)
    pt[p] = 1
    G,y = grounded(L,S,pt)
    x = K*pt
    assert min(y)>=0 and sum(y)==1 and pi.dot(G)==H
    z = (L + ones(n,n)).inv()*(K*rho-x)
    v = z + K*G + 2*eps*ones(n,1)
    d = z + eps*ones(n,1)
    assert L*z==K*rho-x and L*v==K*rho-K*y
    estimator = w.dot(d)+K*(rho.dot(t)-H/2)
    R = eps+K*H/2
    assert all(abs(d[i]-z[i])==abs(d[i]-v[i])==eps for i in S)
    assert estimator-pi.dot(z)==pi.dot(v)-estimator==R
    if independent:
        optimum = LP(L,S,pi,rho,K,eps)
        assert optimum==2*R,(L,S,pi,rho,K,eps,optimum,2*R)
    return H

def prob(n,rnd):
    x = Matrix([rnd.randrange(5) for _ in range(n)])
    if sum(x)==0:x[0]=1
    return x/sum(x)

def test():
    rnd=Random(20261229)
    count=0
    for n in range(1,11):
        for k in range(18):
            L=zeros(n)
            for i,j in combinations(range(n),2):
                if j==i+1 or rnd.randrange(4)==0:
                    c=Q(rnd.randrange(1,9),rnd.randrange(1,7))
                    L[i,i]+=c
                    L[j,j]+=c
                    L[i,j]-=c
                    L[j,i]-=c
            S=set(rnd.sample(range(n),rnd.randint(1,n)))
            pi,rho=prob(n,rnd),prob(n,rnd)
            K=Q(rnd.randrange(10),rnd.randint(1,5))
            e=Q(rnd.randrange(5),rnd.randint(1,9))
            check(L,S,pi,rho,K,e)
            count+=1
    print("Exact two-profile Z3 optima and independent SymPy witnesses",count)

if __name__=='__main__':
    test()
