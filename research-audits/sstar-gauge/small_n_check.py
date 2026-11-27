# Boundary check at small N (exact rationals, no deps). Multilinear polys in N vars (dim 2^N).
# Instance F = Tseitin parity-constraint polynomials of a small charged graph (variables = edges).
# Build the S* gauge = projection onto span({1} ∪ F) along a coordinate complement; verify
# idempotence, P(1)=1, P(f)=f for f in F; report rank and action beta*r + gamma/(1+r).
import itertools
from fractions import Fraction as Fr
def monos(N): return [frozenset(s) for k in range(N+1) for s in itertools.combinations(range(N),k)]
def mul(p,q):
    r={}
    for a,ca in p.items():
        for b,cb in q.items():
            m=a|b; r[m]=r.get(m,0)+ca*cb
    return r
def parity_poly(vs, charge):
    prod={frozenset():Fr(1)}
    for v in vs: prod=mul(prod,{frozenset():Fr(1), frozenset([v]):Fr(-2)})
    one={frozenset():Fr(1)}
    s = -1 if charge==1 else 1    # indicator XOR=charge = (1 + s*prod)/2
    r={m:s*c/2 for m,c in prod.items()}; r[frozenset()]=r.get(frozenset(),0)+Fr(1,2); return r
def rref_basis(vecs):
    rows=[]; piv=[]
    for v in vecs:
        v=v[:]
        for (p,row) in zip(piv,rows):
            if v[p]!=0:
                c=v[p]/row[p]; v=[a-c*b for a,b in zip(v,row)]
        nz=[i for i,a in enumerate(v) if a!=0]
        if nz: rows.append(v); piv.append(nz[0])
    return rows,piv
def solve(Bt, piv, x):  # find coefficients c with sum c_j B_j restricted to piv rows = x[piv]
    r=len(Bt); A=[[Bt[j][piv[i]] for j in range(r)]+[x[piv[i]]] for i in range(r)]
    for i in range(r):
        p=next(k for k in range(i,r) if A[k][i]!=0); A[i],A[p]=A[p],A[i]
        A[i]=[a/A[i][i] for a in A[i]]
        for k in range(r):
            if k!=i and A[k][i]!=0: A[k]=[a-A[k][i]*b for a,b in zip(A[k],A[i])]
    return [A[i][r] for i in range(r)]
def proj(Bt,piv,x):
    c=solve(Bt,piv,x); return [sum(c[j]*Bt[j][i] for j in range(len(Bt))) for i in range(len(x))]
for name,edges,charges in [("triangle",[(0,1),(1,2),(0,2)],[1,0,0]),
                           ("C4",[(0,1),(1,2),(2,3),(3,0)],[1,0,0,0]),
                           ("K4",[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)],[1,0,0,0]),
                           ("K3,3",[(a,b) for a in range(3) for b in range(3,6)],[1,0,0,0,0,0])]:
    N=len(edges); M=monos(N); idx={m:i for i,m in enumerate(M)}
    tov=lambda p:[p.get(m,Fr(0)) for m in M]
    F=[parity_poly([i for i,e in enumerate(edges) if v in e], charges[v]) for v in range(len(charges))]
    one=tov({frozenset():Fr(1)}); cols=[one]+[tov(f) for f in F]
    Bt,piv=rref_basis(cols); r=len(Bt)
    ok = all(proj(Bt,piv,c)==c for c in cols)
    import random; random.seed(0)
    for _ in range(5):
        x=[Fr(random.randint(-3,3)) for _ in M]; px=proj(Bt,piv,x); ok &= proj(Bt,piv,px)==px
    for beta,gamma in [(1,1),(1,4),(Fr(1,10),1)]:
        print(f"{name}: N={N} vars dim={len(M)} |F|={len(F)} rank={r}<= {len(F)+1} checks={ok} "
              f"beta={beta} gamma={gamma}: action={beta*r+Fr(gamma)/(1+r)} const={beta+Fr(gamma,2)} zero={gamma}")
