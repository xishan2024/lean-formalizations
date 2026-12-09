"""Generate polynomial d=4 certificates on n=512+r+8k.  Lean checks
the resulting certificate properties algebraically."""
import sympy as s
from math import lcm
from functools import reduce, lru_cache
from pathlib import Path
k,x=s.symbols('k x')
R={0:([8,0,'e'],[1,2],[-4,'f']),1:([3,-1,'f','e'],[2],[]),2:([6,2,-2,'f','e'],[0,1],[]),3:([9,5,1,-3,'f','e'],[0,1,2],[]),4:([4,0,'f','e'],[3],[]),5:([7,3,-1,'f','e'],[0,2],[]),7:([5,1,-3,'f','e'],[0,2],[])}
def cleared(values):
    Ds=[s.Poly(s.fraction(s.cancel(v))[1],k,domain=s.QQ) for v in values]
    D=reduce(s.lcm,Ds,s.Poly(1,k,domain=s.QQ)).as_expr()
    vals=[s.Poly(s.cancel(D*v),k,domain=s.QQ) for v in [1]+values]
    factor=lcm(*(c.q for t in vals for c in t.all_coeffs()))
    vals=[s.expand(p.as_expr()*factor) for p in vals]
    if vals[0].subs(k,0)<0: vals=[-v for v in vals]
    return vals
def par(r,I): return (-1)**int((3*(512+r)-s.sympify(I).subs(k,0))/4)
@lru_cache(None)
def certs(r):
    n=512+r+8*k
    Q=3*n
    if r==6:
        I=[2,-n]
        return (n,s.sympify(n+2),I,[12*n*(n-1),27*n-18],s.Integer(1),
            [n*(3*n+2),(n-1)*8+(3*n+2),(n-2)*2+16,s.Integer(6)],
            [s.Integer(0)]*4)
    X,J,Y=R[r]
    def conv(x):return {'e':-n,'f':4-n}.get(x,s.sympify(x))
    X=list(map(conv,X)); Y=list(map(conv,Y))
    def p(j,x):
        return [1,x,(x*x-2*x-Q)/2,(x**3-6*x*x+(14-3*Q)*x+4*Q)/6][j]
    rows=[(j,False) for j in [1,2,3]]+([(j,True) for j in J] if r else [])
    M=s.Matrix([[p(j,x)*(par(r,x) if t else 1) for x in X] for j,t in rows])
    a=M.inv()*s.Matrix([-p(j,Q) for j,t in rows])
    M2=s.Matrix([[p(j,x) for j in [1,2,3]]+[-par(r,x)*p(j,x) for j in J] for x in X+Y])
    v=M2.inv()*s.Matrix([-1]*len(X+Y))
    D,*U=cleared(list(a))
    G,*V=cleared(list(v))
    H=[V[3+J.index(j)] if j in J else s.Integer(0) for j in range(4)]
    return n,D,X,U,G,[G]+V[:3],H
def expr(v, t='t'):
    p=s.Poly(s.expand(v),k)
    return '+'.join(str(c)+(f'*{t}^{j}' if j>1 else f'*{t}' if j==1 else '') for (j,),c in sorted(p.terms()) if c) or '0'
def lean_data(r):
    n,D,X,U,G,V,H=certs(r)
    ix=[s.expand((3*n-x)/4) for x in X]
    data=[f'D := {expr(D)}',f'a := [(0,{expr(D)})' + ''.join(
        f',({expr(i,"k")},{expr(u)})' for i,u in zip(ix,U))+']',
        f'G := {expr(G)}', f'w := [{",".join(map(expr,V))}]', f'h := [{",".join(map(expr,H))}]']
    return "  | "+str(r)+" => {\n    "+",\n    ".join(data)+"}\n"
def main():
    out='''import QuantumFormalizations.CRSS.DistanceFourData

namespace QuantumFormalizations.CRSS

/-- Explicit cleared polynomial certificates for n = 512 + r + 8k. -/
def d4LargeData (r k : Nat) : D4Data :=
  let t : Int := k
  match r with
'''
    out+="".join(lean_data(r) for r in range(8))
    out+='  | _ => {D:=1,a:=[],G:=1,w:=[],h:=[]}\n\nend QuantumFormalizations.CRSS\n'
    Path(__file__).with_name('DistanceFourLargeData.lean').write_text(out)
    for r in range(8):
        n,D,XX,U,G,V,H=certs(r)
        Q=3*n
        ps=[1,x,(x*x-2*x-Q)/2,(x**3-6*x*x+(14-3*Q)*x+4*Q)/6]
        print(r, [s.factor(t) for t in V])
        for sign in [1,-1]:
            ff=s.factor(sum((v-sign*h)*p for v,h,p in zip(V,H,ps)))
            print(" ",sign,ff)
if __name__=='__main__':main()
