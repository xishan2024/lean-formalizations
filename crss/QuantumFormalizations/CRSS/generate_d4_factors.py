"""Emit exact cubic factorizations and positivity proofs for the parity grids."""
from generate_d4 import *
def exp(e): return str(s.expand(e)).replace('**','^').replace('k','t')
def fact(r,sgn):
    n,D,B,U,G,V,H=certs(r); Q=3*n
    ps=[1,x,(x*x-2*x-Q)/2,(x**3-6*x*x+(14-3*Q)*x+4*Q)/6]
    return s.factor_list(sum(6*(v-sgn*h)*p for v,h,p in zip(V,H,ps)))
out='''import QuantumFormalizations.CRSS.DistanceFourLargeData
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace QuantumFormalizations.CRSS
set_option maxHeartbeats 0
set_option maxRecDepth 1024

private def cubic4 (d : D4Data) (n : Nat) (x s : Int) : Int :=
  (d4CertW d 0-s*d4CertH d 0)*6 +
  (d4CertW d 1-s*d4CertH d 1)*(6*x) +
  (d4CertW d 2-s*d4CertH d 2)*(3*(x^2-2*x-3*(n:Int))) +
  (d4CertW d 3-s*d4CertH d 3)*(x^3-6*x^2+(14-9*(n:Int))*x+12*(n:Int))

private theorem pair_roots_nonnegative {x a b : Int}
    (hab : a ≤ b) (hx : x ≤ a ∨ b ≤ x) : 0 ≤ (x-a)*(x-b) := by
  rcases hx with h|h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr (h.trans hab))
  · exact mul_nonneg (sub_nonneg.mpr (hab.trans h)) (sub_nonneg.mpr h)

/-- Sign proof on both parity grids for the all-length cubic certificates.
The displayed identities are checked by polynomial normalization. -/
theorem d4_large_cubic_nonnegative (r k i : Nat) (hr : r<8) (hi : i ≤ 512+r+8*k) :
    d4CertSixF (512+r+8*k) (d4LargeData r k) i ≥ 0 := by
  let n : Nat := 512+r+8*k
  let t : Int := k
  let x : Int := 3*(n:Int)-4*(i:Int)
  have ht : 0 ≤ t := by positivity
  have htn : (n:Int) = 512+(r:Int)+8*t := by push_cast; rfl
  have hxdef : x = 3*(512+(r:Int)+8*t)-4*(i:Int) := by simp [x,htn]
  change d4CertSixF n (d4LargeData r k) i ≥ 0
  have hconv : d4CertSixF n (d4LargeData r k) i =
      cubic4 (d4LargeData r k) n x (paritySign i) := by
    norm_num [d4CertSixF,intSum,List.range_succ,sixKraw,cubic4,x] <;> ring
  rw [hconv]
  interval_cases r
'''
for r in range(8):
    out+='  · by_cases hp : i%2 = 0\n'
    for sign in [1,-1]:
        c,fs=fact(r,sign)
        edge = next(p for p,d in fs if s.diff(p,x)==1 and s.diff(p,k)==8)
        fs=[(p,d) for p,d in fs if p!=edge]
        scalars=[(p,d) for p,d in fs if not p.has(x)]
        remaining=[(p,d) for p,d in fs if p.has(x)]
        cterm=s.sympify(c)
        for p,d in scalars: cterm*=p**d
        edgeE=exp(edge)
        out+=f'    · have he : 0 ≤ {edgeE} := by dsimp [n,t,x] at *; omega\n'
        if len(remaining)==1:
            p,d=remaining[0]; assert d==2
            core=f'({exp(p)})^2'
            out+=f'      have hh : 0 ≤ {core} := sq_nonneg _\n'
        elif all(s.diff(p,x)==1 and not p.has(k) for p,d in remaining):
            a,b=sorted(int(-p.subs(x,0)) for p,d in remaining)
            core=f'(x-({a}:Int))*(x-({b}:Int))'
            out+=f'''      have hh : 0 ≤ {core} :=
        pair_roots_nonnegative (by decide) (by dsimp [n,t,x] at *; omega)
'''
        else:
            p,_=next((p,d) for p,d in remaining if not p.has(k))
            q,_=next((p,d) for p,d in remaining if p.has(k))
            a=int(-p.subs(x,0))
            L=s.diff(q,x); C=q.subs(x,0)
            le,ce=exp(L),exp(C)
            core=f'(x-({a}:Int))*(({le})*x+({ce}))'
            lo=exp(q.subs(x,a-8)); hi=exp(q.subs(x,a+8))
            out+=f'''      have hL : 0 ≤ {le} := by positivity
      have hminus : 0 ≤ -({lo}) := by ring_nf; positivity
      have hplus : 0 ≤ {hi} := by positivity
      have hsplit : x ≤ ({a-8}:Int) ∨ x = ({a}:Int) ∨ ({a+8}:Int) ≤ x := by
        dsimp [n,t,x] at *
        omega
      have hh : 0 ≤ {core} := by
        rcases hsplit with hl|hz|hr
        · apply mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (by omega))
          have h := mul_le_mul_of_nonneg_left hl hL
          linarith only [h,hminus]
        · rw [hz, sub_self, zero_mul]
        · apply mul_nonneg (sub_nonneg.mpr (by omega))
          have h := mul_le_mul_of_nonneg_left hr hL
          linarith only [h,hplus]
'''
        ce=exp(cterm)
        out+=f'''      have hc : (0:Int) ≤ {ce} := by positivity
      have hfact : cubic4 (d4LargeData {r} k) n x (paritySign i) =
          ({ce})*({edgeE})*({core}) := by
        simp [cubic4,d4LargeData,d4CertW,d4CertH,paritySign,hp,htn,t]
        ring
      rw [hfact]
      exact mul_nonneg (mul_nonneg hc he) hh
'''
out='import Mathlib.Tactic.Linarith\n'+out
out+='\nend QuantumFormalizations.CRSS\n'
Path(__file__).with_name('DistanceFourCubic.lean').write_text(out)
