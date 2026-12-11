module

public import QuantumFormalizations.HammingBound.QutritCoreMultiplierAlgebra
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Tactic.ComputeDegree

@[expose] public section
namespace QuantumFormalizations.HammingBound
open Polynomial

set_option maxHeartbeats 0
set_option maxRecDepth 16000

structure MultPolyEdge where
  den : Polynomial ℝ
  minusNum : Polynomial ℝ
  plusNum : Polynomial ℝ

noncomputable def multiplierPolynomialEdge (x u lam v : Polynomial ℝ) : MultPolyEdge :=
  let sig := 2-u
  let out := lam-2+u
  let nu := lam-2+(u+v-x)*C (1/2)
  ⟨32*v*(v+x)*nu+C (49/2)*(sig-v+x)^2*(u-v+x),
    56*(v+x)*(sig-v+x)^2*out,
    14*(v+x)*(u-v+x)*(sig+x)*nu⟩

noncomputable def multiplierPolynomialNumerator (x u w lam : Polynomial ℝ) : Polynomial ℝ :=
  let sig := 2-u
  let out := lam-2+u
  let n0 := out-x
  let e := ((u-w)*C (1/2)+x)*(lam-2+(u+w)*C (1/2))
  let delta := lam*(lam+7-x)-2*(lam-sig)*(9*sig+lam+7-x)
  let a0 := C (8/9)*(lam-sig)*(6*sig-7)
  let am1 := C (1/9)*sig*(8*lam-15*sig+7+7*x)
  let ap1 := C (64/9)*(lam-sig)*(lam-sig-x)
  let am2 := C (-2/9)*(sig-w)^2*out*(out+x)
  let m := multiplierPolynomialEdge x u lam (w-x)
  let p := multiplierPolynomialEdge x u lam (w+x)
  let common := e*sig*n0*m.den*p.den
  let q0 := (delta+a0)*common+am2*sig*n0*m.den*p.den
  let q1 := am1*(m.minusNum*e*n0*p.den+p.minusNum*e*n0*m.den)
  let q2 := ap1*(m.plusNum*e*sig*p.den+p.plusNum*e*sig*m.den)
  0-(q0+q1+q2)

theorem multiplierPolynomialNumerator_eval (x u w lam : Polynomial ℝ) (c : ℝ) :
    eval c (multiplierPolynomialNumerator x u w lam) =
      coreMultiplierNumerator (eval c x) (eval c u) (eval c w) (eval c lam) := by
  unfold multiplierPolynomialNumerator multiplierPolynomialEdge coreMultiplierNumerator coreMultBase coreMultEdge
  dsimp only
  simp only [eval_add,eval_sub,eval_mul,eval_pow,eval_C,eval_ofNat,eval_zero,div_eq_mul_inv,one_mul]

theorem multiplierPolynomialDegree_w (x u w0 w1 lam : ℝ) :
    (multiplierPolynomialNumerator (C x) (C u) (C w0+C w1*X) (C lam)).natDegree ≤ 8 := by
  unfold multiplierPolynomialNumerator multiplierPolynomialEdge
  dsimp only
  compute_degree!

theorem multiplierPolynomialDegree_lam (x u w lam0 lam1 : ℝ) :
    (multiplierPolynomialNumerator (C x) (C u) (C w) (C lam0+C lam1*X)).natDegree ≤ 6 := by
  unfold multiplierPolynomialNumerator multiplierPolynomialEdge
  dsimp only
  compute_degree!

#print axioms multiplierPolynomialNumerator_eval
#print axioms multiplierPolynomialDegree_w
#print axioms multiplierPolynomialDegree_lam
end QuantumFormalizations.HammingBound
