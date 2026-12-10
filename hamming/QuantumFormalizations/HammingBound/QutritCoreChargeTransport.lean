import QuantumFormalizations.HammingBound.QutritCoreMultiplierScalar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace QuantumFormalizations.HammingBound
open scoped BigOperators

/-- Charge each edge to its adjacent nodes using any already-verified
proportional weight. The operation is an equality, not a relaxation. -/
theorem qutrit_finite_edge_charge {V E : Type*} [Fintype V] [Fintype E]
    (D : V → ℝ) (B X : E → ℝ) (W : E → V → ℝ)
    (hB : ∀ e, B e = ∑ v, W e v * D v) :
    (∑ e, X e * B e) = ∑ v, D v * (∑ e, X e * W e v) := by
  simp only [hB,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro e _
  ring

/-- The coefficientwise multiplier step leaves favorable endpoint slack
on the upper-bound side. -/
theorem qutrit_core_charge_residual {V E : Type*} [Fintype V] [Fintype E]
    (D L : V → ℝ) (B X : E → ℝ) (W : E → V → ℝ) (C δ slack : ℝ)
    (hD : ∀ v, 0≤D v) (hδ : δ≤0) (hC : (∑ v, D v)≤C) (hz : slack≤0)
    (hB : ∀ e, B e = ∑ v, W e v * D v)
    (hlocal : ∀ v, δ+L v+(∑ e, X e*W e v)≤0) :
    δ*C+(∑ v, D v*L v)+(∑ e, X e*B e)+slack≤0 := by
  have hC' := mul_le_mul_of_nonpos_left hC hδ
  rw [qutrit_finite_edge_charge D B X W hB]
  have h : δ*(∑ v,D v)+(∑ v,D v*L v)+(∑ v,D v*(∑ e,X e*W e v)) =
      ∑ v,D v*(δ+L v+(∑ e,X e*W e v)) := by
    simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    simp only [mul_comm δ]
  have hh : (∑ v,D v*(δ+L v+(∑ e,X e*W e v)))≤0 :=
    Finset.sum_nonpos (fun v _ => mul_nonpos_of_nonneg_of_nonpos (hD v) (hlocal v))
  linarith


private noncomputable def endpointMass {V : Type*} (a : Option V) (v : V) : ℝ := by
  classical
  exact if a=some v then 1 else 0

private theorem endpointMass_sum {V : Type*} [Fintype V] (a : Option V) (D : V → ℝ) :
    (∑ v, endpointMass a v*D v) = a.elim 0 D := by
  classical
  cases a with
  | none => simp [endpointMass]
  | some a => simp [endpointMass,ite_mul,eq_comm]

/-- Exact proportional charging for either two-sided parity edges or
the one-sided odd endpoint. A missing endpoint is represented by none. -/
theorem qutrit_proportional_edge_weight {V E : Type*} [Fintype V] [Fintype E]
    (D : V → ℝ) (B : E → ℝ) (left right : E → Option V)
    (hden : ∀ e, 0<(left e).elim 0 D+(right e).elim 0 D) :
    ∃ W : E → V → ℝ, ∀ e, B e = ∑ v, W e v*D v := by
  classical
  let z (e : E) := B e/((left e).elim 0 D+(right e).elim 0 D)
  let W (e : E) (v : V) := z e*(endpointMass (left e) v+endpointMass (right e) v)
  refine ⟨W,?_⟩
  intro e
  calc
    B e = z e*((left e).elim 0 D+(right e).elim 0 D) := by
      exact (div_mul_cancel₀ _ (hden e).ne').symm
    _ = _ := by
      simp_rw [W,mul_assoc,add_mul,←Finset.mul_sum,Finset.sum_add_distrib,endpointMass_sum]

/-- Bound the overlap by the uniform node charge. In the manuscript
A and B₀ are the explicit geometric tail coefficients (S266). -/
theorem qutrit_half_gap_charge_upper {V E : Type*} [Fintype V] [Fintype E]
    (D : V → ℝ) (B : E → ℝ) (W : E → V → ℝ) (C A B₀ Z : ℝ)
    (hD : ∀ v, 0≤D v) (hB₀ : 0≤B₀)
    (hB : ∀ e, B e = ∑ v, W e v*D v)
    (hlocal : ∀ v, (∑ e, W e v)≤Z)
    (hC : C≤A*(∑ v,D v)+B₀*(∑ e,B e)) :
    C≤(A+B₀*Z)*(∑ v,D v) := by
  have hswap := qutrit_finite_edge_charge D B (fun _ => 1) W hB
  simp only [one_mul] at hswap
  have hsum : (∑ e,B e)≤Z*(∑ v,D v) := by
    rw [hswap,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro v _
    exact (mul_le_mul_of_nonneg_left (hlocal v) (hD v)).trans_eq (mul_comm _ _)
  have he := mul_le_mul_of_nonneg_left hsum hB₀
  nlinarith only [hC,he]

#print axioms QuantumFormalizations.HammingBound.qutrit_half_gap_charge_upper
#print axioms QuantumFormalizations.HammingBound.qutrit_proportional_edge_weight
#print axioms QuantumFormalizations.HammingBound.qutrit_core_charge_residual
end QuantumFormalizations.HammingBound
