module

public import QuantumFormalizations.Werner.CovariantResponse
public import QuantumFormalizations.Werner.WernerParentPOVM

@[expose] public section

noncomputable section


namespace WernerThreshold
open MeasureTheory Set
open scoped BigOperators ENNReal ComplexConjugate Matrix

private theorem sphereParentEffect_trace (n : ℕ) (S : Set (WernerSphere (n+1))) :
    (sphereParentEffect n S).trace = ((n+1:ℕ):ℂ)*((wernerSpherePrior n).real S : ℂ) := by
  let μ := wernerSpherePrior n
  change (∑ i, ((n+1:ℕ):ℂ) * (∫ x in S, sphereEntry i i x ∂μ)) = _
  rw [← Finset.mul_sum]
  have hint (i : Fin (n+1)) : Integrable (sphereEntry i i) (μ.restrict S) :=
    (sphereEntry_integrable i i).restrict
  rw [← integral_finset_sum _ (fun i _ => hint i)]
  change (((n+1:ℕ):ℂ) * (∫ x in S, (sphereState x).trace ∂μ)) = _
  simp only [sphereState_trace, integral_const, Complex.real_smul, mul_one]
  simp only [Measure.real, Measure.restrict_apply_univ]
  rfl

/-- The covariant Markov kernel implements the actual critical Werner
assemblage for the continuous POVM (d,P,dω(P)), on every measurable event. -/
theorem covariantResponse_actualWerner (n : ℕ) (hn : 0<n)
    (S : Set (WernerSphere (n+1))) (hS : MeasurableSet S) (i j : Fin (n+1)) :
    (∫ r, (covariantResponseKernel n r S).toReal • sphereEntry i j r ∂wernerSpherePrior n) =
      conditional (sphereParentEffect n S) (state (n+1) (critical (n+1))) i j := by
  rw [covariantResponse_eventMoment n hn S hS i j, conditional_critical (by omega : 2≤n+1),
    sphereParentEffect_trace]
  have hd : (((n+1:ℕ):ℂ)) ≠ 0 := by exact_mod_cast (show n+1 ≠ 0 by omega)
  simp only [sphereParentEffect, Matrix.of_apply, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.one_apply, smul_eq_mul]
  have hd' : (n:ℂ)+1 ≠ 0 := by exact_mod_cast (show n+1≠0 by omega)
  have hd'' : 1+(n:ℂ) ≠ 0 := by simpa only [add_comm] using hd'
  by_cases he : i=j <;> simp only [he, if_true, if_false] <;>
    push_cast <;> field_simp [hd',hd''] <;> ring

end WernerThreshold
