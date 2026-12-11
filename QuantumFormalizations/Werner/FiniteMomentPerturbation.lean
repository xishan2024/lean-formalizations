module

public import QuantumFormalizations.Werner.CompactRayMeasures
public import Mathlib.LinearAlgebra.Dimension.Finite

/-! A nonzero bounded measurable perturbation in the kernel of any
finite list of integral moment constraints. -/

@[expose] public section

noncomputable section
open Set MeasureTheory Filter
open scoped BigOperators
namespace WernerLHS

theorem bounded_finite_moment_perturbation {X I : Type*} [MeasurableSpace X] [Fintype I]
    (μ : Measure X) [IsFiniteMeasure μ] (f : I → X → ℝ) (hf : ∀ i, Integrable (f i) μ)
    (S : Set X) (E : Fin (Fintype.card I + 1) → Set X)
    (hmeas : ∀ a, MeasurableSet (E a)) (hpos : ∀ a, μ (E a)≠0)
    (hdis : Pairwise (fun a b => Disjoint (E a) (E b))) (hsub : ∀ a, E a⊆S)
    (ε : ℝ) (hε : 0<ε) :
    ∃ δ : X → ℝ, Measurable δ ∧ (∀ x, |δ x|≤ε) ∧ (∀ x∉S, δ x=0) ∧
      (∀ i, Integrable (fun x => δ x*f i x) μ ∧ (∫ x, δ x*f i x ∂μ)=0) ∧
      ∃ T : Set X, MeasurableSet T ∧ μ T≠0 ∧ ∃ c≠0, ∀ x∈T, δ x=c := by
  classical
  let w := fun a i => ∫ x in E a, f i x ∂μ
  have hlin : ¬ LinearIndependent ℝ w := by
    intro h
    have hcard := h.fintype_card_le_finrank
    simpa using hcard
  obtain ⟨t,ht,j,hj⟩ := Fintype.not_linearIndependent_iff.mp hlin
  let C := (∑ a, |t a|)+1
  have hC : 0<C := by
    have h0 : 0≤∑ a, |t a| := Finset.sum_nonneg (fun a _ => abs_nonneg _)
    dsimp [C]
    linarith
  let c := fun a => (ε/C)*t a
  let δ := fun x => ∑ a, (E a).indicator (fun _ => c a) x
  have hδm : Measurable δ :=
    Finset.measurable_sum _ (fun a _ => measurable_const.indicator (hmeas a))
  have hc : (∑ a, |c a|) ≤ ε := by
    have hεC := div_nonneg hε.le hC.le
    simp_rw [c,abs_mul,abs_of_nonneg hεC, ← Finset.mul_sum]
    calc
      _ ≤ (ε/C)*C := mul_le_mul_of_nonneg_left (by dsimp [C]; linarith) hεC
      _ = _ := div_mul_cancel₀ _ hC.ne'
  have hbound (x : X) : |δ x|≤ε := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    refine (Finset.sum_le_sum (fun a _ => ?_)).trans hc
    by_cases hx : x∈E a <;> simp [hx]
  have hout (x : X) (hx : x∉S) : δ x=0 := by
    unfold δ
    apply Finset.sum_eq_zero
    intro a _
    have hx' : x∉E a := fun hx' => hx (hsub a hx')
    simp [hx']
  refine ⟨δ,hδm,hbound,hout,fun i => ?_,E j,hmeas j,hpos j,c j,?_,?_⟩
  · have hre (x : X) :
        δ x*f i x = ∑ a, (E a).indicator (fun z => c a*f i z) x := by
      unfold δ
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      by_cases hx : x∈E a <;> simp [hx]
    have hi (a) : Integrable ((E a).indicator (fun z => c a*f i z)) μ :=
      ((hf i).const_mul _).indicator (hmeas a)
    simp_rw [hre]
    refine ⟨integrable_finset_sum _ (fun a _ => hi a),?_⟩
    rw [integral_finset_sum _ (fun a _ => hi a)]
    have he (a : Fin (Fintype.card I + 1)) :
        (∫ x, (E a).indicator (fun z => c a*f i z) x ∂μ) = c a*w a i := by
      rw [integral_indicator (hmeas a),integral_const_mul]
    simp_rw [he]
    change (∑ a, (ε/C)*t a*w a i)=0
    simp_rw [mul_assoc, ← Finset.mul_sum]
    have hz := congrFun ht i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hz
    rw [hz,mul_zero]
  · exact mul_ne_zero (div_pos hε hC).ne' hj
  · intro x hx
    unfold δ
    rw [Finset.sum_eq_single j]
    · exact indicator_of_mem hx _
    · intro a _ ha
      have hxa : x∉E a := fun hxa => (Set.disjoint_left.mp (hdis ha)) hxa hx
      simp [hxa]
    · simp

#print axioms WernerLHS.bounded_finite_moment_perturbation
end WernerLHS
