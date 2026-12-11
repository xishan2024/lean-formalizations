module

public import Mathlib.MeasureTheory.Function.LocallyIntegrable

public import QuantumFormalizations.Werner.SphereUniform
public import QuantumFormalizations.Werner.SpectralPOVM
public import Mathlib.Probability.Kernel.Composition.MapComap

@[expose] public section

noncomputable section


namespace WernerThreshold
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators ComplexConjugate ComplexOrder Matrix

private theorem finiteMeasureReal_as_sum {J : Type*} [Fintype J] [MeasurableSpace J]
    [MeasurableSingletonClass J] (m : Measure J) [IsFiniteMeasure m] (S : Set J) [DecidablePred (· ∈ S)] :
    (m S).toReal = ∑ j, if j ∈ S then (m {j}).toReal else 0 := by
  classical
  let s := (Finset.univ : Finset J).filter (· ∈ S)
  have hs : (s : Set J) = S := by ext j; simp [s]
  conv_lhs => rw [← hs, ← sum_measure_singleton, ENNReal.toReal_sum (fun j _ => measure_ne_top _ _)]
  simp only [s, Finset.sum_filter]

theorem integrable_smul_kernelEvent {X O : Type*} [MeasurableSpace X] [MeasurableSpace O]
    (κ : Kernel X O) [IsMarkovKernel κ] (μ : Measure X) {g : X → ℂ}
    (hg : Integrable g μ) {S : Set O} (hS : MeasurableSet S) :
    Integrable (fun x => (κ x S).toReal • g x) μ := by
  have hm := (Kernel.measurable_coe κ hS).ennreal_toReal
  refine hg.norm.mono' (hm.aestronglyMeasurable.smul hg.aestronglyMeasurable) ?_
  filter_upwards [] with x
  have H : κ x S ≤ 1 := by simpa only [measure_univ] using (measure_mono (subset_univ S) : κ x S ≤ κ x univ)
  have H' : (κ x S).toReal ≤ 1 := by
    simpa only [ENNReal.toReal_one] using
      (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.one_ne_top).mpr H
  rw [norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_of_le_one_left (norm_nonneg _) H'

private theorem kernelPush_singleton_integral {X J L : Type*} [Fintype J]
    [MeasurableSpace X] [MeasurableSpace J] [MeasurableSpace L]
    [MeasurableSingletonClass J] [MeasurableSingletonClass L] [DecidableEq L]
    (κ : Kernel X J) [IsMarkovKernel κ] (μ : Measure X)
    (label : J → L) (hl : Measurable label) (g : X → ℂ) (hg : Integrable g μ) (a : L) :
    (∫ x, ((κ.map label) x {a}).toReal • g x ∂μ) =
      ∑ j, if label j=a then (∫ x, (κ x {j}).toReal • g x ∂μ) else 0 := by
  classical
  have h (x : X) : (((κ.map label) x) {a}).toReal =
      ∑ j, if label j=a then (κ x {j}).toReal else 0 := by
    rw [Kernel.map_apply' κ hl _ (measurableSet_singleton a)]
    simpa only [Set.mem_preimage, Set.mem_singleton_iff] using
      finiteMeasureReal_as_sum (κ x) (label ⁻¹' {a})
  simp_rw [h, Finset.sum_smul, ite_smul, zero_smul]
  rw [integral_finset_sum _]
  · apply Finset.sum_congr rfl
    intro j _
    by_cases h : label j=a <;> simp [h]
  · intro j _
    by_cases h : label j=a
    · simpa [h] using integrable_smul_kernelEvent κ μ hg (measurableSet_singleton j)
    · simpa only [if_neg h, Pi.zero_def] using (integrable_zero X ℂ μ)

/-- The critical Werner assemblage entry for a physical POVM effect A. -/
noncomputable def criticalEffectEntry {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (i j : Fin d) : ℂ :=
  (((d : ℂ) + 1) * (A.trace / (d : ℂ)) * (if i=j then 1 else 0) - A i j) / (d : ℂ)^2

/-- Every finite POVM admits a genuine Markov LHS response for the critical
general-dimensional Werner assemblage, with one common hidden sphere prior. -/
theorem finitePOVM_critical_response {n : ℕ} {L : Type*} [Fintype L] [MeasurableSpace L]
    [MeasurableSingletonClass L] (A : L → Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (hA : ∀ a, (A a).PosSemidef) (hM : ∑ a, A a = 1) :
    ∃ κ : Kernel (WernerSphere (n+1)) L, IsMarkovKernel κ ∧
      ∀ a (i j : Fin (n+1)),
        (∫ x, (κ x {a}).toReal • sphereEntry i j x ∂wernerSpherePrior n) =
          criticalEffectEntry (A a) i j := by
  classical
  let d := n+1
  have hd : 0 < d := Nat.succ_pos n
  let T := PositiveAtom A hA
  letI : Nonempty T := nonempty_positiveAtom A hA hd hM
  let J := Fin (Fintype.card T)
  let e : T ≃ J := Fintype.equivFin T
  letI : Nonempty J := Nonempty.map e inferInstance
  let u (b : J) := atomRay A hA (e.symm b)
  let w (b : J) := atomWeight A hA (e.symm b)
  have hw : ∑ b, w b = 1 := (Equiv.sum_comp e.symm (atomWeight A hA)).trans
    (atomWeight_total A hA hd hM)
  have hwt b : w b ≠ 0 := atomWeight_pos A hA hd _
  have hu b : amplitude (u b) (u b) = 1 := atomRay_unit A hA _
  have ht (i j : Fin d) : ∑ b, (w b).toReal * (u b i * conj (u b j)) =
      (if i=j then (1 : ℂ) else 0) / (d : ℂ) :=
    (Equiv.sum_comp e.symm (fun q : T => (atomWeight A hA q).toReal *
      (atomRay A hA q i * conj (atomRay A hA q j)))).trans
      (atomWeight_effect A hA hd hM i j)
  obtain ⟨κ0,hκ,h0⟩ := exists_rankOne_sphere_response w hw hwt u hu ht
  letI : IsMarkovKernel κ0 := hκ
  let label (b : J) := (e.symm b).val.1
  have hl : Measurable label := measurable_of_countable _
  refine ⟨κ0.map label, Kernel.IsMarkovKernel.map κ0 hl, ?_⟩
  intro a i j
  have hg : Integrable (sphereEntry i j) (wernerSpherePrior n) :=
    (continuous_sphereEntry i j).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [kernelPush_singleton_integral κ0 _ label hl _ hg a]
  simp_rw [h0]
  change (∑ b : J, if label b=a then (w b).toReal • ((d : ℝ)⁻¹ •
    ((if i=j then (1 : ℂ) else 0) + (if i=j then (1 : ℂ) else 0) / (d : ℂ)
      - covarianceEntry i j (u b))) else 0) = _
  let D : ℂ := if i=j then 1 else 0
  have hsum :
      (∑ b : J, if label b=a then (w b).toReal • ((d : ℝ)⁻¹ •
        (D + D / (d : ℂ) - covarianceEntry i j (u b))) else 0) =
      ∑ q : T, if q.val.1=a then (atomWeight A hA q).toReal • ((d : ℝ)⁻¹ •
        (D + D / (d : ℂ) - covarianceEntry i j (atomRay A hA q))) else 0 :=
    Equiv.sum_comp e.symm (fun q : T => if q.val.1=a then (atomWeight A hA q).toReal • ((d : ℝ)⁻¹ •
        (D + D / (d : ℂ) - covarianceEntry i j (atomRay A hA q))) else 0)
  rw [hsum]
  have hcalc (q : T) :
      (if q.val.1=a then (atomWeight A hA q).toReal • ((d : ℝ)⁻¹ •
        (D + D / (d : ℂ) - covarianceEntry i j (atomRay A hA q))) else 0) =
      (d : ℂ)⁻¹ * (
        (if q.val.1=a then ((atomWeight A hA q).toReal : ℂ) else 0)*(D + D / (d : ℂ)) -
        if q.val.1=a then ((atomWeight A hA q).toReal : ℂ) *
          (atomRay A hA q i * conj (atomRay A hA q j)) else 0) := by
    by_cases h : q.val.1=a
    · simp only [h, if_true, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, covarianceEntry]
      ring
    · simp [h]
  simp_rw [hcalc]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul,
    atomWeight_trace_label A hA a, atomWeight_effect_label A hA a i j]
  change (d : ℂ)⁻¹ * ((A a).trace / (d:ℂ) * (D + D / (d:ℂ)) - A a i j / (d:ℂ)) =
    (((d : ℂ) + 1) * ((A a).trace / (d:ℂ))*D - A a i j) / (d:ℂ)^2
  have hdn : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  field_simp <;> ring

theorem criticalEffectEntry_sum {d : ℕ} {L : Type*} (s : Finset L)
    (A : L → Matrix (Fin d) (Fin d) ℂ) (i j : Fin d) :
    criticalEffectEntry (∑ a ∈ s, A a) i j = ∑ a ∈ s, criticalEffectEntry (A a) i j := by
  unfold criticalEffectEntry
  rw [Matrix.trace_sum, Matrix.sum_apply]
  rw [← Finset.sum_div]
  congr 1
  rw [Finset.sum_sub_distrib]
  congr 1
  rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_div]

theorem finitePOVM_critical_response_events {n : ℕ} {L : Type*} [Fintype L] [MeasurableSpace L]
    [MeasurableSingletonClass L] (A : L → Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (hA : ∀ a, (A a).PosSemidef) (hM : ∑ a, A a = 1) :
    ∃ κ : Kernel (WernerSphere (n+1)) L, IsMarkovKernel κ ∧
      ∀ (S : Finset L) (i j : Fin (n+1)),
        (∫ x, (κ x (S : Set L)).toReal • sphereEntry i j x ∂wernerSpherePrior n) =
          criticalEffectEntry (∑ a ∈ S, A a) i j := by
  obtain ⟨κ,hκ,he⟩ := finitePOVM_critical_response A hA hM
  letI := hκ
  refine ⟨κ,hκ, ?_⟩
  intro S i j
  have hg : Integrable (sphereEntry i j) (wernerSpherePrior n) :=
    (continuous_sphereEntry i j).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h (x : WernerSphere (n+1)) : (κ x (S : Set L)).toReal = ∑ a ∈ S, (κ x {a}).toReal := by
    conv_lhs => rw [← sum_measure_singleton, ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
  simp_rw [h, Finset.sum_smul, criticalEffectEntry_sum]
  rw [integral_finset_sum _ (fun a _ => integrable_smul_kernelEvent κ _ hg (measurableSet_singleton a))]
  exact Finset.sum_congr rfl (fun a _ => he a i j)

end WernerThreshold
