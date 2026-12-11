module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Tactic

@[expose] public section

noncomputable section


namespace WernerThreshold
open MeasureTheory Set
open scoped ENNReal BigOperators

/-- Product densities integrate by repeated Tonelli on a finite product. -/
theorem lintegral_pi_fin_mul {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] :
    ∀ (d : ℕ) (μ : Fin d → Measure A) [∀ i, SigmaFinite (μ i)]
      (f : Fin d → A → ℝ≥0∞), (∀ i, Measurable (f i)) →
      (∫⁻ x, ∏ i, f i (x i) ∂Measure.pi μ) = ∏ i, ∫⁻ x, f i x ∂μ i := by
  intro d
  induction d with
  | zero =>
    intro μ _ f hf
    have he : (fun x : Fin 0 → A => ∏ i, f i (x i)) = fun _ => 1 := by
      funext x
      simp
    rw [he, lintegral_const, Measure.pi_univ]
    simp
  | succ n ih =>
    intro μ _ f hf
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => A) 0
    have hp := measurePreserving_piFinSuccAbove μ 0
    have h := (hp.symm e).lintegral_comp_emb e.symm.measurableEmbedding
      (fun x : Fin (n+1) → A => ∏ i, f i (x i))
    change _ = _ at h
    rw [← h]
    have he (p : A × (Fin n → A)) :
        (∏ i, f i (e.symm p i)) = f 0 p.1 * ∏ i, f i.succ (p.2 i) := by
      rw [Fin.prod_univ_succ]
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
    simp_rw [he, Fin.succAbove_zero]
    have hmeas : Measurable (fun p : A × (Fin n → A) => f 0 p.1 * ∏ i, f i.succ (p.2 i)) :=
      ((hf 0).comp measurable_fst).mul ((Finset.measurable_prod _ (fun i _ =>
        (hf i.succ).comp ((measurable_pi_apply i).comp measurable_snd))))
    rw [lintegral_prod _ hmeas.aemeasurable]
    have hi (a : A) :
        (∫⁻ x, f 0 a * ∏ i, f i.succ (x i) ∂Measure.pi (fun i : Fin n => μ i.succ)) =
          f 0 a * (∫⁻ x, ∏ i, f i.succ (x i) ∂Measure.pi (fun i : Fin n => μ i.succ)) :=
      lintegral_const_mul _ (Finset.measurable_prod _ (fun i _ => (hf i.succ).comp (measurable_pi_apply i)))
    simp_rw [hi, ih (fun i : Fin n => μ i.succ) (fun i : Fin n => f i.succ) (fun i : Fin n => hf i.succ)]
    rw [lintegral_mul_const _ (hf 0), Fin.prod_univ_succ]

/-- The product of the coordinate measures with densities equals the density
given by the product of the coordinate densities. -/
theorem pi_fin_withDensity {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    (d : ℕ) (μ : Fin d → Measure A) [∀ i, SigmaFinite (μ i)]
    (f : Fin d → A → ℝ≥0∞) [∀ i, SigmaFinite ((μ i).withDensity (f i))]
    (hf : ∀ i, Measurable (f i)) :
    (Measure.pi μ).withDensity (fun x => ∏ i, f i (x i)) =
      Measure.pi (fun i => (μ i).withDensity (f i)) := by
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi,
    lintegral_pi_fin_mul _ _ _ hf]
  simp_rw [withDensity_apply _ (hs _)]

end WernerThreshold

