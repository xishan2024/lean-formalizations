module

public import QuantumFormalizations.Werner.ScalarKick
public import QuantumFormalizations.Werner.GaussianUnitary

@[expose] public section

noncomputable section


namespace WernerThreshold
open MeasureTheory Set
open scoped ENNReal

def axisCoordinates (n : ℕ) :
    (Fin (n+1) → ℂ) ≃ᵐ ℂ × (Fin n → ℂ) :=
  MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℂ) 0

theorem axisCoordinates_apply_first (n : ℕ) (z : Fin (n+1) → ℂ) :
    (axisCoordinates n z).1 = z 0 := rfl

theorem gaussian_axis_split (n : ℕ) :
    MeasurePreserving (axisCoordinates n) (standardGaussian (n+1))
      (complexGaussian.prod (standardGaussian n)) :=
  measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => complexGaussian) 0

noncomputable def axisKick {n : ℕ} (h ε : ℝ) : (Fin (n+1) → ℂ) → (Fin (n+1) → ℂ) :=
  (axisCoordinates n).symm ∘ Prod.map (scalarKick h ε) id ∘ (axisCoordinates n)

theorem axisKick_measurable {n : ℕ} (h ε : ℝ) :
    Measurable (axisKick (n := n) h ε) := by
  unfold axisKick
  exact (axisCoordinates n).symm.measurable.comp
    (((measurable_scalarKick h ε).prodMap measurable_id).comp (axisCoordinates n).measurable)

theorem axisKick_zero {n : ℕ} (h ε : ℝ) (z : Fin (n+1) → ℂ) :
    axisKick h ε z 0 = scalarKick h ε (z 0) := by
  simp [axisKick, axisCoordinates, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]

theorem axisKick_succ {n : ℕ} (h ε : ℝ) (z : Fin (n+1) → ℂ) (i : Fin n) :
    axisKick h ε z i.succ = z i.succ := by
  simp [axisKick, axisCoordinates, MeasurableEquiv.piFinSuccAbove_symm_apply,
    Fin.insertNthEquiv, MeasurableEquiv.piFinSuccAbove, Fin.tail]

private theorem smul_prod_left {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (c : ℝ≥0∞) (μ : Measure A) (ν : Measure B) [SFinite ν] :
    c • (μ.prod ν) = (c • μ).prod ν := by
  ext s hs
  rw [Measure.smul_apply, Measure.prod_apply hs, Measure.prod_apply hs, lintegral_smul_measure]

theorem axisKick_gaussian_tail {n : ℕ} (h : ℝ) (hh : 0 ≤ h) (ε : ℝ) (hε : ε^2 = 1) :
    ENNReal.ofReal (Real.exp (-h)) • (standardGaussian (n+1)).map (axisKick h ε) =
      (standardGaussian (n+1)).restrict {z | h ≤ Complex.normSq (z 0)} := by
  let e := axisCoordinates n
  let g : ℂ × (Fin n → ℂ) → ℂ × (Fin n → ℂ) := Prod.map (scalarKick h ε) id
  let q := ENNReal.ofReal (Real.exp (-h))
  have hm : Measurable g := (measurable_scalarKick h ε).prodMap measurable_id
  have hsplit := gaussian_axis_split n
  haveI : IsProbabilityMeasure (standardGaussian n) := by unfold standardGaussian; infer_instance
  have ht := Measure.map_prod_map complexGaussian (standardGaussian n)
    (measurable_scalarKick h ε) (measurable_id : Measurable (id : (Fin n → ℂ) → (Fin n → ℂ)))
  rw [Measure.map_id] at ht
  change q • (standardGaussian (n+1)).map (e.symm ∘ g ∘ e) = _
  rw [← Measure.map_map e.symm.measurable (hm.comp e.measurable),
    ← Measure.map_map hm e.measurable]
  change q • ((((standardGaussian (n+1)).map e).map g).map e.symm) = _
  rw [hsplit.map_eq, ← ht, ← Measure.map_smul _ e.symm.measurable.aemeasurable, smul_prod_left, scalarKick_gaussian_tail h hh ε hε,
    Measure.restrict_prod_eq_prod_univ, ← hsplit.map_eq]
  have hnorm : Measurable (fun z : ℂ => ‖z‖^2) := by fun_prop
  have hcut : MeasurableSet {z : ℂ | h ≤ Complex.normSq z} := by
    change MeasurableSet (Complex.normSq ⁻¹' Ici h)
    exact measurableSet_Ici.preimage (by simpa [Complex.sq_norm] using hnorm)
  rw [Measure.restrict_map e.measurable (hcut.prod MeasurableSet.univ),
    Measure.map_map e.symm.measurable e.measurable]
  simp only [MeasurableEquiv.symm_comp_self, Measure.map_id]
  congr 1
  ext z
  change ((axisCoordinates n z).1 ∈ {z : ℂ | h ≤ Complex.normSq z} ∧
    (axisCoordinates n z).2 ∈ univ) ↔ _
  simp [axisCoordinates_apply_first]

end WernerThreshold
