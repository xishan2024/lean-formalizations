module

public import QuantumFormalizations.Werner.BorelPOVM
public import QuantumFormalizations.Werner.FiniteResponse

@[expose] public section

noncomputable section


namespace WernerThreshold
open MeasureTheory Set Function
open scoped ENNReal BigOperators ComplexConjugate ComplexOrder Matrix

noncomputable def criticalEffectMap {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  (d : ℂ)⁻¹ • ((((d : ℂ)+1)*(A.trace/(d : ℂ))) • (1 : Matrix (Fin d) (Fin d) ℂ) - A)

theorem criticalEffectMap_entry {d : ℕ} (hd : 0 < d) (A : Matrix (Fin d) (Fin d) ℂ) (i j : Fin d) :
    criticalEffectMap A i j = (d : ℂ) * criticalEffectEntry A i j := by
  have h0 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  simp only [criticalEffectMap, criticalEffectEntry, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.one_apply, smul_eq_mul]
  field_simp <;> ring

theorem criticalEffectMap_posSemidef {d : ℕ} (hd : 0 < d) {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosSemidef) : (criticalEffectMap A).PosSemidef := by
  let U := hA.1.eigenvectorUnitary
  let evals := hA.1.eigenvalues
  let t := ∑ k, evals k
  let c := ((d : ℝ)+1)*(t/(d : ℝ))
  have hdR : (0:ℝ) < (d:ℝ) := by exact_mod_cast hd
  have ht : A.trace = (t : ℂ) := by rw [spectralVector_trace hA, Complex.ofReal_sum]
  have ht0 : 0 ≤ t := Finset.sum_nonneg (fun _ _ => hA.eigenvalues_nonneg _)
  have hct : t ≤ c := by
    unfold c
    rw [add_mul, ← mul_div_assoc, mul_div_cancel_left₀ _ hdR.ne', one_mul]
    exact le_add_of_nonneg_right (div_nonneg ht0 hdR.le)
  let q (k : Fin d) := ((c - evals k)/(d : ℝ) : ℝ)
  have hq (k : Fin d) : 0 ≤ q k := by
    have hkt : evals k ≤ t :=
      Finset.single_le_sum (fun k _ => hA.eigenvalues_nonneg k) (Finset.mem_univ k)
    exact div_nonneg (sub_nonneg.mpr (hkt.trans hct)) hdR.le
  let D := Matrix.diagonal (fun k => (q k : ℂ))
  have hD : D.PosSemidef :=
    Matrix.PosSemidef.diagonal (fun k => Complex.zero_le_real.mpr (hq k))
  have hU : (U : Matrix (Fin d) (Fin d) ℂ) * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ = 1 :=
    Unitary.coe_mul_star_self U
  have hdiag :
      D = (d : ℂ)⁻¹ • (((c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) -
        Matrix.diagonal (RCLike.ofReal ∘ evals)) := by
    ext i j
    by_cases h : i=j
    · subst j
      simp [D, q, Matrix.smul_apply, Matrix.sub_apply, Complex.ofReal_div, Complex.ofReal_sub, div_eq_mul_inv]
      ring
    · simp [D, Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_apply_ne _ h, Matrix.one_apply, h]
  have H : (U : Matrix (Fin d) (Fin d) ℂ) * D * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ =
      criticalEffectMap A := by
    rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, mul_one, hU]
    rw [← show A = (U : Matrix (Fin d) (Fin d) ℂ) * Matrix.diagonal (RCLike.ofReal ∘ evals) *
        (U : Matrix (Fin d) (Fin d) ℂ)ᴴ from hA.1.spectral_theorem]
    unfold criticalEffectMap
    simp [c, ht, Complex.ofReal_div]
  rw [← H]
  exact hD.mul_mul_conjTranspose_same (U : Matrix (Fin d) (Fin d) ℂ)

theorem criticalEffectMap_one {d : ℕ} (hd : 0 < d) :
    criticalEffectMap (1 : Matrix (Fin d) (Fin d) ℂ) = 1 := by
  have h0 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  ext i j
  by_cases hij : i=j
  · subst j
    simp [criticalEffectMap, Matrix.trace_one, Fintype.card_fin, Matrix.smul_apply, Matrix.sub_apply]
    field_simp <;> ring
  · simp [criticalEffectMap, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, hij]

theorem criticalEffectMap_zero {d : ℕ} :
    criticalEffectMap (0 : Matrix (Fin d) (Fin d) ℂ) = 0 := by
  simp [criticalEffectMap]

noncomputable def criticalBorelPOVM {d : ℕ} {O : Type*} [MeasurableSpace O] (hd : 0 < d)
    (M : BorelPOVM d O) : BorelPOVM d O where
  effect S := criticalEffectMap (M.effect S)
  effect_empty := by rw [M.effect_empty, criticalEffectMap_zero]
  effect_univ := by rw [M.effect_univ, criticalEffectMap_one hd]
  positive S hS := criticalEffectMap_posSemidef hd (M.positive S hS)
  additive := by
    intro S hS hdS i j
    have htr : HasSum (fun k => (M.effect (S k)).trace) (M.effect (⋃ k, S k)).trace :=
      hasSum_sum (fun i _ => M.additive S hS hdS i i)
    have ht := ((htr.div_const (d : ℂ)).mul_left ((d : ℂ)+1)).mul_right ((1 : Matrix (Fin d) (Fin d) ℂ) i j)
    have ha := (ht.sub (M.additive S hS hdS i j)).mul_left ((d : ℂ)⁻¹)
    simpa only [criticalEffectMap, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul] using ha

noncomputable def borelPOVM_criticalQuadraticMeasure {d : ℕ} {O : Type*} [MeasurableSpace O]
    (hd : 0 < d) (M : BorelPOVM d O) (v : Fin d → ℂ) : Measure O :=
  ENNReal.ofReal ((d : ℝ)⁻¹) • borelPOVM_quadraticMeasure (criticalBorelPOVM hd M) v

theorem borelPOVM_criticalQuadraticMeasure_apply {d : ℕ} {O : Type*} [MeasurableSpace O]
    (hd : 0 < d) (M : BorelPOVM d O) (v : Fin d → ℂ) (S : Set O) (hS : MeasurableSet S) :
    (borelPOVM_criticalQuadraticMeasure hd M v S).toReal =
      (d : ℝ)⁻¹ * borelQuadratic (criticalEffectMap (M.effect S)) v := by
  have hn := borelQuadratic_nonneg (criticalEffectMap_posSemidef hd (M.positive S hS)) v
  unfold borelPOVM_criticalQuadraticMeasure
  rw [Measure.smul_apply, smul_eq_mul, borelPOVM_quadraticMeasure_apply _ _ _ hS,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  change _ * (ENNReal.ofReal (borelQuadratic (criticalEffectMap (M.effect S)) v)).toReal = _
  rw [ENNReal.toReal_ofReal hn]

instance borelPOVM_criticalQuadraticMeasure_finite {d : ℕ} {O : Type*} [MeasurableSpace O]
    (hd : 0 < d) (M : BorelPOVM d O) (v : Fin d → ℂ) :
    IsFiniteMeasure (borelPOVM_criticalQuadraticMeasure hd M v) := by
  constructor
  rw [borelPOVM_criticalQuadraticMeasure, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

noncomputable def criticalEffectMatrix {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ := fun i j => criticalEffectEntry A i j

theorem criticalEffectMatrix_of_map {d : ℕ} (hd : 0 < d) (A : Matrix (Fin d) (Fin d) ℂ) :
    criticalEffectMatrix A = (d : ℂ)⁻¹ • criticalEffectMap A := by
  have h0 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  ext i j
  rw [Matrix.smul_apply, criticalEffectMap_entry hd, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ h0,
    one_mul]
  rfl

theorem borelPOVM_criticalQuadraticMeasure_exact {d : ℕ} {O : Type*} [MeasurableSpace O]
    (hd : 0 < d) (M : BorelPOVM d O) (v : Fin d → ℂ) (S : Set O) (hS : MeasurableSet S) :
    (borelPOVM_criticalQuadraticMeasure hd M v S).toReal =
      borelQuadratic (criticalEffectMatrix (M.effect S)) v := by
  rw [borelPOVM_criticalQuadraticMeasure_apply hd M v S hS, criticalEffectMatrix_of_map hd]
  unfold borelQuadratic
  rw [Matrix.smul_mulVec, dotProduct_smul]
  simp [smul_eq_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_inv]

end WernerThreshold
