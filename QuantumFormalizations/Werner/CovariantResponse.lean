module

public import Mathlib.MeasureTheory.Function.LocallyIntegrable

public import QuantumFormalizations.Werner.PortCompatibility

public import QuantumFormalizations.Werner.ExponentialSector
public import QuantumFormalizations.Werner.ExponentialMinimum
public import QuantumFormalizations.Werner.SphereUniform
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

noncomputable section


namespace WernerThreshold
open MeasureTheory Set Matrix
open scoped BigOperators ENNReal

noncomputable def covSectorMatrix (n : ℕ) (c : ℝ) (t : Fin (n+1) → ℝ) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℝ := fun i j => (if i=j then c else 0) + t i

theorem covSectorMatrix_det (n : ℕ) (c : ℝ) (t : Fin (n+1) → ℝ) (hc : c ≠ 0)
    (hs : c+∑ i, t i=1) : (covSectorMatrix n c t).det = c^n := by
  let A : Matrix (Fin (n+1)) (Fin 1) ℝ := replicateCol (Fin 1) fun i => t i/c
  let B : Matrix (Fin 1) (Fin (n+1)) ℝ := replicateRow (Fin 1) fun _ => 1
  have he : covSectorMatrix n c t = c • (1+A*B) := by
    ext i j
    simp [covSectorMatrix, A, B, Matrix.mul_apply, Matrix.one_apply]
    split_ifs <;> field_simp [hc] <;> ring
  have hdet : (1+A*B).det =
      1 + (fun _ : Fin (n+1) => (1:ℝ)) ⬝ᵥ (fun i : Fin (n+1) => t i/c) :=
    Matrix.det_one_add_replicateCol_mul_replicateRow (ι := Fin 1)
      (fun i : Fin (n+1) => t i/c) (fun _ : Fin (n+1) => (1:ℝ))
  rw [he, Matrix.det_smul, hdet]
  simp only [Fintype.card_fin, dotProduct, one_mul, pow_succ, mul_assoc]
  rw [← Finset.sum_div]
  have h : c*(1+(∑ i, t i)/c)=1 := by
    calc
      _ = c+(∑ i, t i) := by field_simp [hc] <;> ring
      _ = 1 := hs
  rw [h, mul_one]

theorem covSectorMatrix_mulVec (n : ℕ) (c : ℝ) (t x : Fin (n+1) → ℝ) (i : Fin (n+1)) :
    (covSectorMatrix n c t).mulVec x i = c*x i+t i*∑ j, x j := by
  classical
  simp [Matrix.mulVec, dotProduct, covSectorMatrix, add_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, ite_mul]

def covSectorMap (n : ℕ) (c : ℝ) (t x : Fin (n+1) → ℝ) : Fin (n+1) → ℝ :=
  fun i => c*x i+t i*∑ j, x j

theorem covSectorMap_sum (n : ℕ) (c : ℝ) (t : Fin (n+1) → ℝ) (hs : c+∑ i, t i=1)
    (x : Fin (n+1) → ℝ) : (∑ i, covSectorMap n c t x i) = ∑ i, x i := by
  simp only [covSectorMap, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [← add_mul, hs, one_mul]

theorem covSectorMap_image_orthant (n : ℕ) (c : ℝ) (t : Fin (n+1) → ℝ) (hc : 0<c)
    (hs : c+∑ i, t i=1) :
    covSectorMap n c t '' {x | ∀ i, 0 ≤ x i} = {y | ∀ i, t i*(∑ j, y j) ≤ y i} := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    change ∀ i, t i*(∑ j, covSectorMap n c t x j) ≤ covSectorMap n c t x i
    rw [covSectorMap_sum n c t hs]
    intro i
    unfold covSectorMap
    exact le_add_of_nonneg_left (mul_nonneg hc.le (hx i))
  · intro hy
    change ∀ i, t i*(∑ j, y j) ≤ y i at hy
    let x : Fin (n+1) → ℝ := fun i => (y i-t i*∑ j, y j)/c
    have hxsum : (∑ i, x i) = ∑ i, y i := by
      dsimp [x]
      rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul]
      apply (div_eq_iff hc.ne').2
      linear_combination -(∑ i, y i)*hs
    refine ⟨x, fun i => div_nonneg (sub_nonneg.mpr (hy i)) hc.le, ?_⟩
    funext i
    dsimp [covSectorMap]
    rw [hxsum]
    dsimp [x]
    field_simp [hc.ne'] <;> ring

theorem covSector_weighted_tail (n : ℕ) (c : ℝ) (t : Fin (n+1) → ℝ) (hc : 0<c)
    (hs : c+∑ i, t i=1) (w : ℝ → ℝ≥0∞) (hw : Measurable w) :
    (∫⁻ y in {y : Fin (n+1) → ℝ | ∀ i, t i*(∑ j, y j) ≤ y i},
      w (∑ j, y j)) =
    ENNReal.ofReal (c^n) *
      (∫⁻ x in {x : Fin (n+1) → ℝ | ∀ i, 0 ≤ x i}, w (∑ j, x j)) := by
  let V := Fin (n+1) → ℝ
  let F : V →ₗ[ℝ] V := Matrix.toLin' (covSectorMatrix n c t)
  let T : Set V := {y | ∀ i, t i*(∑ j, y j) ≤ y i}
  let S : Set V := {x | ∀ i, 0 ≤ x i}
  let f : V → ℝ≥0∞ := fun y => w (∑ j, y j)
  let a := ENNReal.ofReal (c^n)
  have hF (x : V) : F x = covSectorMap n c t x := by
    funext i
    change (covSectorMatrix n c t).mulVec x i = covSectorMap n c t x i
    rw [covSectorMatrix_mulVec]
    rfl
  have hdet : (covSectorMatrix n c t).det ≠ 0 := by
    rw [covSectorMatrix_det n c t hc.ne' hs]
    exact pow_ne_zero _ hc.ne'
  have hm := Real.map_matrix_volume_pi_eq_smul_volume_pi hdet
  rw [covSectorMatrix_det n c t hc.ne' hs, abs_of_pos (inv_pos.mpr (pow_pos hc n)),
    ENNReal.ofReal_inv_of_pos (pow_pos hc n)] at hm
  change Measure.map F volume = a⁻¹ • volume at hm
  have hT : MeasurableSet T := by
    change MeasurableSet {y : V | ∀ i, t i*(∑ j, y j) ≤ y i}
    rw [setOf_forall]
    exact MeasurableSet.iInter fun i =>
      measurableSet_le ((continuous_const.mul (continuous_finset_sum _ fun j _ => continuous_apply j)).measurable)
        (measurable_pi_apply i)
  have hfm : Measurable f :=
    hw.comp ((continuous_finset_sum _ fun j _ => continuous_apply j).measurable)
  have hpre : F ⁻¹' T = S := by
    ext x
    change (∀ i, t i*(∑ j, F x j) ≤ F x i) ↔ ∀ i, 0≤x i
    rw [hF, covSectorMap_sum n c t hs]
    simp only [covSectorMap]
    constructor
    · intro h i
      exact nonneg_of_mul_nonneg_right (by linarith [h i]) hc
    · intro h i
      linarith [mul_nonneg hc.le (h i)]
  have hcomp : (fun x => f (F x)) = f := by
    funext x
    change w (∑ j, F x j) = w (∑ j, x j)
    rw [hF, covSectorMap_sum n c t hs]
  have h := setLIntegral_map (μ:=volume) hT hfm F.continuous_on_pi.measurable
  rw [hm, hpre, hcomp, Measure.restrict_smul, lintegral_smul_measure] at h
  simp only [smul_eq_mul] at h
  have ha0 : a ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (pow_pos hc n))
  have hat : a ≠ ⊤ := ENNReal.ofReal_ne_top
  change (∫⁻ y in T, f y) = a * (∫⁻ x in S, f x)
  rw [← h, ← mul_assoc, ENNReal.mul_inv_cancel ha0 hat, one_mul]

end WernerThreshold

namespace WernerThreshold
open MeasureTheory Set Filter
open scoped BigOperators ENNReal RealInnerProductSpace ComplexConjugate

noncomputable def covExpTotalWeight (n : ℕ) (s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (s/((n+1 : ℕ) : ℝ))

private theorem covExpTotalWeight_measurable (n : ℕ) : Measurable (covExpTotalWeight n) :=
  (measurable_id.div_const _).ennreal_ofReal

noncomputable def covWeightedExp (n : ℕ) : Measure (Fin (n+1) → ℝ) :=
  (WernerProjective.expProduct n).withDensity (fun x => covExpTotalWeight n (∑ i, x i))

private noncomputable def covWeightedGaussian (n : ℕ) : Measure (Fin (n+1) → ℂ) :=
  WernerLHS.traceWeighted (standardGaussian (n+1)) wernerEnergy (((n+1 : ℕ) : ℝ))

private theorem covWeightedGaussian_probability (n : ℕ) : IsProbabilityMeasure (covWeightedGaussian n) :=
  WernerLHS.traceWeighted_probability _ _ _ (by positivity)
    wernerEnergy_nonneg integrable_wernerEnergy mean_wernerEnergy

private theorem measurable_covNormSq : Measurable Complex.normSq := by
  have hm : Measurable (fun z : ℂ => ‖z‖^2) := by fun_prop
  simpa only [Complex.sq_norm] using hm

private theorem covWeightedGaussian_map (n : ℕ) :
    (covWeightedGaussian n).map (fun z i => Complex.normSq (z i)) = covWeightedExp n := by
  let F : (Fin (n+1) → ℂ) → Fin (n+1) → ℝ := fun z i => Complex.normSq (z i)
  let f : (Fin (n+1) → ℝ) → ℝ≥0∞ := fun y => covExpTotalWeight n (∑ i, y i)
  have hF : Measurable F :=
    Measurable.of_eval (fun i => measurable_covNormSq.comp (measurable_pi_apply i))
  have hf : Measurable f :=
    (covExpTotalWeight_measurable n).comp (Finset.measurable_sum _ (fun i _ => measurable_pi_apply i))
  have hmap : (standardGaussian (n+1)).map F = WernerProjective.expProduct n :=
    complexGaussian_product_squared
  have hW : (fun z : Fin (n+1) → ℂ => ENNReal.ofReal (wernerEnergy z / (((n+1 : ℕ) : ℝ)))) = f ∘ F := by
    funext z
    simp only [Function.comp_apply, F, f, covExpTotalWeight, wernerEnergy_eq_sum]
  ext s hs
  change (((standardGaussian (n+1)).withDensity
    (fun z => ENNReal.ofReal (wernerEnergy z/(((n+1:ℕ):ℝ))))).map F) s =
      ((WernerProjective.expProduct n).withDensity f) s
  rw [hW, Measure.map_apply hF hs, withDensity_apply _ (hF hs), withDensity_apply _ hs,
    ← hmap, setLIntegral_map hs hf hF]
  rfl

private theorem covWeightedExp_probability (n : ℕ) : IsProbabilityMeasure (covWeightedExp n) := by
  letI := covWeightedGaussian_probability n
  rw [← covWeightedGaussian_map]
  exact isProbabilityMeasure_map (Measurable.of_eval (fun i =>
    measurable_covNormSq.comp (measurable_pi_apply i))).aemeasurable

private theorem covWeightedExp_sector (n : ℕ) (c : ℝ) (t : Fin (n+1) → ℝ)
    (hc : 0<c) (ht : ∀ i, 0 ≤ t i) (hs : c+∑ i, t i=1) :
    covWeightedExp n {y | ∀ i, t i*(∑ j, y j) ≤ y i} = ENNReal.ofReal (c^n) := by
  let T : Set (Fin (n+1) → ℝ) := {y | ∀ i, t i*(∑ j, y j) ≤ y i}
  let S := WernerProjective.expOrthant n
  let f : ℝ → ℝ≥0∞ := fun s => WernerProjective.expTotal s * covExpTotalWeight n s
  have hf : Measurable f :=
    WernerProjective.expTotal_measurable.mul (covExpTotalWeight_measurable n)
  have hT : MeasurableSet T := by
    change MeasurableSet {y : Fin (n+1) → ℝ | ∀ i, t i*(∑ j, y j) ≤ y i}
    rw [setOf_forall]
    exact MeasurableSet.iInter (fun i => measurableSet_le
      (measurable_const.mul (Finset.measurable_sum _ (fun j _ => measurable_pi_apply j)))
      (measurable_pi_apply i))
  have hS : MeasurableSet S := WernerProjective.expOrthant_measurable n
  have hsub : T ⊆ S := by
    intro y hy
    have H : covSectorMap n c t '' S = T := covSectorMap_image_orthant n c t hc hs
    rw [← H] at hy
    obtain ⟨x,hx,rfl⟩ := hy
    change ∀ i, 0 ≤ x i at hx
    intro i
    exact add_nonneg (mul_nonneg hc.le (hx i)) (mul_nonneg (ht i) (Finset.sum_nonneg fun j _ => hx j))
  have hD : covWeightedExp n = volume.withDensity (S.indicator fun x => f (∑ i, x i)) := by
    unfold covWeightedExp
    rw [WernerProjective.expProduct_density, ← withDensity_mul]
    · congr 1
      funext y
      by_cases hy : y ∈ S <;> simp [S, hy, f, Set.indicator, WernerProjective.expOrthant]
    · exact (WernerProjective.expTotal_measurable.comp
        (Finset.measurable_sum _ (fun i _ => measurable_pi_apply i))).indicator hS
    · exact (covExpTotalWeight_measurable n).comp (Finset.measurable_sum _ (fun i _ => measurable_pi_apply i))
  have hmass : (∫⁻ x in S, f (∑ i, x i)) = 1 := by
    letI := covWeightedExp_probability n
    have H := congrArg (fun μ : Measure (Fin (n+1) → ℝ) => μ univ) hD
    change covWeightedExp n univ = volume.withDensity (S.indicator (fun x => f (∑ i, x i))) univ at H
    rw [measure_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_indicator hS] at H
    exact H.symm
  change covWeightedExp n T = _
  rw [hD, withDensity_apply _ hT]
  have hI : (∫⁻ y in T, (S.indicator (fun x => f (∑ i, x i))) y) =
      ∫⁻ y in T, f (∑ i, y i) := by
    apply setLIntegral_congr_fun hT
    exact fun y hy => indicator_of_mem (hsub hy) _
  rw [hI, covSector_weighted_tail n c t hc hs f hf]
  change ENNReal.ofReal (c^n)*(∫⁻ x in S, f (∑ i, x i)) = _
  rw [hmass, mul_one]

noncomputable def covOriginOverlap {n : ℕ} (x : WernerSphere (n+1)) : ℝ :=
  Complex.normSq (gaussianCartesian (n+1) x.val 0)

theorem continuous_covOriginOverlap {n : ℕ} : Continuous (covOriginOverlap (n := n)) := by
  unfold covOriginOverlap
  have h : Continuous (fun z : ℂ => ‖z‖^2) := by fun_prop
  simp only [Complex.sq_norm] at h
  exact h.comp ((continuous_apply 0).comp ((gaussianCartesian (n+1)).continuous.comp continuous_subtype_val))

theorem covOriginOverlap_bounds {n : ℕ} (x : WernerSphere (n+1)) :
    0 ≤ covOriginOverlap x ∧ covOriginOverlap x ≤ 1 := by
  refine ⟨Complex.normSq_nonneg _,?_⟩
  have hx : ‖x.val‖=1 := by simpa only [WernerSphere, Metric.mem_sphere, dist_eq_norm, sub_zero] using x.property
  have hsum : (∑ i, Complex.normSq (gaussianCartesian (n+1) x.val i)) = 1 := by
    rw [← wernerEnergy_eq_sum]
    simp [wernerEnergy,hx]
  rw [← hsum]
  exact Finset.single_le_sum (fun i _ => Complex.normSq_nonneg _) (Finset.mem_univ 0)

private theorem covWeightedGaussian_energy_ae_pos (n : ℕ) :
    ∀ᵐ z ∂covWeightedGaussian n, 0 < wernerEnergy z := by
  rw [ae_iff]
  let S : Set (Fin (n+1) → ℂ) := {z | ¬0 < wernerEnergy z}
  have hs : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_wernerEnergy).compl
  change covWeightedGaussian n S = 0
  rw [covWeightedGaussian, WernerLHS.traceWeighted, withDensity_apply _ hs]
  rw [show (∫⁻ z in S, ENNReal.ofReal (wernerEnergy z / ((n+1:ℕ):ℝ)) ∂standardGaussian (n+1)) =
      ∫⁻ _z in S, 0 ∂standardGaussian (n+1) by
    apply setLIntegral_congr_fun hs
    intro z hz
    have h0 : wernerEnergy z = 0 := le_antisymm (le_of_not_gt hz) (wernerEnergy_nonneg z)
    change ENNReal.ofReal (wernerEnergy z / ((n+1:ℕ):ℝ)) = 0
    rw [h0, zero_div, ENNReal.ofReal_zero]]
  simp

/-- Exact single-axis overlap survival law for the actual trace-weighted
Gaussian sphere ensemble. -/
theorem covOriginOverlap_tail (n : ℕ) (t : ℝ) (ht : 0 ≤ t) (ht1 : t < 1) :
    wernerSpherePrior n {x | t ≤ covOriginOverlap x} = ENNReal.ofReal ((1-t)^n) := by
  let τ (i : Fin (n+1)) := if i=0 then t else 0
  let E : Set (Fin (n+1) → ℝ) := {x | ∀ i, τ i*(∑ j,x j) ≤ x i}
  have hE : MeasurableSet E := by
    change MeasurableSet {x : Fin (n+1) → ℝ | ∀ i, τ i*(∑ j,x j) ≤ x i}
    rw [setOf_forall]
    exact MeasurableSet.iInter (fun i => measurableSet_le
      (measurable_const.mul (Finset.measurable_sum _ (fun j _ => measurable_pi_apply j)))
      (measurable_pi_apply i))
  have hs : 1-t+∑ i, τ i=1 := by
    simp [τ]
  have hn (i : Fin (n+1)) : 0 ≤ τ i := by by_cases h : i=0 <;> simp [τ,h,ht]
  have hEtotal := covWeightedExp_sector n (1-t) τ (sub_pos.mpr ht1) hn hs
  have hset : MeasurableSet {x : WernerSphere (n+1) | t ≤ covOriginOverlap x} :=
    measurableSet_le measurable_const continuous_covOriginOverlap.measurable
  change (covWeightedGaussian n).map wernerDirection {x | t ≤ covOriginOverlap x} = _
  have hF : Measurable (fun z : Fin (n+1) → ℂ => fun i => Complex.normSq (z i)) :=
    Measurable.of_eval (fun i => measurable_covNormSq.comp (measurable_pi_apply i))
  change covWeightedExp n E = _ at hEtotal
  rw [Measure.map_apply measurable_wernerDirection hset, ← hEtotal, ← covWeightedGaussian_map,
    Measure.map_apply hF hE]
  apply measure_congr
  filter_upwards [covWeightedGaussian_energy_ae_pos n] with z hz
  have H := congrArg Complex.re (wernerEnergy_smul_sphereEntry z 0 0)
  simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, sphereEntry, covarianceEntry, Complex.mul_conj] at H
  change wernerEnergy z * covOriginOverlap (wernerDirection z) = Complex.normSq (z 0) at H
  apply propext
  change (t ≤ covOriginOverlap (wernerDirection z)) ↔
    ∀ i : Fin (n+1), τ i*(∑ j, Complex.normSq (z j)) ≤ Complex.normSq (z i)
  rw [← wernerEnergy_eq_sum]
  constructor
  · intro h i
    by_cases hi : i=0
    · subst i
      rw [show τ 0=t by simp [τ], ← H, mul_comm t]
      exact mul_le_mul_of_nonneg_left h hz.le
    · simp [τ,hi,Complex.normSq_nonneg]
  · intro h
    have h0 := h 0
    rw [show τ 0=t by simp [τ], ← H, mul_comm t] at h0
    exact le_of_not_gt (fun hbad => (not_lt_of_ge h0) (mul_lt_mul_of_pos_left hbad hz))

end WernerThreshold

namespace WernerThreshold
open MeasureTheory Set Filter
open scoped BigOperators ENNReal Interval

private theorem integral_complement_power (m : ℕ) (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    (∫ t in (0:ℝ)..x, ((m+1 : ℕ) : ℝ) * max (1-t) 0 ^ m) =
      1 - (1-x)^(m+1) := by
  have H : (∫ t in (0:ℝ)..x, ((m+1 : ℕ) : ℝ) * max (1-t) 0 ^ m) =
      ∫ t in (0:ℝ)..x, ((m+1 : ℕ) : ℝ) * (1-t)^m := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hx]
    intro t ht
    dsimp only
    rw [max_eq_left (sub_nonneg.mpr (ht.2.trans hx1))]
  rw [H, intervalIntegral.integral_const_mul]
  rw [show (∫ t in (0:ℝ)..x, (1-t)^m) =
      ∫ t in (1-x)..(1-0), t^m from intervalIntegral.integral_comp_sub_left _ _]
  rw [integral_pow]
  simp only [sub_zero, one_pow]
  field_simp <;> push_cast <;> ring

/-- All integer power moments of the complement of the overlap with a fixed
axis, under the actual trace-weighted sphere prior. -/
theorem covOriginOverlap_complement_moment (n m : ℕ) :
    (∫ x, (1-covOriginOverlap x)^(m+1) ∂wernerSpherePrior n) =
      (n:ℝ)/((n:ℝ)+(m:ℝ)+1) := by
  let μ := wernerSpherePrior n
  let f : WernerSphere (n+1) → ℝ := covOriginOverlap
  let g : ℝ → ℝ := fun t => ((m+1 : ℕ) : ℝ) * max (1-t) 0 ^ m
  let k : ℝ → ℝ := fun t => ((m+1 : ℕ) : ℝ) * (1-t)^(n+m)
  have hf : Continuous f := continuous_covOriginOverlap
  have hfn (x : WernerSphere (n+1)) : 0 ≤ f x := (covOriginOverlap_bounds x).1
  have hfb (x : WernerSphere (n+1)) : f x ≤ 1 := (covOriginOverlap_bounds x).2
  have hg : Continuous g := by unfold g; fun_prop
  have hgn (t : ℝ) : 0 ≤ g t := by unfold g; positivity
  have hk : Continuous k := by unfold k; fun_prop
  have hk_nn : ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 1), 0 ≤ k t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr ht.2) _)
  have hcomp := lintegral_comp_eq_lintegral_meas_le_mul (g := g) μ (Eventually.of_forall hfn)
    hf.measurable.aemeasurable (fun t _ => hg.intervalIntegrable _ _) (Eventually.of_forall hgn)
  have hc (x : WernerSphere (n+1)) : (∫ t in (0)..f x, g t) = 1-(1-f x)^(m+1) :=
    integral_complement_power m (f x) (hfn x) (hfb x)
  simp_rw [hc] at hcomp
  let w (t : ℝ) := μ {x | t ≤ f x} * ENNReal.ofReal (g t)
  have hrest : (∫⁻ t in Ioi (0:ℝ), w t) = ∫⁻ t in Ioc (0:ℝ) 1, w t := by
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioc]
    apply lintegral_congr
    intro t
    by_cases ht : 0<t
    · by_cases ht1 : t≤1
      · rw [indicator_of_mem (show t ∈ Ioi (0:ℝ) from ht), indicator_of_mem (show t ∈ Ioc (0:ℝ) 1 from ⟨ht,ht1⟩)]
      · have he : {x | t ≤ f x} = ∅ := by
          ext x
          exact iff_false_intro (fun h => ht1 (h.trans (hfb x)))
        rw [indicator_of_mem (show t ∈ Ioi (0:ℝ) from ht), indicator_of_notMem (fun h : t ∈ Ioc (0:ℝ) 1 => ht1 h.2)]
        simp [w,he]
    · rw [indicator_of_notMem (show t ∉ Ioi (0:ℝ) from ht), indicator_of_notMem (fun h : t ∈ Ioc (0:ℝ) 1 => ht h.1)]
  change (∫⁻ x, ENNReal.ofReal (1-(1-f x)^(m+1)) ∂μ) = ∫⁻ t in Ioi (0:ℝ), w t at hcomp
  rw [hrest] at hcomp
  have hEq : (∫⁻ t in Ioc (0:ℝ) 1, w t) = ∫⁻ t in Ioc (0:ℝ) 1, ENNReal.ofReal (k t) := by
    apply lintegral_congr_ae
    have hne : ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 1), t≠1 :=
      ae_restrict_of_ae (by rw [ae_iff]; simp)
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hne] with t ht hn
    have ht1 : t<1 := lt_of_le_of_ne ht.2 hn
    unfold w k g
    change wernerSpherePrior n {x | t ≤ covOriginOverlap x} *
      ENNReal.ofReal (((m+1:ℕ):ℝ)*max (1-t) 0^m) = _
    rw [covOriginOverlap_tail n t ht.1.le ht1, max_eq_left (sub_nonneg.mpr ht.2),
      ← ENNReal.ofReal_mul (pow_nonneg (sub_nonneg.mpr ht.2) _), pow_add]
    ring_nf
  rw [hEq] at hcomp
  have hkind : IntegrableOn k (Ioc (0:ℝ) 1) :=
    (hk.intervalIntegrable (0:ℝ) 1).1
  have hKI : (∫ t in Ioc (0:ℝ) 1, k t) = ((m+1:ℕ):ℝ)/((n+m+1:ℕ):ℝ) := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    unfold k
    rw [intervalIntegral.integral_const_mul]
    rw [show (∫ t in (0:ℝ)..1, (1-t)^(n+m)) =
        ∫ t in (1-1)..(1-0), t^(n+m) from intervalIntegral.integral_comp_sub_left _ _]
    rw [integral_pow]
    simp only [sub_self, sub_zero, one_pow, zero_pow (Nat.succ_ne_zero _), Nat.cast_succ]
    ring
  have hd : Integrable (fun x => 1-(1-f x)^(m+1)) μ :=
    (continuous_const.sub ((continuous_const.sub hf).pow _)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hdn : ∀ᵐ x ∂μ, 0 ≤ 1-(1-f x)^(m+1) := by
    apply Eventually.of_forall
    intro x
    apply sub_nonneg.mpr
    exact pow_le_one₀ (sub_nonneg.mpr (hfb x)) (sub_le_self _ (hfn x))
  rw [← ofReal_integral_eq_lintegral_ofReal hd hdn,
    ← ofReal_integral_eq_lintegral_ofReal hkind hk_nn, hKI] at hcomp
  have hPow : Integrable (fun x => (1-f x)^(m+1)) μ :=
    ((continuous_const.sub hf).pow _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hReal := congrArg ENNReal.toReal hcomp
  rw [ENNReal.toReal_ofReal (integral_nonneg_of_ae hdn), ENNReal.toReal_ofReal (by positivity),
    integral_sub (integrable_const _) hPow] at hReal
  rw [integral_const, probReal_univ, smul_eq_mul, one_mul] at hReal
  change (∫ x, (1-f x)^(m+1) ∂μ) = _
  rw [eq_sub_of_add_eq' (show ((m+1:ℕ):ℝ)/((n+m+1:ℕ):ℝ) + (∫ x, (1-f x)^(m+1) ∂μ) = 1 by linarith)]
  push_cast
  have hden : (n:ℝ)+(m:ℝ)+1 ≠ 0 := by positivity
  field_simp <;> ring

end WernerThreshold

namespace WernerThreshold
open MeasureTheory Set Filter
open scoped BigOperators ComplexConjugate ENNReal

noncomputable def covOriginWeight {n : ℕ} (x : WernerSphere (n+1)) : ℝ :=
  ((n+2 : ℕ) : ℝ)*(1-covOriginOverlap x)^((n+1)*n)

theorem continuous_covOriginWeight {n : ℕ} : Continuous (covOriginWeight (n := n)) :=
  continuous_const.mul ((continuous_const.sub continuous_covOriginOverlap).pow _)

theorem covOriginWeight_nonneg {n : ℕ} (x : WernerSphere (n+1)) : 0 ≤ covOriginWeight x :=
  mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr (covOriginOverlap_bounds x).2) _)

private theorem covOriginOverlap_power_pos (n p : ℕ) (hp : 0<p) :
    (∫ x, (1-covOriginOverlap x)^p ∂wernerSpherePrior n) = (n:ℝ)/((n:ℝ)+(p:ℝ)) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  simpa [Nat.cast_succ, add_assoc] using covOriginOverlap_complement_moment n m

theorem covOriginWeight_integral (n : ℕ) (hn : 0<n) :
    (∫ x, covOriginWeight x ∂wernerSpherePrior n) = 1 := by
  unfold covOriginWeight
  rw [integral_const_mul, covOriginOverlap_power_pos n _ (Nat.mul_pos (by omega) hn)]
  push_cast
  have H : (n:ℝ) + ((n:ℝ)+1)*(n:ℝ) = ((n:ℝ)+2)*(n:ℝ) := by ring
  rw [H]
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  have h2 : (0:ℝ) < (n:ℝ)+2 := by positivity
  field_simp <;> push_cast <;> ring

theorem covOriginWeight_firstMoment (n : ℕ) (hn : 0<n) :
    (∫ x, covOriginWeight x * covOriginOverlap x ∂wernerSpherePrior n) =
      (((n+1 : ℕ) : ℝ)^2)⁻¹ := by
  let f : WernerSphere (n+1) → ℝ := covOriginOverlap
  let p := (n+1)*n
  have hp : 0<p := Nat.mul_pos (by omega) hn
  have H (x : WernerSphere (n+1)) : covOriginWeight x * f x =
      ((n+2 : ℕ):ℝ) * ((1-f x)^p - (1-f x)^(p+1)) := by
    unfold covOriginWeight
    change ((n+2:ℕ):ℝ)*(1-f x)^p*f x = _
    rw [pow_succ]
    ring
  have hI (k : ℕ) : Integrable (fun x => (1-f x)^k) (wernerSpherePrior n) :=
    ((continuous_const.sub continuous_covOriginOverlap).pow k).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change (∫ x, covOriginWeight x * f x ∂wernerSpherePrior n) = _
  simp_rw [H]
  rw [integral_const_mul, integral_sub (hI p) (hI (p+1)),
    covOriginOverlap_power_pos n p hp, covOriginOverlap_power_pos n (p+1) (by omega)]
  unfold p
  push_cast
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  have h1 : (0:ℝ) < (n:ℝ)+1 := by positivity
  have h2 : (0:ℝ) < (n:ℝ)+2 := by positivity
  have hA : (n:ℝ) + ((n:ℝ)+1)*(n:ℝ) = ((n:ℝ)+2)*(n:ℝ) := by ring
  have hB : (n:ℝ) + (((n:ℝ)+1)*(n:ℝ)+1) = ((n:ℝ)+1)^2 := by ring
  rw [hA,hB]
  field_simp <;> ring <;> simp

end WernerThreshold

namespace WernerThreshold
open MeasureTheory Set Filter
open scoped BigOperators ComplexConjugate ENNReal Matrix

noncomputable def covOriginEntry (n : ℕ) (i j : Fin (n+1)) : ℂ :=
  ∫ x, (covOriginWeight x : ℂ) * sphereEntry i j x ∂wernerSpherePrior n

private theorem continuous_covOrigin_weightedEntry {n : ℕ} (i j : Fin (n+1)) :
    Continuous (fun x => (covOriginWeight x : ℂ) * sphereEntry i j x) :=
  (Complex.continuous_ofReal.comp continuous_covOriginWeight).mul (continuous_sphereEntry i j)

private theorem covSphere_integral_rotate {n : ℕ} (U : CSpace (n+1) ≃ₗᵢ[ℝ] CSpace (n+1))
    (f : WernerSphere (n+1) → ℂ) (hf : Continuous f) :
    (∫ x, f (wernerSphereRotate U x) ∂wernerSpherePrior n) = ∫ x, f x ∂wernerSpherePrior n := by
  rw [← integral_map (measurable_wernerSphereRotate U).aemeasurable hf.aestronglyMeasurable,
    wernerSpherePrior_rotation_invariant]

private noncomputable def covSignIsometry {d : ℕ} (i : Fin d) : CSpace d ≃ₗᵢ[ℝ] CSpace d :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun j =>
    if j=i then (LinearIsometryEquiv.neg ℝ : ℂ ≃ₗᵢ[ℝ] ℂ) else LinearIsometryEquiv.refl ℝ ℂ)

private theorem covSignIsometry_coord {d : ℕ} (i j : Fin d) (x : CSpace d) :
    (covSignIsometry i x) j = if j=i then -(x j) else x j := by
  unfold covSignIsometry
  simp only [LinearIsometryEquiv.piLpCongrRight_apply, PiLp.toLp_apply]
  split_ifs <;> rfl

private theorem covOriginWeight_sign_invariant {n : ℕ} (i : Fin (n+1)) (x : WernerSphere (n+1)) :
    covOriginWeight (wernerSphereRotate (covSignIsometry i) x) = covOriginWeight x := by
  unfold covOriginWeight covOriginOverlap
  change _ * (1-Complex.normSq (covSignIsometry i x.val 0))^_ =
    _ * (1-Complex.normSq (x.val 0))^_
  rw [covSignIsometry_coord]
  split_ifs <;> simp only [Complex.normSq_neg]

theorem covOriginEntry_offDiag (n : ℕ) (i j : Fin (n+1)) (hij : i≠j) :
    covOriginEntry n i j = 0 := by
  let U := covSignIsometry i
  let f : WernerSphere (n+1) → ℂ := fun x => (covOriginWeight x : ℂ)*sphereEntry i j x
  have H := covSphere_integral_rotate U f (continuous_covOrigin_weightedEntry i j)
  have Hf (x : WernerSphere (n+1)) : f (wernerSphereRotate U x) = -f x := by
    unfold f
    rw [show U = covSignIsometry i from rfl, covOriginWeight_sign_invariant]
    change (covOriginWeight x : ℂ) * (covSignIsometry i x.val i * conj (covSignIsometry i x.val j)) =
      -((covOriginWeight x : ℂ) * (x.val i * conj (x.val j)))
    rw [covSignIsometry_coord, covSignIsometry_coord, if_pos rfl, if_neg hij.symm]
    ring
  simp_rw [Hf, integral_neg] at H
  change (∫ x, f x ∂wernerSpherePrior n) = 0
  linear_combination -(1/2 : ℂ) * H

private noncomputable def covPermIsometry {d : ℕ} (e : Fin d ≃ Fin d) :
    CSpace d ≃ₗᵢ[ℝ] CSpace d :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℂ e

private theorem covPermIsometry_coord {d : ℕ} (e : Fin d ≃ Fin d) (j : Fin d) (x : CSpace d) :
    (covPermIsometry e x) j = x (e.symm j) := rfl

theorem covOriginEntry_diagonal_congr (n : ℕ) (i j : Fin (n+1)) (hi : i≠0) (hj : j≠0) :
    covOriginEntry n i i = covOriginEntry n j j := by
  let e := Equiv.swap i j
  let U := covPermIsometry e
  let f : WernerSphere (n+1) → ℂ := fun x => (covOriginWeight x : ℂ)*sphereEntry i i x
  have h0 : e.symm 0 = 0 := by simp [e, Equiv.swap_apply_of_ne_of_ne, hi.symm, hj.symm]
  have h1 : e.symm i = j := by simp [e]
  have H := covSphere_integral_rotate U f (continuous_covOrigin_weightedEntry i i)
  have Hf (x : WernerSphere (n+1)) : f (wernerSphereRotate U x) =
      (covOriginWeight x : ℂ)*sphereEntry j j x := by
    unfold f covOriginWeight covOriginOverlap
    change (_ * (1-Complex.normSq (covPermIsometry e x.val 0))^_ : ℝ) *
      (covPermIsometry e x.val i * conj (covPermIsometry e x.val i)) =
      (_ * (1-Complex.normSq (x.val 0))^_ : ℝ) * (x.val j * conj (x.val j))
    rw [covPermIsometry_coord, covPermIsometry_coord, h0, h1]
  simp_rw [Hf] at H
  exact H.symm

theorem covOriginEntry_diagonal_zero (n : ℕ) (hn : 0<n) :
    covOriginEntry n 0 0 = (((n+1 : ℕ) : ℂ)^2)⁻¹ := by
  have H := congrArg Complex.ofReal (covOriginWeight_firstMoment n hn)
  rw [← integral_complex_ofReal] at H
  unfold covOriginEntry
  simpa [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow, sphereEntry, covarianceEntry,
    covOriginOverlap, Complex.mul_conj] using H

theorem covOriginEntry_trace (n : ℕ) (hn : 0<n) : ∑ i, covOriginEntry n i i = 1 := by
  unfold covOriginEntry
  have hI (i : Fin (n+1)) :
      Integrable (fun x => (covOriginWeight x : ℂ) * sphereEntry i i x) (wernerSpherePrior n) :=
    (continuous_covOrigin_weightedEntry i i).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← integral_finset_sum _ (fun i _ => hI i)]
  simp_rw [← Finset.mul_sum]
  change (∫ x, (covOriginWeight x : ℂ) * (sphereState x).trace ∂wernerSpherePrior n) = _
  simp only [sphereState_trace, mul_one, integral_complex_ofReal, covOriginWeight_integral n hn,
    Complex.ofReal_one]

theorem covOriginEntry_diagonal_other (n : ℕ) (hn : 0<n) (i : Fin (n+1)) (hi : i≠0) :
    covOriginEntry n i i = ((n+2 : ℕ) : ℂ) / (((n+1 : ℕ) : ℂ)^2) := by
  have H := covOriginEntry_trace n hn
  rw [Fin.sum_univ_succ, covOriginEntry_diagonal_zero n hn] at H
  have hsum : (∑ j : Fin n, covOriginEntry n j.succ j.succ) = (n:ℂ)*covOriginEntry n i i := by
    simp_rw [covOriginEntry_diagonal_congr n _ i (Fin.succ_ne_zero _) hi]
    simp
  rw [hsum] at H
  have hn0 : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hn1 : ((n+1:ℕ):ℂ) ≠ 0 := by exact_mod_cast (show n+1≠0 by omega)
  have hsolve : (n:ℂ)*covOriginEntry n i i = (n:ℂ) * (((n+2:ℕ):ℂ) / (((n+1:ℕ):ℂ)^2)) := by
    rw [eq_sub_of_add_eq' H]
    have hn1' : (n:ℂ)+1 ≠ 0 := by exact_mod_cast (show n+1≠0 by omega)
    push_cast
    field_simp [hn1'] <;> ring
  exact mul_left_cancel₀ hn0 hsolve

theorem covOriginEntry_matrix (n : ℕ) (hn : 0<n) (i j : Fin (n+1)) :
    covOriginEntry n i j =
      ((n+2 : ℕ) : ℂ) / (((n+1 : ℕ) : ℂ)^2) * (if i=j then 1 else 0) -
      (((n+1 : ℕ) : ℂ))⁻¹ * (if i=0 ∧ j=0 then 1 else 0) := by
  by_cases h : i=j
  · subst j
    by_cases hi : i=0
    · subst i
      rw [covOriginEntry_diagonal_zero n hn]
      have hn1 : ((n+1:ℕ):ℂ) ≠ 0 := by exact_mod_cast (show n+1≠0 by omega)
      simp only [if_true, eq_self_iff_true, and_self, mul_one]
      have hn1' : (n:ℂ)+1 ≠ 0 := by exact_mod_cast (show n+1≠0 by omega)
      push_cast
      field_simp [hn1'] <;> ring
    · simp [hi, covOriginEntry_diagonal_other n hn i hi]
  · rw [covOriginEntry_offDiag n i j h]
    simp [h, show ¬(i=0 ∧ j=0) from fun H => h (H.1.trans H.2.symm)]

end WernerThreshold

namespace WernerThreshold
open MeasureTheory Set Filter
open scoped BigOperators ComplexConjugate ComplexInnerProductSpace ENNReal Matrix

/-- Squared overlap of two unit ray representatives. -/
noncomputable def covariantOverlap {d : ℕ} (u x : WernerSphere d) : ℝ :=
  Complex.normSq ⟪u.val,x.val⟫

noncomputable def covariantResponseWeight {n : ℕ} (u x : WernerSphere (n+1)) : ℝ :=
  ((n+2 : ℕ):ℝ)*(1-covariantOverlap u x)^((n+1)*n)

theorem continuous_covariantOverlap {d : ℕ} :
    Continuous (fun (p : WernerSphere d × WernerSphere d) => covariantOverlap p.1 p.2) := by
  have h : Continuous (fun z : ℂ => ‖z‖^2) := by fun_prop
  simp only [Complex.sq_norm] at h
  exact h.comp ((continuous_subtype_val.comp continuous_fst).inner (continuous_subtype_val.comp continuous_snd))

theorem continuous_covariantResponseWeight {n : ℕ} :
    Continuous (fun (p : WernerSphere (n+1) × WernerSphere (n+1)) => covariantResponseWeight p.1 p.2) :=
  continuous_const.mul ((continuous_const.sub continuous_covariantOverlap).pow _)

private theorem covSphere_unit {d : ℕ} (x : WernerSphere d) : ‖x.val‖=1 := by
  simpa only [WernerSphere, Metric.mem_sphere, dist_eq_norm, sub_zero] using x.property

private noncomputable def covBasisReal {d : ℕ} (b : OrthonormalBasis (Fin d) ℂ (CSpace d)) :
    CSpace d ≃ₗᵢ[ℝ] CSpace d :=
  { b.repr.toLinearEquiv.restrictScalars ℝ with norm_map' := b.repr.norm_map }

private theorem covOverlap_vs_origin {n : ℕ} (u x : WernerSphere (n+1))
    (b : OrthonormalBasis (Fin (n+1)) ℂ (CSpace (n+1))) (hb : b 0 = u.val) :
    covariantOverlap u x = covOriginOverlap (wernerSphereRotate (covBasisReal b) x) := by
  unfold covariantOverlap covOriginOverlap
  change Complex.normSq ⟪u.val,x.val⟫ = Complex.normSq (b.repr x.val 0)
  rw [b.repr_apply_apply,hb]

private theorem covWeight_vs_origin {n : ℕ} (u x : WernerSphere (n+1))
    (b : OrthonormalBasis (Fin (n+1)) ℂ (CSpace (n+1))) (hb : b 0 = u.val) :
    covariantResponseWeight u x = covOriginWeight (wernerSphereRotate (covBasisReal b) x) := by
  unfold covariantResponseWeight covOriginWeight
  rw [covOverlap_vs_origin u x b hb]

theorem covariantResponseWeight_nonneg {n : ℕ} (u x : WernerSphere (n+1)) :
    0 ≤ covariantResponseWeight u x := by
  obtain ⟨b,hb⟩ := exists_basis_first u.val (covSphere_unit u)
  rw [covWeight_vs_origin u x b hb]
  exact covOriginWeight_nonneg _

private theorem covIntegral_rotate_real {n : ℕ} (U : CSpace (n+1) ≃ₗᵢ[ℝ] CSpace (n+1))
    (f : WernerSphere (n+1) → ℝ) (hf : Continuous f) :
    (∫ x, f (wernerSphereRotate U x) ∂wernerSpherePrior n) = ∫ x, f x ∂wernerSpherePrior n := by
  rw [← integral_map (measurable_wernerSphereRotate U).aemeasurable hf.aestronglyMeasurable,
    wernerSpherePrior_rotation_invariant]

/-- Equation (14) is a probability response for each fixed hidden ray. -/
theorem covariantResponseWeight_normalized (n : ℕ) (hn : 0<n) (u : WernerSphere (n+1)) :
    (∫ x, covariantResponseWeight u x ∂wernerSpherePrior n) = 1 := by
  obtain ⟨b,hb⟩ := exists_basis_first u.val (covSphere_unit u)
  simp_rw [covWeight_vs_origin u _ b hb]
  rw [covIntegral_rotate_real _ _ continuous_covOriginWeight, covOriginWeight_integral n hn]

theorem covariantResponseWeight_firstMoment (n : ℕ) (hn : 0<n) (u : WernerSphere (n+1)) :
    (∫ x, covariantResponseWeight u x * covariantOverlap u x ∂wernerSpherePrior n) =
      (((n+1 : ℕ):ℝ)^2)⁻¹ := by
  obtain ⟨b,hb⟩ := exists_basis_first u.val (covSphere_unit u)
  simp_rw [covWeight_vs_origin u _ b hb, covOverlap_vs_origin u _ b hb]
  rw [covIntegral_rotate_real _ (fun x => covOriginWeight x * covOriginOverlap x)
    (continuous_covOriginWeight.mul continuous_covOriginOverlap), covOriginWeight_firstMoment n hn]

private theorem covRotate_inverse {d : ℕ} (U : CSpace d ≃ₗᵢ[ℝ] CSpace d) (x : WernerSphere d) :
    wernerSphereRotate U (wernerSphereRotate U.symm x) = x :=
  Subtype.ext (U.apply_symm_apply x.val)

private theorem covBasis_inverse_expansion {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℂ (CSpace d)) (x : CSpace d) (i : Fin d) :
    (b.repr.symm x) i = ∑ k, x k * b k i := by
  have H := congrArg (fun z : CSpace d => gaussianCartesian d z i) (b.sum_repr_symm x)
  change gaussianCartesian d (∑ k, x k • b k) i = (b.repr.symm x) i at H
  rw [← H, map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl (fun k _ => rfl)

private theorem covBasis_rowCompleteness {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℂ (CSpace d)) (i j : Fin d) :
    (∑ k, b k i * conj (b k j)) = if i=j then 1 else 0 := by
  have H := b.sum_inner_mul_inner (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  simpa [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right, PiLp.single_apply,
    eq_comm] using H

private theorem covBasis_sphereEntry {d : ℕ} (b : OrthonormalBasis (Fin d) ℂ (CSpace d))
    (x : WernerSphere d) (i j : Fin d) :
    sphereEntry i j (wernerSphereRotate (covBasisReal b).symm x) =
      ∑ k, ∑ l, (b k i * conj (b l j)) * sphereEntry k l x := by
  change (b.repr.symm x.val i * conj (b.repr.symm x.val j)) = _
  simp only [covBasis_inverse_expansion, map_sum, map_mul]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  change (x.val k * b k i) * (conj (x.val l) * conj (b l j)) =
    (b k i * conj (b l j)) * (x.val k * conj (x.val l))
  ring

private theorem covBasis_integrated_entry {n : ℕ}
    (b : OrthonormalBasis (Fin (n+1)) ℂ (CSpace (n+1))) (i j : Fin (n+1)) :
    (∫ x, (covOriginWeight x : ℂ) * sphereEntry i j (wernerSphereRotate (covBasisReal b).symm x)
      ∂wernerSpherePrior n) =
      ∑ k, ∑ l, (b k i * conj (b l j)) * covOriginEntry n k l := by
  have he (x : WernerSphere (n+1)) :
      (covOriginWeight x : ℂ) * sphereEntry i j (wernerSphereRotate (covBasisReal b).symm x) =
      ∑ k, ∑ l, (b k i * conj (b l j)) * ((covOriginWeight x : ℂ) * sphereEntry k l x) := by
    rw [covBasis_sphereEntry, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    ring
  simp_rw [he]
  have hI (k l : Fin (n+1)) : Integrable
      (fun x => (b k i * conj (b l j)) * ((covOriginWeight x : ℂ)*sphereEntry k l x))
      (wernerSpherePrior n) :=
    ((continuous_covOrigin_weightedEntry k l).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul _
  rw [integral_finset_sum _ (fun k _ => integrable_finset_sum _ (fun l _ => hI k l))]
  apply Finset.sum_congr rfl
  intro k _
  rw [integral_finset_sum _ (fun l _ => hI k l)]
  simp only [covOriginEntry, integral_const_mul]

/-- Exact full matrix moment of the covariant response Eq. (14), not just
the mean overlap. Hence it reproduces the normalized conditional state. -/
theorem covariantResponse_matrixMoment (n : ℕ) (hn : 0<n) (u : WernerSphere (n+1))
    (i j : Fin (n+1)) :
    (∫ x, (covariantResponseWeight u x : ℂ)*sphereEntry i j x ∂wernerSpherePrior n) =
      ((n+2 : ℕ):ℂ) / (((n+1 : ℕ):ℂ)^2) * (if i=j then 1 else 0) -
      (((n+1 : ℕ):ℂ))⁻¹ * sphereEntry i j u := by
  obtain ⟨b,hb⟩ := exists_basis_first u.val (covSphere_unit u)
  let U := covBasisReal b
  let f : WernerSphere (n+1) → ℂ := fun x => (covariantResponseWeight u x : ℂ)*sphereEntry i j x
  have hf : Continuous f :=
    (Complex.continuous_ofReal.comp (continuous_covariantResponseWeight.comp
      (continuous_const.prodMk continuous_id))).mul (continuous_sphereEntry i j)
  change (∫ x, f x ∂wernerSpherePrior n) = _
  rw [← covSphere_integral_rotate U.symm f hf]
  have Hr (x : WernerSphere (n+1)) : f (wernerSphereRotate U.symm x) =
      (covOriginWeight x : ℂ)*sphereEntry i j (wernerSphereRotate U.symm x) := by
    unfold f
    rw [covWeight_vs_origin u _ b hb, show covBasisReal b = U from rfl, covRotate_inverse]
  simp_rw [Hr]
  change (∫ x, (covOriginWeight x : ℂ)*sphereEntry i j (wernerSphereRotate (covBasisReal b).symm x)
    ∂wernerSpherePrior n) = _
  rw [covBasis_integrated_entry]
  simp_rw [covOriginEntry_matrix n hn, mul_sub, Finset.sum_sub_distrib]
  let c : ℂ := ((n+2:ℕ):ℂ) / (((n+1:ℕ):ℂ)^2)
  let k : ℂ := (((n+1:ℕ):ℂ))⁻¹
  have hDiag :
      (∑ a : Fin (n+1), ∑ l, (b a i * conj (b l j)) * (c * (if a=l then 1 else 0))) =
      c * (if i=j then 1 else 0) := by
    calc
      _ = ∑ a : Fin (n+1), c * (b a i * conj (b a j)) := by
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.sum_eq_single a]
        · simp; ring
        · intro l _ hl
          simp [hl.symm]
        · simp
      _ = _ := by rw [← Finset.mul_sum, covBasis_rowCompleteness]
  have hRay :
      (∑ a : Fin (n+1), ∑ l, (b a i * conj (b l j)) * (k * (if a=0 ∧ l=0 then 1 else 0))) =
      k * sphereEntry i j u := by
    rw [Finset.sum_eq_single (0:Fin (n+1))]
    · rw [Finset.sum_eq_single (0:Fin (n+1))]
      · simp only [eq_self_iff_true, and_self, if_true, mul_one, hb]
        unfold sphereEntry covarianceEntry
        change (u.val i * conj (u.val j))*k = k*(u.val i * conj (u.val j))
        ring
      · intro l _ hl
        simp [hl]
      · simp
    · intro a _ ha
      simp [ha]
    · simp
  change (((∑ a : Fin (n+1), ∑ l, (b a i * conj (b l j)) * (c * (if a=l then 1 else 0))) -
      ∑ a : Fin (n+1), ∑ l, (b a i * conj (b l j)) * (k * (if a=0 ∧ l=0 then 1 else 0)))) =
      c*(if i=j then 1 else 0)-k*sphereEntry i j u
  rw [hDiag,hRay]

theorem covariantOverlap_symm {d : ℕ} (u x : WernerSphere d) :
    covariantOverlap u x = covariantOverlap x u := by
  unfold covariantOverlap
  rw [← inner_conj_symm, Complex.normSq_conj]

theorem covariantResponseWeight_symm {n : ℕ} (u x : WernerSphere (n+1)) :
    covariantResponseWeight u x = covariantResponseWeight x u := by
  unfold covariantResponseWeight
  rw [covariantOverlap_symm]

open ProbabilityTheory
open scoped MeasureTheory

/-- The covariant response Eq. (14) as an actual measurable conditional law
from hidden rays to recorded outcome rays. -/
noncomputable def covariantResponseKernel (n : ℕ) :
    Kernel (WernerSphere (n+1)) (WernerSphere (n+1)) where
  toFun u := (wernerSpherePrior n).withDensity (fun x => ENNReal.ofReal (covariantResponseWeight u x))
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro S hS
    have h : Measurable (fun x : WernerSphere (n+1) => ∫⁻ y,
        ENNReal.ofReal (covariantResponseWeight x y) ∂(wernerSpherePrior n).restrict S) :=
      Measurable.lintegral_prod_right' (ν := (wernerSpherePrior n).restrict S)
        continuous_covariantResponseWeight.measurable.ennreal_ofReal
    convert h using 1
    funext x
    exact withDensity_apply _ hS

@[simp] theorem covariantResponseKernel_apply (n : ℕ) (u : WernerSphere (n+1)) :
    covariantResponseKernel n u =
      (wernerSpherePrior n).withDensity (fun y => ENNReal.ofReal (covariantResponseWeight u y)) := rfl

private theorem continuous_covariantResponseWeight_right {n : ℕ} (u : WernerSphere (n+1)) :
    Continuous (fun y : WernerSphere (n+1) => covariantResponseWeight u y) := by
  have hN : Continuous (fun z : ℂ => Complex.normSq z) := by
    have h : Continuous (fun z : ℂ => ‖z‖^2) := by fun_prop
    simpa only [Complex.sq_norm] using h
  have h : Continuous (fun y : WernerSphere (n+1) => covariantOverlap u y) :=
    hN.comp (continuous_const.inner continuous_subtype_val)
  exact continuous_const.mul ((continuous_const.sub h).pow _)

private theorem covDensity_probability (n : ℕ) (hn : 0<n) (x : WernerSphere (n+1)) :
    IsProbabilityMeasure ((wernerSpherePrior n).withDensity
      (fun y => ENNReal.ofReal (covariantResponseWeight x y))) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hC := continuous_covariantResponseWeight_right x
  have hi := hC.integrable_of_hasCompactSupport (μ := wernerSpherePrior n)
    (HasCompactSupport.of_compactSpace _)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (covariantResponseWeight_nonneg x)),
    covariantResponseWeight_normalized n hn x, ENNReal.ofReal_one]

theorem covariantResponseKernel_probability (n : ℕ) (hn : 0<n) :
    IsMarkovKernel (covariantResponseKernel n) :=
  IsMarkovKernel.mk (fun x => (covariantResponseKernel_apply n x).symm ▸ covDensity_probability n hn x)

theorem covariantResponseKernel_real (n : ℕ) (u : WernerSphere (n+1))
    (S : Set (WernerSphere (n+1))) (hS : MeasurableSet S) :
    (covariantResponseKernel n u S).toReal = ∫ x in S, covariantResponseWeight u x ∂wernerSpherePrior n := by
  rw [covariantResponseKernel_apply, withDensity_apply _ hS]
  have hC := continuous_covariantResponseWeight_right u
  have hi := hC.integrable_of_hasCompactSupport
    (μ := (wernerSpherePrior n).restrict S) (HasCompactSupport.of_compactSpace _)
  have he : ∀ᵐ x ∂(wernerSpherePrior n).restrict S, 0 ≤ covariantResponseWeight u x :=
    Eventually.of_forall (covariantResponseWeight_nonneg u)
  rw [← ofReal_integral_eq_lintegral_ofReal hi he,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae he)]

/-- The Markov response reproduces the covariant assemblage as an entrywise
identity on every measurable outcome event, not just for rays pointwise. -/
theorem covariantResponse_eventMoment (n : ℕ) (hn : 0<n)
    (S : Set (WernerSphere (n+1))) (hS : MeasurableSet S) (i j : Fin (n+1)) :
    (∫ r, (covariantResponseKernel n r S).toReal • sphereEntry i j r ∂wernerSpherePrior n) =
      ((n+2 : ℕ):ℂ) / (((n+1 : ℕ):ℂ)^2) *
        (if i=j then 1 else 0) * ((wernerSpherePrior n).real S : ℂ) -
      (((n+1 : ℕ):ℂ))⁻¹ * (∫ u in S, sphereEntry i j u ∂wernerSpherePrior n) := by
  let μ := wernerSpherePrior n
  let ν := μ.restrict S
  let f : WernerSphere (n+1) × WernerSphere (n+1) → ℂ := fun p =>
    (covariantResponseWeight p.1 p.2 : ℂ)*sphereEntry i j p.1
  have hC : Continuous f :=
    (Complex.continuous_ofReal.comp continuous_covariantResponseWeight).mul
      ((continuous_sphereEntry i j).comp continuous_fst)
  have hI : Integrable f (μ.prod ν) :=
    hC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hwt (r : WernerSphere (n+1)) :
      (covariantResponseKernel n r S).toReal • sphereEntry i j r =
      ∫ u, f (r,u) ∂ν := by
    rw [covariantResponseKernel_real n r S hS, Complex.real_smul,
      ← integral_complex_ofReal, ← integral_mul_const]
  simp_rw [hwt]
  rw [← integral_prod f hI, integral_prod_symm f hI]
  have H (u : WernerSphere (n+1)) : (∫ r, f (r,u) ∂μ) =
      ((n+2 : ℕ):ℂ) / (((n+1 : ℕ):ℂ)^2) * (if i=j then 1 else 0) -
      (((n+1 : ℕ):ℂ))⁻¹ * sphereEntry i j u := by
    unfold f
    simp only [covariantResponseWeight_symm _ u]
    exact covariantResponse_matrixMoment n hn u i j
  simp_rw [H]
  have hJ : Integrable (sphereEntry i j) ν :=
    (continuous_sphereEntry i j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_sub (integrable_const _) (hJ.const_mul _), integral_const, integral_const_mul]
  change (ν.real univ : ℝ) • _ - _ = _
  have hm : ν.real univ = μ.real S := by
    unfold ν Measure.real
    rw [Measure.restrict_apply_univ]
  rw [hm, Complex.real_smul]
  ring

end WernerThreshold
