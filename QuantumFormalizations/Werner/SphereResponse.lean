module

public import Mathlib.MeasureTheory.Function.LocallyIntegrable

public import QuantumFormalizations.Werner.PhysicalSeed
public import QuantumFormalizations.Werner.TraceWeight
public import QuantumFormalizations.Werner.CompactLHS

@[expose] public section

noncomputable section


namespace WernerThreshold
open MeasureTheory Set
open scoped ENNReal BigOperators ComplexConjugate

instance cspaceMeasurable (d : ℕ) : MeasurableSpace (CSpace d) := borel _
instance cspaceBorel (d : ℕ) : BorelSpace (CSpace d) := ⟨rfl⟩

abbrev WernerSphere (d : ℕ) := Metric.sphere (0 : CSpace d) 1

noncomputable def wernerSphereBase {n : ℕ} : WernerSphere (n+1) :=
  ⟨EuclideanSpace.single 0 1, by simp [Metric.mem_sphere, dist_eq_norm]⟩

noncomputable def wernerDirection {n : ℕ} (z : Fin (n+1) → ℂ) : WernerSphere (n+1) :=
  let x := (gaussianCartesian (n+1)).symm z
  if hx : x = 0 then wernerSphereBase else
    ⟨(‖x‖ : ℝ)⁻¹ • x, by
      rw [Metric.mem_sphere, dist_eq_norm, sub_zero, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)⟩

theorem measurable_wernerDirection {n : ℕ} :
    Measurable (wernerDirection (n := n)) := by
  apply Measurable.subtype_mk
  let e := (gaussianCartesian (n+1)).symm
  have hm : Measurable (fun z => if e z = 0 then (wernerSphereBase (n := n)).val
      else (‖e z‖ : ℝ)⁻¹ • e z) :=
    measurable_const.ite (e.continuous.measurable (measurableSet_singleton (0 : CSpace (n+1))))
      ((e.continuous.measurable.norm.inv).smul e.continuous.measurable)
  convert hm using 1
  funext z
  change (↑(dite (e z=0) (fun _ => wernerSphereBase) (fun h => ⟨(‖e z‖ : ℝ)⁻¹ • e z, _⟩)) :
    CSpace (n+1)) = _
  split <;> rfl

noncomputable def sphereEntry {d : ℕ} (i j : Fin d) (x : WernerSphere d) : ℂ :=
  covarianceEntry i j (gaussianCartesian d (x : CSpace d))

theorem continuous_sphereEntry {d : ℕ} (i j : Fin d) :
    Continuous (sphereEntry i j) := by
  unfold sphereEntry covarianceEntry
  apply Continuous.mul
  · exact (continuous_apply i).comp ((gaussianCartesian d).continuous.comp continuous_subtype_val)
  · exact Complex.continuous_conj.comp
      ((continuous_apply j).comp ((gaussianCartesian d).continuous.comp continuous_subtype_val))

noncomputable def wernerEnergy {d : ℕ} (z : Fin d → ℂ) : ℝ :=
  ‖(gaussianCartesian d).symm z‖ ^ 2

theorem measurable_wernerEnergy {d : ℕ} : Measurable (wernerEnergy (d := d)) :=
  ((gaussianCartesian d).symm.continuous.measurable.norm).pow_const 2

theorem wernerEnergy_nonneg {d : ℕ} (z : Fin d → ℂ) : 0 ≤ wernerEnergy z := sq_nonneg _

set_option maxHeartbeats 1000000 in
theorem wernerEnergy_smul_sphereEntry {n : ℕ} (z : Fin (n+1) → ℂ) (i j : Fin (n+1)) :
    wernerEnergy z • sphereEntry i j (wernerDirection z) = covarianceEntry i j z := by
  let x := (gaussianCartesian (n+1)).symm z
  have hz : gaussianCartesian (n+1) x = z := (gaussianCartesian (n+1)).apply_symm_apply z
  by_cases hx : x = 0
  · have hzero : z = 0 := by rw [← hz, hx, map_zero]
    unfold wernerEnergy
    change (‖x‖ ^ 2 : ℝ) • _ = _
    simp [hx, hzero, covarianceEntry]
  · have hne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have hdir : (wernerDirection z).val = (‖x‖ : ℝ)⁻¹ • x := by
      simp [wernerDirection, ← show x = (gaussianCartesian (n+1)).symm z from rfl, hx]
    rw [sphereEntry, hdir, map_smul, hz]
    change (‖x‖ ^ 2 : ℝ) • _ = _
    simp only [covarianceEntry, Pi.smul_apply, Complex.real_smul,
      map_mul, Complex.conj_ofReal]
    have he : ((‖x‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hne
    push_cast
    field_simp <;> ring

theorem wernerEnergy_eq_sum {d : ℕ} (z : Fin d → ℂ) :
    wernerEnergy z = ∑ i, Complex.normSq (z i) := by
  rw [wernerEnergy, PiLp.norm_sq_eq_of_L2]
  simp only [Complex.sq_norm]
  rfl

theorem integrable_wernerEnergy {d : ℕ} : Integrable (wernerEnergy (d := d)) (standardGaussian d) := by
  convert (integrable_finset_sum (Finset.univ : Finset (Fin d))
    (fun i _ => standardGaussian_integrable_energy i)) using 1
  funext z
  exact wernerEnergy_eq_sum z

theorem mean_wernerEnergy {d : ℕ} :
    (∫ z, wernerEnergy z ∂standardGaussian d) = (d : ℝ) := by
  simp_rw [wernerEnergy_eq_sum]
  rw [integral_finset_sum _ (fun i _ => standardGaussian_integrable_energy i)]
  simp [standardGaussian_energy_mean]

noncomputable def pushWeightedSphere {n : ℕ} (μ : Measure (Fin (n+1) → ℂ)) :
    Measure (WernerSphere (n+1)) :=
  (WernerLHS.traceWeighted μ wernerEnergy ((n+1 : ℕ) : ℝ)).map wernerDirection

noncomputable def wernerSpherePrior (n : ℕ) : Measure (WernerSphere (n+1)) :=
  pushWeightedSphere (standardGaussian (n+1))

instance wernerSpherePrior_probability (n : ℕ) : IsProbabilityMeasure (wernerSpherePrior n) := by
  have hd : (0 : ℝ) < ((n+1 : ℕ) : ℝ) := by positivity
  letI := WernerLHS.traceWeighted_probability (standardGaussian (n+1)) wernerEnergy _ hd
    wernerEnergy_nonneg integrable_wernerEnergy mean_wernerEnergy
  constructor
  unfold wernerSpherePrior pushWeightedSphere
  rw [Measure.map_apply measurable_wernerDirection MeasurableSet.univ, preimage_univ, measure_univ]

theorem pushWeightedSphere_integral_entry {n : ℕ} (μ : Measure (Fin (n+1) → ℂ))
    (i j : Fin (n+1)) :
    (∫ x, sphereEntry i j x ∂pushWeightedSphere μ) =
      (((n+1 : ℕ) : ℝ)⁻¹ : ℝ) • (∫ z, covarianceEntry i j z ∂μ) := by
  have hd : (0 : ℝ) < ((n+1 : ℕ) : ℝ) := by positivity
  unfold pushWeightedSphere WernerLHS.traceWeighted
  rw [integral_map measurable_wernerDirection.aemeasurable
    (continuous_sphereEntry i j).aestronglyMeasurable]
  rw [integral_withDensity_eq_integral_toReal_smul
    ((measurable_wernerEnergy.div_const _).ennreal_ofReal)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_smul]
  apply integral_congr_ae
  filter_upwards [] with z
  rw [ENNReal.toReal_ofReal (div_nonneg (wernerEnergy_nonneg z) hd.le), div_eq_inv_mul,
    ← smul_smul, wernerEnergy_smul_sphereEntry]

noncomputable def labelSphereJoint {n : ℕ} {L : Type*} [Fintype L] [MeasurableSpace L]
    (w : L → ℝ≥0∞) (μ : L → Measure (Fin (n+1) → ℂ)) :
    Measure (WernerSphere (n+1) × L) :=
  ∑ a, w a • (pushWeightedSphere (μ a)).map (fun x => (x,a))

theorem pushWeightedSphere_sum {n : ℕ} {L : Type*} (s : Finset L)
    (w : L → ℝ≥0∞) (μ : L → Measure (Fin (n+1) → ℂ)) :
    pushWeightedSphere (∑ a ∈ s, w a • μ a) = ∑ a ∈ s, w a • pushWeightedSphere (μ a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pushWeightedSphere, WernerLHS.traceWeighted]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    unfold pushWeightedSphere WernerLHS.traceWeighted
    rw [withDensity_add_measure, withDensity_smul_measure, Measure.map_add _ _ measurable_wernerDirection,
      Measure.map_smul _ measurable_wernerDirection.aemeasurable]

theorem labelSphereJoint_fst {n : ℕ} {L : Type*} [Fintype L] [MeasurableSpace L]
    (w : L → ℝ≥0∞) (μ : L → Measure (Fin (n+1) → ℂ))
    (hμ : ∑ a, w a • μ a = standardGaussian (n+1)) :
    (labelSphereJoint w μ).fst = wernerSpherePrior n := by
  have ht := pushWeightedSphere_sum Finset.univ w μ
  rw [hμ] at ht
  ext s hs
  change (labelSphereJoint w μ).map Prod.fst s = _
  rw [Measure.map_apply measurable_fst hs, labelSphereJoint, Measure.finset_sum_apply,
    wernerSpherePrior, ht, Measure.finset_sum_apply]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Measure.smul_apply]
  rw [Measure.map_apply (show Measurable (fun x : WernerSphere (n+1) => (x,a)) from measurable_id.prodMk measurable_const) (measurable_fst hs)]
  rfl

theorem continuous_sphereEntry_label {n : ℕ} {L : Type*}
    [TopologicalSpace L] [DiscreteTopology L] [DecidableEq L]
    (a : L) (i j : Fin (n+1)) :
    Continuous (fun (x : WernerSphere (n+1) × L) =>
      if x.2=a then sphereEntry i j x.1 else 0) := by
  have hc : Continuous (fun b : L => if b=a then (1:ℂ) else 0) := continuous_of_discreteTopology
  simpa only [Function.comp_def, Pi.mul_def, ite_mul, one_mul, zero_mul] using
    (hc.comp continuous_snd).mul ((continuous_sphereEntry i j).comp continuous_fst)

instance wernerSphereCompact (d : ℕ) : CompactSpace (WernerSphere d) :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : CSpace d) 1)

theorem labelSphereJoint_probability {n : ℕ} {L : Type*} [Fintype L] [MeasurableSpace L]
    (w : L → ℝ≥0∞) (μ : L → Measure (Fin (n+1) → ℂ))
    (hμ : ∑ a, w a • μ a = standardGaussian (n+1)) :
    IsProbabilityMeasure (labelSphereJoint w μ) := by
  have hf := congrArg (fun ν : Measure (WernerSphere (n+1)) => ν univ)
    (labelSphereJoint_fst w μ hμ)
  change (labelSphereJoint w μ).map Prod.fst univ = wernerSpherePrior n univ at hf
  rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ,
    show wernerSpherePrior n univ = 1 from measure_univ] at hf
  exact ⟨hf⟩

theorem labelSphereJoint_entry {n : ℕ} {L : Type*} [Fintype L] [MeasurableSpace L]
    [TopologicalSpace L] [DiscreteTopology L] [BorelSpace L] [DecidableEq L]
    (w : L → ℝ≥0∞) (μ : L → Measure (Fin (n+1) → ℂ))
    (hμ : ∑ a, w a • μ a = standardGaussian (n+1))
    (a : L) (i j : Fin (n+1)) :
    (∫ x : WernerSphere (n+1) × L, (if x.2=a then sphereEntry i j x.1 else 0)
      ∂labelSphereJoint w μ) =
      (w a).toReal • ((((n+1 : ℕ) : ℝ)⁻¹ : ℝ) • ∫ z, covarianceEntry i j z ∂μ a) := by
  letI : IsProbabilityMeasure (labelSphereJoint w μ) := labelSphereJoint_probability w μ hμ
  let f := fun x : WernerSphere (n+1) × L => if x.2=a then sphereEntry i j x.1 else 0
  have hfc : Continuous f := continuous_sphereEntry_label a i j
  have hfi : Integrable f (labelSphereJoint w μ) := hfc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace f)
  have hdom (b : L) : w b • (pushWeightedSphere (μ b)).map (fun x => (x,b)) ≤
      labelSphereJoint w μ := by
    unfold labelSphereJoint
    refine Measure.le_iff.mpr (fun T hT => ?_)
    rw [Measure.finset_sum_apply]
    exact Finset.single_le_sum (f := fun y => (w y • (pushWeightedSphere (μ y)).map (fun x => (x,y))) T)
      (fun _ _ => bot_le) (Finset.mem_univ b)
  have hm (b : L) : Integrable f (w b • (pushWeightedSphere (μ b)).map (fun x => (x,b))) :=
    hfi.mono_measure (hdom b)
  change (∫ x, f x ∂labelSphereJoint w μ) = _
  unfold labelSphereJoint
  rw [integral_finset_sum_measure (fun b _ => hm b), Finset.sum_eq_single a]
  · rw [integral_smul_measure, integral_map (show Measurable (fun x : WernerSphere (n+1) => (x,a)) from measurable_id.prodMk measurable_const).aemeasurable
      hfc.aestronglyMeasurable]
    simp only [f, if_true]
    rw [pushWeightedSphere_integral_entry]
  · intro b _ hb
    rw [integral_smul_measure, integral_map (show Measurable (fun x : WernerSphere (n+1) => (x,b)) from measurable_id.prodMk measurable_const).aemeasurable
      hfc.aestronglyMeasurable]
    simp [f,hb]
  · simp

open Filter Topology ProbabilityTheory
open scoped MeasureTheory

private noncomputable def sphereStep (k : ℕ) : ℝ := ((k : ℝ)+1)⁻¹

private theorem sphereStep_pos (k : ℕ) : 0 < sphereStep k := by unfold sphereStep; positivity

private theorem sphereStep_factor :
    Tendsto (fun k => sphereStep k / (Real.exp (sphereStep k)-1)) atTop (𝓝 1) := by
  apply step_factor_tendsto.comp
  apply tendsto_nhdsWithin_iff.mpr
  have ht : Tendsto (fun k : ℕ => (k : ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun k => le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop
  refine ⟨tendsto_inv_atTop_zero.comp ht, ?_⟩
  exact Filter.Eventually.of_forall (fun k => by simpa using (sphereStep_pos k).ne')

/-- Eq. (5), in its trace-weighted hidden-state form, for finite rank-one POVMs.
The Markov response has the same hidden-state law for every frame. -/
theorem exists_rankOne_sphere_response {n : ℕ} {L : Type*} [Fintype L] [Nonempty L]
    [TopologicalSpace L] [DiscreteTopology L] [MeasurableSpace L] [BorelSpace L]
    [StandardBorelSpace L] [BorelSpace (WernerSphere (n+1) × L)]
    (w : L → ℝ≥0∞) (hw : ∑ a, w a = 1) (hwpos : ∀ a, w a ≠ 0)
    (u : L → (Fin (n+1) → ℂ)) (hu : ∀ a, amplitude (u a) (u a) = 1)
    (htight : ∀ i j : Fin (n+1), ∑ b, (w b).toReal * (u b i * conj (u b j)) =
      (if i=j then (1 : ℂ) else 0) / ((n+1 : ℕ) : ℂ)) :
    ∃ κ : Kernel (WernerSphere (n+1)) L, IsMarkovKernel κ ∧
      ∀ a (i j : Fin (n+1)),
        (∫ x, (κ x {a}).toReal • sphereEntry i j x ∂wernerSpherePrior n) =
          (w a).toReal • (((n+1 : ℕ) : ℝ)⁻¹ •
            ((if i=j then (1 : ℂ) else 0) + (if i=j then (1 : ℂ) else 0) / ((n+1 : ℕ) : ℂ)
            - covarianceEntry i j (u a))) := by
  classical
  let μ (k : ℕ) (a : L) := stoppedLaw (gaussianFrameUpdate (sphereStep k) w u)
    (ENNReal.ofReal (Real.exp (-sphereStep k))) (gaussianRenewalSeed (sphereStep k) (u a))
  let ρ (k : ℕ) := labelSphereJoint w (μ k)
  have hμ (k : ℕ) : ∑ a, w a • μ k a = standardGaussian (n+1) :=
    gaussianRenewal_recovers_marginal (sphereStep k) (sphereStep_pos k) w hw u hu
  letI (k : ℕ) : IsProbabilityMeasure (ρ k) := labelSphereJoint_probability w (μ k) (hμ k)
  have hfst (k : ℕ) : (ρ k).fst = wernerSpherePrior n := labelSphereJoint_fst w (μ k) (hμ k)
  let coeff (b : Bool) : ℂ →L[ℝ] ℝ := if b then Complex.reCLM else Complex.imCLM
  let f (a : L) (i j : Fin (n+1)) := fun x : WernerSphere (n+1) × L =>
    if x.2=a then sphereEntry i j x.1 else 0
  have hf (a i j) : Continuous (f a i j) := continuous_sphereEntry_label a i j
  let I := L × Fin (n+1) × Fin (n+1) × Bool
  let obs (e : I) : WernerLHS.RayFn (WernerSphere (n+1) × L) :=
    BoundedContinuousFunction.mkOfCompact ⟨fun x => coeff e.2.2.2 (f e.1 e.2.1 e.2.2.1 x),
      (coeff e.2.2.2).continuous.comp (hf e.1 e.2.1 e.2.2.1)⟩
  let D (i j : Fin (n+1)) : ℂ := if i=j then 1 else 0
  let R (a : L) (i j : Fin (n+1)) := D i j / ((n+1 : ℕ) : ℂ) - covarianceEntry i j (u a)
  let c (a : L) : ℝ := (w a).toReal * (((n+1 : ℕ) : ℝ)⁻¹)
  let target (e : I) : ℝ := coeff e.2.2.2 (c e.1 • (D e.2.1 e.2.2.1 + R e.1 e.2.1 e.2.2.1))
  have hlim (e : I) : Tendsto (fun k => ∫ x, obs e x ∂ρ k) atTop (𝓝 (target e)) := by
    obtain ⟨a,i,j,b⟩ := e
    have hk (k : ℕ) : (∫ x, obs (a,i,j,b) x ∂ρ k) =
        coeff b (c a • (D i j + (sphereStep k / (Real.exp (sphereStep k)-1)) • R a i j)) := by
      change (∫ x, coeff b (f a i j x) ∂ρ k) = _
      rw [(coeff b).integral_comp_comm ((hf a i j).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace (f a i j)))]
      change coeff b (∫ x, f a i j x ∂labelSphereJoint w (μ k)) = _
      rw [labelSphereJoint_entry w (μ k) (hμ k) a i j]
      unfold μ
      rw [gaussianRenewal_covariance_eq8 _ (sphereStep_pos k) w hw hwpos u hu a i j (htight i j)]
      simp only [c, D, R, mul_smul]
    simp_rw [hk]
    have ht1 := sphereStep_factor.smul (tendsto_const_nhds (x := R a i j))
    have ht2 := (tendsto_const_nhds (x := c a)).smul
      ((tendsto_const_nhds (x := D i j)).add ht1)
    simpa only [Function.comp_def, one_smul, target] using ((coeff b).continuous.continuousAt.tendsto.comp ht2)
  obtain ⟨κ,hκ,hobs⟩ := WernerLHS.compact_response_limit (wernerSpherePrior n) obs target ρ hfst hlim
  letI := hκ
  refine ⟨κ, hκ, ?_⟩
  intro a i j
  have hint : Integrable (f a i j) (wernerSpherePrior n ⊗ₘ κ) :=
    (hf a i j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace (f a i j))
  have he (b : Bool) :
      coeff b (∫ x, f a i j x ∂(wernerSpherePrior n ⊗ₘ κ)) =
        coeff b (c a • (D i j + R a i j)) := by
    rw [← (coeff b).integral_comp_comm hint]
    exact hobs (a,i,j,b)
  have he' : (∫ x, f a i j x ∂(wernerSpherePrior n ⊗ₘ κ)) = c a • (D i j + R a i j) :=
    Complex.ext (he true) (he false)
  rw [Measure.integral_compProd hint] at he'
  have hinner (x : WernerSphere (n+1)) :
      (∫ y, f a i j (x,y) ∂κ x) = (κ x {a}).toReal • sphereEntry i j x := by
    change (∫ y, (if y=a then sphereEntry i j x else 0) ∂κ x) = _
    rw [show (fun y => if y=a then sphereEntry i j x else 0) =
      ({a} : Set L).indicator (fun _ => sphereEntry i j x) by
      funext y; simp [Set.indicator, Set.mem_singleton_iff]]
    rw [integral_indicator (measurableSet_singleton a), setIntegral_const]
    rfl
  simp_rw [hinner] at he'
  rw [he']
  unfold c R D
  rw [mul_smul]
  congr 2
  abel

end WernerThreshold
