module

public import QuantumFormalizations.Werner.PolarRenewal
public import QuantumFormalizations.Werner.ProductDensity
public import QuantumFormalizations.Werner.ComplexPolar
public import QuantumFormalizations.Werner.ExponentialSector
public import QuantumFormalizations.Werner.ProjectiveSimplex

@[expose] public section

noncomputable section


open MeasureTheory Set
open scoped ENNReal BigOperators
namespace WernerProjective

noncomputable def expProduct (n : ℕ) : Measure (Fin (n+1) → ℝ) :=
  Measure.pi (fun _ : Fin (n+1) => WernerThreshold.radialLaw)

def expOrthant (n : ℕ) : Set (Fin (n+1) → ℝ) := {x | ∀ i, 0 ≤ x i}

theorem expOrthant_measurable (n : ℕ) : MeasurableSet (expOrthant n) := by
  unfold expOrthant
  rw [setOf_forall]
  exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)

noncomputable def expTotal (s : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-s))

theorem expTotal_measurable : Measurable expTotal := by unfold expTotal; fun_prop

theorem expProduct_probability (n : ℕ) : IsProbabilityMeasure (expProduct n) := by
  letI : IsProbabilityMeasure WernerThreshold.radialLaw :=
    ⟨WernerThreshold.radial_total_mass⟩
  unfold expProduct
  infer_instance

theorem expProduct_density (n : ℕ) :
    expProduct n = volume.withDensity ((expOrthant n).indicator
      (fun x => expTotal (∑ i, x i))) := by
  letI : IsProbabilityMeasure WernerThreshold.radialLaw :=
    ⟨WernerThreshold.radial_total_mass⟩
  have hp := @WernerThreshold.pi_fin_withDensity ℝ _ _ (n+1)
    (fun _ => (volume : Measure ℝ)) (fun _ => inferInstance)
    (fun _ => WernerThreshold.radialDensity)
    (fun _ => inferInstanceAs (SigmaFinite WernerThreshold.radialLaw))
    (fun _ => WernerThreshold.measurable_radialDensity)
  change (volume : Measure (Fin (n+1) → ℝ)).withDensity
      (fun x => ∏ i, WernerThreshold.radialDensity (x i)) = expProduct n at hp
  rw [← hp]
  congr 1
  funext x
  by_cases hx : x ∈ expOrthant n
  · rw [indicator_of_mem hx]
    change ∀ i, 0≤x i at hx
    simp only [WernerThreshold.radialDensity, if_pos (hx _)]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos (-(x i))).le)]
    unfold expTotal
    rw [← Real.exp_sum, ← Finset.sum_neg_distrib]
  · rw [indicator_of_notMem hx]
    change ¬∀ i, 0≤x i at hx
    push_neg at hx
    obtain ⟨i,hi⟩ := hx
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by
      simp [WernerThreshold.radialDensity, not_le_of_gt hi])

theorem expOrthant_mass (n : ℕ) :
    (∫⁻ x in expOrthant n, expTotal (∑ i, x i)) = 1 := by
  letI := expProduct_probability n
  rw [← lintegral_indicator (expOrthant_measurable n)]
  have hm : expProduct n univ = 1 := measure_univ
  rw [expProduct_density, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hm
  exact hm

/-- Exact survival law of the least normalized coordinate of independent
    exponential radii, written as a cone event so division at zero is avoided. -/
theorem expProduct_sector_tail (n : ℕ) (t : ℝ) (ht : 0≤t)
    (hc : 0<1-((n:ℝ)+1)*t) :
    expProduct n {x | ∀ i, t*(∑ j, x j) ≤ x i} =
      ENNReal.ofReal ((1-((n:ℝ)+1)*t)^n) := by
  let c := 1-((n:ℝ)+1)*t
  let T : Set (Fin (n+1) → ℝ) := {x | ∀ i, t*(∑ j, x j)≤x i}
  have hs : c+((n:ℝ)+1)*t=1 := by dsimp [c]; ring
  have hT : MeasurableSet T := by
    change MeasurableSet {x : Fin (n+1) → ℝ | ∀ i, t*(∑ j, x j)≤x i}
    rw [setOf_forall]
    exact MeasurableSet.iInter fun i =>
      measurableSet_le ((continuous_const.mul
        (continuous_finset_sum _ fun j _ => continuous_apply j)).measurable)
        (measurable_pi_apply i)
  have hsub : T ⊆ expOrthant n := by
    intro y hy
    have he : sectorMap n c t '' expOrthant n = T := sectorMap_image_orthant n c t hc hs
    rw [← he] at hy
    obtain ⟨x,hx,rfl⟩ := hy
    change ∀ i,0≤x i at hx
    change ∀ i,0≤sectorMap n c t x i
    intro i
    exact add_nonneg (mul_nonneg hc.le (hx i))
      (mul_nonneg ht (Finset.sum_nonneg fun i _ => hx i))
  change expProduct n T = ENNReal.ofReal (c^n)
  rw [expProduct_density, withDensity_apply _ hT]
  have he : (∫⁻ y in T, (expOrthant n).indicator (fun x => expTotal (∑ j, x j)) y) =
      ∫⁻ y in T, expTotal (∑ j, y j) := by
    exact setLIntegral_congr_fun hT (fun x hx => indicator_of_mem (hsub hx) _)
  rw [he, sector_weighted_tail n c t hc hs expTotal expTotal_measurable]
  change ENNReal.ofReal (c^n) * (∫⁻ x in expOrthant n, expTotal (∑ i, x i)) = _
  rw [expOrthant_mass, mul_one]

def leastRawExp (n : ℕ) (x : Fin (n+1) → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty x

noncomputable def expMinNormalized (n : ℕ) (x : Fin (n+1) → ℝ) : ℝ :=
  leastRawExp n x / (∑ i, x i)

theorem expMinNormalized_measurable (n : ℕ) : Measurable (expMinNormalized n) := by
  have hmin : Continuous (leastRawExp n) := by
    apply Continuous.finset_inf'_apply
    intro i _
    exact continuous_apply i
  exact hmin.measurable.div (continuous_finset_sum _ fun i _ => continuous_apply i).measurable

theorem expProduct_ae_orthant (n : ℕ) : ∀ᵐ x ∂expProduct n, x ∈ expOrthant n := by
  rw [expProduct_density, withDensity_indicator (expOrthant_measurable n)]
  exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem (expOrthant_measurable n))

theorem expProduct_ae_sum_pos (n : ℕ) : ∀ᵐ x ∂expProduct n, 0 < ∑ i, x i := by
  have hz : expProduct n {0} = 0 := by
    rw [expProduct_density]
    exact withDensity_absolutelyContinuous _ _ (measure_singleton _)
  have hne : ∀ᵐ x ∂expProduct n, x ≠ 0 := by
    rw [ae_iff]
    simpa using hz
  filter_upwards [expProduct_ae_orthant n, hne] with x hx hn
  change ∀ i, 0≤x i at hx
  by_contra! h
  apply hn
  funext i
  exact le_antisymm ((Finset.single_le_sum (fun j _ => hx j) (Finset.mem_univ i)).trans h) (hx i)

theorem expMinNormalized_bounds (n : ℕ) (x : Fin (n+1) → ℝ)
    (hx : x ∈ expOrthant n) (hs : 0 < ∑ i, x i) :
    0 ≤ expMinNormalized n x ∧ expMinNormalized n x ≤ 1/((n:ℝ)+1) := by
  change ∀ i, 0≤x i at hx
  constructor
  · exact div_nonneg (Finset.le_inf' _ _ (fun i _ => hx i)) hs.le
  · have hl : (∑ _i : Fin (n+1), leastRawExp n x) ≤ ∑ i, x i :=
      Finset.sum_le_sum (fun i _ => Finset.inf'_le _ (Finset.mem_univ i))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one] at hl
    unfold expMinNormalized
    apply (div_le_div_iff₀ hs (by positivity : 0<(n:ℝ)+1)).mpr
    simpa [mul_comm] using hl

theorem expProduct_min_expected (n : ℕ) :
    (∫ x, expMinNormalized n x ∂expProduct n) = 1/(((n : ℝ)+1)^2) := by
  letI := expProduct_probability n
  have hb : ∀ᵐ x ∂expProduct n, 0 ≤ expMinNormalized n x ∧
      expMinNormalized n x ≤ 1/((n:ℝ)+1) := by
    filter_upwards [expProduct_ae_orthant n, expProduct_ae_sum_pos n] with x hx hs
    exact expMinNormalized_bounds n x hx hs
  have hi : Integrable (expMinNormalized n) (expProduct n) := by
    apply (integrable_const (μ:=expProduct n) (1/((n:ℝ)+1))).mono'
      (expMinNormalized_measurable n).aestronglyMeasurable
    filter_upwards [hb] with x h
    simpa [Real.norm_eq_abs, abs_of_nonneg h.1] using h.2
  refine expectation_of_simplex_tail n _ hi (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2) ?_
  intro t ht
  have hv : 0 < (n : ℝ)+1 := by positivity
  have hc : 0<1-((n:ℝ)+1)*t := by
    have h := (lt_div_iff₀ hv).mp ht.2
    nlinarith
  have he : {x | t ≤ expMinNormalized n x} =ᵐ[expProduct n]
      {x | ∀ i, t*(∑ j, x j)≤x i} := by
    filter_upwards [expProduct_ae_sum_pos n] with x hx
    apply propext
    change (t ≤ leastRawExp n x / (∑ i, x i)) ↔ ∀ i, t*(∑ j, x j)≤x i
    rw [le_div_iff₀ hx, leastRawExp, Finset.le_inf'_iff]
    simp
  rw [Measure.real, measure_congr he, expProduct_sector_tail n t ht.1.le hc]
  exact ENNReal.toReal_ofReal (pow_nonneg hc.le _)

/-- The expected minimum squared coordinate of a Gaussian direction. -/
theorem complexGaussian_direction_min_expected (n : ℕ) :
    (∫ z : Fin (n+1) → ℂ,
       expMinNormalized n (fun i => Complex.normSq (z i))
       ∂(Measure.pi fun _ : Fin (n+1) => WernerThreshold.complexGaussian)) =
      1/(((n : ℝ)+1)^2) := by
  have hm1 : Measurable Complex.normSq := by
    have h : Measurable (fun z : ℂ => ‖z‖^2) := by fun_prop
    simpa [Complex.sq_norm] using h
  have hm : Measurable (fun z : Fin (n+1) → ℂ => fun i => Complex.normSq (z i)) :=
    Measurable.of_eval fun i => hm1.comp (measurable_pi_apply i)
  rw [← integral_map hm.aemeasurable (expMinNormalized_measurable n).aestronglyMeasurable,
    WernerThreshold.complexGaussian_product_squared]
  exact expProduct_min_expected n

#print axioms WernerProjective.expProduct_min_expected
#print axioms WernerProjective.complexGaussian_direction_min_expected
#print axioms WernerProjective.expProduct_density
#print axioms WernerProjective.expProduct_sector_tail

end WernerProjective
