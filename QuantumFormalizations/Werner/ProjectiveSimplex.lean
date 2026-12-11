module

public import Mathlib.Tactic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Integral.Prod
/-! Algebraic ingredients for the sharp arbitrary-dimensional projective
    steering inequality: minimum postprocessing and the simplex tail. -/

@[expose] public section

noncomputable section

open scoped BigOperators
open Set

namespace WernerProjective

/-- Any probabilistic announcement has expected matching probability at least
    the least possible diagonal probability. -/
theorem postprocessing_min_bound {ι : Type*} [Fintype ι]
    (p q : ι → ℝ) (m : ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hm : ∀ i, m ≤ q i) : m ≤ ∑ i, p i * q i := by
  calc
    m = ∑ i, p i * m := by rw [← Finset.sum_mul, hs, one_mul]
    _ ≤ ∑ i, p i * q i := by
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hm i) (hp i)

/-- A mixed state's diagonal is the average of its pure constituents' diagonals.
    This proves the required lower bound for the mixed state once per constituent
    lower bounds are integrated. -/
theorem mixture_lower_bound {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : κ → ℝ) (q : κ → ι → ℝ) (m : κ → ℝ) (hp : ∀ j, 0 ≤ p j)
    (hm : ∀ j i, m j ≤ q j i) (i : ι) :
    (∑ j, p j * m j) ≤ ∑ j, p j * q j i :=
  Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hm j i) (hp j)

/-- Use the first n coordinates of the (n+1)-outcome simplex, with the last
    coordinate determined by the requirement that the probabilities sum to one. -/
def reducedSimplex (n : ℕ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) ≤ 1}

def simplexTail (n : ℕ) (t : ℝ) : Set (Fin n → ℝ) :=
  {x | (∀ i, t ≤ x i) ∧ (∑ i, x i) ≤ 1 - t}

private theorem total_affine (n : ℕ) (t c : ℝ) (x : Fin n → ℝ) :
    (∑ i, (t + c * x i)) = (n : ℝ) * t + c * ∑ i, x i := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp [nsmul_eq_mul]

/-- The event that every one of the n+1 coordinates exceeds t is a common
    translation plus an isotropic dilation of the usual simplex. -/
theorem simplexTail_eq_image (n : ℕ) (t : ℝ) (hc : 0 < 1 - ((n : ℝ) + 1) * t) :
    simplexTail n t =
      (fun x : Fin n → ℝ => fun i => t + (1 - ((n : ℝ) + 1) * t) * x i) ''
        reducedSimplex n := by
  let c := 1 - ((n : ℝ) + 1) * t
  change simplexTail n t = (fun (x : Fin n → ℝ) i => t + c*x i) '' reducedSimplex n
  ext y
  constructor
  · intro hy
    change (∀ i, t ≤ y i) ∧ (∑ i, y i) ≤ 1 - t at hy
    let x : Fin n → ℝ := fun i => (y i - t) / c
    have hxy : (fun i => t + c*x i) = y := by
      funext i
      dsimp [x]
      have hcn : c ≠ 0 := hc.ne'
      field_simp [hcn] <;> ring
    refine ⟨x, ?_, hxy⟩
    change (∀ i, 0 ≤ x i) ∧ (∑ i, x i) ≤ 1
    refine ⟨fun i => div_nonneg (sub_nonneg.mpr (hy.1 i)) hc.le, ?_⟩
    have hsum := total_affine n t c x
    rw [show (∑ i, (t + c*x i)) = ∑ i, y i from congrArg (fun z : Fin n → ℝ => ∑ i, z i) hxy] at hsum
    apply (mul_le_mul_iff_right₀ hc).mp
    dsimp only [c] at hsum ⊢
    have hr : (n : ℝ)*t+(1-((n : ℝ)+1)*t)=1-t := by ring
    linarith [hy.2]
  · rintro ⟨x, hx, rfl⟩
    change (∀ i, 0 ≤ x i) ∧ (∑ i, x i) ≤ 1 at hx
    change (∀ i, t ≤ t+c*x i) ∧ (∑ i, (t+c*x i)) ≤ 1-t
    refine ⟨fun i => le_add_of_nonneg_right (mul_nonneg hc.le (hx.1 i)), ?_⟩
    rw [total_affine]
    have h := mul_le_mul_of_nonneg_left hx.2 hc.le
    dsimp [c] at h ⊢
    linarith

open MeasureTheory
open scoped Pointwise

/-- Exact tail volume in arbitrary dimension. Uniformity of the diagonal law
    for a Haar-random basis is a separate probabilistic bridge. -/
theorem simplexTail_volume (n : ℕ) (t : ℝ) (hc : 0 < 1 - ((n : ℝ) + 1) * t) :
    volume (simplexTail n t) =
      ENNReal.ofReal ((1 - ((n : ℝ) + 1) * t) ^ n) * volume (reducedSimplex n) := by
  let c := 1 - ((n : ℝ) + 1) * t
  let a : Fin n → ℝ := fun _ => t
  rw [simplexTail_eq_image n t hc]
  change volume ((fun (x : Fin n → ℝ) i => t + c*x i) '' reducedSimplex n) =
    ENNReal.ofReal (c^n) * volume (reducedSimplex n)
  have he : (fun (x : Fin n → ℝ) i => t + c*x i) '' reducedSimplex n =
      (fun y => a+y) '' (c • reducedSimplex n) := by
    rw [← Set.image_smul, Set.image_image]
    rfl
  rw [he, Set.image_add_left, measure_preimage_add, MeasureTheory.Measure.addHaar_smul_of_nonneg volume hc.le]
  simp [c]

/-- Integrating the (n+1)-coordinate simplex tail gives the dimension-square
    constant in the projective steering inequality. -/
theorem tailPolynomial_integral (n : ℕ) :
    (∫ t in (0 : ℝ)..(1/((n : ℝ)+1)), (1-((n : ℝ)+1)*t)^n) =
      1/(((n : ℝ)+1)^2) := by
  let D : ℝ := (n : ℝ)+1
  have hD : D ≠ 0 := by dsimp [D]; positivity
  change (∫ t in (0 : ℝ)..(1/D), (1-D*t)^n) = 1/(D^2)
  rw [intervalIntegral.integral_comp_sub_mul (fun x : ℝ => x^n) hD 1]
  have hz : 1-D*(1/D) = 0 := by field_simp <;> ring
  rw [hz, mul_zero, sub_zero, integral_pow]
  simp only [one_pow, ne_eq, Nat.succ_ne_zero, not_false_eq_true, zero_pow, sub_zero,
    smul_eq_mul]
  have hn : (n : ℝ)+1 = D := rfl
  rw [hn]
  field_simp [hD] <;> ring

/-- Layer-cake evaluation for any probability law with the uniform simplex
    tail. The pure-state Haar diagonal law is deliberately not a premise-free
    theorem of this module. -/
theorem expectation_of_simplex_tail {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (n : ℕ) (f : Ω → ℝ) (hf : Integrable f μ)
    (hnon : 0 ≤ᵐ[μ] f)
    (hup : f ≤ᵐ[μ] (fun _ => 1/((n : ℝ)+1)))
    (htail : ∀ t ∈ Ioo 0 (1/((n : ℝ)+1)),
      μ.real {x | t ≤ f x} = (1-((n : ℝ)+1)*t)^n) :
    (∫ x, f x ∂μ) = 1/(((n : ℝ)+1)^2) := by
  have h : 0 ≤ 1/((n : ℝ)+1) := by positivity
  rw [hf.integral_eq_integral_Ioc_meas_le hnon hup,
    integral_Ioc_eq_integral_Ioo]
  calc
    _ = ∫ t in Ioo 0 (1/((n : ℝ)+1)), (1-((n : ℝ)+1)*t)^n := by
      exact setIntegral_congr_fun measurableSet_Ioo htail
    _ = ∫ t in (0 : ℝ)..(1/((n : ℝ)+1)), (1-((n : ℝ)+1)*t)^n := by
      rw [intervalIntegral.integral_of_le h, integral_Ioc_eq_integral_Ioo]
    _ = _ := tailPolynomial_integral n

theorem simplexTail_measurable (n : ℕ) (t : ℝ) : MeasurableSet (simplexTail n t) := by
  have h1 : IsClosed (⋂ i : Fin n, {x : Fin n → ℝ | t ≤ x i}) :=
    isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  have h2 : IsClosed {x : Fin n → ℝ | (∑ i, x i) ≤ 1-t} :=
    isClosed_le (continuous_finset_sum _ fun i _ => continuous_apply i) continuous_const
  have he : simplexTail n t =
      (⋂ i : Fin n, {x : Fin n → ℝ | t ≤ x i}) ∩ {x : Fin n → ℝ | (∑ i, x i) ≤ 1-t} := by
    ext x
    simp [simplexTail]
  rw [he]
  exact (h1.inter h2).measurableSet

theorem simplexTail_subset_reduced (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    simplexTail n t ⊆ reducedSimplex n := by
  intro x h
  change (∀ i, t ≤ x i) ∧ (∑ i, x i) ≤ 1-t at h
  change (∀ i, 0 ≤ x i) ∧ (∑ i, x i) ≤ 1
  exact ⟨fun i => ht.trans (h.1 i), h.2.trans (by linarith)⟩

theorem reducedSimplex_volume_nonzero_finite (n : ℕ) :
    volume (reducedSimplex n) ≠ 0 ∧ volume (reducedSimplex n) ≠ ⊤ := by
  let lo : Fin n → ℝ := fun _ => 0
  let hi : Fin n → ℝ := fun _ => 1
  let sm : Fin n → ℝ := fun _ => 1/((n : ℝ)+1)
  have hsmall : Icc lo sm ⊆ reducedSimplex n := by
    intro x hx
    change lo ≤ x ∧ x ≤ sm at hx
    change (∀ i, 0 ≤ x i) ∧ (∑ i, x i) ≤ 1
    refine ⟨hx.1, (Finset.sum_le_sum fun i _ => hx.2 i).trans ?_⟩
    have hD : 0 < (n:ℝ)+1 := by positivity
    simp [sm, nsmul_eq_mul]
    rw [← div_eq_mul_inv, div_le_iff₀ hD]
    linarith
  have hlarge : reducedSimplex n ⊆ Icc lo hi := by
    intro x hx
    change (∀ i, 0 ≤ x i) ∧ (∑ i, x i) ≤ 1 at hx
    change lo ≤ x ∧ x ≤ hi
    exact ⟨hx.1, fun i => (Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)).trans hx.2⟩
  constructor
  · intro h
    have hs := measure_mono (μ := (volume : Measure (Fin n → ℝ))) hsmall
    rw [h, Real.volume_Icc_pi] at hs
    have hn : (∏ i, ENNReal.ofReal (sm i-lo i)) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro i _
      apply ne_of_gt
      simp [sm, lo] <;> positivity
    exact hn (le_antisymm hs (zero_le))
  · apply ne_of_lt
    have hl := measure_mono (μ := (volume : Measure (Fin n → ℝ))) hlarge
    rw [Real.volume_Icc_pi] at hl
    exact lt_of_le_of_lt hl (by simp [hi,lo])

/-- Normalized Lebesgue measure of the simplex tail, i.e. the exact uniform
    simplex probability. A Haar basis still must be shown to induce this law. -/
theorem simplexTail_normalized (n : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (hc : 0 < 1 - ((n : ℝ)+1)*t) :
    ((volume (reducedSimplex n))⁻¹ • volume.restrict (reducedSimplex n)) (simplexTail n t) =
      ENNReal.ofReal ((1-((n : ℝ)+1)*t)^n) := by
  obtain ⟨hzero, htop⟩ := reducedSimplex_volume_nonzero_finite n
  rw [Measure.smul_apply, Measure.restrict_apply (simplexTail_measurable n t),
    inter_eq_left.mpr (simplexTail_subset_reduced n ht), simplexTail_volume n t hc]
  simp only [smul_eq_mul]
  rw [show (volume (reducedSimplex n))⁻¹ *
      (ENNReal.ofReal ((1-((n : ℝ)+1)*t)^n) * volume (reducedSimplex n)) =
      ENNReal.ofReal ((1-((n : ℝ)+1)*t)^n) *
        ((volume (reducedSimplex n))⁻¹ * volume (reducedSimplex n)) by ac_rfl,
      ENNReal.inv_mul_cancel hzero htop, mul_one]

def completedCoords (n : ℕ) (x : Fin n → ℝ) : Fin (n+1) → ℝ :=
  Fin.cons (1-∑ i, x i) x

def leastCoord (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (completedCoords n x)

theorem leastCoord_continuous (n : ℕ) : Continuous (leastCoord n) := by
  apply Continuous.finset_inf'_apply
  intro i _
  refine Fin.cases ?_ (fun i => ?_) i
  · simpa [completedCoords, Pi.sub_def] using
      (continuous_const.sub (continuous_finset_sum _ fun i _ => continuous_apply i) :
        Continuous fun x : Fin n → ℝ => 1-∑ i, x i)
  · simpa [completedCoords, Pi.sub_def] using (continuous_apply i : Continuous fun x : Fin n → ℝ => x i)

theorem tail_leastCoord (n : ℕ) (t : ℝ) :
    {x | t ≤ leastCoord n x} = simplexTail n t := by
  ext x
  change t ≤ leastCoord n x ↔ (∀ i, t ≤ x i) ∧ (∑ i, x i) ≤ 1-t
  simp only [leastCoord, Finset.le_inf'_iff, Finset.mem_univ, true_implies,
    Fin.forall_fin_succ, completedCoords, Fin.cons_zero, Fin.cons_succ]
  constructor
  · rintro ⟨h1,h2⟩
    exact ⟨h2, by linarith⟩
  · rintro ⟨h1,h2⟩
    exact ⟨by linarith,h1⟩

theorem leastCoord_upper (n : ℕ) (x : Fin n → ℝ) : leastCoord n x ≤ 1/((n : ℝ)+1) := by
  have h : ∀ i, leastCoord n x ≤ completedCoords n x i :=
    fun i => Finset.inf'_le _ (Finset.mem_univ i)
  have hs : (∑ i, completedCoords n x i)=1 := by
    rw [Fin.sum_univ_succ]
    simp [completedCoords]
  have he : (∑ _i : Fin (n+1), leastCoord n x) ≤ ∑ i, completedCoords n x i :=
    Finset.sum_le_sum (fun i _ => h i)
  rw [hs] at he
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one] at he
  rw [le_div_iff₀ (by positivity : 0 < (n : ℝ)+1)]
  simpa only [mul_comm] using he

noncomputable def uniformSimplex (n : ℕ) : Measure (Fin n → ℝ) :=
  (volume (reducedSimplex n))⁻¹ • volume.restrict (reducedSimplex n)

theorem uniformSimplex_probability (n : ℕ) : IsProbabilityMeasure (uniformSimplex n) := by
  obtain ⟨hzero, htop⟩ := reducedSimplex_volume_nonzero_finite n
  refine ⟨?_⟩
  unfold uniformSimplex
  rw [Measure.smul_apply, Measure.restrict_apply_univ]
  exact ENNReal.inv_mul_cancel hzero htop

/-- Full expected minimum for the uniform simplex law in dimension n+1.
    The separate probabilistic obligation is to identify the pure-state Haar
    basis diagonal with this probability law. -/
theorem uniformSimplex_expected_min (n : ℕ) :
    (∫ x, leastCoord n x ∂uniformSimplex n) = 1/(((n : ℝ)+1)^2) := by
  letI := uniformSimplex_probability n
  have hsm : MeasurableSet (reducedSimplex n) := by
    simpa [reducedSimplex, simplexTail] using simplexTail_measurable n 0
  have hs : ∀ᵐ x ∂uniformSimplex n, x ∈ reducedSimplex n :=
    Measure.ae_smul_measure (ae_restrict_mem hsm) _
  have hnn : 0 ≤ᵐ[uniformSimplex n] leastCoord n := by
    filter_upwards [hs] with x hx
    have hxt : x ∈ simplexTail n 0 := by simpa [reducedSimplex, simplexTail] using hx
    have he := Set.ext_iff.mp (tail_leastCoord n 0) x
    exact he.mpr hxt
  have hup : leastCoord n ≤ᵐ[uniformSimplex n] (fun _ => 1/((n:ℝ)+1)) :=
    Filter.Eventually.of_forall (leastCoord_upper n)
  have hi : Integrable (leastCoord n) (uniformSimplex n) := by
    apply (integrable_const (μ:=uniformSimplex n) (1/((n:ℝ)+1))).mono'
      (leastCoord_continuous n).aestronglyMeasurable
    filter_upwards [hnn, hup] with x hnx hux
    simpa [Real.norm_eq_abs, abs_of_nonneg hnx] using hux
  refine expectation_of_simplex_tail n _ hi hnn hup ?_
  intro t ht
  have hD : 0 < (n : ℝ)+1 := by positivity
  have hc : 0 < 1-((n : ℝ)+1)*t := by
    have h := (lt_div_iff₀ hD).mp ht.2
    nlinarith
  rw [Measure.real, tail_leastCoord, uniformSimplex, simplexTail_normalized n t ht.1.le hc]
  exact ENNReal.toReal_ofReal (pow_nonneg hc.le _)

/-- Integrate only the minimum diagonal term, not the setting-dependent
    response functions. In particular this step does not silently add joint
    measurability of the hidden response across measurement settings. -/
theorem average_matching_lower_bound {B Λ : Type*} [MeasurableSpace B] [MeasurableSpace Λ]
    (ν : Measure B) (μ : Measure Λ) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (m : B → Λ → ℝ) (lower observed : ℝ)
    (hm : Integrable (Function.uncurry m) (ν.prod μ))
    (hhidden : ∀ᵐ y ∂μ, lower ≤ ∫ x, m x y ∂ν)
    (hsetting : ∀ᵐ x ∂ν, (∫ y, m x y ∂μ) ≤ observed) :
    lower ≤ observed := by
  calc
    lower = ∫ _y : Λ, lower ∂μ := by simp
    _ ≤ ∫ y, ∫ x, m x y ∂ν ∂μ :=
      integral_mono_ae (integrable_const _) hm.integral_prod_right hhidden
    _ = ∫ x, ∫ y, m x y ∂μ ∂ν := (integral_integral_swap hm).symm
    _ ≤ ∫ _x : B, observed ∂ν :=
      integral_mono_ae hm.integral_prod_left (integrable_const _) hsetting
    _ = observed := by simp

#print axioms WernerProjective.average_matching_lower_bound

#print axioms WernerProjective.uniformSimplex_expected_min
#print axioms WernerProjective.simplexTail_normalized
#print axioms WernerProjective.tailPolynomial_integral
#print axioms WernerProjective.expectation_of_simplex_tail
#print axioms WernerProjective.simplexTail_volume

#print axioms WernerProjective.postprocessing_min_bound
#print axioms WernerProjective.mixture_lower_bound
#print axioms WernerProjective.simplexTail_eq_image
end WernerProjective
