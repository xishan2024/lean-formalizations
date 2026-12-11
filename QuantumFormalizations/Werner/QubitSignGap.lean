module

public import Mathlib.MeasureTheory.Function.LocallyIntegrable

public import QuantumFormalizations.Werner.PortCompatibility

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Orientation
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic

@[expose] public section

noncomputable section


namespace WernerThreshold
open MeasureTheory Set Filter Topology
open scoped BigOperators RealInnerProductSpace

abbrev BlochVec := EuclideanSpace ℝ (Fin 3)
abbrev BlochSphere := Metric.sphere (0 : BlochVec) 1

instance blochVecMeasurableSpace : MeasurableSpace BlochVec := borel _
instance blochVecBorelSpace : BorelSpace BlochVec := ⟨rfl⟩
instance blochSphereCompact : CompactSpace BlochSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : BlochVec) 1)

noncomputable abbrev blochStd : OrthonormalBasis (Fin 3) ℝ BlochVec :=
  EuclideanSpace.basisFun (Fin 3) ℝ

def BlochFrame := {b : OrthonormalBasis (Fin 3) ℝ BlochVec // blochStd.toBasis.det b = 1}

noncomputable def blochCoordinate (F : BlochFrame) (x : BlochSphere) (i : Fin 3) : ℝ :=
  ⟪F.val i,x.val⟫

private theorem qubit_exists_basis_first (u : BlochVec) (hu : ‖u‖ = 1) :
    ∃ b : OrthonormalBasis (Fin 3) ℝ BlochVec, b 0 = u := by
  have H : Orthonormal ℝ (({(0 : Fin 3)} : Set (Fin 3)).restrict
      (fun _ : Fin 3 => u)) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hi : i.val = 0 := i.property
    have hj : j.val = 0 := j.property
    have he : i = j := Subtype.ext (hi.trans hj.symm)
    rw [if_pos he]
    change ⟪u,u⟫ = 1
    rw [real_inner_self_eq_norm_sq, hu]
    norm_num
  have hdim : Module.finrank ℝ BlochVec = Fintype.card (Fin 3) := by simp
  obtain ⟨b, hb⟩ := H.exists_orthonormalBasis_extension_of_card_eq hdim
  exact ⟨b, hb 0 (Set.mem_singleton 0)⟩

private theorem bloom_has_positive_ref :
    ∃ y : BlochVec, ‖y‖ = 1 ∧ ∀ i, 0 < ⟪blochStd i,y⟫ := by
  let x : BlochVec := (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun _ => (1 : ℝ))
  have hx : x ≠ 0 := by intro h; have hh := congrArg (fun v : BlochVec => v 0) h; norm_num [x] at hh
  have hp : 0 < ‖x‖ := norm_pos_iff.mpr hx
  refine ⟨‖x‖⁻¹ • x, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
  · intro i
    simp only [blochStd, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left,
      RCLike.conj_to_real, one_mul]
    change 0 < ‖x‖⁻¹ * 1
    simpa using inv_pos.mpr hp

/-- Any unit Bloch vector has strictly positive coordinates in some oriented frame.
An odd permutation fixes orientation without disturbing coordinate positivity. -/
theorem exists_positive_blochFrame (x : BlochSphere) :
    ∃ F : BlochFrame, ∀ i, 0 < blochCoordinate F x i := by
  have hx : ‖x.val‖ = 1 := by
    simpa only [BlochSphere, Metric.mem_sphere, dist_eq_norm, sub_zero] using x.property
  obtain ⟨y,hy,hyp⟩ := bloom_has_positive_ref
  obtain ⟨b,hb⟩ := qubit_exists_basis_first y hy
  obtain ⟨c,hc⟩ := qubit_exists_basis_first x.val hx
  let U := b.repr.trans c.repr.symm
  have hU : U y = x.val := by
    change c.repr.symm (b.repr y) = _
    rw [←hb, b.repr_self, ←c.repr_self, LinearIsometryEquiv.symm_apply_apply, hc]
  let e := blochStd.map U
  have he (i : Fin 3) : 0 < ⟪e i,x.val⟫ := by
    change 0 < ⟪U (blochStd i),x.val⟫
    rw [← hU, U.inner_map_map]
    exact hyp i
  rcases blochStd.det_to_matrix_orthonormalBasis_real e with h | h
  · exact ⟨⟨e,h⟩, he⟩
  · let p : Fin 3 ≃ Fin 3 := Equiv.swap 0 1
    let E := e.reindex p
    have hE : blochStd.toBasis.det E = 1 := by
      have hprev : (fun i => E i) = e ∘ (Equiv.swap (0 : Fin 3) 1) := by
        funext i
        simp [E, p]
      change blochStd.toBasis.det (fun i => E i) = _
      rw [hprev, AlternatingMap.map_swap _ _ (by decide : (0:Fin 3) ≠ 1), h]
      norm_num
    refine ⟨⟨E,hE⟩, fun i => ?_⟩
    simpa only [blochCoordinate, E, OrthonormalBasis.reindex_apply] using he (p.symm i)

end WernerThreshold

namespace WernerThreshold
open MeasureTheory Set Filter Topology
open scoped BigOperators RealInnerProductSpace

/-- The four joint eigenvalue patterns of XX, YY, ZZ. Each has negative product. -/
def qubitBellSign (q : Fin 4) (i : Fin 3) : ℝ :=
  if q.val=0 ∨ q.val=i.val+1 then -1 else 1

def qubitAbsCap (v : Fin 3 → ℝ) : ℝ := ∑ i, |v i|

def qubitBellScore (q : Fin 4) (v : Fin 3 → ℝ) : ℝ :=
  ∑ i, qubitBellSign q i * v i

def qubitWeightedBellScore (w : Fin 4 → ℝ) (v : Fin 3 → ℝ) : ℝ :=
  ∑ q, w q * qubitBellScore q v

private theorem abs_qubitBellSign (q : Fin 4) (i : Fin 3) : |qubitBellSign q i| = 1 := by
  unfold qubitBellSign
  split_ifs <;> norm_num

private theorem qubit_exists_negative_sign (q : Fin 4) : ∃ i, qubitBellSign q i = -1 := by
  fin_cases q
  · exact ⟨0,rfl⟩
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩

private theorem abs_bellScore_bound (q : Fin 4) (v : Fin 3 → ℝ) :
    |qubitBellScore q v| ≤ qubitAbsCap v := by
  unfold qubitBellScore qubitAbsCap
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_mul, abs_qubitBellSign, one_mul, le_refl]

private theorem bellScore_strict (q : Fin 4) (v : Fin 3 → ℝ) (hv : ∀ i, 0 < v i) :
    qubitBellScore q v < qubitAbsCap v := by
  obtain ⟨j,hj⟩ := qubit_exists_negative_sign q
  unfold qubitBellScore qubitAbsCap
  refine Finset.sum_lt_sum
    (fun i _ => (le_abs_self _).trans ?_) ⟨j, Finset.mem_univ _, ?_⟩
  · rw [abs_mul, abs_qubitBellSign, one_mul]
  · rw [hj, abs_of_pos (hv j)]
    linarith [hv j]

private theorem abs_weightedBell_bound (w : Fin 4 → ℝ) (v : Fin 3 → ℝ)
    (hw : ∀ q, 0 ≤ w q) (hs : ∑ q, w q = 1) :
    |qubitWeightedBellScore w v| ≤ qubitAbsCap v := by
  unfold qubitWeightedBellScore
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ = ∑ q, w q * |qubitBellScore q v| := by
      simp_rw [abs_mul, abs_of_nonneg (hw _)]
    _ ≤ ∑ q, w q * qubitAbsCap v :=
      Finset.sum_le_sum (fun q _ => mul_le_mul_of_nonneg_left (abs_bellScore_bound _ _) (hw q))
    _ = _ := by rw [← Finset.sum_mul, hs, one_mul]

/-- The convex Bell score is strictly smaller than independent sign alignment
when all three coordinate products are positive. -/
theorem weightedBell_strict_positive (w : Fin 4 → ℝ) (v : Fin 3 → ℝ)
    (hw : ∀ q, 0 ≤ w q) (hs : ∑ q, w q = 1) (hv : ∀ i, 0 < v i) :
    qubitWeightedBellScore w v < qubitAbsCap v := by
  have hp : ∃ q, 0 < w q := by
    by_contra! hn
    have H : ∑ q, w q ≤ 0 := Finset.sum_nonpos (fun q _ => hn q)
    rw [hs] at H
    norm_num at H
  obtain ⟨q,hq⟩ := hp
  unfold qubitWeightedBellScore
  calc
    _ < ∑ j, w j * qubitAbsCap v := by
      exact Finset.sum_lt_sum
        (fun j _ => mul_le_mul_of_nonneg_left (bellScore_strict j v hv).le (hw j))
        ⟨q, Finset.mem_univ _, mul_lt_mul_of_pos_left (bellScore_strict q v hv) hq⟩
    _ = _ := by rw [← Finset.sum_mul, hs, one_mul]

abbrev BlochPair := BlochSphere × BlochSphere
abbrev BlochFramePair := BlochFrame × BlochFrame

noncomputable def blochProduct (F G : BlochFrame) (x : BlochPair) (i : Fin 3) : ℝ :=
  blochCoordinate F x.1 i * blochCoordinate G x.2 i

def blochPositiveChart (FG : BlochFramePair) : Set BlochPair :=
  {x | ∀ i, 0 < blochProduct FG.1 FG.2 x i}

theorem continuous_blochCoordinate (F : BlochFrame) (i : Fin 3) :
    Continuous (fun x => blochCoordinate F x i) := by
  unfold blochCoordinate
  exact continuous_const.inner continuous_subtype_val

theorem continuous_blochProduct (F G : BlochFrame) (i : Fin 3) :
    Continuous (fun x => blochProduct F G x i) :=
  ((continuous_blochCoordinate F i).comp continuous_fst).mul
    ((continuous_blochCoordinate G i).comp continuous_snd)

theorem isOpen_blochPositiveChart (FG : BlochFramePair) :
    IsOpen (blochPositiveChart FG) := by
  have h : blochPositiveChart FG = ⋂ i : Fin 3, {x | 0 < blochProduct FG.1 FG.2 x i} := by
    ext x; simp [blochPositiveChart]
  rw [h]
  exact isOpen_iInter_of_finite (fun i => isOpen_lt continuous_const (continuous_blochProduct _ _ i))

/-- Independently oriented positive charts give a finite open cover of the
whole pair of Bloch spheres. -/
theorem finite_blochPositive_chart_cover :
    ∃ t : Finset BlochFramePair, (Set.univ : Set BlochPair) ⊆ ⋃ FG ∈ t, blochPositiveChart FG := by
  apply isCompact_univ.elim_finite_subcover blochPositiveChart isOpen_blochPositiveChart
  intro x _
  obtain ⟨F,hF⟩ := exists_positive_blochFrame x.1
  obtain ⟨G,hG⟩ := exists_positive_blochFrame x.2
  refine mem_iUnion.mpr ⟨(F,G), ?_⟩
  intro i
  exact mul_pos (hF i) (hG i)

private theorem measurable_qubitWeightedBell (F G : BlochFrame)
    (w : BlochPair → Fin 4 → ℝ) (hm : ∀ q, Measurable (fun x => w x q)) :
    Measurable (fun x => qubitWeightedBellScore (w x) (blochProduct F G x)) := by
  unfold qubitWeightedBellScore qubitBellScore
  exact Finset.measurable_sum _ (fun q _ => (hm q).mul
    (Finset.measurable_sum _ (fun i _ => measurable_const.mul (continuous_blochProduct F G i).measurable)))

theorem blochPositiveChart_null_of_saturation (μ : Measure BlochPair) [IsProbabilityMeasure μ]
    (F G : BlochFrame) (w : BlochPair → Fin 4 → ℝ)
    (hm : ∀ q, Measurable (fun x => w x q))
    (hw : ∀ x q, 0 ≤ w x q) (hs : ∀ x, ∑ q, w x q = 1)
    (hcap : (∫ x, qubitAbsCap (blochProduct F G x) ∂μ) = 3/4)
    (hbell : (∫ x, qubitWeightedBellScore (w x) (blochProduct F G x) ∂μ) = 3/4) :
    μ (blochPositiveChart (F,G)) = 0 := by
  let a := fun x => qubitAbsCap (blochProduct F G x)
  let b := fun x => qubitWeightedBellScore (w x) (blochProduct F G x)
  have ha : Integrable a μ := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact continuous_finset_sum _ (fun i _ => (continuous_blochProduct F G i).abs)
    · exact HasCompactSupport.of_compactSpace _
  have hpoint (x : BlochPair) : |b x| ≤ a x := abs_weightedBell_bound _ _ (hw x) (hs x)
  have hb : Integrable b μ :=
    ha.mono' (measurable_qubitWeightedBell F G w hm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hpoint x)
  have hn : ∀ x, 0 ≤ a x - b x := fun x => sub_nonneg.mpr ((le_abs_self _).trans (hpoint x))
  have hzero : (∫ x, (a x-b x) ∂μ) = 0 := by
    rw [integral_sub ha hb]
    exact sub_eq_zero.mpr (hcap.trans hbell.symm)
  have hae : (fun x => a x - b x) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg hn (ha.sub hb)).mp hzero
  rw [Filter.EventuallyEq, ae_iff] at hae
  refine measure_mono_null (fun x hx => ?_) hae
  have hlt : b x < a x := weightedBell_strict_positive _ _ (hw x) (hs x) hx
  exact (sub_pos.mpr hlt).ne'

/-- No probability law on two pure Bloch spheres can simultaneously saturate
the product-frame absolute cap and the Bell score for every pair of independent
oriented frames. -/
theorem qubitSignGap_no_probability (μ : Measure BlochPair) [IsProbabilityMeasure μ]
    (h : ∀ F G : BlochFrame,
      ∃ w : BlochPair → Fin 4 → ℝ,
        (∀ q, Measurable (fun x => w x q)) ∧
        (∀ x q, 0 ≤ w x q) ∧ (∀ x, ∑ q, w x q = 1) ∧
        (∫ x, qubitAbsCap (blochProduct F G x) ∂μ) = 3/4 ∧
        (∫ x, qubitWeightedBellScore (w x) (blochProduct F G x) ∂μ) = 3/4) :
    False := by
  have hz (FG : BlochFramePair) : μ (blochPositiveChart FG) = 0 := by
    rcases h FG.1 FG.2 with ⟨w,hm,hw,hs,hcap,hbell⟩
    exact blochPositiveChart_null_of_saturation μ _ _ w hm hw hs hcap hbell
  obtain ⟨t,ht⟩ := finite_blochPositive_chart_cover
  have hzero : μ (⋃ FG ∈ t, blochPositiveChart FG) = 0 := by
    apply le_antisymm _ bot_le
    simpa [hz] using (measure_biUnion_finset_le (μ := μ) t blochPositiveChart)
  have htot : μ (Set.univ : Set BlochPair) = 0 := measure_mono_null ht hzero
  simpa using htot

/-- Pushforward-free version: arbitrary hidden sample space, with its measurable
pair of unit Bloch vectors. The Bell response may use additional hidden data. -/
theorem qubitSignGap_no_hidden_probability {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (r : X → BlochPair) (hr : Measurable r)
    (h : ∀ F G : BlochFrame,
      ∃ w : X → Fin 4 → ℝ,
        (∀ q, Measurable (fun x => w x q)) ∧
        (∀ᵐ x ∂μ, (∀ q, 0 ≤ w x q) ∧ ∑ q, w x q = 1) ∧
        (∫ x, qubitAbsCap (blochProduct F G (r x)) ∂μ) = 3/4 ∧
        (∫ x, qubitWeightedBellScore (w x) (blochProduct F G (r x)) ∂μ) = 3/4) :
    False := by
  have hz (FG : BlochFramePair) : μ (r ⁻¹' blochPositiveChart FG) = 0 := by
    rcases h FG.1 FG.2 with ⟨w,hm,hw,hcap,hbell⟩
    let ac : BlochPair → ℝ := fun x => qubitAbsCap (blochProduct FG.1 FG.2 x)
    let a : X → ℝ := ac ∘ r
    let b : X → ℝ := fun x => qubitWeightedBellScore (w x) (blochProduct FG.1 FG.2 (r x))
    have hac : Continuous ac :=
      continuous_finset_sum _ (fun i _ => (continuous_blochProduct FG.1 FG.2 i).abs)
    have ha : Integrable a μ := by
      letI : IsProbabilityMeasure (μ.map r) := isProbabilityMeasure_map hr.aemeasurable
      have hint : Integrable ac (μ.map r) :=
        hac.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      exact (integrable_map_measure hac.aestronglyMeasurable hr.aemeasurable).mp hint
    have hpoint : ∀ᵐ x ∂μ, |b x| ≤ a x :=
      hw.mono (fun x h => abs_weightedBell_bound _ _ h.1 h.2)
    have hmB : Measurable b := by
      unfold b qubitWeightedBellScore qubitBellScore
      exact Finset.measurable_sum _ (fun q _ => (hm q).mul (Finset.measurable_sum _
        (fun i _ => measurable_const.mul ((continuous_blochProduct _ _ i).measurable.comp hr))))
    have hb : Integrable b μ :=
      ha.mono' hmB.aestronglyMeasurable
        (hpoint.mono fun x hx => by simpa only [Real.norm_eq_abs] using hx)
    have hn : ∀ᵐ x ∂μ, 0 ≤ a x - b x :=
      hpoint.mono (fun x hx => sub_nonneg.mpr ((le_abs_self _).trans hx))
    have hz' : (∫ x, (a x-b x) ∂μ) = 0 := by
      rw [integral_sub ha hb]
      exact sub_eq_zero.mpr (hcap.trans hbell.symm)
    have hae : (fun x => a x-b x) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hn (ha.sub hb)).mp hz'
    have hchart : ∀ᵐ x ∂μ, x ∉ r ⁻¹' blochPositiveChart FG := by
      filter_upwards [hw,hae] with x hx heq
      intro hpos
      exact (sub_pos.mpr (weightedBell_strict_positive _ _ hx.1 hx.2 hpos)).ne' heq
    rw [ae_iff] at hchart
    rw [show {a | ¬a ∉ r ⁻¹' blochPositiveChart FG} = r ⁻¹' blochPositiveChart FG by
      ext a; simp] at hchart
    exact hchart
  obtain ⟨t,ht⟩ := finite_blochPositive_chart_cover
  have H : (Set.univ : Set X) ⊆ ⋃ FG ∈ t, r ⁻¹' blochPositiveChart FG := by
    intro x _
    have hx := ht (Set.mem_univ (r x))
    simp only [mem_iUnion, exists_prop] at hx ⊢
    exact hx
  have hzero : μ (⋃ FG ∈ t, r ⁻¹' blochPositiveChart FG) = 0 := by
    apply le_antisymm _ bot_le
    simpa [hz] using (measure_biUnion_finset_le (μ := μ) t (fun FG => r ⁻¹' blochPositiveChart FG))
  have htot : μ (Set.univ : Set X) = 0 := measure_mono_null H hzero
  simp at htot

end WernerThreshold
