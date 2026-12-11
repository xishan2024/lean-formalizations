module

public import QuantumFormalizations.Werner.SphereUniform
public import Mathlib.MeasureTheory.Measure.Regular

@[expose] public section

noncomputable section


namespace WernerThreshold
open MeasureTheory Set Function
open scoped ENNReal BigOperators ComplexConjugate ComplexInnerProductSpace

/-- The actual trace-weighted Gaussian sphere law assigns no mass to any
one ray representative. Here the Hilbert space has dimension at least two. -/
theorem wernerSpherePrior_singleton_null (n : ℕ) (hn : 0<n) (y : WernerSphere (n+1)) :
    wernerSpherePrior n ({y} : Set (WernerSphere (n+1))) = 0 := by
  have hy : ‖y.val‖ = 1 := by simpa only [WernerSphere, Metric.mem_sphere,
    dist_eq_norm, sub_zero] using y.property
  obtain ⟨b,hb⟩ := exists_basis_first y.val hy
  let j : Fin (n+1) := ⟨1,by omega⟩
  have hj : j ≠ 0 := by
    intro h
    have H := congrArg Fin.val h
    simp [j] at H
  let u := gaussianCartesian (n+1) (b j)
  have hu : amplitude u u = 1 := by
    rw [← basisCoordinates_apply b j u]
    change b.repr (b j) j = _
    simp
  let μ := WernerLHS.traceWeighted (standardGaussian (n+1)) wernerEnergy (((n+1:ℕ):ℝ))
  have hAC : μ ≪ standardGaussian (n+1) := withDensity_absolutelyContinuous _ _
  have hAE : ∀ᵐ z ∂μ, amplitude u z ≠ 0 :=
    hAC.ae_le (projected_amplitude_ae_ne_zero u hu)
  have hnull : μ {z | amplitude u z = 0} = 0 := by
    rw [ae_iff] at hAE
    simpa using hAE
  change μ.map wernerDirection {y} = 0
  rw [Measure.map_apply measurable_wernerDirection (measurableSet_singleton y)]
  refine measure_mono_null (fun z hz => ?_) hnull
  have hye : wernerDirection z = y := hz
  let v := (gaussianCartesian (n+1)).symm z
  by_cases hv : v = 0
  · have hζ : z=0 := by
      rw [← (gaussianCartesian (n+1)).apply_symm_apply z]
      change gaussianCartesian (n+1) v = 0
      rw [hv, map_zero]
    simp [hζ, amplitude]
  · have hV : (‖v‖ : ℝ)⁻¹ • v = y.val := by
      have H := congrArg Subtype.val hye
      unfold wernerDirection at H
      change (↑(dite (v=0) (fun _ => wernerSphereBase) (fun _ => ⟨(‖v‖ : ℝ)⁻¹ • v, _⟩)) :
        CSpace (n+1)) = y.val at H
      simpa only [dif_neg hv] using H
    have hVr : v = ‖v‖ • y.val := by
      rw [← hV, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]
    change amplitude u z = 0
    rw [← basisCoordinates_apply b j z]
    change b.repr v j = 0
    rw [hVr, ← hb, RCLike.real_smul_eq_coe_smul (K:=ℂ), map_smul]
    rw [b.repr_self]
    simp [PiLp.single_apply,hj,PiLp.smul_apply]

theorem wernerSpherePrior_noAtoms (n : ℕ) (hn : 0<n) : NullSingletonClass (wernerSpherePrior n) :=
  ⟨wernerSpherePrior_singleton_null n hn⟩

/-- A positive measurable set of a finite atomless regular measure on a
compact space has a measurable subset with strictly intermediate mass. -/
theorem exists_nontrivial_compact_measure_split {X : Type*} [MeasurableSpace X]
    [TopologicalSpace X] [BorelSpace X] [CompactSpace X] [MeasurableSingletonClass X]
    (μ : Measure X) [IsFiniteMeasure μ] [NullSingletonClass μ] [Measure.OuterRegular μ]
    (S : Set X) (hS : MeasurableSet S) (hp : 0 < μ S) :
    ∃ A ⊆ S, MeasurableSet A ∧ 0 < μ A ∧ μ A < μ S := by
  classical
  by_contra! hsplit
  have hsmall (x : X) : ∃ U : Set X, x ∈ U ∧ IsOpen U ∧ μ U < μ S := by
    have H : μ ({x} : Set X) < μ S := by simpa only [measure_singleton] using hp
    obtain ⟨U, hU, hUopen, hUmeasure⟩ := ({x} : Set X).exists_isOpen_lt_of_lt (μ:=μ) _ H
    exact ⟨U,hU (Set.mem_singleton _),hUopen,hUmeasure⟩
  choose U hmem hopen hlt using hsmall
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover U hopen
    (fun x _ => mem_iUnion.mpr ⟨x,hmem x⟩)
  have hu (x : X) : μ (S ∩ U x) = 0 := by
    by_contra hn
    exact not_lt_of_ge
      (hsplit (S∩U x) inter_subset_left (hS.inter (hopen x).measurableSet) (pos_iff_ne_zero.mpr hn))
      ((measure_mono inter_subset_right).trans_lt (hlt x))
  have hzero : μ (⋃ j ∈ t, S ∩ U j) = 0 := by
    apply le_antisymm _ bot_le
    simpa [hu] using measure_biUnion_finset_le (μ:=μ) t (fun j => S∩U j)
  have hSsub : S ⊆ ⋃ j ∈ t, S ∩ U j := by
    intro x hx
    obtain ⟨j,hj,hUx⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
    exact Set.mem_iUnion₂.mpr ⟨j,hj,⟨hx,hUx⟩⟩
  exact hp.ne' (measure_mono_null hSsub hzero)

/-- A positive event contains as many disjoint positive measurable pieces as
desired, without any assumptions on its boundary. -/
theorem exists_disjoint_positive_compact_pieces {X : Type*} [MeasurableSpace X]
    [TopologicalSpace X] [BorelSpace X] [CompactSpace X] [MeasurableSingletonClass X]
    (μ : Measure X) [IsFiniteMeasure μ] [NullSingletonClass μ] [Measure.OuterRegular μ]
    (k : ℕ) (S : Set X) (hS : MeasurableSet S) (hp : 0 < μ S) :
    ∃ A : Fin k → Set X, (∀ j, A j ⊆ S ∧ MeasurableSet (A j) ∧ 0 < μ (A j)) ∧
      Pairwise (Disjoint on A) := by
  induction k generalizing S with
  | zero => exact ⟨fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
  | succ k ih =>
    obtain ⟨A,hA,hAm,hAp,hAl⟩ := exists_nontrivial_compact_measure_split μ S hS hp
    have hdiffm : MeasurableSet (S \ A) := hS.diff hAm
    have hdiffp : 0 < μ (S \ A) := by
      rw [measure_diff hA hAm.nullMeasurableSet (measure_ne_top _ _)]
      exact tsub_pos_of_lt hAl
    obtain ⟨B,hB,hBd⟩ := ih (S \ A) hdiffm hdiffp
    let C : Fin (k+1) → Set X := Fin.cases A B
    refine ⟨C, fun j => ?_, ?_⟩
    · refine Fin.cases ⟨hA,hAm,hAp⟩ (fun l => ?_) j
      exact ⟨(hB l).1.trans Set.diff_subset,(hB l).2⟩
    · intro i j
      change i ≠ j → Disjoint (C i) (C j)
      refine Fin.cases ?_ (fun a => ?_) i
      · refine Fin.cases ?_ (fun b => ?_) j
        · intro h; exact False.elim (h rfl)
        · intro _
          exact Set.disjoint_left.mpr (fun x hA' hB' => ((hB b).1 hB').2 hA')
      · refine Fin.cases ?_ (fun b => ?_) j
        · intro _
          exact Set.disjoint_left.mpr (fun x hB' hA' => ((hB a).1 hB').2 hA')
        · intro h
          exact hBd (fun he => h (congrArg Fin.succ he))

theorem wernerSpherePrior_disjoint_positive_pieces (n : ℕ) (hn : 0<n)
    (k : ℕ) (S : Set (WernerSphere (n+1))) (hS : MeasurableSet S) (hp : 0 < wernerSpherePrior n S) :
    ∃ A : Fin k → Set (WernerSphere (n+1)),
      (∀ j, A j ⊆ S ∧ MeasurableSet (A j) ∧ 0 < wernerSpherePrior n (A j)) ∧
      Pairwise (Disjoint on A) := by
  letI := wernerSpherePrior_noAtoms n hn
  exact exists_disjoint_positive_compact_pieces (wernerSpherePrior n) k S hS hp

end WernerThreshold
