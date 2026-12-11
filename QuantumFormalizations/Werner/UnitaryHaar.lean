module

public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.Tactic

/-! The compact group of complex unitary matrices, with normalized Haar law.
Only left invariance will be needed for overlaps represented by U†ψ. -/

@[expose] public section

noncomputable section
open Set Matrix MeasureTheory MeasureTheory.Measure TopologicalSpace
open Topology
open scoped BigOperators
namespace WernerProjective

abbrev UnitaryMatrices (d : ℕ) := Matrix.unitaryGroup (Fin d) ℂ

instance unitaryTopologicalGroup (d : ℕ) : IsTopologicalGroup (UnitaryMatrices d) where
  continuous_mul :=
    ((continuous_subtype_val.comp continuous_fst).matrix_mul
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  continuous_inv := continuous_subtype_val.star.subtype_mk _

instance unitaryMeasurableSpace (d : ℕ) : MeasurableSpace (UnitaryMatrices d) :=
  borel (UnitaryMatrices d)

instance unitaryBorelSpace (d : ℕ) : BorelSpace (UnitaryMatrices d) := ⟨rfl⟩

theorem unitaryEntry_norm_le_one (d : ℕ) (U : UnitaryMatrices d) (i j : Fin d) :
    ‖U i j‖ ≤ 1 := by
  have h := congrArg (fun A : Matrix (Fin d) (Fin d) ℂ => (A j j).re) (Matrix.UnitaryGroup.star_mul_self U)
  simp only [Matrix.mul_apply, Matrix.star_apply, Complex.re_sum,
    Matrix.one_apply_eq, Complex.one_re] at h
  have hn (z : ℂ) : (star z*z).re = Complex.normSq z := by
    rw [show star z = (starRingEnd ℂ) z from rfl, ← Complex.normSq_eq_conj_mul_self]
    simp
  simp_rw [hn] at h
  have hbound : Complex.normSq (U i j) ≤ 1 := by
    rw [← h]
    exact Finset.single_le_sum (fun k _ => Complex.normSq_nonneg (U k j)) (Finset.mem_univ i)
  rw [← Complex.sq_norm] at hbound
  nlinarith [norm_nonneg (U i j)]

theorem unitaryMatrices_compact_set (d : ℕ) :
    IsCompact (Matrix.unitaryGroup (Fin d) ℂ : Set (Matrix (Fin d) (Fin d) ℂ)) := by
  let B : Set ℂ := Metric.closedBall 0 1
  let Box : Set (Matrix (Fin d) (Fin d) ℂ) :=
    Set.univ.pi (fun _ : Fin d => Set.univ.pi (fun _ : Fin d => B))
  have hc : IsCompact Box := isCompact_univ_pi fun _ =>
    isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hclosed : IsClosed
      (Matrix.unitaryGroup (Fin d) ℂ : Set (Matrix (Fin d) (Fin d) ℂ)) := by
    have he : (Matrix.unitaryGroup (Fin d) ℂ : Set (Matrix (Fin d) (Fin d) ℂ)) =
        {U | star U * U = 1} := by
      ext U
      exact Matrix.mem_unitaryGroup_iff'
    rw [he]
    exact isClosed_eq (continuous_id.star.matrix_mul continuous_id) continuous_const
  apply hc.of_isClosed_subset hclosed
  intro U hU
  apply Set.mem_pi.mpr
  intro i _
  apply Set.mem_pi.mpr
  intro j _
  change dist (U i j) 0 ≤ 1
  simp only [dist_zero_right]
  exact unitaryEntry_norm_le_one d ⟨U,hU⟩ i j

instance unitaryCompactSpace (d : ℕ) : CompactSpace (UnitaryMatrices d) :=
  isCompact_iff_compactSpace.mp (unitaryMatrices_compact_set d)

def unitaryPositiveCompact (d : ℕ) : PositiveCompacts (UnitaryMatrices d) :=
  ⟨⟨univ,isCompact_univ⟩, by simp⟩

def unitaryHaar (d : ℕ) : Measure (UnitaryMatrices d) := haarMeasure (unitaryPositiveCompact d)

instance unitaryHaar_probability (d : ℕ) : IsProbabilityMeasure (unitaryHaar d) :=
  ⟨haarMeasure_self (K₀:=unitaryPositiveCompact d)⟩

instance unitaryHaar_left_invariant (d : ℕ) : Measure.IsMulLeftInvariant (unitaryHaar d) := by
  unfold unitaryHaar
  infer_instance

#print axioms WernerProjective.unitaryMatrices_compact_set
#print axioms WernerProjective.unitaryHaar_probability
end WernerProjective
