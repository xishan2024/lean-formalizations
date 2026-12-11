module

public import QuantumFormalizations.Werner.ProjectiveUpper
public import QuantumFormalizations.Werner.FiniteSettingsCompactness

/-! Compact space of density matrices with the entry topology. -/

@[expose] public section

noncomputable section
open Matrix MeasureTheory Set
open scoped BigOperators Matrix ComplexOrder Topology
namespace WernerThreshold

variable {J : Type*} [Fintype J] [DecidableEq J]

def densitySet (J : Type*) [Fintype J] [DecidableEq J] : Set (Matrix J J ℂ) :=
  {A | A.PosSemidef ∧ A.trace=1}

abbrev DensitySpace (J : Type*) [Fintype J] [DecidableEq J] := ↥(densitySet J)

theorem continuous_sesqMatrix (u v : J → ℂ) :
    Continuous (fun A : Matrix J J ℂ => sesqMatrix A u v) := by
  simp_rw [sesqMatrix_expand]
  exact continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
    (continuous_const.mul (continuous_id.matrix_elem i j)).mul continuous_const

theorem matrixPSDisClosed : IsClosed {A : Matrix J J ℂ | A.PosSemidef} := by
  have eq : {A : Matrix J J ℂ | A.PosSemidef} =
      {A : Matrix J J ℂ | Aᴴ=A} ∩
        ⋂ v : J → ℂ, ({A | 0 ≤ (sesqMatrix A v v).re} ∩ {A | (sesqMatrix A v v).im=0}) := by
    ext A
    rw [mem_inter_iff, mem_iInter]
    change A.PosSemidef ↔ _
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    change (A.IsHermitian ∧ ∀ v, 0 ≤ sesqMatrix A v v) ↔ _
    simp [RCLike.nonneg_iff (K:=ℂ), Matrix.IsHermitian]
  rw [eq]
  apply IsClosed.inter (isClosed_eq continuous_id.star continuous_id)
  exact isClosed_iInter fun v =>
    (isClosed_le continuous_const (Complex.continuous_re.comp (continuous_sesqMatrix v v))).inter
      (isClosed_eq (Complex.continuous_im.comp (continuous_sesqMatrix v v)) continuous_const)

theorem densitySet_isClosed : IsClosed (densitySet J) :=
  matrixPSDisClosed.inter (isClosed_eq (continuous_finset_sum _ fun i _ =>
    continuous_id.matrix_elem i i) continuous_const)

theorem densitySet_entry_norm_bound (A : Matrix J J ℂ) (hA : A ∈ densitySet J) (i j : J) :
    ‖A i j‖ ≤ 1 := by
  let e : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  let B : Local (Fintype.card J) := A.submatrix e e
  have ht : B.trace=1 := (Equiv.sum_comp e (fun k => A k k)).trans hA.2
  have he := density_entry_norm_le_one B (hA.1.submatrix e) ht (e.symm i) (e.symm j)
  simpa only [B, Matrix.submatrix_apply, Equiv.apply_symm_apply] using he

theorem densitySet_isCompact : IsCompact (densitySet J) := by
  let B : Set ℂ := Metric.closedBall 0 1
  let Box : Set (Matrix J J ℂ) := Set.univ.pi (fun _ : J => Set.univ.pi (fun _ : J => B))
  have hc : IsCompact Box :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  apply hc.of_isClosed_subset densitySet_isClosed
  intro A hA
  apply Set.mem_pi.mpr
  intro i _
  apply Set.mem_pi.mpr
  intro j _
  change dist (A i j) 0 ≤ 1
  rw [dist_zero_right]
  exact densitySet_entry_norm_bound A hA i j

instance densityCompactSpace : CompactSpace (DensitySpace J) :=
  isCompact_iff_compactSpace.mp densitySet_isCompact

instance densityPseudoMetrizable : TopologicalSpace.PseudoMetrizableSpace (DensitySpace J) := by
  letI : TopologicalSpace.PseudoMetrizableSpace (Matrix J J ℂ) :=
    (inferInstance : TopologicalSpace.PseudoMetrizableSpace (J → J → ℂ))
  infer_instance

instance densityMeasurableSpace : MeasurableSpace (DensitySpace J) := borel _
instance densityBorelSpace : BorelSpace (DensitySpace J) := ⟨rfl⟩

theorem densityEntry_continuous (i j : J) :
    Continuous (fun x : DensitySpace J => x.val i j) :=
  continuous_subtype_val.matrix_elem i j

theorem density_matrix_measurable :
    @Measurable (DensitySpace J) (J → J → ℂ) _ _ Subtype.val :=
  Measurable.of_eval fun i => Measurable.of_eval fun j =>
    (densityEntry_continuous i j).measurable

#print axioms WernerThreshold.densitySet_isCompact
end WernerThreshold
