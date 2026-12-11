module

public import QuantumFormalizations.HammingBound.QutritAffineSlabs

@[expose] public section

namespace QuantumFormalizations.HammingBound
open scoped BigOperators Matrix

/-- Contract the first input coordinate at one fixed output coordinate. -/
def affineFirstCoeff4 (D L W d : Fin 4 → ℕ) (a : (Fin 4 → ℕ) → ℤ)
    (i : ℕ) : (Fin 3 → ℕ) → ℤ :=
  let T := bernWeightTable (D 0) (L 0) (W 0) (d 0)
  fun b => affineRangeSum (d 0+1) fun k =>
    a (Matrix.vecCons k b) * bernGetWeight (D 0) (L 0) (W 0) (d 0) T i k

theorem affineFirstCoeff4_eq (D L W d : Fin 4 → ℕ) (a : (Fin 4 → ℕ) → ℤ)
    (i : ℕ) (b : Fin 3 → ℕ) :
    affineFirstCoeff4 D L W d a i b =
      ∑ k ∈ Finset.range (d 0+1),
        a (Matrix.vecCons k b) * affineIntWeight (D 0) (L 0) (W 0) (d 0) i k := by
  simp only [affineFirstCoeff4, affineRangeSum_eq, bernGetWeight_eq]

theorem affineIntControl4_first (D L W d i : Fin 4 → ℕ) (a : (Fin 4 → ℕ) → ℤ) :
    affineIntControl 3 (dropFin4 D) (dropFin4 L) (dropFin4 W) (dropFin4 d)
      (affineFirstCoeff4 D L W d a (i 0)) (dropFin4 i) =
      affineIntControl 4 D L W d a i := by
  unfold affineIntControl tensorAffineIntWeight
  rw [ratBox_sum4, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [affineFirstCoeff4_eq, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u _
  simp only [Fin.prod_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, dropFin4]
  ring

private theorem affineCheck_iff (m : ℕ) (D L W d : Fin m → ℕ) (a : (Fin m → ℕ) → ℤ) :
    checkAffineIntControls m D L W d a = true ↔
      ∀ i ∈ ratBoxIndices m d, 0 ≤ affineIntControl m D L W d a i := by
  unfold checkAffineIntControls
  rw [decide_eq_true_eq, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h i hi
    exact le_of_not_gt (fun hn => h i (Finset.mem_filter.mpr ⟨hi, hn⟩))
  · intro h i hi
    have hi' := Finset.mem_filter.mp hi
    exact (not_lt_of_ge (h i hi'.1)) hi'.2

/-- Check exactly the two last axes at fixed first and second output coordinates. -/
def checkAffineSlab4 (D L W d : Fin 4 → ℕ) (a : (Fin 4 → ℕ) → ℤ)
    (i j : ℕ) : Bool :=
  checkAffineSlab3 (dropFin4 D) (dropFin4 L) (dropFin4 W) (dropFin4 d)
    (affineFirstCoeff4 D L W d a i) j

theorem fastCheckAffine4_of_slabs (D L W d : Fin 4 → ℕ) (a : (Fin 4 → ℕ) → ℤ)
    (h : ∀ i ≤ d 0, ∀ j ≤ d 1, checkAffineSlab4 D L W d a i j = true) :
    fastCheckAffine4 D L W d a = true := by
  rw [fastCheckAffine4_eq, affineCheck_iff]
  intro i hi
  have hhead : i 0 ≤ d 0 :=
    Nat.lt_succ_iff.mp (Finset.mem_range.mp ((Fintype.mem_piFinset.mp hi) 0))
  have htail : dropFin4 i ∈ ratBoxIndices 3 (dropFin4 d) :=
    Fintype.mem_piFinset.mpr (fun k => Fintype.mem_piFinset.mp hi k.succ)
  have h3 := fastCheckAffine3_of_slabs (dropFin4 D) (dropFin4 L) (dropFin4 W) (dropFin4 d)
    (affineFirstCoeff4 D L W d a (i 0)) (fun k hk => h (i 0) hhead k hk)
  rw [fastCheckAffine3_eq, affineCheck_iff] at h3
  have hp := h3 (dropFin4 i) htail
  rwa [affineIntControl4_first] at hp

#print axioms fastCheckAffine4_of_slabs
end QuantumFormalizations.HammingBound
