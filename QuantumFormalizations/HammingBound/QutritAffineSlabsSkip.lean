module

public import QuantumFormalizations.HammingBound.QutritAffineSlabsFour

@[expose] public section

namespace QuantumFormalizations.HammingBound
open scoped BigOperators Matrix

def affineTimesWeight (weight : ℤ) (coefficient : Unit → ℤ) : ℤ :=
  if weight = 0 then 0 else coefficient () * weight

theorem affineTimesWeight_eq (weight : ℤ) (coefficient : Unit → ℤ) :
    affineTimesWeight weight coefficient = coefficient () * weight := by
  by_cases h : weight = 0 <;> simp [affineTimesWeight,h]

def affineSlab3Skip (D L W d : Fin 3 → ℕ) (a : (Fin 3 → ℕ) → ℤ)
    (i : ℕ) : Array (Array ℤ) :=
  let T0 := bernWeightTable (D 0) (L 0) (W 0) (d 0)
  let T1 := bernWeightTable (D 1) (L 1) (W 1) (d 1)
  let T2 := bernWeightTable (D 2) (L 2) (W 2) (d 2)
  let b := affineTable2 (d 1) (d 2) fun v w =>
    affineRangeSum (d 0+1) fun u => affineTimesWeight (bernGetWeight (D 0) (L 0) (W 0) (d 0) T0 i u) fun _ => a ![u,v,w]
  let c := affineTable2 (d 1) (d 2) fun j w =>
    affineRangeSum (d 1+1) fun v => affineTimesWeight (bernGetWeight (D 1) (L 1) (W 1) (d 1) T1 j v) fun _ => affineTableRead2 b v w
  affineTable2 (d 1) (d 2) fun j k =>
    affineRangeSum (d 2+1) fun w => affineTimesWeight (bernGetWeight (D 2) (L 2) (W 2) (d 2) T2 k w) fun _ => affineTableRead2 c j w

theorem affineSlab3Skip_read (D L W d : Fin 3 → ℕ) (a : (Fin 3 → ℕ) → ℤ)
    (i j k : ℕ) (hi : i≤d 0) (hj : j≤d 1) (hk : k≤d 2) :
    affineTableRead2 (affineSlab3Skip D L W d a i) j k =
      table3Read (affineControlArray3 D L W d a) i j k := by
  unfold affineSlab3Skip affineControlArray3
  dsimp only
  simp only [affineTimesWeight_eq]
  rw [affineTableRead2_eq _ _ _ _ _ hj hk, table3_read _ _ _ _ _ hi hj hk, affineRangeSum_eq]
  apply Finset.sum_congr rfl
  intro w hw
  have hw' : w≤d 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hw)
  rw [affineTableRead2_eq _ _ _ _ _ hj hw', table3_read _ _ _ _ _ hi hj hw',
    affineRangeSum_eq, bernGetWeight_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro v hv
  have hv' : v≤d 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
  rw [affineTableRead2_eq _ _ _ _ _ hv' hw', table3_read _ _ _ _ _ hi hv' hw',
    affineRangeSum_eq, bernGetWeight_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  rw [bernGetWeight_eq]

def checkAffineSlab3Skip (D L W d : Fin 3 → ℕ) (a : (Fin 3 → ℕ) → ℤ)
    (i : ℕ) : Bool :=
  let A := affineSlab3Skip D L W d a i
  (List.range (d 1+1)).all fun j =>
    (List.range (d 2+1)).all fun k => decide (0 ≤ affineTableRead2 A j k)

theorem checkAffineSlab3Skip_eq (D L W d : Fin 3 → ℕ) (a : (Fin 3 → ℕ) → ℤ)
    (i : ℕ) (hi : i ≤ d 0) : checkAffineSlab3Skip D L W d a i = checkAffineSlab3 D L W d a i := by
  apply Bool.eq_iff_iff.mpr
  unfold checkAffineSlab3Skip checkAffineSlab3
  dsimp only
  simp only [List.all_eq_true]
  constructor <;> intro h j hj k hk
  · rw [affineSlab3_eq D L W d a i j k hi (Nat.lt_succ_iff.mp (List.mem_range.mp hj)) (Nat.lt_succ_iff.mp (List.mem_range.mp hk)),
        ← affineSlab3Skip_read D L W d a i j k hi (Nat.lt_succ_iff.mp (List.mem_range.mp hj)) (Nat.lt_succ_iff.mp (List.mem_range.mp hk))]
    exact h j hj k hk
  · rw [affineSlab3Skip_read D L W d a i j k hi (Nat.lt_succ_iff.mp (List.mem_range.mp hj)) (Nat.lt_succ_iff.mp (List.mem_range.mp hk)),
        ← affineSlab3_eq D L W d a i j k hi (Nat.lt_succ_iff.mp (List.mem_range.mp hj)) (Nat.lt_succ_iff.mp (List.mem_range.mp hk))]
    exact h j hj k hk

def affineFirstCoeff4Skip (D L W d : Fin 4 → ℕ) (a : (Fin 4 → ℕ) → ℤ)
    (i : ℕ) : (Fin 3 → ℕ) → ℤ :=
  let T := bernWeightTable (D 0) (L 0) (W 0) (d 0)
  fun b => affineRangeSum (d 0+1) fun k =>
    affineTimesWeight (bernGetWeight (D 0) (L 0) (W 0) (d 0) T i k) fun _ =>
      a (Matrix.vecCons k b)

theorem affineFirstCoeff4Skip_eq (D L W d : Fin 4 → ℕ) (a : (Fin 4 → ℕ) → ℤ) (i : ℕ) :
    affineFirstCoeff4Skip D L W d a i = affineFirstCoeff4 D L W d a i := by
  simp only [affineFirstCoeff4Skip, affineFirstCoeff4, affineTimesWeight_eq]

def checkAffineSlab4Skip (D L W d : Fin 4 → ℕ) (a : (Fin 4 → ℕ) → ℤ)
    (i j : ℕ) : Bool :=
  checkAffineSlab3Skip (dropFin4 D) (dropFin4 L) (dropFin4 W) (dropFin4 d)
    (affineFirstCoeff4Skip D L W d a i) j

theorem checkAffineSlab4Skip_eq (D L W d : Fin 4 → ℕ) (a : (Fin 4 → ℕ) → ℤ)
    (i j : ℕ) (hj : j ≤ d 1) :
    checkAffineSlab4Skip D L W d a i j = checkAffineSlab4 D L W d a i j := by
  unfold checkAffineSlab4Skip checkAffineSlab4
  rw [affineFirstCoeff4Skip_eq,checkAffineSlab3Skip_eq _ _ _ _ _ _ hj]

#print axioms checkAffineSlab4Skip_eq
end QuantumFormalizations.HammingBound
