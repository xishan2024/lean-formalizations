module

public import QuantumFormalizations.HammingBound.QutritCachedAffineWeights

@[expose] public section

namespace QuantumFormalizations.HammingBound
open scoped BigOperators Matrix

def affineRangeSum (n : ℕ) (f : ℕ → ℤ) : ℤ := ((List.range n).map f).sum

theorem affineRangeSum_eq (n : ℕ) (f : ℕ → ℤ) :
    affineRangeSum n f = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp [affineRangeSum]
  | succ n ih =>
    simp only [affineRangeSum, List.range_succ, List.map_append, List.sum_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Finset.sum_range_succ] at ih ⊢
    rw [ih]

def affineTable2 (p q : ℕ) (f : ℕ → ℕ → ℤ) : Array (Array ℤ) :=
  Array.ofFn (fun j : Fin (p+1) => Array.ofFn (fun k : Fin (q+1) => f j k))

def affineTableRead2 (A : Array (Array ℤ)) (j k : ℕ) : ℤ :=
  ((A[j]?.getD #[])[k]?.getD 0)

theorem affineTableRead2_eq (p q : ℕ) (f : ℕ → ℕ → ℤ) (j k : ℕ)
    (hj : j ≤ p) (hk : k ≤ q) : affineTableRead2 (affineTable2 p q f) j k = f j k := by
  have hJ : j < p+1 := by omega
  have hK : k < q+1 := by omega
  simp [affineTableRead2,affineTable2,Array.getElem?_eq_getElem,hJ,hK]

def affineSlab3 (D L W d : Fin 3 → ℕ) (a : (Fin 3 → ℕ) → ℤ)
    (i : ℕ) : Array (Array ℤ) :=
  let T0 := bernWeightTable (D 0) (L 0) (W 0) (d 0)
  let T1 := bernWeightTable (D 1) (L 1) (W 1) (d 1)
  let T2 := bernWeightTable (D 2) (L 2) (W 2) (d 2)
  let b := affineTable2 (d 1) (d 2) fun v w =>
    affineRangeSum (d 0+1) fun u => a ![u,v,w]*bernGetWeight (D 0) (L 0) (W 0) (d 0) T0 i u
  let c := affineTable2 (d 1) (d 2) fun j w =>
    affineRangeSum (d 1+1) fun v => affineTableRead2 b v w*bernGetWeight (D 1) (L 1) (W 1) (d 1) T1 j v
  affineTable2 (d 1) (d 2) fun j k =>
    affineRangeSum (d 2+1) fun w => affineTableRead2 c j w*bernGetWeight (D 2) (L 2) (W 2) (d 2) T2 k w

theorem affineSlab3_eq (D L W d : Fin 3 → ℕ) (a : (Fin 3 → ℕ) → ℤ)
    (i j k : ℕ) (hi : i≤d 0) (hj : j≤d 1) (hk : k≤d 2) :
    affineTableRead2 (affineSlab3 D L W d a i) j k =
      table3Read (affineControlArray3 D L W d a) i j k := by
  unfold affineSlab3 affineControlArray3
  dsimp only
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

def checkAffineSlab3 (D L W d : Fin 3 → ℕ) (a : (Fin 3 → ℕ) → ℤ)
    (i : ℕ) : Bool :=
  let A := affineSlab3 D L W d a i
  (List.range (d 1+1)).all fun j =>
    (List.range (d 2+1)).all fun k => decide (0 ≤ affineTableRead2 A j k)

theorem fastCheckAffine3_of_slabs (D L W d : Fin 3 → ℕ) (a : (Fin 3 → ℕ) → ℤ)
    (h : ∀ i ≤ d 0, checkAffineSlab3 D L W d a i = true) :
    fastCheckAffine3 D L W d a = true := by
  unfold fastCheckAffine3
  rw [decide_eq_true_eq, Finset.card_eq_zero]
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hn
  have hs := Finset.mem_filter.mp hn
  have hb (j : Fin 3) : i j ≤ d j := by
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp ((Fintype.mem_piFinset.mp hs.1) j))
  have hh := h (i 0) (hb 0)
  unfold checkAffineSlab3 at hh
  have hm := List.all_eq_true.mp hh (i 1) (List.mem_range.mpr (by have := hb 1; omega))
  have hn := List.all_eq_true.mp hm (i 2) (List.mem_range.mpr (by have := hb 2; omega))
  have hv := of_decide_eq_true hn
  rw [affineSlab3_eq _ _ _ _ _ _ _ _ (hb 0) (hb 1) (hb 2)] at hv
  exact (not_lt_of_ge hv) hs.2

#print axioms fastCheckAffine3_of_slabs
end QuantumFormalizations.HammingBound
