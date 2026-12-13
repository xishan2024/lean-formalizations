module

public import QuantumFormalizations.HammingBound.KernelLiteEquivalence
public import QuantumFormalizations.HammingBound.KernelLiteWindowSeedEquivalence

@[expose] public section

namespace QuantumFormalizations.HammingBound
open HammingKernelLiteWindow

private theorem checkShells_exact (n t V s m : Nat) (O L : List Int)
    (hO : m+4 ≤ O.length) (hL : m ≤ L.length) :
    checkShells n t V m s O L =
      (List.range m).all (fun i => if HammingKernelLite.finiteShellValid t (s+i) then
        decide (0 ≤ defect n t (s+i) V (L[i]?.getD 0)
          (O[i]?.getD 0) (O[i+1]?.getD 0) (O[i+2]?.getD 0)
          (O[i+3]?.getD 0) (O[i+4]?.getD 0)) else true) := by
  induction m generalizing s O L with
  | zero => rfl
  | succ m ih =>
    obtain ⟨a,O, rfl⟩ := List.exists_cons_of_length_pos (by omega : 0 < O.length)
    simp only [List.length_cons] at hO
    obtain ⟨b,O, rfl⟩ := List.exists_cons_of_length_pos (by omega : 0 < O.length)
    simp only [List.length_cons] at hO
    obtain ⟨c,O, rfl⟩ := List.exists_cons_of_length_pos (by omega : 0 < O.length)
    simp only [List.length_cons] at hO
    obtain ⟨d,O, rfl⟩ := List.exists_cons_of_length_pos (by omega : 0 < O.length)
    simp only [List.length_cons] at hO
    obtain ⟨e,O, rfl⟩ := List.exists_cons_of_length_pos (by omega : 0 < O.length)
    obtain ⟨l,L, rfl⟩ := List.exists_cons_of_length_pos (by omega : 0 < L.length)
    simp only [List.length_cons] at hO hL
    rw [checkShells, ih (s+1) (b::c::d::e::O) L (by simp; omega) (by simp at hL; omega),
      List.range_succ_eq_map]
    simp only [List.all_cons,List.all_map, Function.comp_def, Nat.add_zero,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    congr 1
    apply congrArg ((List.range m).all)
    funext i
    rw [show s+1+i=s+(i+1) by omega]

private theorem overlap_length (n t j : Nat) :
    (HammingKernelLite.balancedSuffix n t j).length = j+1 := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [HammingKernelLite.balancedSuffix, List.length_cons, ih]

private theorem lloyd_length (n t : Nat) (a b : Int) (j : Nat) :
    (HammingKernelLite.seededLloydRev n t a b j).length = j+2 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [HammingKernelLite.seededLloydRev, List.length_cons, ih]

private theorem getD_append_zeros (O : List Int) (i : Nat) :
    ((O ++ [0,0])[i]?).getD 0 = (O[i]?).getD 0 := by
  by_cases hi : i < O.length
  · rw [List.getElem?_append_left hi]
  · have hnone : O[i]? = none := List.getElem?_eq_none (by omega)
    rw [List.getElem?_append_right (by omega), hnone]
    generalize i-O.length = k
    cases k with
    | zero => rfl
    | succ k => cases k <;> rfl

private theorem window_lookup (n t s k : Nat)
    (hs : HammingKernelLite.finiteShellValid t s) (hk : k ≤ 4) (hn : 2*t+2 ≤ n) :
    ((windowOverlaps n t)[s+k]?).getD 0 =
      HammingKernelLite.sharedBalancedOverlapGet n (HammingKernelLite.finiteBridgeStart t)
        (HammingKernelLite.sharedBalancedOverlapTable n t (HammingKernelLite.finiteBridgeStart t))
        ((s:Int)+(k:Int)-2) := by
  let j := HammingKernelLite.finiteBridgeStart t
  let O := HammingKernelLite.balancedSuffix n t (2*t+1-j)
  change (([0,0] ++ List.replicate j 0 ++ O ++ [0,0])[s+k]?).getD 0 =
    HammingKernelLite.sharedBalancedOverlapGet n j O.toArray ((s:Int)+(k:Int)-2)
  simp only [List.append_assoc]
  unfold HammingKernelLite.sharedBalancedOverlapGet
  by_cases h0 : s+k < 2
  · rw [List.getElem?_append_left (by simpa using h0), if_neg (by omega)]
    have hsmall : s+k = 0 ∨ s+k = 1 := by omega
    rcases hsmall with hh | hh <;> rw [hh] <;> rfl
  · rw [List.getElem?_append_right (by simp; omega)]
    have hb : j = 0 ∨ j+2 ≤ s := by
      exact finiteBridgeStart_compatible t s (show finiteShellValid t s from hs)
    have hj : j ≤ s+k-2 := by omega
    rw [List.getElem?_append_right (by simpa using hj), getD_append_zeros]
    have hs' := hs.2.1
    rw [if_pos (by constructor <;> omega), List.getElem?_toArray]
    have hidx : ((s:Int)+(k:Int)-2).toNat = s+k-2 := by omega
    rw [hidx]
    simp only [List.length_cons, List.length_nil, List.length_replicate]

private theorem window_row_eq (t n : Nat) (u : HammingKernelLite.RowSeed)
    (ht : 1 ≤ t) (hn : 2*t+2 ≤ n) :
    rowCheck t n u = HammingKernelLite.seededBalancedCheckLength t n u := by
  unfold rowCheck
  rw [checkShells_exact]
  · unfold HammingKernelLite.seededBalancedCheckLength
    apply congrArg ((List.range (2*t+1)).all)
    funext s
    by_cases hs : HammingKernelLite.finiteShellValid t s
    · simp only [Nat.zero_add, if_pos hs, defect, gammaStencil, HammingKernelLite.seededLloydRow,
        List.getElem?_toArray]
      rw [show s=s+0 by omega, window_lookup n t s 0 hs (by omega) hn,
        window_lookup n t s 1 hs (by omega) hn,
        window_lookup n t s 2 hs (by omega) hn,
        window_lookup n t s 3 hs (by omega) hn,
        window_lookup n t s 4 hs (by omega) hn]
      simp only [Nat.add_zero, HammingKernelLite.fastGammaFive, Int.natCast_zero, Int.natCast_one, Nat.cast_ofNat,
        show (s:Int)+1-2=(s:Int)-1 by omega, show (s:Int)+2-2=(s:Int) by omega,
        show (s:Int)+3-2=(s:Int)+1 by omega, show (s:Int)+4-2=(s:Int)+2 by omega,
        Int.add_zero] <;> rfl
    · simp only [Nat.zero_add, if_neg hs]
  · unfold windowOverlaps
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate,
      overlap_length]
    omega
  · rw [List.length_reverse, lloyd_length]
    omega

private theorem window_rows_eq (t n m : Nat) (u : HammingKernelLite.RowSeed)
    (ht : 1 ≤ t) (hn : 2*t+2 ≤ n) :
    HammingKernelLite.checkRows 8 t (rowCheck t) m n u =
      HammingKernelLite.checkRows 8 t (HammingKernelLite.seededBalancedCheckLength t) m n u := by
  induction m generalizing n u with
  | zero => rfl
  | succ m ih =>
    rw [HammingKernelLite.checkRows, HammingKernelLite.checkRows, window_row_eq t n u ht hn,
      ih (n+1) _ (by omega)]

theorem kernelWindow_lengthBlock_eq (t n m : Nat) (ht : 1 ≤ t) (hn : 2*t+2 ≤ n) :
    rowBlock t n m = sharedBalancedRowBlock t n m := by
  rw [← kernelLite_checkLengthBlock_eq]
  rw [rowBlock_eq_reference]
  unfold rowBlockReference HammingKernelLite.checkLengthBlock
  exact window_rows_eq t n m _ ht hn

#print axioms kernelWindow_lengthBlock_eq

end QuantumFormalizations.HammingBound
