module

public import QuantumFormalizations.HammingBound.KernelLengthSplit
public import QuantumFormalizations.HammingBound.KernelLite

@[expose] public section

namespace QuantumFormalizations.HammingBound

private def translateSeed (u : HammingKernelLite.RowSeed) : HammingKernelLength.RowSeed :=
  ⟨u.vol, u.edge, u.prevEdge⟩

private theorem volume_loop_eq (b n m j w : Nat) :
    HammingKernelLite.volumeLoop b n m j w = HammingKernelVolume.volumeLoop b n m j w := by
  induction m generalizing j w with
  | zero => rfl
  | succ m ih => simp only [HammingKernelLite.volumeLoop, HammingKernelVolume.volumeLoop, ih]

private theorem choose_eq (n j : Nat) : HammingKernelLite.fastChoose n j = fastChoose n j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [HammingKernelLite.fastChoose, fastChoose, ih]

private theorem balanced_step_eq (s N t k w : Nat) :
    HammingKernelLite.nextBalanced s N t k w = nextBalanced s N t k w := rfl

private theorem balanced_forward_eq (s N t m k w : Nat) :
    HammingKernelLite.balancedForward s N t m k w = balancedForward s N t m k w := by
  induction m generalizing k w with
  | zero => rfl
  | succ m ih =>
    simp only [HammingKernelLite.balancedForward, balancedForward, balanced_step_eq, ih]

private theorem balanced_increment_eq (n t s : Nat) :
    HammingKernelLite.fastBalancedIncrement n t s = fastBalancedIncrement n t s := by
  simp only [HammingKernelLite.fastBalancedIncrement, fastBalancedIncrement, choose_eq,
    balanced_forward_eq]

private theorem balanced_suffix_eq (n t m : Nat) :
    HammingKernelLite.balancedSuffix n t m = balancedSuffix n t m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [HammingKernelLite.balancedSuffix, balancedSuffix, balanced_increment_eq, ih]

private theorem overlap_table_eq (n t start : Nat) :
    HammingKernelLite.sharedBalancedOverlapTable n t start = sharedBalancedOverlapTable n t start := by
  simp only [HammingKernelLite.sharedBalancedOverlapTable, sharedBalancedOverlapTable,
    balanced_suffix_eq]

private theorem lloyd_update_eq (n t s : Nat) (x y : Int) :
    HammingKernelLite.lloydRadialUpdate n t s x y = lloydRadialUpdate n t s x y := rfl

private theorem seeded_lloyd_reverse_eq (n t : Nat) (a b : Int) (m : Nat) :
    HammingKernelLite.seededLloydRev n t a b m = seededLloydRev n t a b m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [HammingKernelLite.seededLloydRev, seededLloydRev, lloyd_update_eq, ih]

private theorem seeded_lloyd_eq (n t : Nat) (u : HammingKernelLite.RowSeed) :
    HammingKernelLite.seededLloydRow n t u = seededLloydRow n t (translateSeed u) := by
  simp only [HammingKernelLite.seededLloydRow, seededLloydRow, translateSeed,
    seeded_lloyd_reverse_eq]

private theorem translateSeed_start (n t : Nat) :
    translateSeed (HammingKernelLite.firstRowSeed n t) = firstRowSeed n t := by
  simp only [translateSeed, HammingKernelLite.firstRowSeed, firstRowSeed, volume_loop_eq, choose_eq]

private theorem translateSeed_next (b n t : Nat) (u : HammingKernelLite.RowSeed) :
    translateSeed (HammingKernelLite.nextRowSeed b n t u) =
      HammingKernelLength.nextRowSeed b n t (translateSeed u) := rfl

private theorem lite_checkLength_eq (t n : Nat) (u : HammingKernelLite.RowSeed) :
    HammingKernelLite.seededBalancedCheckLength t n u =
      seededBalancedCheckLength t n (translateSeed u) := by
  let J := finiteBridgeStart t
  have hJ : HammingKernelLite.finiteBridgeStart t = J := rfl
  simp only [HammingKernelLite.seededBalancedCheckLength, seededBalancedCheckLength, hJ,
    overlap_table_eq, seeded_lloyd_eq, translateSeed]
  rfl

private theorem lite_checkRows_eq (t len start : Nat) (u : HammingKernelLite.RowSeed) :
    HammingKernelLite.checkRows 8 t (HammingKernelLite.seededBalancedCheckLength t) len start u =
      HammingKernelLength.checkRows 8 t (seededBalancedCheckLength t) len start
        (translateSeed u) := by
  induction len generalizing start u with
  | zero => rfl
  | succ len ih =>
    rw [HammingKernelLite.checkRows, HammingKernelLength.checkRows, lite_checkLength_eq,
      ih, translateSeed_next]

theorem kernelLite_checkLengthBlock_eq (t start len : Nat) :
    HammingKernelLite.checkLengthBlock t start len = sharedBalancedRowBlock t start len := by
  unfold HammingKernelLite.checkLengthBlock sharedBalancedRowBlock
  rw [lite_checkRows_eq, translateSeed_start]

#print axioms kernelLite_checkLengthBlock_eq

end QuantumFormalizations.HammingBound
