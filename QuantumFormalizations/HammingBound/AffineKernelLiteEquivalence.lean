module

public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyData
public import QuantumFormalizations.HammingBound.QutritSparseEarlyInteriorData
public import QuantumFormalizations.HammingBound.QutritAffineSlabsSkip

@[expose] public section

namespace QuantumFormalizations.HammingBound
open scoped BigOperators Matrix

private theorem lite_factorial (n : ℕ) : HammingKernelLite.factorial n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [HammingKernelLite.factorial,Nat.factorial_succ,ih]

private theorem lite_choose (n k : ℕ) : HammingKernelLite.fastChoose n k = fastChoose n k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [HammingKernelLite.fastChoose,fastChoose,ih]

private theorem lite_bernsteinWeight (d i k : ℕ) :
    HammingKernelLite.bernsteinWeight d i k = bernsteinIntWeight d i k := by
  simp only [HammingKernelLite.bernsteinWeight,bernsteinIntWeight,lite_factorial,lite_choose]

private theorem lite_affineWeight (D L W d i k : ℕ) :
    HammingKernelLite.affineWeight D L W d i k = affineIntWeight D L W d i k := by
  unfold HammingKernelLite.affineWeight affineIntWeight
  rw [show HammingKernelLite.affineRangeSum = affineRangeSum from rfl,affineRangeSum_eq]
  simp only [lite_bernsteinWeight,lite_choose]

private theorem lite_weightTable (D L W d : ℕ) :
    HammingKernelLite.bernWeightTable D L W d = bernWeightTable D L W d := by
  simp only [HammingKernelLite.bernWeightTable,bernWeightTable,lite_affineWeight]

private theorem lite_readWeight (D L W d : ℕ) (T : Array (Array ℤ)) (i k : ℕ) :
    HammingKernelLite.bernGetWeight D L W d T i k = bernGetWeight D L W d T i k := by
  simp only [HammingKernelLite.bernGetWeight,bernGetWeight,lite_affineWeight]

private theorem lite_vec3 (u v w : ℕ) : HammingKernelLite.vec3 u v w = ![u,v,w] := by
  funext i
  fin_cases i <;> rfl

theorem affineKernelLite_check3_eq (D L W d : Fin 3 → ℕ) (a : (Fin 3 → ℕ) → ℤ)
    (i : ℕ) : HammingKernelLite.checkAffineSlab3Skip D L W d a i =
      checkAffineSlab3Skip D L W d a i := by
  simp only [HammingKernelLite.checkAffineSlab3Skip,checkAffineSlab3Skip,
    HammingKernelLite.affineSlab3Skip,affineSlab3Skip,lite_readWeight,lite_weightTable,lite_vec3]
  rfl

theorem affineKernelLite_check4_eq (D L W d : Fin 4 → ℕ) (a : (Fin 4 → ℕ) → ℤ)
    (i j : ℕ) : HammingKernelLite.checkAffineSlab4Skip D L W d a i j =
      checkAffineSlab4Skip D L W d a i j := by
  simp only [HammingKernelLite.checkAffineSlab4Skip,checkAffineSlab4Skip,affineKernelLite_check3_eq,
    HammingKernelLite.affineFirstCoeff4Skip,affineFirstCoeff4Skip,lite_readWeight,lite_weightTable]
  rfl

theorem affineKernelLite_early_coeff (k : Fin 4 → ℕ) :
    HammingKernelLite.multEarlyInteriorCoeff k = multEarlyInteriorCoeff k := rfl

#print axioms affineKernelLite_check4_eq
#print axioms affineKernelLite_early_coeff
end QuantumFormalizations.HammingBound
