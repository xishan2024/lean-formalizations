module

public import QuantumFormalizations.HammingBound.GridKernelLite
public import QuantumFormalizations.HammingBound.QutritMultiplierGridCoefficients
public import QuantumFormalizations.HammingBound.QutritAffineSlabs

@[expose] public section
namespace QuantumFormalizations.HammingBound
open scoped BigOperators Matrix

theorem multiplierGridCoeff_lite_eq (a : (Fin 4 → ℕ) → ℤ) (w lam : ℤ) (i j : ℕ) :
    HammingKernelLite.multiplierGridCoeff a w lam i j =
      multiplierGridCoefficient a w lam i j := by
  have h (i j k l : ℕ) : HammingKernelLite.vec4 i j k l = ![i,j,k,l] := by
    funext u
    fin_cases u <;> rfl
  unfold HammingKernelLite.multiplierGridCoeff multiplierGridCoefficient
  simp only [show HammingKernelLite.affineRangeSum = affineRangeSum from rfl,affineRangeSum_eq,h]

theorem multiplierGridRow_sound (a : (Fin 4 → ℕ) → ℤ) (w lam : ℤ)
    (M i j : ℕ) (hj : j < M) (L : List ℤ)
    (hL : HammingKernelLite.multiplierGridRow a w lam M i = L) :
    multiplierGridCoefficient a w lam i j = L.getD j 0 := by
  rw [← multiplierGridCoeff_lite_eq, ← hL]
  simp [HammingKernelLite.multiplierGridRow,List.getD_eq_getElem?_getD,
    List.getElem?_range,hj]

#print axioms multiplierGridRow_sound
end QuantumFormalizations.HammingBound
