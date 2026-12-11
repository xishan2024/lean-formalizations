module

import QuantumFormalizations.HammingBound.QutritEarlyC0Slab00
import QuantumFormalizations.HammingBound.QutritEarlyC0Slab01
import QuantumFormalizations.HammingBound.QutritEarlyC0Slab02
import QuantumFormalizations.HammingBound.QutritEarlyC0Slab03
import QuantumFormalizations.HammingBound.QutritEarlyC0Slab04
import QuantumFormalizations.HammingBound.QutritEarlyC0Slab05
import QuantumFormalizations.HammingBound.QutritEarlyC0Slab06
import QuantumFormalizations.HammingBound.QutritEarlyC0Slab07
public import QuantumFormalizations.HammingBound.QutritSparseEarlyC0Sound
public import QuantumFormalizations.HammingBound.AffineKernelLiteEquivalence

@[expose] public section
namespace QuantumFormalizations.HammingBound

private theorem degree : multEarlyC0Degree = HammingKernelLite.multEarlyC0Degree := by
  funext k
  fin_cases k <;> rfl

private theorem coeff : multEarlyC0Coeff = HammingKernelLite.multEarlyC0Coeff := rfl

theorem multEarlyC0_controls_nonneg : multEarlyC0ControlOK := by
  unfold multEarlyC0ControlOK multEarlyC0Tree
  simp only [BernsteinSplitTree.leafBoxes,List.all_cons,List.all_nil,Bool.and_true]
  apply fastCheckAffine3_of_slabs
  intro i hi
  rw [← checkAffineSlab3Skip_eq _ _ _ _ _ _ hi, ← affineKernelLite_check3_eq, degree, coeff]
  change i ≤ 7 at hi
  interval_cases i
  · exact HammingKernelLite.c0SlabEarly0
  · exact HammingKernelLite.c0SlabEarly1
  · exact HammingKernelLite.c0SlabEarly2
  · exact HammingKernelLite.c0SlabEarly3
  · exact HammingKernelLite.c0SlabEarly4
  · exact HammingKernelLite.c0SlabEarly5
  · exact HammingKernelLite.c0SlabEarly6
  · exact HammingKernelLite.c0SlabEarly7

#print axioms multEarlyC0_controls_nonneg
end QuantumFormalizations.HammingBound
