module

import QuantumFormalizations.HammingBound.QutritLateC0Slab00
import QuantumFormalizations.HammingBound.QutritLateC0Slab01
import QuantumFormalizations.HammingBound.QutritLateC0Slab02
import QuantumFormalizations.HammingBound.QutritLateC0Slab03
import QuantumFormalizations.HammingBound.QutritLateC0Slab04
import QuantumFormalizations.HammingBound.QutritLateC0Slab05
import QuantumFormalizations.HammingBound.QutritLateC0Slab06
import QuantumFormalizations.HammingBound.QutritLateC0Slab07
import QuantumFormalizations.HammingBound.QutritLateC0Slab08
import QuantumFormalizations.HammingBound.QutritLateC0Slab09
import QuantumFormalizations.HammingBound.QutritLateC0Slab10
import QuantumFormalizations.HammingBound.QutritLateC0Slab11
public import QuantumFormalizations.HammingBound.QutritSparseLateC0Sound
public import QuantumFormalizations.HammingBound.AffineKernelLiteEquivalence

@[expose] public section
namespace QuantumFormalizations.HammingBound

private theorem degree : multLateC0Degree = HammingKernelLite.multLateC0Degree := by
  funext k
  fin_cases k <;> rfl

private theorem coeff : multLateC0Coeff = HammingKernelLite.multLateC0Coeff := rfl

theorem multLateC0_controls_nonneg : multLateC0ControlOK := by
  unfold multLateC0ControlOK multLateC0Tree
  simp only [BernsteinSplitTree.leafBoxes,List.all_cons,List.all_nil,Bool.and_true]
  apply fastCheckAffine3_of_slabs
  intro i hi
  rw [← checkAffineSlab3Skip_eq _ _ _ _ _ _ hi, ← affineKernelLite_check3_eq, degree, coeff]
  change i ≤ 11 at hi
  interval_cases i
  · exact HammingKernelLite.c0SlabLate0
  · exact HammingKernelLite.c0SlabLate1
  · exact HammingKernelLite.c0SlabLate2
  · exact HammingKernelLite.c0SlabLate3
  · exact HammingKernelLite.c0SlabLate4
  · exact HammingKernelLite.c0SlabLate5
  · exact HammingKernelLite.c0SlabLate6
  · exact HammingKernelLite.c0SlabLate7
  · exact HammingKernelLite.c0SlabLate8
  · exact HammingKernelLite.c0SlabLate9
  · exact HammingKernelLite.c0SlabLate10
  · exact HammingKernelLite.c0SlabLate11

#print axioms multLateC0_controls_nonneg
end QuantumFormalizations.HammingBound
