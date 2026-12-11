module

import QuantumFormalizations.HammingBound.QutritLateGapBox2Slab0
import QuantumFormalizations.HammingBound.QutritLateGapBox2Slab1
import QuantumFormalizations.HammingBound.QutritLateGapBox2Slab2
import QuantumFormalizations.HammingBound.QutritLateGapBox2Slab3
import QuantumFormalizations.HammingBound.QutritLateGapBox2Slab4
import QuantumFormalizations.HammingBound.QutritLateGapBox2Slab5
import QuantumFormalizations.HammingBound.QutritLateGapBox2Slab6
import QuantumFormalizations.HammingBound.QutritLateGapBox2Slab7
import QuantumFormalizations.HammingBound.QutritLateGapBox2Slab8
import QuantumFormalizations.HammingBound.QutritLateGapBox2Slab9
import QuantumFormalizations.HammingBound.QutritLateGapBox2Slab10
public import QuantumFormalizations.HammingBound.QutritHalfGapLateInteriorData
public import QuantumFormalizations.HammingBound.AffineKernelLiteEquivalence

@[expose] public section
namespace QuantumFormalizations.HammingBound

private theorem geoD : coreBoxD 2 = HammingKernelLite.gapLateBoxD2 := by
  funext k
  fin_cases k <;> decide +kernel

private theorem geoL : coreBoxL 2 = HammingKernelLite.gapLateBoxL2 := by
  funext k
  fin_cases k <;> decide +kernel

private theorem degree : gapLateDegree = HammingKernelLite.gapLateDegree := by
  funext k
  fin_cases k <;> decide +kernel

private theorem coeff : gapLateCoeff = HammingKernelLite.gapLateCoeff := rfl

theorem gapLate_box2 :
    fastCheckAffine3 (coreBoxD 2) (coreBoxL 2) (fun _ => 1)
      gapLateDegree gapLateCoeff = true := by
  apply fastCheckAffine3_of_slabs
  intro i hi
  rw [← checkAffineSlab3Skip_eq _ _ _ _ _ _ hi, ← affineKernelLite_check3_eq,
    geoD, geoL, degree, coeff]
  change i ≤ 10 at hi
  interval_cases i
  · exact HammingKernelLite.gapLateKernel_box2_slab0
  · exact HammingKernelLite.gapLateKernel_box2_slab1
  · exact HammingKernelLite.gapLateKernel_box2_slab2
  · exact HammingKernelLite.gapLateKernel_box2_slab3
  · exact HammingKernelLite.gapLateKernel_box2_slab4
  · exact HammingKernelLite.gapLateKernel_box2_slab5
  · exact HammingKernelLite.gapLateKernel_box2_slab6
  · exact HammingKernelLite.gapLateKernel_box2_slab7
  · exact HammingKernelLite.gapLateKernel_box2_slab8
  · exact HammingKernelLite.gapLateKernel_box2_slab9
  · exact HammingKernelLite.gapLateKernel_box2_slab10

#print axioms gapLate_box2
end QuantumFormalizations.HammingBound
