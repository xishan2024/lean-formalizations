module

import QuantumFormalizations.HammingBound.QutritLateGapBox3Slab0
import QuantumFormalizations.HammingBound.QutritLateGapBox3Slab1
import QuantumFormalizations.HammingBound.QutritLateGapBox3Slab2
import QuantumFormalizations.HammingBound.QutritLateGapBox3Slab3
import QuantumFormalizations.HammingBound.QutritLateGapBox3Slab4
import QuantumFormalizations.HammingBound.QutritLateGapBox3Slab5
import QuantumFormalizations.HammingBound.QutritLateGapBox3Slab6
import QuantumFormalizations.HammingBound.QutritLateGapBox3Slab7
import QuantumFormalizations.HammingBound.QutritLateGapBox3Slab8
import QuantumFormalizations.HammingBound.QutritLateGapBox3Slab9
import QuantumFormalizations.HammingBound.QutritLateGapBox3Slab10
public import QuantumFormalizations.HammingBound.QutritHalfGapLateInteriorData
public import QuantumFormalizations.HammingBound.AffineKernelLiteEquivalence

@[expose] public section
namespace QuantumFormalizations.HammingBound

private theorem geoD : coreBoxD 3 = HammingKernelLite.gapLateBoxD3 := by
  funext k
  fin_cases k <;> decide +kernel

private theorem geoL : coreBoxL 3 = HammingKernelLite.gapLateBoxL3 := by
  funext k
  fin_cases k <;> decide +kernel

private theorem degree : gapLateDegree = HammingKernelLite.gapLateDegree := by
  funext k
  fin_cases k <;> decide +kernel

private theorem coeff : gapLateCoeff = HammingKernelLite.gapLateCoeff := rfl

theorem gapLate_box3 :
    fastCheckAffine3 (coreBoxD 3) (coreBoxL 3) (fun _ => 1)
      gapLateDegree gapLateCoeff = true := by
  apply fastCheckAffine3_of_slabs
  intro i hi
  rw [← checkAffineSlab3Skip_eq _ _ _ _ _ _ hi, ← affineKernelLite_check3_eq,
    geoD, geoL, degree, coeff]
  change i ≤ 10 at hi
  interval_cases i
  · exact HammingKernelLite.gapLateKernel_box3_slab0
  · exact HammingKernelLite.gapLateKernel_box3_slab1
  · exact HammingKernelLite.gapLateKernel_box3_slab2
  · exact HammingKernelLite.gapLateKernel_box3_slab3
  · exact HammingKernelLite.gapLateKernel_box3_slab4
  · exact HammingKernelLite.gapLateKernel_box3_slab5
  · exact HammingKernelLite.gapLateKernel_box3_slab6
  · exact HammingKernelLite.gapLateKernel_box3_slab7
  · exact HammingKernelLite.gapLateKernel_box3_slab8
  · exact HammingKernelLite.gapLateKernel_box3_slab9
  · exact HammingKernelLite.gapLateKernel_box3_slab10

#print axioms gapLate_box3
end QuantumFormalizations.HammingBound
