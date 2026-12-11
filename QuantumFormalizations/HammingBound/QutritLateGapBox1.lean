module

import QuantumFormalizations.HammingBound.QutritLateGapBox1Slab0
import QuantumFormalizations.HammingBound.QutritLateGapBox1Slab1
import QuantumFormalizations.HammingBound.QutritLateGapBox1Slab2
import QuantumFormalizations.HammingBound.QutritLateGapBox1Slab3
import QuantumFormalizations.HammingBound.QutritLateGapBox1Slab4
import QuantumFormalizations.HammingBound.QutritLateGapBox1Slab5
import QuantumFormalizations.HammingBound.QutritLateGapBox1Slab6
import QuantumFormalizations.HammingBound.QutritLateGapBox1Slab7
import QuantumFormalizations.HammingBound.QutritLateGapBox1Slab8
import QuantumFormalizations.HammingBound.QutritLateGapBox1Slab9
import QuantumFormalizations.HammingBound.QutritLateGapBox1Slab10
public import QuantumFormalizations.HammingBound.QutritHalfGapLateInteriorData
public import QuantumFormalizations.HammingBound.AffineKernelLiteEquivalence

@[expose] public section
namespace QuantumFormalizations.HammingBound

private theorem geoD : coreBoxD 1 = HammingKernelLite.gapLateBoxD1 := by
  funext k
  fin_cases k <;> decide +kernel

private theorem geoL : coreBoxL 1 = HammingKernelLite.gapLateBoxL1 := by
  funext k
  fin_cases k <;> decide +kernel

private theorem degree : gapLateDegree = HammingKernelLite.gapLateDegree := by
  funext k
  fin_cases k <;> decide +kernel

private theorem coeff : gapLateCoeff = HammingKernelLite.gapLateCoeff := rfl

theorem gapLate_box1 :
    fastCheckAffine3 (coreBoxD 1) (coreBoxL 1) (fun _ => 1)
      gapLateDegree gapLateCoeff = true := by
  apply fastCheckAffine3_of_slabs
  intro i hi
  rw [← checkAffineSlab3Skip_eq _ _ _ _ _ _ hi, ← affineKernelLite_check3_eq,
    geoD, geoL, degree, coeff]
  change i ≤ 10 at hi
  interval_cases i
  · exact HammingKernelLite.gapLateKernel_box1_slab0
  · exact HammingKernelLite.gapLateKernel_box1_slab1
  · exact HammingKernelLite.gapLateKernel_box1_slab2
  · exact HammingKernelLite.gapLateKernel_box1_slab3
  · exact HammingKernelLite.gapLateKernel_box1_slab4
  · exact HammingKernelLite.gapLateKernel_box1_slab5
  · exact HammingKernelLite.gapLateKernel_box1_slab6
  · exact HammingKernelLite.gapLateKernel_box1_slab7
  · exact HammingKernelLite.gapLateKernel_box1_slab8
  · exact HammingKernelLite.gapLateKernel_box1_slab9
  · exact HammingKernelLite.gapLateKernel_box1_slab10

#print axioms gapLate_box1
end QuantumFormalizations.HammingBound
