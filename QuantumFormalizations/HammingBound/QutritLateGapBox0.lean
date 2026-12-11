module

import QuantumFormalizations.HammingBound.QutritLateGapBox0Slab0
import QuantumFormalizations.HammingBound.QutritLateGapBox0Slab1
import QuantumFormalizations.HammingBound.QutritLateGapBox0Slab2
import QuantumFormalizations.HammingBound.QutritLateGapBox0Slab3
import QuantumFormalizations.HammingBound.QutritLateGapBox0Slab4
import QuantumFormalizations.HammingBound.QutritLateGapBox0Slab5
import QuantumFormalizations.HammingBound.QutritLateGapBox0Slab6
import QuantumFormalizations.HammingBound.QutritLateGapBox0Slab7
import QuantumFormalizations.HammingBound.QutritLateGapBox0Slab8
import QuantumFormalizations.HammingBound.QutritLateGapBox0Slab9
import QuantumFormalizations.HammingBound.QutritLateGapBox0Slab10
public import QuantumFormalizations.HammingBound.QutritHalfGapLateInteriorData
public import QuantumFormalizations.HammingBound.AffineKernelLiteEquivalence

@[expose] public section
namespace QuantumFormalizations.HammingBound

private theorem geoD : coreBoxD 0 = HammingKernelLite.gapLateBoxD0 := by
  funext k
  fin_cases k <;> decide +kernel

private theorem geoL : coreBoxL 0 = HammingKernelLite.gapLateBoxL0 := by
  funext k
  fin_cases k <;> decide +kernel

private theorem degree : gapLateDegree = HammingKernelLite.gapLateDegree := by
  funext k
  fin_cases k <;> decide +kernel

private theorem coeff : gapLateCoeff = HammingKernelLite.gapLateCoeff := rfl

theorem gapLate_box0 :
    fastCheckAffine3 (coreBoxD 0) (coreBoxL 0) (fun _ => 1)
      gapLateDegree gapLateCoeff = true := by
  apply fastCheckAffine3_of_slabs
  intro i hi
  rw [← checkAffineSlab3Skip_eq _ _ _ _ _ _ hi, ← affineKernelLite_check3_eq,
    geoD, geoL, degree, coeff]
  change i ≤ 10 at hi
  interval_cases i
  · exact HammingKernelLite.gapLateKernel_box0_slab0
  · exact HammingKernelLite.gapLateKernel_box0_slab1
  · exact HammingKernelLite.gapLateKernel_box0_slab2
  · exact HammingKernelLite.gapLateKernel_box0_slab3
  · exact HammingKernelLite.gapLateKernel_box0_slab4
  · exact HammingKernelLite.gapLateKernel_box0_slab5
  · exact HammingKernelLite.gapLateKernel_box0_slab6
  · exact HammingKernelLite.gapLateKernel_box0_slab7
  · exact HammingKernelLite.gapLateKernel_box0_slab8
  · exact HammingKernelLite.gapLateKernel_box0_slab9
  · exact HammingKernelLite.gapLateKernel_box0_slab10

#print axioms gapLate_box0
end QuantumFormalizations.HammingBound
