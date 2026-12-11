module

import QuantumFormalizations.HammingBound.QutritLateGapBox5Slab0
import QuantumFormalizations.HammingBound.QutritLateGapBox5Slab1
import QuantumFormalizations.HammingBound.QutritLateGapBox5Slab2
import QuantumFormalizations.HammingBound.QutritLateGapBox5Slab3
import QuantumFormalizations.HammingBound.QutritLateGapBox5Slab4
import QuantumFormalizations.HammingBound.QutritLateGapBox5Slab5
import QuantumFormalizations.HammingBound.QutritLateGapBox5Slab6
import QuantumFormalizations.HammingBound.QutritLateGapBox5Slab7
import QuantumFormalizations.HammingBound.QutritLateGapBox5Slab8
import QuantumFormalizations.HammingBound.QutritLateGapBox5Slab9
import QuantumFormalizations.HammingBound.QutritLateGapBox5Slab10
public import QuantumFormalizations.HammingBound.QutritHalfGapLateInteriorData
public import QuantumFormalizations.HammingBound.AffineKernelLiteEquivalence

@[expose] public section
namespace QuantumFormalizations.HammingBound

private theorem geoD : coreBoxD 5 = HammingKernelLite.gapLateBoxD5 := by
  funext k
  fin_cases k <;> decide +kernel

private theorem geoL : coreBoxL 5 = HammingKernelLite.gapLateBoxL5 := by
  funext k
  fin_cases k <;> decide +kernel

private theorem degree : gapLateDegree = HammingKernelLite.gapLateDegree := by
  funext k
  fin_cases k <;> decide +kernel

private theorem coeff : gapLateCoeff = HammingKernelLite.gapLateCoeff := rfl

theorem gapLate_box5 :
    fastCheckAffine3 (coreBoxD 5) (coreBoxL 5) (fun _ => 1)
      gapLateDegree gapLateCoeff = true := by
  apply fastCheckAffine3_of_slabs
  intro i hi
  rw [← checkAffineSlab3Skip_eq _ _ _ _ _ _ hi, ← affineKernelLite_check3_eq,
    geoD, geoL, degree, coeff]
  change i ≤ 10 at hi
  interval_cases i
  · exact HammingKernelLite.gapLateKernel_box5_slab0
  · exact HammingKernelLite.gapLateKernel_box5_slab1
  · exact HammingKernelLite.gapLateKernel_box5_slab2
  · exact HammingKernelLite.gapLateKernel_box5_slab3
  · exact HammingKernelLite.gapLateKernel_box5_slab4
  · exact HammingKernelLite.gapLateKernel_box5_slab5
  · exact HammingKernelLite.gapLateKernel_box5_slab6
  · exact HammingKernelLite.gapLateKernel_box5_slab7
  · exact HammingKernelLite.gapLateKernel_box5_slab8
  · exact HammingKernelLite.gapLateKernel_box5_slab9
  · exact HammingKernelLite.gapLateKernel_box5_slab10

#print axioms gapLate_box5
end QuantumFormalizations.HammingBound
