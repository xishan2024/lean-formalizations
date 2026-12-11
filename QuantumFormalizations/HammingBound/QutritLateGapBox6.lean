module

import QuantumFormalizations.HammingBound.QutritLateGapBox6Slab0
import QuantumFormalizations.HammingBound.QutritLateGapBox6Slab1
import QuantumFormalizations.HammingBound.QutritLateGapBox6Slab2
import QuantumFormalizations.HammingBound.QutritLateGapBox6Slab3
import QuantumFormalizations.HammingBound.QutritLateGapBox6Slab4
import QuantumFormalizations.HammingBound.QutritLateGapBox6Slab5
import QuantumFormalizations.HammingBound.QutritLateGapBox6Slab6
import QuantumFormalizations.HammingBound.QutritLateGapBox6Slab7
import QuantumFormalizations.HammingBound.QutritLateGapBox6Slab8
import QuantumFormalizations.HammingBound.QutritLateGapBox6Slab9
import QuantumFormalizations.HammingBound.QutritLateGapBox6Slab10
public import QuantumFormalizations.HammingBound.QutritHalfGapLateInteriorData
public import QuantumFormalizations.HammingBound.AffineKernelLiteEquivalence

@[expose] public section
namespace QuantumFormalizations.HammingBound

private theorem geoD : coreBoxD 6 = HammingKernelLite.gapLateBoxD6 := by
  funext k
  fin_cases k <;> decide +kernel

private theorem geoL : coreBoxL 6 = HammingKernelLite.gapLateBoxL6 := by
  funext k
  fin_cases k <;> decide +kernel

private theorem degree : gapLateDegree = HammingKernelLite.gapLateDegree := by
  funext k
  fin_cases k <;> decide +kernel

private theorem coeff : gapLateCoeff = HammingKernelLite.gapLateCoeff := rfl

theorem gapLate_box6 :
    fastCheckAffine3 (coreBoxD 6) (coreBoxL 6) (fun _ => 1)
      gapLateDegree gapLateCoeff = true := by
  apply fastCheckAffine3_of_slabs
  intro i hi
  rw [← checkAffineSlab3Skip_eq _ _ _ _ _ _ hi, ← affineKernelLite_check3_eq,
    geoD, geoL, degree, coeff]
  change i ≤ 10 at hi
  interval_cases i
  · exact HammingKernelLite.gapLateKernel_box6_slab0
  · exact HammingKernelLite.gapLateKernel_box6_slab1
  · exact HammingKernelLite.gapLateKernel_box6_slab2
  · exact HammingKernelLite.gapLateKernel_box6_slab3
  · exact HammingKernelLite.gapLateKernel_box6_slab4
  · exact HammingKernelLite.gapLateKernel_box6_slab5
  · exact HammingKernelLite.gapLateKernel_box6_slab6
  · exact HammingKernelLite.gapLateKernel_box6_slab7
  · exact HammingKernelLite.gapLateKernel_box6_slab8
  · exact HammingKernelLite.gapLateKernel_box6_slab9
  · exact HammingKernelLite.gapLateKernel_box6_slab10

#print axioms gapLate_box6
end QuantumFormalizations.HammingBound
