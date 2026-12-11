module

import QuantumFormalizations.HammingBound.QutritLateGapBox4Slab0
import QuantumFormalizations.HammingBound.QutritLateGapBox4Slab1
import QuantumFormalizations.HammingBound.QutritLateGapBox4Slab2
import QuantumFormalizations.HammingBound.QutritLateGapBox4Slab3
import QuantumFormalizations.HammingBound.QutritLateGapBox4Slab4
import QuantumFormalizations.HammingBound.QutritLateGapBox4Slab5
import QuantumFormalizations.HammingBound.QutritLateGapBox4Slab6
import QuantumFormalizations.HammingBound.QutritLateGapBox4Slab7
import QuantumFormalizations.HammingBound.QutritLateGapBox4Slab8
import QuantumFormalizations.HammingBound.QutritLateGapBox4Slab9
import QuantumFormalizations.HammingBound.QutritLateGapBox4Slab10
public import QuantumFormalizations.HammingBound.QutritHalfGapLateInteriorData
public import QuantumFormalizations.HammingBound.AffineKernelLiteEquivalence

@[expose] public section
namespace QuantumFormalizations.HammingBound

private theorem geoD : coreBoxD 4 = HammingKernelLite.gapLateBoxD4 := by
  funext k
  fin_cases k <;> decide +kernel

private theorem geoL : coreBoxL 4 = HammingKernelLite.gapLateBoxL4 := by
  funext k
  fin_cases k <;> decide +kernel

private theorem degree : gapLateDegree = HammingKernelLite.gapLateDegree := by
  funext k
  fin_cases k <;> decide +kernel

private theorem coeff : gapLateCoeff = HammingKernelLite.gapLateCoeff := rfl

theorem gapLate_box4 :
    fastCheckAffine3 (coreBoxD 4) (coreBoxL 4) (fun _ => 1)
      gapLateDegree gapLateCoeff = true := by
  apply fastCheckAffine3_of_slabs
  intro i hi
  rw [← checkAffineSlab3Skip_eq _ _ _ _ _ _ hi, ← affineKernelLite_check3_eq,
    geoD, geoL, degree, coeff]
  change i ≤ 10 at hi
  interval_cases i
  · exact HammingKernelLite.gapLateKernel_box4_slab0
  · exact HammingKernelLite.gapLateKernel_box4_slab1
  · exact HammingKernelLite.gapLateKernel_box4_slab2
  · exact HammingKernelLite.gapLateKernel_box4_slab3
  · exact HammingKernelLite.gapLateKernel_box4_slab4
  · exact HammingKernelLite.gapLateKernel_box4_slab5
  · exact HammingKernelLite.gapLateKernel_box4_slab6
  · exact HammingKernelLite.gapLateKernel_box4_slab7
  · exact HammingKernelLite.gapLateKernel_box4_slab8
  · exact HammingKernelLite.gapLateKernel_box4_slab9
  · exact HammingKernelLite.gapLateKernel_box4_slab10

#print axioms gapLate_box4
end QuantumFormalizations.HammingBound
