module

import QuantumFormalizations.HammingBound.QutritEarlyGapBox0Slab0
import QuantumFormalizations.HammingBound.QutritEarlyGapBox0Slab1
import QuantumFormalizations.HammingBound.QutritEarlyGapBox0Slab2
import QuantumFormalizations.HammingBound.QutritEarlyGapBox0Slab3
import QuantumFormalizations.HammingBound.QutritEarlyGapBox0Slab4
import QuantumFormalizations.HammingBound.QutritEarlyGapBox0Slab5
import QuantumFormalizations.HammingBound.QutritEarlyGapBox0Slab6
import QuantumFormalizations.HammingBound.QutritEarlyGapBox0Slab7
import QuantumFormalizations.HammingBound.QutritEarlyGapBox0Slab8
import QuantumFormalizations.HammingBound.QutritEarlyGapBox0Slab9
import QuantumFormalizations.HammingBound.QutritEarlyGapBox0Slab10
import QuantumFormalizations.HammingBound.QutritEarlyGapBox0Slab11
import QuantumFormalizations.HammingBound.QutritEarlyGapBox0Slab12
import QuantumFormalizations.HammingBound.QutritEarlyGapBox0Slab13
public import QuantumFormalizations.HammingBound.QutritEarlyGapData
public import QuantumFormalizations.HammingBound.QutritAffineSlabs

@[expose] public section

namespace QuantumFormalizations.HammingBound

theorem gapEarly_box0 :
    fastCheckAffine3 (coreBoxD 0) (coreBoxL 0) (fun _ => 1)
      gapEarlyDegree gapEarlyCoeff = true := by
  apply fastCheckAffine3_of_slabs
  intro i hi
  change i ≤ 13 at hi
  interval_cases i
  · exact gapEarly_box0_slab0
  · exact gapEarly_box0_slab1
  · exact gapEarly_box0_slab2
  · exact gapEarly_box0_slab3
  · exact gapEarly_box0_slab4
  · exact gapEarly_box0_slab5
  · exact gapEarly_box0_slab6
  · exact gapEarly_box0_slab7
  · exact gapEarly_box0_slab8
  · exact gapEarly_box0_slab9
  · exact gapEarly_box0_slab10
  · exact gapEarly_box0_slab11
  · exact gapEarly_box0_slab12
  · exact gapEarly_box0_slab13

#print axioms gapEarly_box0
end QuantumFormalizations.HammingBound
