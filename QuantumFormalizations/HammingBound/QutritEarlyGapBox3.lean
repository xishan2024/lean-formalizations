module

import QuantumFormalizations.HammingBound.QutritEarlyGapBox3Slab0
import QuantumFormalizations.HammingBound.QutritEarlyGapBox3Slab1
import QuantumFormalizations.HammingBound.QutritEarlyGapBox3Slab2
import QuantumFormalizations.HammingBound.QutritEarlyGapBox3Slab3
import QuantumFormalizations.HammingBound.QutritEarlyGapBox3Slab4
import QuantumFormalizations.HammingBound.QutritEarlyGapBox3Slab5
import QuantumFormalizations.HammingBound.QutritEarlyGapBox3Slab6
import QuantumFormalizations.HammingBound.QutritEarlyGapBox3Slab7
import QuantumFormalizations.HammingBound.QutritEarlyGapBox3Slab8
import QuantumFormalizations.HammingBound.QutritEarlyGapBox3Slab9
import QuantumFormalizations.HammingBound.QutritEarlyGapBox3Slab10
import QuantumFormalizations.HammingBound.QutritEarlyGapBox3Slab11
import QuantumFormalizations.HammingBound.QutritEarlyGapBox3Slab12
import QuantumFormalizations.HammingBound.QutritEarlyGapBox3Slab13
public import QuantumFormalizations.HammingBound.QutritEarlyGapData
public import QuantumFormalizations.HammingBound.QutritAffineSlabs

@[expose] public section

namespace QuantumFormalizations.HammingBound

theorem gapEarly_box3 :
    fastCheckAffine3 (coreBoxD 3) (coreBoxL 3) (fun _ => 1)
      gapEarlyDegree gapEarlyCoeff = true := by
  apply fastCheckAffine3_of_slabs
  intro i hi
  change i ≤ 13 at hi
  interval_cases i
  · exact gapEarly_box3_slab0
  · exact gapEarly_box3_slab1
  · exact gapEarly_box3_slab2
  · exact gapEarly_box3_slab3
  · exact gapEarly_box3_slab4
  · exact gapEarly_box3_slab5
  · exact gapEarly_box3_slab6
  · exact gapEarly_box3_slab7
  · exact gapEarly_box3_slab8
  · exact gapEarly_box3_slab9
  · exact gapEarly_box3_slab10
  · exact gapEarly_box3_slab11
  · exact gapEarly_box3_slab12
  · exact gapEarly_box3_slab13

#print axioms gapEarly_box3
end QuantumFormalizations.HammingBound
