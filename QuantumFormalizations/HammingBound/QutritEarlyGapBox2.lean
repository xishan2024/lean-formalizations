module

import QuantumFormalizations.HammingBound.QutritEarlyGapBox2Slab0
import QuantumFormalizations.HammingBound.QutritEarlyGapBox2Slab1
import QuantumFormalizations.HammingBound.QutritEarlyGapBox2Slab2
import QuantumFormalizations.HammingBound.QutritEarlyGapBox2Slab3
import QuantumFormalizations.HammingBound.QutritEarlyGapBox2Slab4
import QuantumFormalizations.HammingBound.QutritEarlyGapBox2Slab5
import QuantumFormalizations.HammingBound.QutritEarlyGapBox2Slab6
import QuantumFormalizations.HammingBound.QutritEarlyGapBox2Slab7
import QuantumFormalizations.HammingBound.QutritEarlyGapBox2Slab8
import QuantumFormalizations.HammingBound.QutritEarlyGapBox2Slab9
import QuantumFormalizations.HammingBound.QutritEarlyGapBox2Slab10
import QuantumFormalizations.HammingBound.QutritEarlyGapBox2Slab11
import QuantumFormalizations.HammingBound.QutritEarlyGapBox2Slab12
import QuantumFormalizations.HammingBound.QutritEarlyGapBox2Slab13
public import QuantumFormalizations.HammingBound.QutritEarlyGapData
public import QuantumFormalizations.HammingBound.QutritAffineSlabs

@[expose] public section

namespace QuantumFormalizations.HammingBound

theorem gapEarly_box2 :
    fastCheckAffine3 (coreBoxD 2) (coreBoxL 2) (fun _ => 1)
      gapEarlyDegree gapEarlyCoeff = true := by
  apply fastCheckAffine3_of_slabs
  intro i hi
  change i ≤ 13 at hi
  interval_cases i
  · exact gapEarly_box2_slab0
  · exact gapEarly_box2_slab1
  · exact gapEarly_box2_slab2
  · exact gapEarly_box2_slab3
  · exact gapEarly_box2_slab4
  · exact gapEarly_box2_slab5
  · exact gapEarly_box2_slab6
  · exact gapEarly_box2_slab7
  · exact gapEarly_box2_slab8
  · exact gapEarly_box2_slab9
  · exact gapEarly_box2_slab10
  · exact gapEarly_box2_slab11
  · exact gapEarly_box2_slab12
  · exact gapEarly_box2_slab13

#print axioms gapEarly_box2
end QuantumFormalizations.HammingBound
