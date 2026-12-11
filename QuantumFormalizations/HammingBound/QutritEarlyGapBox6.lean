module

import QuantumFormalizations.HammingBound.QutritEarlyGapBox6Slab0
import QuantumFormalizations.HammingBound.QutritEarlyGapBox6Slab1
import QuantumFormalizations.HammingBound.QutritEarlyGapBox6Slab2
import QuantumFormalizations.HammingBound.QutritEarlyGapBox6Slab3
import QuantumFormalizations.HammingBound.QutritEarlyGapBox6Slab4
import QuantumFormalizations.HammingBound.QutritEarlyGapBox6Slab5
import QuantumFormalizations.HammingBound.QutritEarlyGapBox6Slab6
import QuantumFormalizations.HammingBound.QutritEarlyGapBox6Slab7
import QuantumFormalizations.HammingBound.QutritEarlyGapBox6Slab8
import QuantumFormalizations.HammingBound.QutritEarlyGapBox6Slab9
import QuantumFormalizations.HammingBound.QutritEarlyGapBox6Slab10
import QuantumFormalizations.HammingBound.QutritEarlyGapBox6Slab11
import QuantumFormalizations.HammingBound.QutritEarlyGapBox6Slab12
import QuantumFormalizations.HammingBound.QutritEarlyGapBox6Slab13
public import QuantumFormalizations.HammingBound.QutritEarlyGapData
public import QuantumFormalizations.HammingBound.QutritAffineSlabs

@[expose] public section

namespace QuantumFormalizations.HammingBound

theorem gapEarly_box6 :
    fastCheckAffine3 (coreBoxD 6) (coreBoxL 6) (fun _ => 1)
      gapEarlyDegree gapEarlyCoeff = true := by
  apply fastCheckAffine3_of_slabs
  intro i hi
  change i ≤ 13 at hi
  interval_cases i
  · exact gapEarly_box6_slab0
  · exact gapEarly_box6_slab1
  · exact gapEarly_box6_slab2
  · exact gapEarly_box6_slab3
  · exact gapEarly_box6_slab4
  · exact gapEarly_box6_slab5
  · exact gapEarly_box6_slab6
  · exact gapEarly_box6_slab7
  · exact gapEarly_box6_slab8
  · exact gapEarly_box6_slab9
  · exact gapEarly_box6_slab10
  · exact gapEarly_box6_slab11
  · exact gapEarly_box6_slab12
  · exact gapEarly_box6_slab13

#print axioms gapEarly_box6
end QuantumFormalizations.HammingBound
