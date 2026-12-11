module

import QuantumFormalizations.HammingBound.QutritEarlyGapBox4Slab0
import QuantumFormalizations.HammingBound.QutritEarlyGapBox4Slab1
import QuantumFormalizations.HammingBound.QutritEarlyGapBox4Slab2
import QuantumFormalizations.HammingBound.QutritEarlyGapBox4Slab3
import QuantumFormalizations.HammingBound.QutritEarlyGapBox4Slab4
import QuantumFormalizations.HammingBound.QutritEarlyGapBox4Slab5
import QuantumFormalizations.HammingBound.QutritEarlyGapBox4Slab6
import QuantumFormalizations.HammingBound.QutritEarlyGapBox4Slab7
import QuantumFormalizations.HammingBound.QutritEarlyGapBox4Slab8
import QuantumFormalizations.HammingBound.QutritEarlyGapBox4Slab9
import QuantumFormalizations.HammingBound.QutritEarlyGapBox4Slab10
import QuantumFormalizations.HammingBound.QutritEarlyGapBox4Slab11
import QuantumFormalizations.HammingBound.QutritEarlyGapBox4Slab12
import QuantumFormalizations.HammingBound.QutritEarlyGapBox4Slab13
public import QuantumFormalizations.HammingBound.QutritEarlyGapData
public import QuantumFormalizations.HammingBound.QutritAffineSlabs

@[expose] public section

namespace QuantumFormalizations.HammingBound

theorem gapEarly_box4 :
    fastCheckAffine3 (coreBoxD 4) (coreBoxL 4) (fun _ => 1)
      gapEarlyDegree gapEarlyCoeff = true := by
  apply fastCheckAffine3_of_slabs
  intro i hi
  change i ≤ 13 at hi
  interval_cases i
  · exact gapEarly_box4_slab0
  · exact gapEarly_box4_slab1
  · exact gapEarly_box4_slab2
  · exact gapEarly_box4_slab3
  · exact gapEarly_box4_slab4
  · exact gapEarly_box4_slab5
  · exact gapEarly_box4_slab6
  · exact gapEarly_box4_slab7
  · exact gapEarly_box4_slab8
  · exact gapEarly_box4_slab9
  · exact gapEarly_box4_slab10
  · exact gapEarly_box4_slab11
  · exact gapEarly_box4_slab12
  · exact gapEarly_box4_slab13

#print axioms gapEarly_box4
end QuantumFormalizations.HammingBound
