module

import QuantumFormalizations.HammingBound.QutritEarlyGapBox5Slab0
import QuantumFormalizations.HammingBound.QutritEarlyGapBox5Slab1
import QuantumFormalizations.HammingBound.QutritEarlyGapBox5Slab2
import QuantumFormalizations.HammingBound.QutritEarlyGapBox5Slab3
import QuantumFormalizations.HammingBound.QutritEarlyGapBox5Slab4
import QuantumFormalizations.HammingBound.QutritEarlyGapBox5Slab5
import QuantumFormalizations.HammingBound.QutritEarlyGapBox5Slab6
import QuantumFormalizations.HammingBound.QutritEarlyGapBox5Slab7
import QuantumFormalizations.HammingBound.QutritEarlyGapBox5Slab8
import QuantumFormalizations.HammingBound.QutritEarlyGapBox5Slab9
import QuantumFormalizations.HammingBound.QutritEarlyGapBox5Slab10
import QuantumFormalizations.HammingBound.QutritEarlyGapBox5Slab11
import QuantumFormalizations.HammingBound.QutritEarlyGapBox5Slab12
import QuantumFormalizations.HammingBound.QutritEarlyGapBox5Slab13
public import QuantumFormalizations.HammingBound.QutritEarlyGapData
public import QuantumFormalizations.HammingBound.QutritAffineSlabs

@[expose] public section

namespace QuantumFormalizations.HammingBound

theorem gapEarly_box5 :
    fastCheckAffine3 (coreBoxD 5) (coreBoxL 5) (fun _ => 1)
      gapEarlyDegree gapEarlyCoeff = true := by
  apply fastCheckAffine3_of_slabs
  intro i hi
  change i ≤ 13 at hi
  interval_cases i
  · exact gapEarly_box5_slab0
  · exact gapEarly_box5_slab1
  · exact gapEarly_box5_slab2
  · exact gapEarly_box5_slab3
  · exact gapEarly_box5_slab4
  · exact gapEarly_box5_slab5
  · exact gapEarly_box5_slab6
  · exact gapEarly_box5_slab7
  · exact gapEarly_box5_slab8
  · exact gapEarly_box5_slab9
  · exact gapEarly_box5_slab10
  · exact gapEarly_box5_slab11
  · exact gapEarly_box5_slab12
  · exact gapEarly_box5_slab13

#print axioms gapEarly_box5
end QuantumFormalizations.HammingBound
