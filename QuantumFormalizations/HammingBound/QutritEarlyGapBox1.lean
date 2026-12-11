module

import QuantumFormalizations.HammingBound.QutritEarlyGapBox1Slab0
import QuantumFormalizations.HammingBound.QutritEarlyGapBox1Slab1
import QuantumFormalizations.HammingBound.QutritEarlyGapBox1Slab2
import QuantumFormalizations.HammingBound.QutritEarlyGapBox1Slab3
import QuantumFormalizations.HammingBound.QutritEarlyGapBox1Slab4
import QuantumFormalizations.HammingBound.QutritEarlyGapBox1Slab5
import QuantumFormalizations.HammingBound.QutritEarlyGapBox1Slab6
import QuantumFormalizations.HammingBound.QutritEarlyGapBox1Slab7
import QuantumFormalizations.HammingBound.QutritEarlyGapBox1Slab8
import QuantumFormalizations.HammingBound.QutritEarlyGapBox1Slab9
import QuantumFormalizations.HammingBound.QutritEarlyGapBox1Slab10
import QuantumFormalizations.HammingBound.QutritEarlyGapBox1Slab11
import QuantumFormalizations.HammingBound.QutritEarlyGapBox1Slab12
import QuantumFormalizations.HammingBound.QutritEarlyGapBox1Slab13
public import QuantumFormalizations.HammingBound.QutritEarlyGapData
public import QuantumFormalizations.HammingBound.QutritAffineSlabs

@[expose] public section

namespace QuantumFormalizations.HammingBound

theorem gapEarly_box1 :
    fastCheckAffine3 (coreBoxD 1) (coreBoxL 1) (fun _ => 1)
      gapEarlyDegree gapEarlyCoeff = true := by
  apply fastCheckAffine3_of_slabs
  intro i hi
  change i ≤ 13 at hi
  interval_cases i
  · exact gapEarly_box1_slab0
  · exact gapEarly_box1_slab1
  · exact gapEarly_box1_slab2
  · exact gapEarly_box1_slab3
  · exact gapEarly_box1_slab4
  · exact gapEarly_box1_slab5
  · exact gapEarly_box1_slab6
  · exact gapEarly_box1_slab7
  · exact gapEarly_box1_slab8
  · exact gapEarly_box1_slab9
  · exact gapEarly_box1_slab10
  · exact gapEarly_box1_slab11
  · exact gapEarly_box1_slab12
  · exact gapEarly_box1_slab13

#print axioms gapEarly_box1
end QuantumFormalizations.HammingBound
