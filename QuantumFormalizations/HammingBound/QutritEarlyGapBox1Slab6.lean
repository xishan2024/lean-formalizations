module

import QuantumFormalizations.HammingBound.QutritEarlyGapBox1Slab5
public import QuantumFormalizations.HammingBound.QutritEarlyGapData
public import QuantumFormalizations.HammingBound.QutritAffineSlabs

@[expose] public section

namespace QuantumFormalizations.HammingBound

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem gapEarly_box1_slab6 :
    checkAffineSlab3 (coreBoxD 1) (coreBoxL 1) (fun _ => 1)
      gapEarlyDegree gapEarlyCoeff 6 = true := by
  decide +kernel

#print axioms gapEarly_box1_slab6
end QuantumFormalizations.HammingBound
