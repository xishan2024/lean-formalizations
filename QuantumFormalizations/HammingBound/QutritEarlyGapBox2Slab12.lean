module

import QuantumFormalizations.HammingBound.QutritEarlyGapBox2Slab11
public import QuantumFormalizations.HammingBound.QutritEarlyGapData
public import QuantumFormalizations.HammingBound.QutritAffineSlabs

@[expose] public section

namespace QuantumFormalizations.HammingBound

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem gapEarly_box2_slab12 :
    checkAffineSlab3 (coreBoxD 2) (coreBoxL 2) (fun _ => 1)
      gapEarlyDegree gapEarlyCoeff 12 = true := by
  decide +kernel

#print axioms gapEarly_box2_slab12
end QuantumFormalizations.HammingBound
