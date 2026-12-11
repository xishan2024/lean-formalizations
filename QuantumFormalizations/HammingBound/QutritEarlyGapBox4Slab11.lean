module

import QuantumFormalizations.HammingBound.QutritEarlyGapBox4Slab10
public import QuantumFormalizations.HammingBound.QutritEarlyGapData
public import QuantumFormalizations.HammingBound.QutritAffineSlabs

@[expose] public section

namespace QuantumFormalizations.HammingBound

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem gapEarly_box4_slab11 :
    checkAffineSlab3 (coreBoxD 4) (coreBoxL 4) (fun _ => 1)
      gapEarlyDegree gapEarlyCoeff 11 = true := by
  decide +kernel

#print axioms gapEarly_box4_slab11
end QuantumFormalizations.HammingBound
