module

import QuantumFormalizations.HammingBound.QutritEarlyGapBox5
public import QuantumFormalizations.HammingBound.QutritEarlyGapData
public import QuantumFormalizations.HammingBound.QutritAffineSlabs

@[expose] public section

namespace QuantumFormalizations.HammingBound

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem gapEarly_box6_slab0 :
    checkAffineSlab3 (coreBoxD 6) (coreBoxL 6) (fun _ => 1)
      gapEarlyDegree gapEarlyCoeff 0 = true := by
  decide +kernel

#print axioms gapEarly_box6_slab0
end QuantumFormalizations.HammingBound
