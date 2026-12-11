module

import QuantumFormalizations.HammingBound.QutritEarlyGapBox0Slab3
public import QuantumFormalizations.HammingBound.QutritEarlyGapData
public import QuantumFormalizations.HammingBound.QutritAffineSlabs

@[expose] public section

namespace QuantumFormalizations.HammingBound

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem gapEarly_box0_slab4 :
    checkAffineSlab3 (coreBoxD 0) (coreBoxL 0) (fun _ => 1)
      gapEarlyDegree gapEarlyCoeff 4 = true := by
  decide +kernel

#print axioms gapEarly_box0_slab4
end QuantumFormalizations.HammingBound
