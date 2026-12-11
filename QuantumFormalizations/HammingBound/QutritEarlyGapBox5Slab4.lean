module

import QuantumFormalizations.HammingBound.QutritEarlyGapBox5Slab3
public import QuantumFormalizations.HammingBound.QutritEarlyGapData
public import QuantumFormalizations.HammingBound.QutritAffineSlabs

@[expose] public section

namespace QuantumFormalizations.HammingBound

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem gapEarly_box5_slab4 :
    checkAffineSlab3 (coreBoxD 5) (coreBoxL 5) (fun _ => 1)
      gapEarlyDegree gapEarlyCoeff 4 = true := by
  decide +kernel

#print axioms gapEarly_box5_slab4
end QuantumFormalizations.HammingBound
