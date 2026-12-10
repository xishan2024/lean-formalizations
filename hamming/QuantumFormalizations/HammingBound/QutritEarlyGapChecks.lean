import QuantumFormalizations.HammingBound.QutritEarlyGapData

namespace QuantumFormalizations.HammingBound
open scoped BigOperators Matrix
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 0
set_option Elab.async false

theorem gapEarly_checks :
    (List.range 7).all (fun i =>
      let k : Fin 7 := ⟨i%7, Nat.mod_lt _ (by decide)⟩
      fastCheckAffine3 (coreBoxD k) (coreBoxL k) (fun _ => 1) gapEarlyDegree gapEarlyCoeff) = true := by
  native_decide


#print axioms gapEarly_checks
end QuantumFormalizations.HammingBound
