import QuantumFormalizations.HammingBound.QutritSparseEarlyInteriorSound
import QuantumFormalizations.HammingBound.QutritEarlyMultiplierBoxes00
import QuantumFormalizations.HammingBound.QutritEarlyMultiplierBoxes03
import QuantumFormalizations.HammingBound.QutritEarlyMultiplierBoxes06
import QuantumFormalizations.HammingBound.QutritEarlyMultiplierBoxes09
import QuantumFormalizations.HammingBound.QutritEarlyMultiplierBoxes12
import QuantumFormalizations.HammingBound.QutritEarlyMultiplierBoxes15
import QuantumFormalizations.HammingBound.QutritEarlyMultiplierBoxes18
import QuantumFormalizations.HammingBound.QutritEarlyMultiplierBoxes21
import QuantumFormalizations.HammingBound.QutritEarlyMultiplierBoxes24
import QuantumFormalizations.HammingBound.QutritEarlyMultiplierBoxes27
import QuantumFormalizations.HammingBound.QutritEarlyMultiplierBoxes30
import QuantumFormalizations.HammingBound.QutritEarlyMultiplierBoxes33

namespace QuantumFormalizations.HammingBound
set_option maxHeartbeats 0
set_option maxRecDepth 16000
private theorem multEarlyInteriorBoxes_split_for_check :
    multEarlyInteriorBoxes = (multEarlyInteriorBoxes.drop 0).take 3 ++ (multEarlyInteriorBoxes.drop 3).take 3 ++ (multEarlyInteriorBoxes.drop 6).take 3 ++ (multEarlyInteriorBoxes.drop 9).take 3 ++ (multEarlyInteriorBoxes.drop 12).take 3 ++ (multEarlyInteriorBoxes.drop 15).take 3 ++ (multEarlyInteriorBoxes.drop 18).take 3 ++ (multEarlyInteriorBoxes.drop 21).take 3 ++ (multEarlyInteriorBoxes.drop 24).take 3 ++ (multEarlyInteriorBoxes.drop 27).take 3 ++ (multEarlyInteriorBoxes.drop 30).take 3 ++ (multEarlyInteriorBoxes.drop 33).take 3 := by rfl

theorem multEarlyInteriorControlOK_verified : multEarlyInteriorControlOK := by
  change multEarlyInteriorBoxes.all multEarlyInteriorTest = true
  rw [multEarlyInteriorBoxes_split_for_check]
  simp only [List.all_append, multEarlyInteriorGroup0, multEarlyInteriorGroup3, multEarlyInteriorGroup6, multEarlyInteriorGroup9, multEarlyInteriorGroup12, multEarlyInteriorGroup15, multEarlyInteriorGroup18, multEarlyInteriorGroup21, multEarlyInteriorGroup24, multEarlyInteriorGroup27, multEarlyInteriorGroup30, multEarlyInteriorGroup33, Bool.and_self]

#print axioms multEarlyInteriorControlOK_verified
end QuantumFormalizations.HammingBound
