module
import QuantumFormalizations.HammingBound.QutritEarlyGapBox0
import QuantumFormalizations.HammingBound.QutritEarlyGapBox1
import QuantumFormalizations.HammingBound.QutritEarlyGapBox2
import QuantumFormalizations.HammingBound.QutritEarlyGapBox3
import QuantumFormalizations.HammingBound.QutritEarlyGapBox4
import QuantumFormalizations.HammingBound.QutritEarlyGapBox5
import QuantumFormalizations.HammingBound.QutritEarlyGapBox6
public import QuantumFormalizations.HammingBound.QutritEarlyGapData
@[expose] public section
namespace QuantumFormalizations.HammingBound
theorem gapEarly_checks :
    (List.range 7).all (fun i =>
      let k : Fin 7 := ⟨i%7, Nat.mod_lt _ (by decide)⟩
      fastCheckAffine3 (coreBoxD k) (coreBoxL k) (fun _ => 1) gapEarlyDegree gapEarlyCoeff) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have hi7 : i < 7 := List.mem_range.mp hi
  interval_cases i
  · exact gapEarly_box0
  · exact gapEarly_box1
  · exact gapEarly_box2
  · exact gapEarly_box3
  · exact gapEarly_box4
  · exact gapEarly_box5
  · exact gapEarly_box6

#print axioms gapEarly_checks
end QuantumFormalizations.HammingBound
