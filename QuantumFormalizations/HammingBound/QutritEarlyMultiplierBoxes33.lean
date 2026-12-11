module

import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox33
import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox34
import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox35
public import QuantumFormalizations.HammingBound.QutritEarlyMultiplierBoxesData

@[expose] public section
namespace QuantumFormalizations.HammingBound

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem multEarlyInteriorGroup33 :
    ((multEarlyInteriorBoxes.drop 33).take 3).all multEarlyInteriorTest = true := by
  apply List.all_eq_true.mpr
  intro b hb
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hb
  by_cases hi3 : i < 3
  · rw [List.getElem?_take_of_lt hi3,List.getElem?_drop] at hi
    have hg : (multEarlyInteriorBoxes[33+i]?.getD (fun _ => 1, fun _ => 0)) = b := by
      simp only [hi,Option.getD_some]
    rw [←hg]
    interval_cases i
    · exact earlyMultiplierMemoBox33
    · exact earlyMultiplierMemoBox34
    · exact earlyMultiplierMemoBox35
  · rw [List.getElem?_take_eq_none (Nat.le_of_not_lt hi3)] at hi
    contradiction

#print axioms multEarlyInteriorGroup33
end QuantumFormalizations.HammingBound
