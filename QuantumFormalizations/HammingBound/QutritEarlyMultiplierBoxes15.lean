module

import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox15
import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox16
import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox17
public import QuantumFormalizations.HammingBound.QutritEarlyMultiplierBoxesData

@[expose] public section
namespace QuantumFormalizations.HammingBound

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem multEarlyInteriorGroup15 :
    ((multEarlyInteriorBoxes.drop 15).take 3).all multEarlyInteriorTest = true := by
  apply List.all_eq_true.mpr
  intro b hb
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hb
  by_cases hi3 : i < 3
  · rw [List.getElem?_take_of_lt hi3,List.getElem?_drop] at hi
    have hg : (multEarlyInteriorBoxes[15+i]?.getD (fun _ => 1, fun _ => 0)) = b := by
      simp only [hi,Option.getD_some]
    rw [←hg]
    interval_cases i
    · exact earlyMultiplierMemoBox15
    · exact earlyMultiplierMemoBox16
    · exact earlyMultiplierMemoBox17
  · rw [List.getElem?_take_eq_none (Nat.le_of_not_lt hi3)] at hi
    contradiction

#print axioms multEarlyInteriorGroup15
end QuantumFormalizations.HammingBound
