module

public import QuantumFormalizations.HammingBound.Affine4MemoLateBox00
public import QuantumFormalizations.HammingBound.Affine4MemoLateBox01

@[expose] public section
namespace QuantumFormalizations.HammingBound

theorem originalLateMultiplierMemoControls :
    multLateInteriorBoxes.all multLateInteriorTest = true := by
  apply List.all_eq_true.mpr
  intro b hb
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hb
  have hlen : multLateInteriorBoxes.length = 2 := by decide +kernel
  have hi2 : i < 2 := by
    obtain ⟨hi',_⟩ := List.getElem?_eq_some_iff.mp hi
    simpa only [hlen] using hi'
  have hg : (multLateInteriorBoxes[i]?).getD (fun _ => 1, fun _ => 0) = b := by
    simp only [hi,Option.getD_some]
  rw [←hg]
  interval_cases i
  · exact lateMultiplierMemoBox00
  · exact lateMultiplierMemoBox01

#print axioms originalLateMultiplierMemoControls
end QuantumFormalizations.HammingBound
