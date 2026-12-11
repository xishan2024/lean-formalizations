module

import QuantumFormalizations.HammingBound.QutritLateGapBox0
import QuantumFormalizations.HammingBound.QutritLateGapBox1
import QuantumFormalizations.HammingBound.QutritLateGapBox2
import QuantumFormalizations.HammingBound.QutritLateGapBox3
import QuantumFormalizations.HammingBound.QutritLateGapBox4
import QuantumFormalizations.HammingBound.QutritLateGapBox5
import QuantumFormalizations.HammingBound.QutritLateGapBox6
public import QuantumFormalizations.HammingBound.QutritHalfGapLateInteriorIdentity
public import QuantumFormalizations.HammingBound.QutritCoreHalfGapBoxes
public import QuantumFormalizations.HammingBound.QutritCoreHalfGapAlgebra
public import Mathlib.Tactic

@[expose] public section

/-! Exact tensor Bernstein verification of the late half-gap
interior from the supplement of Zhang--Chen v2. -/
namespace QuantumFormalizations.HammingBound
open scoped BigOperators Matrix
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 0
set_option Elab.async false

private theorem gapLate_checks :
    (List.range 7).all (fun i =>
      let k : Fin 7 := ⟨i%7, Nat.mod_lt _ (by decide)⟩
      fastCheckAffine3 (coreBoxD k) (coreBoxL k) (fun _ => 1) gapLateDegree gapLateCoeff) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have hi7 : i < 7 := List.mem_range.mp hi
  interval_cases i
  · exact gapLate_box0
  · exact gapLate_box1
  · exact gapLate_box2
  · exact gapLate_box3
  · exact gapLate_box4
  · exact gapLate_box5
  · exact gapLate_box6

theorem coreHalfGap_late_interior_nonneg (r : Fin 3 → ℝ) (hr : InUnitCube r) :
    0≤gapLateExpr r := by
  obtain ⟨i,y,hy,he⟩ := coreHalfGap_box_cover r hr
  have h := List.all_eq_true.mp gapLate_checks i.val (List.mem_range.mpr i.isLt)
  have h' : (⟨i.val%7,Nat.mod_lt _ (by decide)⟩:Fin 7)=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  dsimp only at h
  rw [h',fastCheckAffine3_eq] at h
  have hp := bernstein_affine_int_nonneg 3 (coreBoxD i) (coreBoxL i) (fun _ => 1)
    gapLateDegree gapLateCoeff (coreBoxD_pos i) h y (fun j => (hy j).1) (fun j => (hy j).2)
  rw [he,←gapLate_identity] at hp
  exact nonneg_of_mul_nonneg_right hp (by norm_num)

#print axioms QuantumFormalizations.HammingBound.gapLate_identity
#print axioms QuantumFormalizations.HammingBound.coreHalfGap_late_interior_nonneg
end QuantumFormalizations.HammingBound
