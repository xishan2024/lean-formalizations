module

import QuantumFormalizations.HammingBound.QutritEarlyGridW2L5Value
import QuantumFormalizations.HammingBound.QutritEarlyGridW2L6Pure
public import QuantumFormalizations.HammingBound.QutritMultiplierGridLiteEquivalence
public import QuantumFormalizations.HammingBound.QutritMultiplierGridCompactRational
public import QuantumFormalizations.HammingBound.QutritEarlyGridCompactChart
public import QuantumFormalizations.HammingBound.QutritSparseEarlyInteriorData

@[expose] public section
namespace QuantumFormalizations.HammingBound
open scoped BigOperators Matrix

set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

private def table : List (List Int) := [HammingKernelLite.coeffEarlyGridW2L6Row0,
   HammingKernelLite.coeffEarlyGridW2L6Row1,
   HammingKernelLite.coeffEarlyGridW2L6Row2,
   HammingKernelLite.coeffEarlyGridW2L6Row3,
   HammingKernelLite.coeffEarlyGridW2L6Row4,
   HammingKernelLite.coeffEarlyGridW2L6Row5,
   HammingKernelLite.coeffEarlyGridW2L6Row6,
   HammingKernelLite.coeffEarlyGridW2L6Row7]

private theorem actual : multEarlyInteriorCoeff = HammingKernelLite.multEarlyInteriorCoeff := rfl

private theorem table_correct (i j : ℕ) (hi : i < 8) (hj : j < 12) :
    multiplierGridCoefficient multEarlyInteriorCoeff 2 6 i j = (table.getD i []).getD j 0 := by
  rw [actual]
  interval_cases i
  · exact multiplierGridRow_sound _ _ _ 12 0 j hj HammingKernelLite.coeffEarlyGridW2L6Row0
      HammingKernelLite.exactEarlyGridW2L6Row0
  · exact multiplierGridRow_sound _ _ _ 12 1 j hj HammingKernelLite.coeffEarlyGridW2L6Row1
      HammingKernelLite.exactEarlyGridW2L6Row1
  · exact multiplierGridRow_sound _ _ _ 12 2 j hj HammingKernelLite.coeffEarlyGridW2L6Row2
      HammingKernelLite.exactEarlyGridW2L6Row2
  · exact multiplierGridRow_sound _ _ _ 12 3 j hj HammingKernelLite.coeffEarlyGridW2L6Row3
      HammingKernelLite.exactEarlyGridW2L6Row3
  · exact multiplierGridRow_sound _ _ _ 12 4 j hj HammingKernelLite.coeffEarlyGridW2L6Row4
      HammingKernelLite.exactEarlyGridW2L6Row4
  · exact multiplierGridRow_sound _ _ _ 12 5 j hj HammingKernelLite.coeffEarlyGridW2L6Row5
      HammingKernelLite.exactEarlyGridW2L6Row5
  · exact multiplierGridRow_sound _ _ _ 12 6 j hj HammingKernelLite.coeffEarlyGridW2L6Row6
      HammingKernelLite.exactEarlyGridW2L6Row6
  · exact multiplierGridRow_sound _ _ _ 12 7 j hj HammingKernelLite.coeffEarlyGridW2L6Row7
      HammingKernelLite.exactEarlyGridW2L6Row7

private def checkRow (i : ℕ) : Bool :=
  (List.range 13).all (fun j =>
    decide (ratInteriorEarly 1628060251717513248768 i j 2 6 = (i:ℚ)^5 * ratDenseGridValue table 8 12 i j))

private theorem exactRow0 : checkRow 0 = true := by decide +kernel
private theorem exactRow1 : checkRow 1 = true := by decide +kernel
private theorem exactRow2 : checkRow 2 = true := by decide +kernel
private theorem exactRow3 : checkRow 3 = true := by decide +kernel
private theorem exactRow4 : checkRow 4 = true := by decide +kernel
private theorem exactRow5 : checkRow 5 = true := by decide +kernel
private theorem exactRow6 : checkRow 6 = true := by decide +kernel
private theorem exactRow7 : checkRow 7 = true := by decide +kernel
private theorem exactRow8 : checkRow 8 = true := by decide +kernel
private theorem exactRow9 : checkRow 9 = true := by decide +kernel
private theorem exactRow10 : checkRow 10 = true := by decide +kernel
private theorem exactRow11 : checkRow 11 = true := by decide +kernel
private theorem exactRow12 : checkRow 12 = true := by decide +kernel

private theorem exactRow (i : ℕ) (hi : i < 13) : checkRow i = true := by
  interval_cases i
  · exact exactRow0
  · exact exactRow1
  · exact exactRow2
  · exact exactRow3
  · exact exactRow4
  · exact exactRow5
  · exact exactRow6
  · exact exactRow7
  · exact exactRow8
  · exact exactRow9
  · exact exactRow10
  · exact exactRow11
  · exact exactRow12

private theorem sample (i j : Fin 13) :
    compactEarlyGridChart 1628060251717513248768 2 6 i.val j.val =
      (i.val:ℝ)^5 * (∑ a ∈ Finset.range 8, ∑ b ∈ Finset.range 12, (((table.getD a []).getD b 0:ℤ):ℝ)*(i.val:ℝ)^a*(j.val:ℝ)^b) := by
  have h := exactRow i.val i.isLt
  have h' := List.all_eq_true.mp h j.val (List.mem_range.mpr j.isLt)
  have hr := congrArg (fun t : ℚ => (t:ℝ)) (of_decide_eq_true h')
  simp only [ratInteriorEarly_cast,ratDenseGridValue_cast,Rat.cast_mul,Rat.cast_pow] at hr
  push_cast at hr
  simpa only [compactEarlyGridChart] using hr

theorem multiplierEarlyGridW2L6 (X Y : ℝ) :
    let q := Y/2
    let x := q*X
    let u := 2-X
    let w := X*(q+(2:ℝ)*(1-q))
    let lam := (72/17:ℝ)+(6:ℝ)*(373/84+x-72/17)
    (1628060251717513248768:ℝ) * coreMultiplierNumerator x u w lam = X^5 * (∑ i ∈ Finset.range 8, ∑ j ∈ Finset.range 12, (multiplierGridCoefficient multEarlyInteriorCoeff 2 6 i j:ℝ)*X^i*Y^j) := by
  change compactEarlyGridChart 1628060251717513248768 2 6 X Y = _
  rw [compactEarlyGridIdentity 1628060251717513248768 2 6 (fun i j => (((table.getD i []).getD j 0:ℤ):ℝ)) sample]
  refine congrArg (fun z : ℝ => X^5*z) ?_
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [table_correct i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)]

#print axioms multiplierEarlyGridW2L6
end QuantumFormalizations.HammingBound
