module

import QuantumFormalizations.HammingBound.QutritEarlyGridW8L6Value
import QuantumFormalizations.HammingBound.QutritLateGridW0L0Pure
public import QuantumFormalizations.HammingBound.QutritMultiplierGridLiteEquivalence
public import QuantumFormalizations.HammingBound.QutritMultiplierGridCompactRational
public import QuantumFormalizations.HammingBound.QutritLateGridCompactChart
public import QuantumFormalizations.HammingBound.QutritSparseLateInteriorData

@[expose] public section
namespace QuantumFormalizations.HammingBound
open scoped BigOperators Matrix

set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

private def table : List (List Int) := [HammingKernelLite.coeffLateGridW0L0Row0,
   HammingKernelLite.coeffLateGridW0L0Row1,
   HammingKernelLite.coeffLateGridW0L0Row2,
   HammingKernelLite.coeffLateGridW0L0Row3,
   HammingKernelLite.coeffLateGridW0L0Row4,
   HammingKernelLite.coeffLateGridW0L0Row5,
   HammingKernelLite.coeffLateGridW0L0Row6,
   HammingKernelLite.coeffLateGridW0L0Row7,
   HammingKernelLite.coeffLateGridW0L0Row8,
   HammingKernelLite.coeffLateGridW0L0Row9,
   HammingKernelLite.coeffLateGridW0L0Row10,
   HammingKernelLite.coeffLateGridW0L0Row11]

private theorem actual : multLateInteriorCoeff = HammingKernelLite.multLateInteriorCoeff := rfl

private theorem table_correct (i j : ℕ) (hi : i < 12) (hj : j < 13) :
    multiplierGridCoefficient multLateInteriorCoeff 0 0 i j = (table.getD i []).getD j 0 := by
  rw [actual]
  interval_cases i
  · exact multiplierGridRow_sound _ _ _ 13 0 j hj HammingKernelLite.coeffLateGridW0L0Row0
      HammingKernelLite.exactLateGridW0L0Row0
  · exact multiplierGridRow_sound _ _ _ 13 1 j hj HammingKernelLite.coeffLateGridW0L0Row1
      HammingKernelLite.exactLateGridW0L0Row1
  · exact multiplierGridRow_sound _ _ _ 13 2 j hj HammingKernelLite.coeffLateGridW0L0Row2
      HammingKernelLite.exactLateGridW0L0Row2
  · exact multiplierGridRow_sound _ _ _ 13 3 j hj HammingKernelLite.coeffLateGridW0L0Row3
      HammingKernelLite.exactLateGridW0L0Row3
  · exact multiplierGridRow_sound _ _ _ 13 4 j hj HammingKernelLite.coeffLateGridW0L0Row4
      HammingKernelLite.exactLateGridW0L0Row4
  · exact multiplierGridRow_sound _ _ _ 13 5 j hj HammingKernelLite.coeffLateGridW0L0Row5
      HammingKernelLite.exactLateGridW0L0Row5
  · exact multiplierGridRow_sound _ _ _ 13 6 j hj HammingKernelLite.coeffLateGridW0L0Row6
      HammingKernelLite.exactLateGridW0L0Row6
  · exact multiplierGridRow_sound _ _ _ 13 7 j hj HammingKernelLite.coeffLateGridW0L0Row7
      HammingKernelLite.exactLateGridW0L0Row7
  · exact multiplierGridRow_sound _ _ _ 13 8 j hj HammingKernelLite.coeffLateGridW0L0Row8
      HammingKernelLite.exactLateGridW0L0Row8
  · exact multiplierGridRow_sound _ _ _ 13 9 j hj HammingKernelLite.coeffLateGridW0L0Row9
      HammingKernelLite.exactLateGridW0L0Row9
  · exact multiplierGridRow_sound _ _ _ 13 10 j hj HammingKernelLite.coeffLateGridW0L0Row10
      HammingKernelLite.exactLateGridW0L0Row10
  · exact multiplierGridRow_sound _ _ _ 13 11 j hj HammingKernelLite.coeffLateGridW0L0Row11
      HammingKernelLite.exactLateGridW0L0Row11

private def checkRow (i : ℕ) : Bool :=
  (List.range 13).all (fun j =>
    decide (ratInteriorLate 203507531464689156096000000000000000000000000 i j 0 0 =  ratDenseGridValue table 12 13 i j))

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
    compactLateGridChart 203507531464689156096000000000000000000000000 0 0 i.val j.val =
       (∑ a ∈ Finset.range 12, ∑ b ∈ Finset.range 13, (((table.getD a []).getD b 0:ℤ):ℝ)*(i.val:ℝ)^a*(j.val:ℝ)^b) := by
  have h := exactRow i.val i.isLt
  have h' := List.all_eq_true.mp h j.val (List.mem_range.mpr j.isLt)
  have hr := congrArg (fun t : ℚ => (t:ℝ)) (of_decide_eq_true h')
  simp only [ratInteriorLate_cast,ratDenseGridValue_cast,Rat.cast_mul,Rat.cast_pow] at hr
  push_cast at hr
  simpa only [compactLateGridChart] using hr

theorem multiplierLateGridW0L0 (X Y : ℝ) :
    let x := X/100
    let u := 29/200+(171/200)*Y
    let w := x+(0:ℝ)*(u-x)
    let lam := (72/17:ℝ)+(0:ℝ)*(373/84+x-72/17)
    (203507531464689156096000000000000000000000000:ℝ) * coreMultiplierNumerator x u w lam =  (∑ i ∈ Finset.range 12, ∑ j ∈ Finset.range 13, (multiplierGridCoefficient multLateInteriorCoeff 0 0 i j:ℝ)*X^i*Y^j) := by
  change compactLateGridChart 203507531464689156096000000000000000000000000 0 0 X Y = _
  rw [compactLateGridIdentity 203507531464689156096000000000000000000000000 0 0 (fun i j => (((table.getD i []).getD j 0:ℤ):ℝ)) sample]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [table_correct i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)]

#print axioms multiplierLateGridW0L0
end QuantumFormalizations.HammingBound
