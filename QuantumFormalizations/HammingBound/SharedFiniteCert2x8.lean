module

import QuantumFormalizations.HammingBound.KernelLiteWindowEquivalence
import QuantumFormalizations.HammingBound.QutritLiteChunks.R224N995L1
import QuantumFormalizations.HammingBound.QutritLiteChunks.R2N9L1
import QuantumFormalizations.HammingBound.QutritLiteChunks.R3N13L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R4N17L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R5N22L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R6N26L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R7N30L3
import QuantumFormalizations.HammingBound.QutritLiteChunks.R8N34L3
import QuantumFormalizations.HammingBound.QutritLiteChunks.R9N39L2
public import QuantumFormalizations.HammingBound.KernelBatchSplit

@[expose] public section

open QuantumFormalizations.HammingBound

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private theorem checkedLengthR2N9L1 : sharedBalancedRowBlock 2 9 1 = true := by
  rw [← kernelWindow_lengthBlock_eq 2 9 1 (by omega) (by omega)]
  exact checkedLiteR2N9L1

private theorem checkedRadius2 : sharedBalancedCheckBlock 2 1 = true := by
  apply sharedFiniteRadius_of_rows 2 (by omega)
  show sharedBalancedRowBlock 2 9 1 = true
  exact checkedLengthR2N9L1

private theorem checkedLengthR3N13L2 : sharedBalancedRowBlock 3 13 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 3 13 2 (by omega) (by omega)]
  exact checkedLiteR3N13L2

private theorem checkedRadius3 : sharedBalancedCheckBlock 3 1 = true := by
  apply sharedFiniteRadius_of_rows 3 (by omega)
  show sharedBalancedRowBlock 3 13 2 = true
  exact checkedLengthR3N13L2

private theorem checkedLengthR4N17L2 : sharedBalancedRowBlock 4 17 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 4 17 2 (by omega) (by omega)]
  exact checkedLiteR4N17L2

private theorem checkedRadius4 : sharedBalancedCheckBlock 4 1 = true := by
  apply sharedFiniteRadius_of_rows 4 (by omega)
  show sharedBalancedRowBlock 4 17 2 = true
  exact checkedLengthR4N17L2

private theorem checkedLengthR5N22L2 : sharedBalancedRowBlock 5 22 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 5 22 2 (by omega) (by omega)]
  exact checkedLiteR5N22L2

private theorem checkedRadius5 : sharedBalancedCheckBlock 5 1 = true := by
  apply sharedFiniteRadius_of_rows 5 (by omega)
  show sharedBalancedRowBlock 5 22 2 = true
  exact checkedLengthR5N22L2

private theorem checkedLengthR6N26L2 : sharedBalancedRowBlock 6 26 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 6 26 2 (by omega) (by omega)]
  exact checkedLiteR6N26L2

private theorem checkedRadius6 : sharedBalancedCheckBlock 6 1 = true := by
  apply sharedFiniteRadius_of_rows 6 (by omega)
  show sharedBalancedRowBlock 6 26 2 = true
  exact checkedLengthR6N26L2

private theorem checkedLengthR7N30L3 : sharedBalancedRowBlock 7 30 3 = true := by
  rw [← kernelWindow_lengthBlock_eq 7 30 3 (by omega) (by omega)]
  exact checkedLiteR7N30L3

private theorem checkedRadius7 : sharedBalancedCheckBlock 7 1 = true := by
  apply sharedFiniteRadius_of_rows 7 (by omega)
  show sharedBalancedRowBlock 7 30 3 = true
  exact checkedLengthR7N30L3

private theorem checkedLengthR8N34L3 : sharedBalancedRowBlock 8 34 3 = true := by
  rw [← kernelWindow_lengthBlock_eq 8 34 3 (by omega) (by omega)]
  exact checkedLiteR8N34L3

private theorem checkedRadius8 : sharedBalancedCheckBlock 8 1 = true := by
  apply sharedFiniteRadius_of_rows 8 (by omega)
  show sharedBalancedRowBlock 8 34 3 = true
  exact checkedLengthR8N34L3

private theorem checkedLengthR9N39L2 : sharedBalancedRowBlock 9 39 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 9 39 2 (by omega) (by omega)]
  exact checkedLiteR9N39L2

private theorem checkedRadius9 : sharedBalancedCheckBlock 9 1 = true := by
  apply sharedFiniteRadius_of_rows 9 (by omega)
  show sharedBalancedRowBlock 9 39 2 = true
  exact checkedLengthR9N39L2

theorem sharedFinitePart2_8 : sharedBalancedCheckBlock 2 8 = true :=
  sharedBalancedCheckBlock_join 2 1 7 checkedRadius2
    (sharedBalancedCheckBlock_join 3 1 6 checkedRadius3
    (sharedBalancedCheckBlock_join 4 1 5 checkedRadius4
    (sharedBalancedCheckBlock_join 5 1 4 checkedRadius5
    (sharedBalancedCheckBlock_join 6 1 3 checkedRadius6
    (sharedBalancedCheckBlock_join 7 1 2 checkedRadius7
    (sharedBalancedCheckBlock_join 8 1 1 checkedRadius8
    (checkedRadius9)))))))

theorem exactFinitePart2_8 : finiteQutritCheckBlock 2 8 = true := by
  rw [← sharedBalancedCheckBlock_eq]
  exact sharedFinitePart2_8

#print axioms exactFinitePart2_8
