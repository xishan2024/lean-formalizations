module

import QuantumFormalizations.HammingBound.KernelLiteWindowEquivalence
import QuantumFormalizations.HammingBound.SharedFiniteCert2x8
import QuantumFormalizations.HammingBound.QutritLiteChunks.R10N43L3
import QuantumFormalizations.HammingBound.QutritLiteChunks.R11N47L3
import QuantumFormalizations.HammingBound.QutritLiteChunks.R12N51L4
import QuantumFormalizations.HammingBound.QutritLiteChunks.R13N56L3
import QuantumFormalizations.HammingBound.QutritLiteChunks.R14N60L4
import QuantumFormalizations.HammingBound.QutritLiteChunks.R15N64L4
import QuantumFormalizations.HammingBound.QutritLiteChunks.R16N68L5
import QuantumFormalizations.HammingBound.QutritLiteChunks.R17N73L4
public import QuantumFormalizations.HammingBound.KernelBatchSplit

@[expose] public section

open QuantumFormalizations.HammingBound

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private theorem checkedLengthR10N43L3 : sharedBalancedRowBlock 10 43 3 = true := by
  rw [← kernelWindow_lengthBlock_eq 10 43 3 (by omega) (by omega)]
  exact checkedLiteR10N43L3

private theorem checkedRadius10 : sharedBalancedCheckBlock 10 1 = true := by
  apply sharedFiniteRadius_of_rows 10 (by omega)
  show sharedBalancedRowBlock 10 43 3 = true
  exact checkedLengthR10N43L3

private theorem checkedLengthR11N47L3 : sharedBalancedRowBlock 11 47 3 = true := by
  rw [← kernelWindow_lengthBlock_eq 11 47 3 (by omega) (by omega)]
  exact checkedLiteR11N47L3

private theorem checkedRadius11 : sharedBalancedCheckBlock 11 1 = true := by
  apply sharedFiniteRadius_of_rows 11 (by omega)
  show sharedBalancedRowBlock 11 47 3 = true
  exact checkedLengthR11N47L3

private theorem checkedLengthR12N51L4 : sharedBalancedRowBlock 12 51 4 = true := by
  rw [← kernelWindow_lengthBlock_eq 12 51 4 (by omega) (by omega)]
  exact checkedLiteR12N51L4

private theorem checkedRadius12 : sharedBalancedCheckBlock 12 1 = true := by
  apply sharedFiniteRadius_of_rows 12 (by omega)
  show sharedBalancedRowBlock 12 51 4 = true
  exact checkedLengthR12N51L4

private theorem checkedLengthR13N56L3 : sharedBalancedRowBlock 13 56 3 = true := by
  rw [← kernelWindow_lengthBlock_eq 13 56 3 (by omega) (by omega)]
  exact checkedLiteR13N56L3

private theorem checkedRadius13 : sharedBalancedCheckBlock 13 1 = true := by
  apply sharedFiniteRadius_of_rows 13 (by omega)
  show sharedBalancedRowBlock 13 56 3 = true
  exact checkedLengthR13N56L3

private theorem checkedLengthR14N60L4 : sharedBalancedRowBlock 14 60 4 = true := by
  rw [← kernelWindow_lengthBlock_eq 14 60 4 (by omega) (by omega)]
  exact checkedLiteR14N60L4

private theorem checkedRadius14 : sharedBalancedCheckBlock 14 1 = true := by
  apply sharedFiniteRadius_of_rows 14 (by omega)
  show sharedBalancedRowBlock 14 60 4 = true
  exact checkedLengthR14N60L4

private theorem checkedLengthR15N64L4 : sharedBalancedRowBlock 15 64 4 = true := by
  rw [← kernelWindow_lengthBlock_eq 15 64 4 (by omega) (by omega)]
  exact checkedLiteR15N64L4

private theorem checkedRadius15 : sharedBalancedCheckBlock 15 1 = true := by
  apply sharedFiniteRadius_of_rows 15 (by omega)
  show sharedBalancedRowBlock 15 64 4 = true
  exact checkedLengthR15N64L4

private theorem checkedLengthR16N68L5 : sharedBalancedRowBlock 16 68 5 = true := by
  rw [← kernelWindow_lengthBlock_eq 16 68 5 (by omega) (by omega)]
  exact checkedLiteR16N68L5

private theorem checkedRadius16 : sharedBalancedCheckBlock 16 1 = true := by
  apply sharedFiniteRadius_of_rows 16 (by omega)
  show sharedBalancedRowBlock 16 68 5 = true
  exact checkedLengthR16N68L5

private theorem checkedLengthR17N73L4 : sharedBalancedRowBlock 17 73 4 = true := by
  rw [← kernelWindow_lengthBlock_eq 17 73 4 (by omega) (by omega)]
  exact checkedLiteR17N73L4

private theorem checkedRadius17 : sharedBalancedCheckBlock 17 1 = true := by
  apply sharedFiniteRadius_of_rows 17 (by omega)
  show sharedBalancedRowBlock 17 73 4 = true
  exact checkedLengthR17N73L4

theorem sharedFinitePart10_8 : sharedBalancedCheckBlock 10 8 = true :=
  sharedBalancedCheckBlock_join 10 1 7 checkedRadius10
    (sharedBalancedCheckBlock_join 11 1 6 checkedRadius11
    (sharedBalancedCheckBlock_join 12 1 5 checkedRadius12
    (sharedBalancedCheckBlock_join 13 1 4 checkedRadius13
    (sharedBalancedCheckBlock_join 14 1 3 checkedRadius14
    (sharedBalancedCheckBlock_join 15 1 2 checkedRadius15
    (sharedBalancedCheckBlock_join 16 1 1 checkedRadius16
    (checkedRadius17)))))))

theorem exactFinitePart10_8 : finiteQutritCheckBlock 10 8 = true := by
  rw [← sharedBalancedCheckBlock_eq]
  exact sharedFinitePart10_8

#print axioms exactFinitePart10_8
