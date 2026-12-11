module

import QuantumFormalizations.HammingBound.KernelLiteWindowEquivalence
import QuantumFormalizations.HammingBound.SharedFiniteCert18x8
import QuantumFormalizations.HammingBound.QutritLiteChunks.R26N111L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R26N113L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R26N115L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R27N115L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R27N117L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R27N119L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R28N119L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R28N121L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R28N123L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R28N125L1
import QuantumFormalizations.HammingBound.QutritLiteChunks.R29N123L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R29N125L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R29N127L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R29N129L1
import QuantumFormalizations.HammingBound.QutritLiteChunks.R30N128L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R30N130L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R30N132L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R30N134L1
import QuantumFormalizations.HammingBound.QutritLiteChunks.R31N132L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R31N134L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R31N136L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R31N138L1
import QuantumFormalizations.HammingBound.QutritLiteChunks.R32N136L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R32N138L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R32N140L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R32N142L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R33N140L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R33N142L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R33N144L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R33N146L2
public import QuantumFormalizations.HammingBound.KernelBatchSplit

@[expose] public section

open QuantumFormalizations.HammingBound

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private theorem checkedLengthR26N111L2 : sharedBalancedRowBlock 26 111 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 26 111 2 (by omega) (by omega)]
  exact checkedLiteR26N111L2

private theorem checkedLengthR26N113L2 : sharedBalancedRowBlock 26 113 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 26 113 2 (by omega) (by omega)]
  exact checkedLiteR26N113L2

private theorem checkedLengthR26N115L2 : sharedBalancedRowBlock 26 115 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 26 115 2 (by omega) (by omega)]
  exact checkedLiteR26N115L2

private theorem checkedRadius26 : sharedBalancedCheckBlock 26 1 = true := by
  apply sharedFiniteRadius_of_rows 26 (by omega)
  show sharedBalancedRowBlock 26 111 6 = true
  exact (sharedBalancedRowBlock_join 26 111 2 4 (by omega) (by omega)
    checkedLengthR26N111L2
    (show sharedBalancedRowBlock 26 (111 + 2) 4 = true from (sharedBalancedRowBlock_join 26 113 2 2 (by omega) (by omega)
    checkedLengthR26N113L2
    (show sharedBalancedRowBlock 26 (113 + 2) 2 = true from checkedLengthR26N115L2))))

private theorem checkedLengthR27N115L2 : sharedBalancedRowBlock 27 115 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 27 115 2 (by omega) (by omega)]
  exact checkedLiteR27N115L2

private theorem checkedLengthR27N117L2 : sharedBalancedRowBlock 27 117 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 27 117 2 (by omega) (by omega)]
  exact checkedLiteR27N117L2

private theorem checkedLengthR27N119L2 : sharedBalancedRowBlock 27 119 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 27 119 2 (by omega) (by omega)]
  exact checkedLiteR27N119L2

private theorem checkedRadius27 : sharedBalancedCheckBlock 27 1 = true := by
  apply sharedFiniteRadius_of_rows 27 (by omega)
  show sharedBalancedRowBlock 27 115 6 = true
  exact (sharedBalancedRowBlock_join 27 115 2 4 (by omega) (by omega)
    checkedLengthR27N115L2
    (show sharedBalancedRowBlock 27 (115 + 2) 4 = true from (sharedBalancedRowBlock_join 27 117 2 2 (by omega) (by omega)
    checkedLengthR27N117L2
    (show sharedBalancedRowBlock 27 (117 + 2) 2 = true from checkedLengthR27N119L2))))

private theorem checkedLengthR28N119L2 : sharedBalancedRowBlock 28 119 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 28 119 2 (by omega) (by omega)]
  exact checkedLiteR28N119L2

private theorem checkedLengthR28N121L2 : sharedBalancedRowBlock 28 121 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 28 121 2 (by omega) (by omega)]
  exact checkedLiteR28N121L2

private theorem checkedLengthR28N123L2 : sharedBalancedRowBlock 28 123 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 28 123 2 (by omega) (by omega)]
  exact checkedLiteR28N123L2

private theorem checkedLengthR28N125L1 : sharedBalancedRowBlock 28 125 1 = true := by
  rw [← kernelWindow_lengthBlock_eq 28 125 1 (by omega) (by omega)]
  exact checkedLiteR28N125L1

private theorem checkedRadius28 : sharedBalancedCheckBlock 28 1 = true := by
  apply sharedFiniteRadius_of_rows 28 (by omega)
  show sharedBalancedRowBlock 28 119 7 = true
  exact (sharedBalancedRowBlock_join 28 119 4 3 (by omega) (by omega)
    (sharedBalancedRowBlock_join 28 119 2 2 (by omega) (by omega)
    checkedLengthR28N119L2
    (show sharedBalancedRowBlock 28 (119 + 2) 2 = true from checkedLengthR28N121L2))
    (show sharedBalancedRowBlock 28 (119 + 4) 3 = true from (sharedBalancedRowBlock_join 28 123 2 1 (by omega) (by omega)
    checkedLengthR28N123L2
    (show sharedBalancedRowBlock 28 (123 + 2) 1 = true from checkedLengthR28N125L1))))

private theorem checkedLengthR29N123L2 : sharedBalancedRowBlock 29 123 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 29 123 2 (by omega) (by omega)]
  exact checkedLiteR29N123L2

private theorem checkedLengthR29N125L2 : sharedBalancedRowBlock 29 125 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 29 125 2 (by omega) (by omega)]
  exact checkedLiteR29N125L2

private theorem checkedLengthR29N127L2 : sharedBalancedRowBlock 29 127 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 29 127 2 (by omega) (by omega)]
  exact checkedLiteR29N127L2

private theorem checkedLengthR29N129L1 : sharedBalancedRowBlock 29 129 1 = true := by
  rw [← kernelWindow_lengthBlock_eq 29 129 1 (by omega) (by omega)]
  exact checkedLiteR29N129L1

private theorem checkedRadius29 : sharedBalancedCheckBlock 29 1 = true := by
  apply sharedFiniteRadius_of_rows 29 (by omega)
  show sharedBalancedRowBlock 29 123 7 = true
  exact (sharedBalancedRowBlock_join 29 123 4 3 (by omega) (by omega)
    (sharedBalancedRowBlock_join 29 123 2 2 (by omega) (by omega)
    checkedLengthR29N123L2
    (show sharedBalancedRowBlock 29 (123 + 2) 2 = true from checkedLengthR29N125L2))
    (show sharedBalancedRowBlock 29 (123 + 4) 3 = true from (sharedBalancedRowBlock_join 29 127 2 1 (by omega) (by omega)
    checkedLengthR29N127L2
    (show sharedBalancedRowBlock 29 (127 + 2) 1 = true from checkedLengthR29N129L1))))

private theorem checkedLengthR30N128L2 : sharedBalancedRowBlock 30 128 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 30 128 2 (by omega) (by omega)]
  exact checkedLiteR30N128L2

private theorem checkedLengthR30N130L2 : sharedBalancedRowBlock 30 130 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 30 130 2 (by omega) (by omega)]
  exact checkedLiteR30N130L2

private theorem checkedLengthR30N132L2 : sharedBalancedRowBlock 30 132 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 30 132 2 (by omega) (by omega)]
  exact checkedLiteR30N132L2

private theorem checkedLengthR30N134L1 : sharedBalancedRowBlock 30 134 1 = true := by
  rw [← kernelWindow_lengthBlock_eq 30 134 1 (by omega) (by omega)]
  exact checkedLiteR30N134L1

private theorem checkedRadius30 : sharedBalancedCheckBlock 30 1 = true := by
  apply sharedFiniteRadius_of_rows 30 (by omega)
  show sharedBalancedRowBlock 30 128 7 = true
  exact (sharedBalancedRowBlock_join 30 128 4 3 (by omega) (by omega)
    (sharedBalancedRowBlock_join 30 128 2 2 (by omega) (by omega)
    checkedLengthR30N128L2
    (show sharedBalancedRowBlock 30 (128 + 2) 2 = true from checkedLengthR30N130L2))
    (show sharedBalancedRowBlock 30 (128 + 4) 3 = true from (sharedBalancedRowBlock_join 30 132 2 1 (by omega) (by omega)
    checkedLengthR30N132L2
    (show sharedBalancedRowBlock 30 (132 + 2) 1 = true from checkedLengthR30N134L1))))

private theorem checkedLengthR31N132L2 : sharedBalancedRowBlock 31 132 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 31 132 2 (by omega) (by omega)]
  exact checkedLiteR31N132L2

private theorem checkedLengthR31N134L2 : sharedBalancedRowBlock 31 134 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 31 134 2 (by omega) (by omega)]
  exact checkedLiteR31N134L2

private theorem checkedLengthR31N136L2 : sharedBalancedRowBlock 31 136 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 31 136 2 (by omega) (by omega)]
  exact checkedLiteR31N136L2

private theorem checkedLengthR31N138L1 : sharedBalancedRowBlock 31 138 1 = true := by
  rw [← kernelWindow_lengthBlock_eq 31 138 1 (by omega) (by omega)]
  exact checkedLiteR31N138L1

private theorem checkedRadius31 : sharedBalancedCheckBlock 31 1 = true := by
  apply sharedFiniteRadius_of_rows 31 (by omega)
  show sharedBalancedRowBlock 31 132 7 = true
  exact (sharedBalancedRowBlock_join 31 132 4 3 (by omega) (by omega)
    (sharedBalancedRowBlock_join 31 132 2 2 (by omega) (by omega)
    checkedLengthR31N132L2
    (show sharedBalancedRowBlock 31 (132 + 2) 2 = true from checkedLengthR31N134L2))
    (show sharedBalancedRowBlock 31 (132 + 4) 3 = true from (sharedBalancedRowBlock_join 31 136 2 1 (by omega) (by omega)
    checkedLengthR31N136L2
    (show sharedBalancedRowBlock 31 (136 + 2) 1 = true from checkedLengthR31N138L1))))

private theorem checkedLengthR32N136L2 : sharedBalancedRowBlock 32 136 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 32 136 2 (by omega) (by omega)]
  exact checkedLiteR32N136L2

private theorem checkedLengthR32N138L2 : sharedBalancedRowBlock 32 138 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 32 138 2 (by omega) (by omega)]
  exact checkedLiteR32N138L2

private theorem checkedLengthR32N140L2 : sharedBalancedRowBlock 32 140 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 32 140 2 (by omega) (by omega)]
  exact checkedLiteR32N140L2

private theorem checkedLengthR32N142L2 : sharedBalancedRowBlock 32 142 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 32 142 2 (by omega) (by omega)]
  exact checkedLiteR32N142L2

private theorem checkedRadius32 : sharedBalancedCheckBlock 32 1 = true := by
  apply sharedFiniteRadius_of_rows 32 (by omega)
  show sharedBalancedRowBlock 32 136 8 = true
  exact (sharedBalancedRowBlock_join 32 136 4 4 (by omega) (by omega)
    (sharedBalancedRowBlock_join 32 136 2 2 (by omega) (by omega)
    checkedLengthR32N136L2
    (show sharedBalancedRowBlock 32 (136 + 2) 2 = true from checkedLengthR32N138L2))
    (show sharedBalancedRowBlock 32 (136 + 4) 4 = true from (sharedBalancedRowBlock_join 32 140 2 2 (by omega) (by omega)
    checkedLengthR32N140L2
    (show sharedBalancedRowBlock 32 (140 + 2) 2 = true from checkedLengthR32N142L2))))

private theorem checkedLengthR33N140L2 : sharedBalancedRowBlock 33 140 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 33 140 2 (by omega) (by omega)]
  exact checkedLiteR33N140L2

private theorem checkedLengthR33N142L2 : sharedBalancedRowBlock 33 142 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 33 142 2 (by omega) (by omega)]
  exact checkedLiteR33N142L2

private theorem checkedLengthR33N144L2 : sharedBalancedRowBlock 33 144 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 33 144 2 (by omega) (by omega)]
  exact checkedLiteR33N144L2

private theorem checkedLengthR33N146L2 : sharedBalancedRowBlock 33 146 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 33 146 2 (by omega) (by omega)]
  exact checkedLiteR33N146L2

private theorem checkedRadius33 : sharedBalancedCheckBlock 33 1 = true := by
  apply sharedFiniteRadius_of_rows 33 (by omega)
  show sharedBalancedRowBlock 33 140 8 = true
  exact (sharedBalancedRowBlock_join 33 140 4 4 (by omega) (by omega)
    (sharedBalancedRowBlock_join 33 140 2 2 (by omega) (by omega)
    checkedLengthR33N140L2
    (show sharedBalancedRowBlock 33 (140 + 2) 2 = true from checkedLengthR33N142L2))
    (show sharedBalancedRowBlock 33 (140 + 4) 4 = true from (sharedBalancedRowBlock_join 33 144 2 2 (by omega) (by omega)
    checkedLengthR33N144L2
    (show sharedBalancedRowBlock 33 (144 + 2) 2 = true from checkedLengthR33N146L2))))

theorem sharedFinitePart26_8 : sharedBalancedCheckBlock 26 8 = true :=
  sharedBalancedCheckBlock_join 26 1 7 checkedRadius26
    (sharedBalancedCheckBlock_join 27 1 6 checkedRadius27
    (sharedBalancedCheckBlock_join 28 1 5 checkedRadius28
    (sharedBalancedCheckBlock_join 29 1 4 checkedRadius29
    (sharedBalancedCheckBlock_join 30 1 3 checkedRadius30
    (sharedBalancedCheckBlock_join 31 1 2 checkedRadius31
    (sharedBalancedCheckBlock_join 32 1 1 checkedRadius32
    (checkedRadius33)))))))

theorem exactFinitePart26_8 : finiteQutritCheckBlock 26 8 = true := by
  rw [← sharedBalancedCheckBlock_eq]
  exact sharedFinitePart26_8

#print axioms exactFinitePart26_8
