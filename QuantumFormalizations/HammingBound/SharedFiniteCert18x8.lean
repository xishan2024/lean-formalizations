module

import QuantumFormalizations.HammingBound.KernelLiteWindowEquivalence
import QuantumFormalizations.HammingBound.SharedFiniteCert10x8
import QuantumFormalizations.HammingBound.QutritLiteChunks.R18N77L4
import QuantumFormalizations.HammingBound.QutritLiteChunks.R19N81L5
import QuantumFormalizations.HammingBound.QutritLiteChunks.R20N85L5
import QuantumFormalizations.HammingBound.QutritLiteChunks.R21N89L6
import QuantumFormalizations.HammingBound.QutritLiteChunks.R22N94L5
import QuantumFormalizations.HammingBound.QutritLiteChunks.R23N98L6
import QuantumFormalizations.HammingBound.QutritLiteChunks.R24N102L6
import QuantumFormalizations.HammingBound.QutritLiteChunks.R25N106L7
public import QuantumFormalizations.HammingBound.KernelBatchSplit

@[expose] public section

open QuantumFormalizations.HammingBound

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private theorem checkedLengthR18N77L4 : sharedBalancedRowBlock 18 77 4 = true := by
  rw [← kernelWindow_lengthBlock_eq 18 77 4 (by omega) (by omega)]
  exact checkedLiteR18N77L4

private theorem checkedRadius18 : sharedBalancedCheckBlock 18 1 = true := by
  apply sharedFiniteRadius_of_rows 18 (by omega)
  show sharedBalancedRowBlock 18 77 4 = true
  exact checkedLengthR18N77L4

private theorem checkedLengthR19N81L5 : sharedBalancedRowBlock 19 81 5 = true := by
  rw [← kernelWindow_lengthBlock_eq 19 81 5 (by omega) (by omega)]
  exact checkedLiteR19N81L5

private theorem checkedRadius19 : sharedBalancedCheckBlock 19 1 = true := by
  apply sharedFiniteRadius_of_rows 19 (by omega)
  show sharedBalancedRowBlock 19 81 5 = true
  exact checkedLengthR19N81L5

private theorem checkedLengthR20N85L5 : sharedBalancedRowBlock 20 85 5 = true := by
  rw [← kernelWindow_lengthBlock_eq 20 85 5 (by omega) (by omega)]
  exact checkedLiteR20N85L5

private theorem checkedRadius20 : sharedBalancedCheckBlock 20 1 = true := by
  apply sharedFiniteRadius_of_rows 20 (by omega)
  show sharedBalancedRowBlock 20 85 5 = true
  exact checkedLengthR20N85L5

private theorem checkedLengthR21N89L6 : sharedBalancedRowBlock 21 89 6 = true := by
  rw [← kernelWindow_lengthBlock_eq 21 89 6 (by omega) (by omega)]
  exact checkedLiteR21N89L6

private theorem checkedRadius21 : sharedBalancedCheckBlock 21 1 = true := by
  apply sharedFiniteRadius_of_rows 21 (by omega)
  show sharedBalancedRowBlock 21 89 6 = true
  exact checkedLengthR21N89L6

private theorem checkedLengthR22N94L5 : sharedBalancedRowBlock 22 94 5 = true := by
  rw [← kernelWindow_lengthBlock_eq 22 94 5 (by omega) (by omega)]
  exact checkedLiteR22N94L5

private theorem checkedRadius22 : sharedBalancedCheckBlock 22 1 = true := by
  apply sharedFiniteRadius_of_rows 22 (by omega)
  show sharedBalancedRowBlock 22 94 5 = true
  exact checkedLengthR22N94L5

private theorem checkedLengthR23N98L6 : sharedBalancedRowBlock 23 98 6 = true := by
  rw [← kernelWindow_lengthBlock_eq 23 98 6 (by omega) (by omega)]
  exact checkedLiteR23N98L6

private theorem checkedRadius23 : sharedBalancedCheckBlock 23 1 = true := by
  apply sharedFiniteRadius_of_rows 23 (by omega)
  show sharedBalancedRowBlock 23 98 6 = true
  exact checkedLengthR23N98L6

private theorem checkedLengthR24N102L6 : sharedBalancedRowBlock 24 102 6 = true := by
  rw [← kernelWindow_lengthBlock_eq 24 102 6 (by omega) (by omega)]
  exact checkedLiteR24N102L6

private theorem checkedRadius24 : sharedBalancedCheckBlock 24 1 = true := by
  apply sharedFiniteRadius_of_rows 24 (by omega)
  show sharedBalancedRowBlock 24 102 6 = true
  exact checkedLengthR24N102L6

private theorem checkedLengthR25N106L7 : sharedBalancedRowBlock 25 106 7 = true := by
  rw [← kernelWindow_lengthBlock_eq 25 106 7 (by omega) (by omega)]
  exact checkedLiteR25N106L7

private theorem checkedRadius25 : sharedBalancedCheckBlock 25 1 = true := by
  apply sharedFiniteRadius_of_rows 25 (by omega)
  show sharedBalancedRowBlock 25 106 7 = true
  exact checkedLengthR25N106L7

theorem sharedFinitePart18_8 : sharedBalancedCheckBlock 18 8 = true :=
  sharedBalancedCheckBlock_join 18 1 7 checkedRadius18
    (sharedBalancedCheckBlock_join 19 1 6 checkedRadius19
    (sharedBalancedCheckBlock_join 20 1 5 checkedRadius20
    (sharedBalancedCheckBlock_join 21 1 4 checkedRadius21
    (sharedBalancedCheckBlock_join 22 1 3 checkedRadius22
    (sharedBalancedCheckBlock_join 23 1 2 checkedRadius23
    (sharedBalancedCheckBlock_join 24 1 1 checkedRadius24
    (checkedRadius25)))))))

theorem exactFinitePart18_8 : finiteQutritCheckBlock 18 8 = true := by
  rw [← sharedBalancedCheckBlock_eq]
  exact sharedFinitePart18_8

#print axioms exactFinitePart18_8
