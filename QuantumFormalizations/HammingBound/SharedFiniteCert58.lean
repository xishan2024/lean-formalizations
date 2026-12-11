module

import QuantumFormalizations.HammingBound.KernelLiteWindowEquivalence
import QuantumFormalizations.HammingBound.SharedFiniteCert56
import QuantumFormalizations.HammingBound.QutritLiteChunks.R58N246L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R58N248L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R58N250L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R58N252L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R58N254L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R58N256L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R58N258L1
import QuantumFormalizations.HammingBound.QutritLiteChunks.R59N250L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R59N252L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R59N254L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R59N256L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R59N258L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R59N260L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R59N262L1
public import QuantumFormalizations.HammingBound.KernelBatchSplit

@[expose] public section

open QuantumFormalizations.HammingBound

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private theorem checkedLengthR58N246L2 : sharedBalancedRowBlock 58 246 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 58 246 2 (by omega) (by omega)]
  exact checkedLiteR58N246L2

private theorem checkedLengthR58N248L2 : sharedBalancedRowBlock 58 248 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 58 248 2 (by omega) (by omega)]
  exact checkedLiteR58N248L2

private theorem checkedLengthR58N250L2 : sharedBalancedRowBlock 58 250 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 58 250 2 (by omega) (by omega)]
  exact checkedLiteR58N250L2

private theorem checkedLengthR58N252L2 : sharedBalancedRowBlock 58 252 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 58 252 2 (by omega) (by omega)]
  exact checkedLiteR58N252L2

private theorem checkedLengthR58N254L2 : sharedBalancedRowBlock 58 254 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 58 254 2 (by omega) (by omega)]
  exact checkedLiteR58N254L2

private theorem checkedLengthR58N256L2 : sharedBalancedRowBlock 58 256 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 58 256 2 (by omega) (by omega)]
  exact checkedLiteR58N256L2

private theorem checkedLengthR58N258L1 : sharedBalancedRowBlock 58 258 1 = true := by
  rw [← kernelWindow_lengthBlock_eq 58 258 1 (by omega) (by omega)]
  exact checkedLiteR58N258L1

private theorem checkedRadius58 : sharedBalancedCheckBlock 58 1 = true := by
  apply sharedFiniteRadius_of_rows 58 (by omega)
  show sharedBalancedRowBlock 58 246 13 = true
  exact (sharedBalancedRowBlock_join 58 246 6 7 (by omega) (by omega)
    (sharedBalancedRowBlock_join 58 246 2 4 (by omega) (by omega)
    checkedLengthR58N246L2
    (show sharedBalancedRowBlock 58 (246 + 2) 4 = true from (sharedBalancedRowBlock_join 58 248 2 2 (by omega) (by omega)
    checkedLengthR58N248L2
    (show sharedBalancedRowBlock 58 (248 + 2) 2 = true from checkedLengthR58N250L2))))
    (show sharedBalancedRowBlock 58 (246 + 6) 7 = true from (sharedBalancedRowBlock_join 58 252 4 3 (by omega) (by omega)
    (sharedBalancedRowBlock_join 58 252 2 2 (by omega) (by omega)
    checkedLengthR58N252L2
    (show sharedBalancedRowBlock 58 (252 + 2) 2 = true from checkedLengthR58N254L2))
    (show sharedBalancedRowBlock 58 (252 + 4) 3 = true from (sharedBalancedRowBlock_join 58 256 2 1 (by omega) (by omega)
    checkedLengthR58N256L2
    (show sharedBalancedRowBlock 58 (256 + 2) 1 = true from checkedLengthR58N258L1))))))

private theorem checkedLengthR59N250L2 : sharedBalancedRowBlock 59 250 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 59 250 2 (by omega) (by omega)]
  exact checkedLiteR59N250L2

private theorem checkedLengthR59N252L2 : sharedBalancedRowBlock 59 252 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 59 252 2 (by omega) (by omega)]
  exact checkedLiteR59N252L2

private theorem checkedLengthR59N254L2 : sharedBalancedRowBlock 59 254 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 59 254 2 (by omega) (by omega)]
  exact checkedLiteR59N254L2

private theorem checkedLengthR59N256L2 : sharedBalancedRowBlock 59 256 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 59 256 2 (by omega) (by omega)]
  exact checkedLiteR59N256L2

private theorem checkedLengthR59N258L2 : sharedBalancedRowBlock 59 258 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 59 258 2 (by omega) (by omega)]
  exact checkedLiteR59N258L2

private theorem checkedLengthR59N260L2 : sharedBalancedRowBlock 59 260 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 59 260 2 (by omega) (by omega)]
  exact checkedLiteR59N260L2

private theorem checkedLengthR59N262L1 : sharedBalancedRowBlock 59 262 1 = true := by
  rw [← kernelWindow_lengthBlock_eq 59 262 1 (by omega) (by omega)]
  exact checkedLiteR59N262L1

private theorem checkedRadius59 : sharedBalancedCheckBlock 59 1 = true := by
  apply sharedFiniteRadius_of_rows 59 (by omega)
  show sharedBalancedRowBlock 59 250 13 = true
  exact (sharedBalancedRowBlock_join 59 250 6 7 (by omega) (by omega)
    (sharedBalancedRowBlock_join 59 250 2 4 (by omega) (by omega)
    checkedLengthR59N250L2
    (show sharedBalancedRowBlock 59 (250 + 2) 4 = true from (sharedBalancedRowBlock_join 59 252 2 2 (by omega) (by omega)
    checkedLengthR59N252L2
    (show sharedBalancedRowBlock 59 (252 + 2) 2 = true from checkedLengthR59N254L2))))
    (show sharedBalancedRowBlock 59 (250 + 6) 7 = true from (sharedBalancedRowBlock_join 59 256 4 3 (by omega) (by omega)
    (sharedBalancedRowBlock_join 59 256 2 2 (by omega) (by omega)
    checkedLengthR59N256L2
    (show sharedBalancedRowBlock 59 (256 + 2) 2 = true from checkedLengthR59N258L2))
    (show sharedBalancedRowBlock 59 (256 + 4) 3 = true from (sharedBalancedRowBlock_join 59 260 2 1 (by omega) (by omega)
    checkedLengthR59N260L2
    (show sharedBalancedRowBlock 59 (260 + 2) 1 = true from checkedLengthR59N262L1))))))

theorem sharedFinitePart58_2 : sharedBalancedCheckBlock 58 2 = true :=
  sharedBalancedCheckBlock_join 58 1 1 checkedRadius58
    (checkedRadius59)

theorem exactFinitePart58_2 : finiteQutritCheckBlock 58 2 = true := by
  rw [← sharedBalancedCheckBlock_eq]
  exact sharedFinitePart58_2

#print axioms exactFinitePart58_2
