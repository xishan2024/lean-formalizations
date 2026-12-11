module

import QuantumFormalizations.HammingBound.KernelLiteWindowEquivalence
import QuantumFormalizations.HammingBound.SharedFiniteCert50x4
import QuantumFormalizations.HammingBound.QutritLiteChunks.R54N229L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R54N231L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R54N233L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R54N235L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R54N237L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R54N239L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R55N233L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R55N235L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R55N237L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R55N239L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R55N241L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R55N243L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R55N245L1
public import QuantumFormalizations.HammingBound.KernelBatchSplit

@[expose] public section

open QuantumFormalizations.HammingBound

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private theorem checkedLengthR54N229L2 : sharedBalancedRowBlock 54 229 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 54 229 2 (by omega) (by omega)]
  exact checkedLiteR54N229L2

private theorem checkedLengthR54N231L2 : sharedBalancedRowBlock 54 231 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 54 231 2 (by omega) (by omega)]
  exact checkedLiteR54N231L2

private theorem checkedLengthR54N233L2 : sharedBalancedRowBlock 54 233 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 54 233 2 (by omega) (by omega)]
  exact checkedLiteR54N233L2

private theorem checkedLengthR54N235L2 : sharedBalancedRowBlock 54 235 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 54 235 2 (by omega) (by omega)]
  exact checkedLiteR54N235L2

private theorem checkedLengthR54N237L2 : sharedBalancedRowBlock 54 237 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 54 237 2 (by omega) (by omega)]
  exact checkedLiteR54N237L2

private theorem checkedLengthR54N239L2 : sharedBalancedRowBlock 54 239 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 54 239 2 (by omega) (by omega)]
  exact checkedLiteR54N239L2

private theorem checkedRadius54 : sharedBalancedCheckBlock 54 1 = true := by
  apply sharedFiniteRadius_of_rows 54 (by omega)
  show sharedBalancedRowBlock 54 229 12 = true
  exact (sharedBalancedRowBlock_join 54 229 6 6 (by omega) (by omega)
    (sharedBalancedRowBlock_join 54 229 2 4 (by omega) (by omega)
    checkedLengthR54N229L2
    (show sharedBalancedRowBlock 54 (229 + 2) 4 = true from (sharedBalancedRowBlock_join 54 231 2 2 (by omega) (by omega)
    checkedLengthR54N231L2
    (show sharedBalancedRowBlock 54 (231 + 2) 2 = true from checkedLengthR54N233L2))))
    (show sharedBalancedRowBlock 54 (229 + 6) 6 = true from (sharedBalancedRowBlock_join 54 235 2 4 (by omega) (by omega)
    checkedLengthR54N235L2
    (show sharedBalancedRowBlock 54 (235 + 2) 4 = true from (sharedBalancedRowBlock_join 54 237 2 2 (by omega) (by omega)
    checkedLengthR54N237L2
    (show sharedBalancedRowBlock 54 (237 + 2) 2 = true from checkedLengthR54N239L2))))))

private theorem checkedLengthR55N233L2 : sharedBalancedRowBlock 55 233 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 55 233 2 (by omega) (by omega)]
  exact checkedLiteR55N233L2

private theorem checkedLengthR55N235L2 : sharedBalancedRowBlock 55 235 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 55 235 2 (by omega) (by omega)]
  exact checkedLiteR55N235L2

private theorem checkedLengthR55N237L2 : sharedBalancedRowBlock 55 237 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 55 237 2 (by omega) (by omega)]
  exact checkedLiteR55N237L2

private theorem checkedLengthR55N239L2 : sharedBalancedRowBlock 55 239 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 55 239 2 (by omega) (by omega)]
  exact checkedLiteR55N239L2

private theorem checkedLengthR55N241L2 : sharedBalancedRowBlock 55 241 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 55 241 2 (by omega) (by omega)]
  exact checkedLiteR55N241L2

private theorem checkedLengthR55N243L2 : sharedBalancedRowBlock 55 243 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 55 243 2 (by omega) (by omega)]
  exact checkedLiteR55N243L2

private theorem checkedLengthR55N245L1 : sharedBalancedRowBlock 55 245 1 = true := by
  rw [← kernelWindow_lengthBlock_eq 55 245 1 (by omega) (by omega)]
  exact checkedLiteR55N245L1

private theorem checkedRadius55 : sharedBalancedCheckBlock 55 1 = true := by
  apply sharedFiniteRadius_of_rows 55 (by omega)
  show sharedBalancedRowBlock 55 233 13 = true
  exact (sharedBalancedRowBlock_join 55 233 6 7 (by omega) (by omega)
    (sharedBalancedRowBlock_join 55 233 2 4 (by omega) (by omega)
    checkedLengthR55N233L2
    (show sharedBalancedRowBlock 55 (233 + 2) 4 = true from (sharedBalancedRowBlock_join 55 235 2 2 (by omega) (by omega)
    checkedLengthR55N235L2
    (show sharedBalancedRowBlock 55 (235 + 2) 2 = true from checkedLengthR55N237L2))))
    (show sharedBalancedRowBlock 55 (233 + 6) 7 = true from (sharedBalancedRowBlock_join 55 239 4 3 (by omega) (by omega)
    (sharedBalancedRowBlock_join 55 239 2 2 (by omega) (by omega)
    checkedLengthR55N239L2
    (show sharedBalancedRowBlock 55 (239 + 2) 2 = true from checkedLengthR55N241L2))
    (show sharedBalancedRowBlock 55 (239 + 4) 3 = true from (sharedBalancedRowBlock_join 55 243 2 1 (by omega) (by omega)
    checkedLengthR55N243L2
    (show sharedBalancedRowBlock 55 (243 + 2) 1 = true from checkedLengthR55N245L1))))))

theorem sharedFinitePart54_2 : sharedBalancedCheckBlock 54 2 = true :=
  sharedBalancedCheckBlock_join 54 1 1 checkedRadius54
    (checkedRadius55)

theorem exactFinitePart54_2 : finiteQutritCheckBlock 54 2 = true := by
  rw [← sharedBalancedCheckBlock_eq]
  exact sharedFinitePart54_2

#print axioms exactFinitePart54_2
