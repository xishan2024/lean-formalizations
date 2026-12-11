module

import QuantumFormalizations.HammingBound.KernelLiteWindowEquivalence
import QuantumFormalizations.HammingBound.SharedFiniteCert54
import QuantumFormalizations.HammingBound.QutritLiteChunks.R56N238L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R56N240L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R56N242L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R56N244L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R56N246L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R56N248L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R57N242L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R57N244L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R57N246L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R57N248L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R57N250L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R57N252L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R57N254L1
public import QuantumFormalizations.HammingBound.KernelBatchSplit

@[expose] public section

open QuantumFormalizations.HammingBound

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private theorem checkedLengthR56N238L2 : sharedBalancedRowBlock 56 238 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 56 238 2 (by omega) (by omega)]
  exact checkedLiteR56N238L2

private theorem checkedLengthR56N240L2 : sharedBalancedRowBlock 56 240 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 56 240 2 (by omega) (by omega)]
  exact checkedLiteR56N240L2

private theorem checkedLengthR56N242L2 : sharedBalancedRowBlock 56 242 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 56 242 2 (by omega) (by omega)]
  exact checkedLiteR56N242L2

private theorem checkedLengthR56N244L2 : sharedBalancedRowBlock 56 244 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 56 244 2 (by omega) (by omega)]
  exact checkedLiteR56N244L2

private theorem checkedLengthR56N246L2 : sharedBalancedRowBlock 56 246 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 56 246 2 (by omega) (by omega)]
  exact checkedLiteR56N246L2

private theorem checkedLengthR56N248L2 : sharedBalancedRowBlock 56 248 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 56 248 2 (by omega) (by omega)]
  exact checkedLiteR56N248L2

private theorem checkedRadius56 : sharedBalancedCheckBlock 56 1 = true := by
  apply sharedFiniteRadius_of_rows 56 (by omega)
  show sharedBalancedRowBlock 56 238 12 = true
  exact (sharedBalancedRowBlock_join 56 238 6 6 (by omega) (by omega)
    (sharedBalancedRowBlock_join 56 238 2 4 (by omega) (by omega)
    checkedLengthR56N238L2
    (show sharedBalancedRowBlock 56 (238 + 2) 4 = true from (sharedBalancedRowBlock_join 56 240 2 2 (by omega) (by omega)
    checkedLengthR56N240L2
    (show sharedBalancedRowBlock 56 (240 + 2) 2 = true from checkedLengthR56N242L2))))
    (show sharedBalancedRowBlock 56 (238 + 6) 6 = true from (sharedBalancedRowBlock_join 56 244 2 4 (by omega) (by omega)
    checkedLengthR56N244L2
    (show sharedBalancedRowBlock 56 (244 + 2) 4 = true from (sharedBalancedRowBlock_join 56 246 2 2 (by omega) (by omega)
    checkedLengthR56N246L2
    (show sharedBalancedRowBlock 56 (246 + 2) 2 = true from checkedLengthR56N248L2))))))

private theorem checkedLengthR57N242L2 : sharedBalancedRowBlock 57 242 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 57 242 2 (by omega) (by omega)]
  exact checkedLiteR57N242L2

private theorem checkedLengthR57N244L2 : sharedBalancedRowBlock 57 244 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 57 244 2 (by omega) (by omega)]
  exact checkedLiteR57N244L2

private theorem checkedLengthR57N246L2 : sharedBalancedRowBlock 57 246 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 57 246 2 (by omega) (by omega)]
  exact checkedLiteR57N246L2

private theorem checkedLengthR57N248L2 : sharedBalancedRowBlock 57 248 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 57 248 2 (by omega) (by omega)]
  exact checkedLiteR57N248L2

private theorem checkedLengthR57N250L2 : sharedBalancedRowBlock 57 250 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 57 250 2 (by omega) (by omega)]
  exact checkedLiteR57N250L2

private theorem checkedLengthR57N252L2 : sharedBalancedRowBlock 57 252 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 57 252 2 (by omega) (by omega)]
  exact checkedLiteR57N252L2

private theorem checkedLengthR57N254L1 : sharedBalancedRowBlock 57 254 1 = true := by
  rw [← kernelWindow_lengthBlock_eq 57 254 1 (by omega) (by omega)]
  exact checkedLiteR57N254L1

private theorem checkedRadius57 : sharedBalancedCheckBlock 57 1 = true := by
  apply sharedFiniteRadius_of_rows 57 (by omega)
  show sharedBalancedRowBlock 57 242 13 = true
  exact (sharedBalancedRowBlock_join 57 242 6 7 (by omega) (by omega)
    (sharedBalancedRowBlock_join 57 242 2 4 (by omega) (by omega)
    checkedLengthR57N242L2
    (show sharedBalancedRowBlock 57 (242 + 2) 4 = true from (sharedBalancedRowBlock_join 57 244 2 2 (by omega) (by omega)
    checkedLengthR57N244L2
    (show sharedBalancedRowBlock 57 (244 + 2) 2 = true from checkedLengthR57N246L2))))
    (show sharedBalancedRowBlock 57 (242 + 6) 7 = true from (sharedBalancedRowBlock_join 57 248 4 3 (by omega) (by omega)
    (sharedBalancedRowBlock_join 57 248 2 2 (by omega) (by omega)
    checkedLengthR57N248L2
    (show sharedBalancedRowBlock 57 (248 + 2) 2 = true from checkedLengthR57N250L2))
    (show sharedBalancedRowBlock 57 (248 + 4) 3 = true from (sharedBalancedRowBlock_join 57 252 2 1 (by omega) (by omega)
    checkedLengthR57N252L2
    (show sharedBalancedRowBlock 57 (252 + 2) 1 = true from checkedLengthR57N254L1))))))

theorem sharedFinitePart56_2 : sharedBalancedCheckBlock 56 2 = true :=
  sharedBalancedCheckBlock_join 56 1 1 checkedRadius56
    (checkedRadius57)

theorem exactFinitePart56_2 : finiteQutritCheckBlock 56 2 = true := by
  rw [← sharedBalancedCheckBlock_eq]
  exact sharedFinitePart56_2

#print axioms exactFinitePart56_2
