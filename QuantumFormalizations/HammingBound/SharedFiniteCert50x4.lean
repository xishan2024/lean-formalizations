module

import QuantumFormalizations.HammingBound.KernelLiteWindowEquivalence
import QuantumFormalizations.HammingBound.SharedFiniteCert42x8
import QuantumFormalizations.HammingBound.QutritLiteChunks.R50N212L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R50N214L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R50N216L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R50N218L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R50N220L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R50N222L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R51N217L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R51N219L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R51N221L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R51N223L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R51N225L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R51N227L1
import QuantumFormalizations.HammingBound.QutritLiteChunks.R52N221L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R52N223L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R52N225L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R52N227L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R52N229L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R52N231L1
import QuantumFormalizations.HammingBound.QutritLiteChunks.R53N225L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R53N227L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R53N229L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R53N231L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R53N233L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R53N235L2
public import QuantumFormalizations.HammingBound.KernelBatchSplit

@[expose] public section

open QuantumFormalizations.HammingBound

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private theorem checkedLengthR50N212L2 : sharedBalancedRowBlock 50 212 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 50 212 2 (by omega) (by omega)]
  exact checkedLiteR50N212L2

private theorem checkedLengthR50N214L2 : sharedBalancedRowBlock 50 214 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 50 214 2 (by omega) (by omega)]
  exact checkedLiteR50N214L2

private theorem checkedLengthR50N216L2 : sharedBalancedRowBlock 50 216 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 50 216 2 (by omega) (by omega)]
  exact checkedLiteR50N216L2

private theorem checkedLengthR50N218L2 : sharedBalancedRowBlock 50 218 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 50 218 2 (by omega) (by omega)]
  exact checkedLiteR50N218L2

private theorem checkedLengthR50N220L2 : sharedBalancedRowBlock 50 220 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 50 220 2 (by omega) (by omega)]
  exact checkedLiteR50N220L2

private theorem checkedLengthR50N222L2 : sharedBalancedRowBlock 50 222 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 50 222 2 (by omega) (by omega)]
  exact checkedLiteR50N222L2

private theorem checkedRadius50 : sharedBalancedCheckBlock 50 1 = true := by
  apply sharedFiniteRadius_of_rows 50 (by omega)
  show sharedBalancedRowBlock 50 212 12 = true
  exact (sharedBalancedRowBlock_join 50 212 6 6 (by omega) (by omega)
    (sharedBalancedRowBlock_join 50 212 2 4 (by omega) (by omega)
    checkedLengthR50N212L2
    (show sharedBalancedRowBlock 50 (212 + 2) 4 = true from (sharedBalancedRowBlock_join 50 214 2 2 (by omega) (by omega)
    checkedLengthR50N214L2
    (show sharedBalancedRowBlock 50 (214 + 2) 2 = true from checkedLengthR50N216L2))))
    (show sharedBalancedRowBlock 50 (212 + 6) 6 = true from (sharedBalancedRowBlock_join 50 218 2 4 (by omega) (by omega)
    checkedLengthR50N218L2
    (show sharedBalancedRowBlock 50 (218 + 2) 4 = true from (sharedBalancedRowBlock_join 50 220 2 2 (by omega) (by omega)
    checkedLengthR50N220L2
    (show sharedBalancedRowBlock 50 (220 + 2) 2 = true from checkedLengthR50N222L2))))))

private theorem checkedLengthR51N217L2 : sharedBalancedRowBlock 51 217 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 51 217 2 (by omega) (by omega)]
  exact checkedLiteR51N217L2

private theorem checkedLengthR51N219L2 : sharedBalancedRowBlock 51 219 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 51 219 2 (by omega) (by omega)]
  exact checkedLiteR51N219L2

private theorem checkedLengthR51N221L2 : sharedBalancedRowBlock 51 221 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 51 221 2 (by omega) (by omega)]
  exact checkedLiteR51N221L2

private theorem checkedLengthR51N223L2 : sharedBalancedRowBlock 51 223 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 51 223 2 (by omega) (by omega)]
  exact checkedLiteR51N223L2

private theorem checkedLengthR51N225L2 : sharedBalancedRowBlock 51 225 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 51 225 2 (by omega) (by omega)]
  exact checkedLiteR51N225L2

private theorem checkedLengthR51N227L1 : sharedBalancedRowBlock 51 227 1 = true := by
  rw [← kernelWindow_lengthBlock_eq 51 227 1 (by omega) (by omega)]
  exact checkedLiteR51N227L1

private theorem checkedRadius51 : sharedBalancedCheckBlock 51 1 = true := by
  apply sharedFiniteRadius_of_rows 51 (by omega)
  show sharedBalancedRowBlock 51 217 11 = true
  exact (sharedBalancedRowBlock_join 51 217 6 5 (by omega) (by omega)
    (sharedBalancedRowBlock_join 51 217 2 4 (by omega) (by omega)
    checkedLengthR51N217L2
    (show sharedBalancedRowBlock 51 (217 + 2) 4 = true from (sharedBalancedRowBlock_join 51 219 2 2 (by omega) (by omega)
    checkedLengthR51N219L2
    (show sharedBalancedRowBlock 51 (219 + 2) 2 = true from checkedLengthR51N221L2))))
    (show sharedBalancedRowBlock 51 (217 + 6) 5 = true from (sharedBalancedRowBlock_join 51 223 2 3 (by omega) (by omega)
    checkedLengthR51N223L2
    (show sharedBalancedRowBlock 51 (223 + 2) 3 = true from (sharedBalancedRowBlock_join 51 225 2 1 (by omega) (by omega)
    checkedLengthR51N225L2
    (show sharedBalancedRowBlock 51 (225 + 2) 1 = true from checkedLengthR51N227L1))))))

private theorem checkedLengthR52N221L2 : sharedBalancedRowBlock 52 221 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 52 221 2 (by omega) (by omega)]
  exact checkedLiteR52N221L2

private theorem checkedLengthR52N223L2 : sharedBalancedRowBlock 52 223 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 52 223 2 (by omega) (by omega)]
  exact checkedLiteR52N223L2

private theorem checkedLengthR52N225L2 : sharedBalancedRowBlock 52 225 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 52 225 2 (by omega) (by omega)]
  exact checkedLiteR52N225L2

private theorem checkedLengthR52N227L2 : sharedBalancedRowBlock 52 227 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 52 227 2 (by omega) (by omega)]
  exact checkedLiteR52N227L2

private theorem checkedLengthR52N229L2 : sharedBalancedRowBlock 52 229 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 52 229 2 (by omega) (by omega)]
  exact checkedLiteR52N229L2

private theorem checkedLengthR52N231L1 : sharedBalancedRowBlock 52 231 1 = true := by
  rw [← kernelWindow_lengthBlock_eq 52 231 1 (by omega) (by omega)]
  exact checkedLiteR52N231L1

private theorem checkedRadius52 : sharedBalancedCheckBlock 52 1 = true := by
  apply sharedFiniteRadius_of_rows 52 (by omega)
  show sharedBalancedRowBlock 52 221 11 = true
  exact (sharedBalancedRowBlock_join 52 221 6 5 (by omega) (by omega)
    (sharedBalancedRowBlock_join 52 221 2 4 (by omega) (by omega)
    checkedLengthR52N221L2
    (show sharedBalancedRowBlock 52 (221 + 2) 4 = true from (sharedBalancedRowBlock_join 52 223 2 2 (by omega) (by omega)
    checkedLengthR52N223L2
    (show sharedBalancedRowBlock 52 (223 + 2) 2 = true from checkedLengthR52N225L2))))
    (show sharedBalancedRowBlock 52 (221 + 6) 5 = true from (sharedBalancedRowBlock_join 52 227 2 3 (by omega) (by omega)
    checkedLengthR52N227L2
    (show sharedBalancedRowBlock 52 (227 + 2) 3 = true from (sharedBalancedRowBlock_join 52 229 2 1 (by omega) (by omega)
    checkedLengthR52N229L2
    (show sharedBalancedRowBlock 52 (229 + 2) 1 = true from checkedLengthR52N231L1))))))

private theorem checkedLengthR53N225L2 : sharedBalancedRowBlock 53 225 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 53 225 2 (by omega) (by omega)]
  exact checkedLiteR53N225L2

private theorem checkedLengthR53N227L2 : sharedBalancedRowBlock 53 227 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 53 227 2 (by omega) (by omega)]
  exact checkedLiteR53N227L2

private theorem checkedLengthR53N229L2 : sharedBalancedRowBlock 53 229 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 53 229 2 (by omega) (by omega)]
  exact checkedLiteR53N229L2

private theorem checkedLengthR53N231L2 : sharedBalancedRowBlock 53 231 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 53 231 2 (by omega) (by omega)]
  exact checkedLiteR53N231L2

private theorem checkedLengthR53N233L2 : sharedBalancedRowBlock 53 233 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 53 233 2 (by omega) (by omega)]
  exact checkedLiteR53N233L2

private theorem checkedLengthR53N235L2 : sharedBalancedRowBlock 53 235 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 53 235 2 (by omega) (by omega)]
  exact checkedLiteR53N235L2

private theorem checkedRadius53 : sharedBalancedCheckBlock 53 1 = true := by
  apply sharedFiniteRadius_of_rows 53 (by omega)
  show sharedBalancedRowBlock 53 225 12 = true
  exact (sharedBalancedRowBlock_join 53 225 6 6 (by omega) (by omega)
    (sharedBalancedRowBlock_join 53 225 2 4 (by omega) (by omega)
    checkedLengthR53N225L2
    (show sharedBalancedRowBlock 53 (225 + 2) 4 = true from (sharedBalancedRowBlock_join 53 227 2 2 (by omega) (by omega)
    checkedLengthR53N227L2
    (show sharedBalancedRowBlock 53 (227 + 2) 2 = true from checkedLengthR53N229L2))))
    (show sharedBalancedRowBlock 53 (225 + 6) 6 = true from (sharedBalancedRowBlock_join 53 231 2 4 (by omega) (by omega)
    checkedLengthR53N231L2
    (show sharedBalancedRowBlock 53 (231 + 2) 4 = true from (sharedBalancedRowBlock_join 53 233 2 2 (by omega) (by omega)
    checkedLengthR53N233L2
    (show sharedBalancedRowBlock 53 (233 + 2) 2 = true from checkedLengthR53N235L2))))))

theorem sharedFinitePart50_4 : sharedBalancedCheckBlock 50 4 = true :=
  sharedBalancedCheckBlock_join 50 1 3 checkedRadius50
    (sharedBalancedCheckBlock_join 51 1 2 checkedRadius51
    (sharedBalancedCheckBlock_join 52 1 1 checkedRadius52
    (checkedRadius53)))

theorem exactFinitePart50_4 : finiteQutritCheckBlock 50 4 = true := by
  rw [← sharedBalancedCheckBlock_eq]
  exact sharedFinitePart50_4

#print axioms exactFinitePart50_4
