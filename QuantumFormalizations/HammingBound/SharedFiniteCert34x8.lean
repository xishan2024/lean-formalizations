module

import QuantumFormalizations.HammingBound.KernelLiteWindowEquivalence
import QuantumFormalizations.HammingBound.SharedFiniteCert26x8
import QuantumFormalizations.HammingBound.QutritLiteChunks.R34N145L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R34N147L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R34N149L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R34N151L1
import QuantumFormalizations.HammingBound.QutritLiteChunks.R35N149L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R35N151L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R35N153L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R35N155L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R36N153L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R36N155L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R36N157L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R36N159L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R37N157L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R37N159L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R37N161L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R37N163L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R37N165L1
import QuantumFormalizations.HammingBound.QutritLiteChunks.R38N161L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R38N163L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R38N165L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R38N167L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R38N169L1
import QuantumFormalizations.HammingBound.QutritLiteChunks.R39N166L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R39N168L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R39N170L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R39N172L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R39N174L1
import QuantumFormalizations.HammingBound.QutritLiteChunks.R40N170L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R40N172L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R40N174L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R40N176L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R40N178L1
import QuantumFormalizations.HammingBound.QutritLiteChunks.R41N174L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R41N176L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R41N178L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R41N180L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R41N182L2
public import QuantumFormalizations.HammingBound.KernelBatchSplit

@[expose] public section

open QuantumFormalizations.HammingBound

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private theorem checkedLengthR34N145L2 : sharedBalancedRowBlock 34 145 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 34 145 2 (by omega) (by omega)]
  exact checkedLiteR34N145L2

private theorem checkedLengthR34N147L2 : sharedBalancedRowBlock 34 147 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 34 147 2 (by omega) (by omega)]
  exact checkedLiteR34N147L2

private theorem checkedLengthR34N149L2 : sharedBalancedRowBlock 34 149 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 34 149 2 (by omega) (by omega)]
  exact checkedLiteR34N149L2

private theorem checkedLengthR34N151L1 : sharedBalancedRowBlock 34 151 1 = true := by
  rw [← kernelWindow_lengthBlock_eq 34 151 1 (by omega) (by omega)]
  exact checkedLiteR34N151L1

private theorem checkedRadius34 : sharedBalancedCheckBlock 34 1 = true := by
  apply sharedFiniteRadius_of_rows 34 (by omega)
  show sharedBalancedRowBlock 34 145 7 = true
  exact (sharedBalancedRowBlock_join 34 145 4 3 (by omega) (by omega)
    (sharedBalancedRowBlock_join 34 145 2 2 (by omega) (by omega)
    checkedLengthR34N145L2
    (show sharedBalancedRowBlock 34 (145 + 2) 2 = true from checkedLengthR34N147L2))
    (show sharedBalancedRowBlock 34 (145 + 4) 3 = true from (sharedBalancedRowBlock_join 34 149 2 1 (by omega) (by omega)
    checkedLengthR34N149L2
    (show sharedBalancedRowBlock 34 (149 + 2) 1 = true from checkedLengthR34N151L1))))

private theorem checkedLengthR35N149L2 : sharedBalancedRowBlock 35 149 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 35 149 2 (by omega) (by omega)]
  exact checkedLiteR35N149L2

private theorem checkedLengthR35N151L2 : sharedBalancedRowBlock 35 151 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 35 151 2 (by omega) (by omega)]
  exact checkedLiteR35N151L2

private theorem checkedLengthR35N153L2 : sharedBalancedRowBlock 35 153 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 35 153 2 (by omega) (by omega)]
  exact checkedLiteR35N153L2

private theorem checkedLengthR35N155L2 : sharedBalancedRowBlock 35 155 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 35 155 2 (by omega) (by omega)]
  exact checkedLiteR35N155L2

private theorem checkedRadius35 : sharedBalancedCheckBlock 35 1 = true := by
  apply sharedFiniteRadius_of_rows 35 (by omega)
  show sharedBalancedRowBlock 35 149 8 = true
  exact (sharedBalancedRowBlock_join 35 149 4 4 (by omega) (by omega)
    (sharedBalancedRowBlock_join 35 149 2 2 (by omega) (by omega)
    checkedLengthR35N149L2
    (show sharedBalancedRowBlock 35 (149 + 2) 2 = true from checkedLengthR35N151L2))
    (show sharedBalancedRowBlock 35 (149 + 4) 4 = true from (sharedBalancedRowBlock_join 35 153 2 2 (by omega) (by omega)
    checkedLengthR35N153L2
    (show sharedBalancedRowBlock 35 (153 + 2) 2 = true from checkedLengthR35N155L2))))

private theorem checkedLengthR36N153L2 : sharedBalancedRowBlock 36 153 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 36 153 2 (by omega) (by omega)]
  exact checkedLiteR36N153L2

private theorem checkedLengthR36N155L2 : sharedBalancedRowBlock 36 155 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 36 155 2 (by omega) (by omega)]
  exact checkedLiteR36N155L2

private theorem checkedLengthR36N157L2 : sharedBalancedRowBlock 36 157 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 36 157 2 (by omega) (by omega)]
  exact checkedLiteR36N157L2

private theorem checkedLengthR36N159L2 : sharedBalancedRowBlock 36 159 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 36 159 2 (by omega) (by omega)]
  exact checkedLiteR36N159L2

private theorem checkedRadius36 : sharedBalancedCheckBlock 36 1 = true := by
  apply sharedFiniteRadius_of_rows 36 (by omega)
  show sharedBalancedRowBlock 36 153 8 = true
  exact (sharedBalancedRowBlock_join 36 153 4 4 (by omega) (by omega)
    (sharedBalancedRowBlock_join 36 153 2 2 (by omega) (by omega)
    checkedLengthR36N153L2
    (show sharedBalancedRowBlock 36 (153 + 2) 2 = true from checkedLengthR36N155L2))
    (show sharedBalancedRowBlock 36 (153 + 4) 4 = true from (sharedBalancedRowBlock_join 36 157 2 2 (by omega) (by omega)
    checkedLengthR36N157L2
    (show sharedBalancedRowBlock 36 (157 + 2) 2 = true from checkedLengthR36N159L2))))

private theorem checkedLengthR37N157L2 : sharedBalancedRowBlock 37 157 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 37 157 2 (by omega) (by omega)]
  exact checkedLiteR37N157L2

private theorem checkedLengthR37N159L2 : sharedBalancedRowBlock 37 159 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 37 159 2 (by omega) (by omega)]
  exact checkedLiteR37N159L2

private theorem checkedLengthR37N161L2 : sharedBalancedRowBlock 37 161 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 37 161 2 (by omega) (by omega)]
  exact checkedLiteR37N161L2

private theorem checkedLengthR37N163L2 : sharedBalancedRowBlock 37 163 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 37 163 2 (by omega) (by omega)]
  exact checkedLiteR37N163L2

private theorem checkedLengthR37N165L1 : sharedBalancedRowBlock 37 165 1 = true := by
  rw [← kernelWindow_lengthBlock_eq 37 165 1 (by omega) (by omega)]
  exact checkedLiteR37N165L1

private theorem checkedRadius37 : sharedBalancedCheckBlock 37 1 = true := by
  apply sharedFiniteRadius_of_rows 37 (by omega)
  show sharedBalancedRowBlock 37 157 9 = true
  exact (sharedBalancedRowBlock_join 37 157 4 5 (by omega) (by omega)
    (sharedBalancedRowBlock_join 37 157 2 2 (by omega) (by omega)
    checkedLengthR37N157L2
    (show sharedBalancedRowBlock 37 (157 + 2) 2 = true from checkedLengthR37N159L2))
    (show sharedBalancedRowBlock 37 (157 + 4) 5 = true from (sharedBalancedRowBlock_join 37 161 2 3 (by omega) (by omega)
    checkedLengthR37N161L2
    (show sharedBalancedRowBlock 37 (161 + 2) 3 = true from (sharedBalancedRowBlock_join 37 163 2 1 (by omega) (by omega)
    checkedLengthR37N163L2
    (show sharedBalancedRowBlock 37 (163 + 2) 1 = true from checkedLengthR37N165L1))))))

private theorem checkedLengthR38N161L2 : sharedBalancedRowBlock 38 161 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 38 161 2 (by omega) (by omega)]
  exact checkedLiteR38N161L2

private theorem checkedLengthR38N163L2 : sharedBalancedRowBlock 38 163 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 38 163 2 (by omega) (by omega)]
  exact checkedLiteR38N163L2

private theorem checkedLengthR38N165L2 : sharedBalancedRowBlock 38 165 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 38 165 2 (by omega) (by omega)]
  exact checkedLiteR38N165L2

private theorem checkedLengthR38N167L2 : sharedBalancedRowBlock 38 167 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 38 167 2 (by omega) (by omega)]
  exact checkedLiteR38N167L2

private theorem checkedLengthR38N169L1 : sharedBalancedRowBlock 38 169 1 = true := by
  rw [← kernelWindow_lengthBlock_eq 38 169 1 (by omega) (by omega)]
  exact checkedLiteR38N169L1

private theorem checkedRadius38 : sharedBalancedCheckBlock 38 1 = true := by
  apply sharedFiniteRadius_of_rows 38 (by omega)
  show sharedBalancedRowBlock 38 161 9 = true
  exact (sharedBalancedRowBlock_join 38 161 4 5 (by omega) (by omega)
    (sharedBalancedRowBlock_join 38 161 2 2 (by omega) (by omega)
    checkedLengthR38N161L2
    (show sharedBalancedRowBlock 38 (161 + 2) 2 = true from checkedLengthR38N163L2))
    (show sharedBalancedRowBlock 38 (161 + 4) 5 = true from (sharedBalancedRowBlock_join 38 165 2 3 (by omega) (by omega)
    checkedLengthR38N165L2
    (show sharedBalancedRowBlock 38 (165 + 2) 3 = true from (sharedBalancedRowBlock_join 38 167 2 1 (by omega) (by omega)
    checkedLengthR38N167L2
    (show sharedBalancedRowBlock 38 (167 + 2) 1 = true from checkedLengthR38N169L1))))))

private theorem checkedLengthR39N166L2 : sharedBalancedRowBlock 39 166 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 39 166 2 (by omega) (by omega)]
  exact checkedLiteR39N166L2

private theorem checkedLengthR39N168L2 : sharedBalancedRowBlock 39 168 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 39 168 2 (by omega) (by omega)]
  exact checkedLiteR39N168L2

private theorem checkedLengthR39N170L2 : sharedBalancedRowBlock 39 170 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 39 170 2 (by omega) (by omega)]
  exact checkedLiteR39N170L2

private theorem checkedLengthR39N172L2 : sharedBalancedRowBlock 39 172 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 39 172 2 (by omega) (by omega)]
  exact checkedLiteR39N172L2

private theorem checkedLengthR39N174L1 : sharedBalancedRowBlock 39 174 1 = true := by
  rw [← kernelWindow_lengthBlock_eq 39 174 1 (by omega) (by omega)]
  exact checkedLiteR39N174L1

private theorem checkedRadius39 : sharedBalancedCheckBlock 39 1 = true := by
  apply sharedFiniteRadius_of_rows 39 (by omega)
  show sharedBalancedRowBlock 39 166 9 = true
  exact (sharedBalancedRowBlock_join 39 166 4 5 (by omega) (by omega)
    (sharedBalancedRowBlock_join 39 166 2 2 (by omega) (by omega)
    checkedLengthR39N166L2
    (show sharedBalancedRowBlock 39 (166 + 2) 2 = true from checkedLengthR39N168L2))
    (show sharedBalancedRowBlock 39 (166 + 4) 5 = true from (sharedBalancedRowBlock_join 39 170 2 3 (by omega) (by omega)
    checkedLengthR39N170L2
    (show sharedBalancedRowBlock 39 (170 + 2) 3 = true from (sharedBalancedRowBlock_join 39 172 2 1 (by omega) (by omega)
    checkedLengthR39N172L2
    (show sharedBalancedRowBlock 39 (172 + 2) 1 = true from checkedLengthR39N174L1))))))

private theorem checkedLengthR40N170L2 : sharedBalancedRowBlock 40 170 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 40 170 2 (by omega) (by omega)]
  exact checkedLiteR40N170L2

private theorem checkedLengthR40N172L2 : sharedBalancedRowBlock 40 172 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 40 172 2 (by omega) (by omega)]
  exact checkedLiteR40N172L2

private theorem checkedLengthR40N174L2 : sharedBalancedRowBlock 40 174 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 40 174 2 (by omega) (by omega)]
  exact checkedLiteR40N174L2

private theorem checkedLengthR40N176L2 : sharedBalancedRowBlock 40 176 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 40 176 2 (by omega) (by omega)]
  exact checkedLiteR40N176L2

private theorem checkedLengthR40N178L1 : sharedBalancedRowBlock 40 178 1 = true := by
  rw [← kernelWindow_lengthBlock_eq 40 178 1 (by omega) (by omega)]
  exact checkedLiteR40N178L1

private theorem checkedRadius40 : sharedBalancedCheckBlock 40 1 = true := by
  apply sharedFiniteRadius_of_rows 40 (by omega)
  show sharedBalancedRowBlock 40 170 9 = true
  exact (sharedBalancedRowBlock_join 40 170 4 5 (by omega) (by omega)
    (sharedBalancedRowBlock_join 40 170 2 2 (by omega) (by omega)
    checkedLengthR40N170L2
    (show sharedBalancedRowBlock 40 (170 + 2) 2 = true from checkedLengthR40N172L2))
    (show sharedBalancedRowBlock 40 (170 + 4) 5 = true from (sharedBalancedRowBlock_join 40 174 2 3 (by omega) (by omega)
    checkedLengthR40N174L2
    (show sharedBalancedRowBlock 40 (174 + 2) 3 = true from (sharedBalancedRowBlock_join 40 176 2 1 (by omega) (by omega)
    checkedLengthR40N176L2
    (show sharedBalancedRowBlock 40 (176 + 2) 1 = true from checkedLengthR40N178L1))))))

private theorem checkedLengthR41N174L2 : sharedBalancedRowBlock 41 174 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 41 174 2 (by omega) (by omega)]
  exact checkedLiteR41N174L2

private theorem checkedLengthR41N176L2 : sharedBalancedRowBlock 41 176 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 41 176 2 (by omega) (by omega)]
  exact checkedLiteR41N176L2

private theorem checkedLengthR41N178L2 : sharedBalancedRowBlock 41 178 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 41 178 2 (by omega) (by omega)]
  exact checkedLiteR41N178L2

private theorem checkedLengthR41N180L2 : sharedBalancedRowBlock 41 180 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 41 180 2 (by omega) (by omega)]
  exact checkedLiteR41N180L2

private theorem checkedLengthR41N182L2 : sharedBalancedRowBlock 41 182 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 41 182 2 (by omega) (by omega)]
  exact checkedLiteR41N182L2

private theorem checkedRadius41 : sharedBalancedCheckBlock 41 1 = true := by
  apply sharedFiniteRadius_of_rows 41 (by omega)
  show sharedBalancedRowBlock 41 174 10 = true
  exact (sharedBalancedRowBlock_join 41 174 4 6 (by omega) (by omega)
    (sharedBalancedRowBlock_join 41 174 2 2 (by omega) (by omega)
    checkedLengthR41N174L2
    (show sharedBalancedRowBlock 41 (174 + 2) 2 = true from checkedLengthR41N176L2))
    (show sharedBalancedRowBlock 41 (174 + 4) 6 = true from (sharedBalancedRowBlock_join 41 178 2 4 (by omega) (by omega)
    checkedLengthR41N178L2
    (show sharedBalancedRowBlock 41 (178 + 2) 4 = true from (sharedBalancedRowBlock_join 41 180 2 2 (by omega) (by omega)
    checkedLengthR41N180L2
    (show sharedBalancedRowBlock 41 (180 + 2) 2 = true from checkedLengthR41N182L2))))))

theorem sharedFinitePart34_8 : sharedBalancedCheckBlock 34 8 = true :=
  sharedBalancedCheckBlock_join 34 1 7 checkedRadius34
    (sharedBalancedCheckBlock_join 35 1 6 checkedRadius35
    (sharedBalancedCheckBlock_join 36 1 5 checkedRadius36
    (sharedBalancedCheckBlock_join 37 1 4 checkedRadius37
    (sharedBalancedCheckBlock_join 38 1 3 checkedRadius38
    (sharedBalancedCheckBlock_join 39 1 2 checkedRadius39
    (sharedBalancedCheckBlock_join 40 1 1 checkedRadius40
    (checkedRadius41)))))))

theorem exactFinitePart34_8 : finiteQutritCheckBlock 34 8 = true := by
  rw [← sharedBalancedCheckBlock_eq]
  exact sharedFinitePart34_8

#print axioms exactFinitePart34_8
