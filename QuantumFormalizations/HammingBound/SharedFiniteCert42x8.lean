module

import QuantumFormalizations.HammingBound.KernelLiteWindowEquivalence
import QuantumFormalizations.HammingBound.SharedFiniteCert34x8
import QuantumFormalizations.HammingBound.QutritLiteChunks.R42N178L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R42N180L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R42N182L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R42N184L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R42N186L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R43N183L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R43N185L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R43N187L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R43N189L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R43N191L1
import QuantumFormalizations.HammingBound.QutritLiteChunks.R44N187L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R44N189L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R44N191L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R44N193L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R44N195L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R45N191L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R45N193L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R45N195L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R45N197L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R45N199L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R46N195L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R46N197L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R46N199L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R46N201L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R46N203L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R46N205L1
import QuantumFormalizations.HammingBound.QutritLiteChunks.R47N200L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R47N202L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R47N204L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R47N206L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R47N208L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R48N204L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R48N206L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R48N208L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R48N210L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R48N212L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R48N214L1
import QuantumFormalizations.HammingBound.QutritLiteChunks.R49N208L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R49N210L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R49N212L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R49N214L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R49N216L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R49N218L1
public import QuantumFormalizations.HammingBound.KernelBatchSplit

@[expose] public section

open QuantumFormalizations.HammingBound

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private theorem checkedLengthR42N178L2 : sharedBalancedRowBlock 42 178 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 42 178 2 (by omega) (by omega)]
  exact checkedLiteR42N178L2

private theorem checkedLengthR42N180L2 : sharedBalancedRowBlock 42 180 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 42 180 2 (by omega) (by omega)]
  exact checkedLiteR42N180L2

private theorem checkedLengthR42N182L2 : sharedBalancedRowBlock 42 182 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 42 182 2 (by omega) (by omega)]
  exact checkedLiteR42N182L2

private theorem checkedLengthR42N184L2 : sharedBalancedRowBlock 42 184 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 42 184 2 (by omega) (by omega)]
  exact checkedLiteR42N184L2

private theorem checkedLengthR42N186L2 : sharedBalancedRowBlock 42 186 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 42 186 2 (by omega) (by omega)]
  exact checkedLiteR42N186L2

private theorem checkedRadius42 : sharedBalancedCheckBlock 42 1 = true := by
  apply sharedFiniteRadius_of_rows 42 (by omega)
  show sharedBalancedRowBlock 42 178 10 = true
  exact (sharedBalancedRowBlock_join 42 178 4 6 (by omega) (by omega)
    (sharedBalancedRowBlock_join 42 178 2 2 (by omega) (by omega)
    checkedLengthR42N178L2
    (show sharedBalancedRowBlock 42 (178 + 2) 2 = true from checkedLengthR42N180L2))
    (show sharedBalancedRowBlock 42 (178 + 4) 6 = true from (sharedBalancedRowBlock_join 42 182 2 4 (by omega) (by omega)
    checkedLengthR42N182L2
    (show sharedBalancedRowBlock 42 (182 + 2) 4 = true from (sharedBalancedRowBlock_join 42 184 2 2 (by omega) (by omega)
    checkedLengthR42N184L2
    (show sharedBalancedRowBlock 42 (184 + 2) 2 = true from checkedLengthR42N186L2))))))

private theorem checkedLengthR43N183L2 : sharedBalancedRowBlock 43 183 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 43 183 2 (by omega) (by omega)]
  exact checkedLiteR43N183L2

private theorem checkedLengthR43N185L2 : sharedBalancedRowBlock 43 185 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 43 185 2 (by omega) (by omega)]
  exact checkedLiteR43N185L2

private theorem checkedLengthR43N187L2 : sharedBalancedRowBlock 43 187 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 43 187 2 (by omega) (by omega)]
  exact checkedLiteR43N187L2

private theorem checkedLengthR43N189L2 : sharedBalancedRowBlock 43 189 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 43 189 2 (by omega) (by omega)]
  exact checkedLiteR43N189L2

private theorem checkedLengthR43N191L1 : sharedBalancedRowBlock 43 191 1 = true := by
  rw [← kernelWindow_lengthBlock_eq 43 191 1 (by omega) (by omega)]
  exact checkedLiteR43N191L1

private theorem checkedRadius43 : sharedBalancedCheckBlock 43 1 = true := by
  apply sharedFiniteRadius_of_rows 43 (by omega)
  show sharedBalancedRowBlock 43 183 9 = true
  exact (sharedBalancedRowBlock_join 43 183 4 5 (by omega) (by omega)
    (sharedBalancedRowBlock_join 43 183 2 2 (by omega) (by omega)
    checkedLengthR43N183L2
    (show sharedBalancedRowBlock 43 (183 + 2) 2 = true from checkedLengthR43N185L2))
    (show sharedBalancedRowBlock 43 (183 + 4) 5 = true from (sharedBalancedRowBlock_join 43 187 2 3 (by omega) (by omega)
    checkedLengthR43N187L2
    (show sharedBalancedRowBlock 43 (187 + 2) 3 = true from (sharedBalancedRowBlock_join 43 189 2 1 (by omega) (by omega)
    checkedLengthR43N189L2
    (show sharedBalancedRowBlock 43 (189 + 2) 1 = true from checkedLengthR43N191L1))))))

private theorem checkedLengthR44N187L2 : sharedBalancedRowBlock 44 187 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 44 187 2 (by omega) (by omega)]
  exact checkedLiteR44N187L2

private theorem checkedLengthR44N189L2 : sharedBalancedRowBlock 44 189 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 44 189 2 (by omega) (by omega)]
  exact checkedLiteR44N189L2

private theorem checkedLengthR44N191L2 : sharedBalancedRowBlock 44 191 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 44 191 2 (by omega) (by omega)]
  exact checkedLiteR44N191L2

private theorem checkedLengthR44N193L2 : sharedBalancedRowBlock 44 193 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 44 193 2 (by omega) (by omega)]
  exact checkedLiteR44N193L2

private theorem checkedLengthR44N195L2 : sharedBalancedRowBlock 44 195 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 44 195 2 (by omega) (by omega)]
  exact checkedLiteR44N195L2

private theorem checkedRadius44 : sharedBalancedCheckBlock 44 1 = true := by
  apply sharedFiniteRadius_of_rows 44 (by omega)
  show sharedBalancedRowBlock 44 187 10 = true
  exact (sharedBalancedRowBlock_join 44 187 4 6 (by omega) (by omega)
    (sharedBalancedRowBlock_join 44 187 2 2 (by omega) (by omega)
    checkedLengthR44N187L2
    (show sharedBalancedRowBlock 44 (187 + 2) 2 = true from checkedLengthR44N189L2))
    (show sharedBalancedRowBlock 44 (187 + 4) 6 = true from (sharedBalancedRowBlock_join 44 191 2 4 (by omega) (by omega)
    checkedLengthR44N191L2
    (show sharedBalancedRowBlock 44 (191 + 2) 4 = true from (sharedBalancedRowBlock_join 44 193 2 2 (by omega) (by omega)
    checkedLengthR44N193L2
    (show sharedBalancedRowBlock 44 (193 + 2) 2 = true from checkedLengthR44N195L2))))))

private theorem checkedLengthR45N191L2 : sharedBalancedRowBlock 45 191 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 45 191 2 (by omega) (by omega)]
  exact checkedLiteR45N191L2

private theorem checkedLengthR45N193L2 : sharedBalancedRowBlock 45 193 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 45 193 2 (by omega) (by omega)]
  exact checkedLiteR45N193L2

private theorem checkedLengthR45N195L2 : sharedBalancedRowBlock 45 195 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 45 195 2 (by omega) (by omega)]
  exact checkedLiteR45N195L2

private theorem checkedLengthR45N197L2 : sharedBalancedRowBlock 45 197 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 45 197 2 (by omega) (by omega)]
  exact checkedLiteR45N197L2

private theorem checkedLengthR45N199L2 : sharedBalancedRowBlock 45 199 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 45 199 2 (by omega) (by omega)]
  exact checkedLiteR45N199L2

private theorem checkedRadius45 : sharedBalancedCheckBlock 45 1 = true := by
  apply sharedFiniteRadius_of_rows 45 (by omega)
  show sharedBalancedRowBlock 45 191 10 = true
  exact (sharedBalancedRowBlock_join 45 191 4 6 (by omega) (by omega)
    (sharedBalancedRowBlock_join 45 191 2 2 (by omega) (by omega)
    checkedLengthR45N191L2
    (show sharedBalancedRowBlock 45 (191 + 2) 2 = true from checkedLengthR45N193L2))
    (show sharedBalancedRowBlock 45 (191 + 4) 6 = true from (sharedBalancedRowBlock_join 45 195 2 4 (by omega) (by omega)
    checkedLengthR45N195L2
    (show sharedBalancedRowBlock 45 (195 + 2) 4 = true from (sharedBalancedRowBlock_join 45 197 2 2 (by omega) (by omega)
    checkedLengthR45N197L2
    (show sharedBalancedRowBlock 45 (197 + 2) 2 = true from checkedLengthR45N199L2))))))

private theorem checkedLengthR46N195L2 : sharedBalancedRowBlock 46 195 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 46 195 2 (by omega) (by omega)]
  exact checkedLiteR46N195L2

private theorem checkedLengthR46N197L2 : sharedBalancedRowBlock 46 197 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 46 197 2 (by omega) (by omega)]
  exact checkedLiteR46N197L2

private theorem checkedLengthR46N199L2 : sharedBalancedRowBlock 46 199 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 46 199 2 (by omega) (by omega)]
  exact checkedLiteR46N199L2

private theorem checkedLengthR46N201L2 : sharedBalancedRowBlock 46 201 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 46 201 2 (by omega) (by omega)]
  exact checkedLiteR46N201L2

private theorem checkedLengthR46N203L2 : sharedBalancedRowBlock 46 203 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 46 203 2 (by omega) (by omega)]
  exact checkedLiteR46N203L2

private theorem checkedLengthR46N205L1 : sharedBalancedRowBlock 46 205 1 = true := by
  rw [← kernelWindow_lengthBlock_eq 46 205 1 (by omega) (by omega)]
  exact checkedLiteR46N205L1

private theorem checkedRadius46 : sharedBalancedCheckBlock 46 1 = true := by
  apply sharedFiniteRadius_of_rows 46 (by omega)
  show sharedBalancedRowBlock 46 195 11 = true
  exact (sharedBalancedRowBlock_join 46 195 6 5 (by omega) (by omega)
    (sharedBalancedRowBlock_join 46 195 2 4 (by omega) (by omega)
    checkedLengthR46N195L2
    (show sharedBalancedRowBlock 46 (195 + 2) 4 = true from (sharedBalancedRowBlock_join 46 197 2 2 (by omega) (by omega)
    checkedLengthR46N197L2
    (show sharedBalancedRowBlock 46 (197 + 2) 2 = true from checkedLengthR46N199L2))))
    (show sharedBalancedRowBlock 46 (195 + 6) 5 = true from (sharedBalancedRowBlock_join 46 201 2 3 (by omega) (by omega)
    checkedLengthR46N201L2
    (show sharedBalancedRowBlock 46 (201 + 2) 3 = true from (sharedBalancedRowBlock_join 46 203 2 1 (by omega) (by omega)
    checkedLengthR46N203L2
    (show sharedBalancedRowBlock 46 (203 + 2) 1 = true from checkedLengthR46N205L1))))))

private theorem checkedLengthR47N200L2 : sharedBalancedRowBlock 47 200 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 47 200 2 (by omega) (by omega)]
  exact checkedLiteR47N200L2

private theorem checkedLengthR47N202L2 : sharedBalancedRowBlock 47 202 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 47 202 2 (by omega) (by omega)]
  exact checkedLiteR47N202L2

private theorem checkedLengthR47N204L2 : sharedBalancedRowBlock 47 204 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 47 204 2 (by omega) (by omega)]
  exact checkedLiteR47N204L2

private theorem checkedLengthR47N206L2 : sharedBalancedRowBlock 47 206 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 47 206 2 (by omega) (by omega)]
  exact checkedLiteR47N206L2

private theorem checkedLengthR47N208L2 : sharedBalancedRowBlock 47 208 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 47 208 2 (by omega) (by omega)]
  exact checkedLiteR47N208L2

private theorem checkedRadius47 : sharedBalancedCheckBlock 47 1 = true := by
  apply sharedFiniteRadius_of_rows 47 (by omega)
  show sharedBalancedRowBlock 47 200 10 = true
  exact (sharedBalancedRowBlock_join 47 200 4 6 (by omega) (by omega)
    (sharedBalancedRowBlock_join 47 200 2 2 (by omega) (by omega)
    checkedLengthR47N200L2
    (show sharedBalancedRowBlock 47 (200 + 2) 2 = true from checkedLengthR47N202L2))
    (show sharedBalancedRowBlock 47 (200 + 4) 6 = true from (sharedBalancedRowBlock_join 47 204 2 4 (by omega) (by omega)
    checkedLengthR47N204L2
    (show sharedBalancedRowBlock 47 (204 + 2) 4 = true from (sharedBalancedRowBlock_join 47 206 2 2 (by omega) (by omega)
    checkedLengthR47N206L2
    (show sharedBalancedRowBlock 47 (206 + 2) 2 = true from checkedLengthR47N208L2))))))

private theorem checkedLengthR48N204L2 : sharedBalancedRowBlock 48 204 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 48 204 2 (by omega) (by omega)]
  exact checkedLiteR48N204L2

private theorem checkedLengthR48N206L2 : sharedBalancedRowBlock 48 206 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 48 206 2 (by omega) (by omega)]
  exact checkedLiteR48N206L2

private theorem checkedLengthR48N208L2 : sharedBalancedRowBlock 48 208 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 48 208 2 (by omega) (by omega)]
  exact checkedLiteR48N208L2

private theorem checkedLengthR48N210L2 : sharedBalancedRowBlock 48 210 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 48 210 2 (by omega) (by omega)]
  exact checkedLiteR48N210L2

private theorem checkedLengthR48N212L2 : sharedBalancedRowBlock 48 212 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 48 212 2 (by omega) (by omega)]
  exact checkedLiteR48N212L2

private theorem checkedLengthR48N214L1 : sharedBalancedRowBlock 48 214 1 = true := by
  rw [← kernelWindow_lengthBlock_eq 48 214 1 (by omega) (by omega)]
  exact checkedLiteR48N214L1

private theorem checkedRadius48 : sharedBalancedCheckBlock 48 1 = true := by
  apply sharedFiniteRadius_of_rows 48 (by omega)
  show sharedBalancedRowBlock 48 204 11 = true
  exact (sharedBalancedRowBlock_join 48 204 6 5 (by omega) (by omega)
    (sharedBalancedRowBlock_join 48 204 2 4 (by omega) (by omega)
    checkedLengthR48N204L2
    (show sharedBalancedRowBlock 48 (204 + 2) 4 = true from (sharedBalancedRowBlock_join 48 206 2 2 (by omega) (by omega)
    checkedLengthR48N206L2
    (show sharedBalancedRowBlock 48 (206 + 2) 2 = true from checkedLengthR48N208L2))))
    (show sharedBalancedRowBlock 48 (204 + 6) 5 = true from (sharedBalancedRowBlock_join 48 210 2 3 (by omega) (by omega)
    checkedLengthR48N210L2
    (show sharedBalancedRowBlock 48 (210 + 2) 3 = true from (sharedBalancedRowBlock_join 48 212 2 1 (by omega) (by omega)
    checkedLengthR48N212L2
    (show sharedBalancedRowBlock 48 (212 + 2) 1 = true from checkedLengthR48N214L1))))))

private theorem checkedLengthR49N208L2 : sharedBalancedRowBlock 49 208 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 49 208 2 (by omega) (by omega)]
  exact checkedLiteR49N208L2

private theorem checkedLengthR49N210L2 : sharedBalancedRowBlock 49 210 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 49 210 2 (by omega) (by omega)]
  exact checkedLiteR49N210L2

private theorem checkedLengthR49N212L2 : sharedBalancedRowBlock 49 212 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 49 212 2 (by omega) (by omega)]
  exact checkedLiteR49N212L2

private theorem checkedLengthR49N214L2 : sharedBalancedRowBlock 49 214 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 49 214 2 (by omega) (by omega)]
  exact checkedLiteR49N214L2

private theorem checkedLengthR49N216L2 : sharedBalancedRowBlock 49 216 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 49 216 2 (by omega) (by omega)]
  exact checkedLiteR49N216L2

private theorem checkedLengthR49N218L1 : sharedBalancedRowBlock 49 218 1 = true := by
  rw [← kernelWindow_lengthBlock_eq 49 218 1 (by omega) (by omega)]
  exact checkedLiteR49N218L1

private theorem checkedRadius49 : sharedBalancedCheckBlock 49 1 = true := by
  apply sharedFiniteRadius_of_rows 49 (by omega)
  show sharedBalancedRowBlock 49 208 11 = true
  exact (sharedBalancedRowBlock_join 49 208 6 5 (by omega) (by omega)
    (sharedBalancedRowBlock_join 49 208 2 4 (by omega) (by omega)
    checkedLengthR49N208L2
    (show sharedBalancedRowBlock 49 (208 + 2) 4 = true from (sharedBalancedRowBlock_join 49 210 2 2 (by omega) (by omega)
    checkedLengthR49N210L2
    (show sharedBalancedRowBlock 49 (210 + 2) 2 = true from checkedLengthR49N212L2))))
    (show sharedBalancedRowBlock 49 (208 + 6) 5 = true from (sharedBalancedRowBlock_join 49 214 2 3 (by omega) (by omega)
    checkedLengthR49N214L2
    (show sharedBalancedRowBlock 49 (214 + 2) 3 = true from (sharedBalancedRowBlock_join 49 216 2 1 (by omega) (by omega)
    checkedLengthR49N216L2
    (show sharedBalancedRowBlock 49 (216 + 2) 1 = true from checkedLengthR49N218L1))))))

theorem sharedFinitePart42_8 : sharedBalancedCheckBlock 42 8 = true :=
  sharedBalancedCheckBlock_join 42 1 7 checkedRadius42
    (sharedBalancedCheckBlock_join 43 1 6 checkedRadius43
    (sharedBalancedCheckBlock_join 44 1 5 checkedRadius44
    (sharedBalancedCheckBlock_join 45 1 4 checkedRadius45
    (sharedBalancedCheckBlock_join 46 1 3 checkedRadius46
    (sharedBalancedCheckBlock_join 47 1 2 checkedRadius47
    (sharedBalancedCheckBlock_join 48 1 1 checkedRadius48
    (checkedRadius49)))))))

theorem exactFinitePart42_8 : finiteQutritCheckBlock 42 8 = true := by
  rw [← sharedBalancedCheckBlock_eq]
  exact sharedFinitePart42_8

#print axioms exactFinitePart42_8
