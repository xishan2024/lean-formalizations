module

import QuantumFormalizations.HammingBound.KernelLiteWindowEquivalence
import QuantumFormalizations.HammingBound.SharedFiniteCert220x3
import QuantumFormalizations.HammingBound.QutritLiteChunks.R223N945L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R223N947L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R223N949L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R223N951L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R223N953L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R223N955L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R223N957L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R223N959L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R223N961L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R223N963L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R223N965L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R223N967L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R223N969L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R223N971L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R223N973L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R223N975L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R223N977L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R223N979L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R223N981L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R223N983L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R223N985L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R223N987L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R223N989L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R223N991L1
import QuantumFormalizations.HammingBound.QutritLiteChunks.R224N949L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R224N951L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R224N953L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R224N955L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R224N957L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R224N959L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R224N961L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R224N963L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R224N965L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R224N967L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R224N969L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R224N971L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R224N973L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R224N975L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R224N977L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R224N979L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R224N981L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R224N983L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R224N985L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R224N987L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R224N989L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R224N991L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R224N993L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R224N995L1
public import QuantumFormalizations.HammingBound.KernelBatchSplit

@[expose] public section

open QuantumFormalizations.HammingBound

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private theorem checkedLengthR223N945L2 : sharedBalancedRowBlock 223 945 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 223 945 2 (by omega) (by omega)]
  exact checkedLiteR223N945L2

private theorem checkedLengthR223N947L2 : sharedBalancedRowBlock 223 947 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 223 947 2 (by omega) (by omega)]
  exact checkedLiteR223N947L2

private theorem checkedLengthR223N949L2 : sharedBalancedRowBlock 223 949 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 223 949 2 (by omega) (by omega)]
  exact checkedLiteR223N949L2

private theorem checkedLengthR223N951L2 : sharedBalancedRowBlock 223 951 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 223 951 2 (by omega) (by omega)]
  exact checkedLiteR223N951L2

private theorem checkedLengthR223N953L2 : sharedBalancedRowBlock 223 953 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 223 953 2 (by omega) (by omega)]
  exact checkedLiteR223N953L2

private theorem checkedLengthR223N955L2 : sharedBalancedRowBlock 223 955 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 223 955 2 (by omega) (by omega)]
  exact checkedLiteR223N955L2

private theorem checkedLengthR223N957L2 : sharedBalancedRowBlock 223 957 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 223 957 2 (by omega) (by omega)]
  exact checkedLiteR223N957L2

private theorem checkedLengthR223N959L2 : sharedBalancedRowBlock 223 959 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 223 959 2 (by omega) (by omega)]
  exact checkedLiteR223N959L2

private theorem checkedLengthR223N961L2 : sharedBalancedRowBlock 223 961 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 223 961 2 (by omega) (by omega)]
  exact checkedLiteR223N961L2

private theorem checkedLengthR223N963L2 : sharedBalancedRowBlock 223 963 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 223 963 2 (by omega) (by omega)]
  exact checkedLiteR223N963L2

private theorem checkedLengthR223N965L2 : sharedBalancedRowBlock 223 965 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 223 965 2 (by omega) (by omega)]
  exact checkedLiteR223N965L2

private theorem checkedLengthR223N967L2 : sharedBalancedRowBlock 223 967 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 223 967 2 (by omega) (by omega)]
  exact checkedLiteR223N967L2

private theorem checkedLengthR223N969L2 : sharedBalancedRowBlock 223 969 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 223 969 2 (by omega) (by omega)]
  exact checkedLiteR223N969L2

private theorem checkedLengthR223N971L2 : sharedBalancedRowBlock 223 971 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 223 971 2 (by omega) (by omega)]
  exact checkedLiteR223N971L2

private theorem checkedLengthR223N973L2 : sharedBalancedRowBlock 223 973 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 223 973 2 (by omega) (by omega)]
  exact checkedLiteR223N973L2

private theorem checkedLengthR223N975L2 : sharedBalancedRowBlock 223 975 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 223 975 2 (by omega) (by omega)]
  exact checkedLiteR223N975L2

private theorem checkedLengthR223N977L2 : sharedBalancedRowBlock 223 977 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 223 977 2 (by omega) (by omega)]
  exact checkedLiteR223N977L2

private theorem checkedLengthR223N979L2 : sharedBalancedRowBlock 223 979 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 223 979 2 (by omega) (by omega)]
  exact checkedLiteR223N979L2

private theorem checkedLengthR223N981L2 : sharedBalancedRowBlock 223 981 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 223 981 2 (by omega) (by omega)]
  exact checkedLiteR223N981L2

private theorem checkedLengthR223N983L2 : sharedBalancedRowBlock 223 983 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 223 983 2 (by omega) (by omega)]
  exact checkedLiteR223N983L2

private theorem checkedLengthR223N985L2 : sharedBalancedRowBlock 223 985 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 223 985 2 (by omega) (by omega)]
  exact checkedLiteR223N985L2

private theorem checkedLengthR223N987L2 : sharedBalancedRowBlock 223 987 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 223 987 2 (by omega) (by omega)]
  exact checkedLiteR223N987L2

private theorem checkedLengthR223N989L2 : sharedBalancedRowBlock 223 989 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 223 989 2 (by omega) (by omega)]
  exact checkedLiteR223N989L2

private theorem checkedLengthR223N991L1 : sharedBalancedRowBlock 223 991 1 = true := by
  rw [← kernelWindow_lengthBlock_eq 223 991 1 (by omega) (by omega)]
  exact checkedLiteR223N991L1

private theorem checkedRadius223 : sharedBalancedCheckBlock 223 1 = true := by
  apply sharedFiniteRadius_of_rows 223 (by omega)
  show sharedBalancedRowBlock 223 945 47 = true
  exact (sharedBalancedRowBlock_join 223 945 24 23 (by omega) (by omega)
    (sharedBalancedRowBlock_join 223 945 12 12 (by omega) (by omega)
    (sharedBalancedRowBlock_join 223 945 6 6 (by omega) (by omega)
    (sharedBalancedRowBlock_join 223 945 2 4 (by omega) (by omega)
    checkedLengthR223N945L2
    (show sharedBalancedRowBlock 223 (945 + 2) 4 = true from (sharedBalancedRowBlock_join 223 947 2 2 (by omega) (by omega)
    checkedLengthR223N947L2
    (show sharedBalancedRowBlock 223 (947 + 2) 2 = true from checkedLengthR223N949L2))))
    (show sharedBalancedRowBlock 223 (945 + 6) 6 = true from (sharedBalancedRowBlock_join 223 951 2 4 (by omega) (by omega)
    checkedLengthR223N951L2
    (show sharedBalancedRowBlock 223 (951 + 2) 4 = true from (sharedBalancedRowBlock_join 223 953 2 2 (by omega) (by omega)
    checkedLengthR223N953L2
    (show sharedBalancedRowBlock 223 (953 + 2) 2 = true from checkedLengthR223N955L2))))))
    (show sharedBalancedRowBlock 223 (945 + 12) 12 = true from (sharedBalancedRowBlock_join 223 957 6 6 (by omega) (by omega)
    (sharedBalancedRowBlock_join 223 957 2 4 (by omega) (by omega)
    checkedLengthR223N957L2
    (show sharedBalancedRowBlock 223 (957 + 2) 4 = true from (sharedBalancedRowBlock_join 223 959 2 2 (by omega) (by omega)
    checkedLengthR223N959L2
    (show sharedBalancedRowBlock 223 (959 + 2) 2 = true from checkedLengthR223N961L2))))
    (show sharedBalancedRowBlock 223 (957 + 6) 6 = true from (sharedBalancedRowBlock_join 223 963 2 4 (by omega) (by omega)
    checkedLengthR223N963L2
    (show sharedBalancedRowBlock 223 (963 + 2) 4 = true from (sharedBalancedRowBlock_join 223 965 2 2 (by omega) (by omega)
    checkedLengthR223N965L2
    (show sharedBalancedRowBlock 223 (965 + 2) 2 = true from checkedLengthR223N967L2))))))))
    (show sharedBalancedRowBlock 223 (945 + 24) 23 = true from (sharedBalancedRowBlock_join 223 969 12 11 (by omega) (by omega)
    (sharedBalancedRowBlock_join 223 969 6 6 (by omega) (by omega)
    (sharedBalancedRowBlock_join 223 969 2 4 (by omega) (by omega)
    checkedLengthR223N969L2
    (show sharedBalancedRowBlock 223 (969 + 2) 4 = true from (sharedBalancedRowBlock_join 223 971 2 2 (by omega) (by omega)
    checkedLengthR223N971L2
    (show sharedBalancedRowBlock 223 (971 + 2) 2 = true from checkedLengthR223N973L2))))
    (show sharedBalancedRowBlock 223 (969 + 6) 6 = true from (sharedBalancedRowBlock_join 223 975 2 4 (by omega) (by omega)
    checkedLengthR223N975L2
    (show sharedBalancedRowBlock 223 (975 + 2) 4 = true from (sharedBalancedRowBlock_join 223 977 2 2 (by omega) (by omega)
    checkedLengthR223N977L2
    (show sharedBalancedRowBlock 223 (977 + 2) 2 = true from checkedLengthR223N979L2))))))
    (show sharedBalancedRowBlock 223 (969 + 12) 11 = true from (sharedBalancedRowBlock_join 223 981 6 5 (by omega) (by omega)
    (sharedBalancedRowBlock_join 223 981 2 4 (by omega) (by omega)
    checkedLengthR223N981L2
    (show sharedBalancedRowBlock 223 (981 + 2) 4 = true from (sharedBalancedRowBlock_join 223 983 2 2 (by omega) (by omega)
    checkedLengthR223N983L2
    (show sharedBalancedRowBlock 223 (983 + 2) 2 = true from checkedLengthR223N985L2))))
    (show sharedBalancedRowBlock 223 (981 + 6) 5 = true from (sharedBalancedRowBlock_join 223 987 2 3 (by omega) (by omega)
    checkedLengthR223N987L2
    (show sharedBalancedRowBlock 223 (987 + 2) 3 = true from (sharedBalancedRowBlock_join 223 989 2 1 (by omega) (by omega)
    checkedLengthR223N989L2
    (show sharedBalancedRowBlock 223 (989 + 2) 1 = true from checkedLengthR223N991L1))))))))))

private theorem checkedLengthR224N949L2 : sharedBalancedRowBlock 224 949 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 224 949 2 (by omega) (by omega)]
  exact checkedLiteR224N949L2

private theorem checkedLengthR224N951L2 : sharedBalancedRowBlock 224 951 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 224 951 2 (by omega) (by omega)]
  exact checkedLiteR224N951L2

private theorem checkedLengthR224N953L2 : sharedBalancedRowBlock 224 953 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 224 953 2 (by omega) (by omega)]
  exact checkedLiteR224N953L2

private theorem checkedLengthR224N955L2 : sharedBalancedRowBlock 224 955 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 224 955 2 (by omega) (by omega)]
  exact checkedLiteR224N955L2

private theorem checkedLengthR224N957L2 : sharedBalancedRowBlock 224 957 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 224 957 2 (by omega) (by omega)]
  exact checkedLiteR224N957L2

private theorem checkedLengthR224N959L2 : sharedBalancedRowBlock 224 959 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 224 959 2 (by omega) (by omega)]
  exact checkedLiteR224N959L2

private theorem checkedLengthR224N961L2 : sharedBalancedRowBlock 224 961 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 224 961 2 (by omega) (by omega)]
  exact checkedLiteR224N961L2

private theorem checkedLengthR224N963L2 : sharedBalancedRowBlock 224 963 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 224 963 2 (by omega) (by omega)]
  exact checkedLiteR224N963L2

private theorem checkedLengthR224N965L2 : sharedBalancedRowBlock 224 965 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 224 965 2 (by omega) (by omega)]
  exact checkedLiteR224N965L2

private theorem checkedLengthR224N967L2 : sharedBalancedRowBlock 224 967 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 224 967 2 (by omega) (by omega)]
  exact checkedLiteR224N967L2

private theorem checkedLengthR224N969L2 : sharedBalancedRowBlock 224 969 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 224 969 2 (by omega) (by omega)]
  exact checkedLiteR224N969L2

private theorem checkedLengthR224N971L2 : sharedBalancedRowBlock 224 971 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 224 971 2 (by omega) (by omega)]
  exact checkedLiteR224N971L2

private theorem checkedLengthR224N973L2 : sharedBalancedRowBlock 224 973 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 224 973 2 (by omega) (by omega)]
  exact checkedLiteR224N973L2

private theorem checkedLengthR224N975L2 : sharedBalancedRowBlock 224 975 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 224 975 2 (by omega) (by omega)]
  exact checkedLiteR224N975L2

private theorem checkedLengthR224N977L2 : sharedBalancedRowBlock 224 977 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 224 977 2 (by omega) (by omega)]
  exact checkedLiteR224N977L2

private theorem checkedLengthR224N979L2 : sharedBalancedRowBlock 224 979 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 224 979 2 (by omega) (by omega)]
  exact checkedLiteR224N979L2

private theorem checkedLengthR224N981L2 : sharedBalancedRowBlock 224 981 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 224 981 2 (by omega) (by omega)]
  exact checkedLiteR224N981L2

private theorem checkedLengthR224N983L2 : sharedBalancedRowBlock 224 983 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 224 983 2 (by omega) (by omega)]
  exact checkedLiteR224N983L2

private theorem checkedLengthR224N985L2 : sharedBalancedRowBlock 224 985 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 224 985 2 (by omega) (by omega)]
  exact checkedLiteR224N985L2

private theorem checkedLengthR224N987L2 : sharedBalancedRowBlock 224 987 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 224 987 2 (by omega) (by omega)]
  exact checkedLiteR224N987L2

private theorem checkedLengthR224N989L2 : sharedBalancedRowBlock 224 989 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 224 989 2 (by omega) (by omega)]
  exact checkedLiteR224N989L2

private theorem checkedLengthR224N991L2 : sharedBalancedRowBlock 224 991 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 224 991 2 (by omega) (by omega)]
  exact checkedLiteR224N991L2

private theorem checkedLengthR224N993L2 : sharedBalancedRowBlock 224 993 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 224 993 2 (by omega) (by omega)]
  exact checkedLiteR224N993L2

private theorem checkedLengthR224N995L1 : sharedBalancedRowBlock 224 995 1 = true := by
  rw [← kernelWindow_lengthBlock_eq 224 995 1 (by omega) (by omega)]
  exact checkedLiteR224N995L1

private theorem checkedRadius224 : sharedBalancedCheckBlock 224 1 = true := by
  apply sharedFiniteRadius_of_rows 224 (by omega)
  show sharedBalancedRowBlock 224 949 47 = true
  exact (sharedBalancedRowBlock_join 224 949 24 23 (by omega) (by omega)
    (sharedBalancedRowBlock_join 224 949 12 12 (by omega) (by omega)
    (sharedBalancedRowBlock_join 224 949 6 6 (by omega) (by omega)
    (sharedBalancedRowBlock_join 224 949 2 4 (by omega) (by omega)
    checkedLengthR224N949L2
    (show sharedBalancedRowBlock 224 (949 + 2) 4 = true from (sharedBalancedRowBlock_join 224 951 2 2 (by omega) (by omega)
    checkedLengthR224N951L2
    (show sharedBalancedRowBlock 224 (951 + 2) 2 = true from checkedLengthR224N953L2))))
    (show sharedBalancedRowBlock 224 (949 + 6) 6 = true from (sharedBalancedRowBlock_join 224 955 2 4 (by omega) (by omega)
    checkedLengthR224N955L2
    (show sharedBalancedRowBlock 224 (955 + 2) 4 = true from (sharedBalancedRowBlock_join 224 957 2 2 (by omega) (by omega)
    checkedLengthR224N957L2
    (show sharedBalancedRowBlock 224 (957 + 2) 2 = true from checkedLengthR224N959L2))))))
    (show sharedBalancedRowBlock 224 (949 + 12) 12 = true from (sharedBalancedRowBlock_join 224 961 6 6 (by omega) (by omega)
    (sharedBalancedRowBlock_join 224 961 2 4 (by omega) (by omega)
    checkedLengthR224N961L2
    (show sharedBalancedRowBlock 224 (961 + 2) 4 = true from (sharedBalancedRowBlock_join 224 963 2 2 (by omega) (by omega)
    checkedLengthR224N963L2
    (show sharedBalancedRowBlock 224 (963 + 2) 2 = true from checkedLengthR224N965L2))))
    (show sharedBalancedRowBlock 224 (961 + 6) 6 = true from (sharedBalancedRowBlock_join 224 967 2 4 (by omega) (by omega)
    checkedLengthR224N967L2
    (show sharedBalancedRowBlock 224 (967 + 2) 4 = true from (sharedBalancedRowBlock_join 224 969 2 2 (by omega) (by omega)
    checkedLengthR224N969L2
    (show sharedBalancedRowBlock 224 (969 + 2) 2 = true from checkedLengthR224N971L2))))))))
    (show sharedBalancedRowBlock 224 (949 + 24) 23 = true from (sharedBalancedRowBlock_join 224 973 12 11 (by omega) (by omega)
    (sharedBalancedRowBlock_join 224 973 6 6 (by omega) (by omega)
    (sharedBalancedRowBlock_join 224 973 2 4 (by omega) (by omega)
    checkedLengthR224N973L2
    (show sharedBalancedRowBlock 224 (973 + 2) 4 = true from (sharedBalancedRowBlock_join 224 975 2 2 (by omega) (by omega)
    checkedLengthR224N975L2
    (show sharedBalancedRowBlock 224 (975 + 2) 2 = true from checkedLengthR224N977L2))))
    (show sharedBalancedRowBlock 224 (973 + 6) 6 = true from (sharedBalancedRowBlock_join 224 979 2 4 (by omega) (by omega)
    checkedLengthR224N979L2
    (show sharedBalancedRowBlock 224 (979 + 2) 4 = true from (sharedBalancedRowBlock_join 224 981 2 2 (by omega) (by omega)
    checkedLengthR224N981L2
    (show sharedBalancedRowBlock 224 (981 + 2) 2 = true from checkedLengthR224N983L2))))))
    (show sharedBalancedRowBlock 224 (973 + 12) 11 = true from (sharedBalancedRowBlock_join 224 985 6 5 (by omega) (by omega)
    (sharedBalancedRowBlock_join 224 985 2 4 (by omega) (by omega)
    checkedLengthR224N985L2
    (show sharedBalancedRowBlock 224 (985 + 2) 4 = true from (sharedBalancedRowBlock_join 224 987 2 2 (by omega) (by omega)
    checkedLengthR224N987L2
    (show sharedBalancedRowBlock 224 (987 + 2) 2 = true from checkedLengthR224N989L2))))
    (show sharedBalancedRowBlock 224 (985 + 6) 5 = true from (sharedBalancedRowBlock_join 224 991 2 3 (by omega) (by omega)
    checkedLengthR224N991L2
    (show sharedBalancedRowBlock 224 (991 + 2) 3 = true from (sharedBalancedRowBlock_join 224 993 2 1 (by omega) (by omega)
    checkedLengthR224N993L2
    (show sharedBalancedRowBlock 224 (993 + 2) 1 = true from checkedLengthR224N995L1))))))))))

theorem sharedFinitePart223_2 : sharedBalancedCheckBlock 223 2 = true :=
  sharedBalancedCheckBlock_join 223 1 1 checkedRadius223
    (checkedRadius224)

theorem exactFinitePart223_2 : finiteQutritCheckBlock 223 2 = true := by
  rw [← sharedBalancedCheckBlock_eq]
  exact sharedFinitePart223_2

#print axioms exactFinitePart223_2
