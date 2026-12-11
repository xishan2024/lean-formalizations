module

import QuantumFormalizations.HammingBound.KernelLiteWindowEquivalence
import QuantumFormalizations.HammingBound.SharedFiniteCert58
import QuantumFormalizations.HammingBound.QutritLiteChunks.R60N255L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R60N257L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R60N259L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R60N261L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R60N263L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R60N265L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R60N267L1
import QuantumFormalizations.HammingBound.QutritLiteChunks.R61N259L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R61N261L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R61N263L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R61N265L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R61N267L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R61N269L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R61N271L1
import QuantumFormalizations.HammingBound.QutritLiteChunks.R62N263L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R62N265L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R62N267L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R62N269L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R62N271L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R62N273L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R62N275L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R63N267L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R63N269L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R63N271L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R63N273L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R63N275L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R63N277L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R63N279L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R64N272L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R64N274L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R64N276L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R64N278L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R64N280L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R64N282L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R64N284L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R65N276L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R65N278L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R65N280L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R65N282L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R65N284L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R65N286L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R65N288L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R66N280L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R66N282L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R66N284L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R66N286L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R66N288L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R66N290L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R66N292L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R66N294L1
import QuantumFormalizations.HammingBound.QutritLiteChunks.R67N284L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R67N286L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R67N288L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R67N290L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R67N292L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R67N294L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R67N296L2
import QuantumFormalizations.HammingBound.QutritLiteChunks.R67N298L1
public import QuantumFormalizations.HammingBound.KernelBatchSplit

@[expose] public section

open QuantumFormalizations.HammingBound

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private theorem checkedLengthR60N255L2 : sharedBalancedRowBlock 60 255 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 60 255 2 (by omega) (by omega)]
  exact checkedLiteR60N255L2

private theorem checkedLengthR60N257L2 : sharedBalancedRowBlock 60 257 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 60 257 2 (by omega) (by omega)]
  exact checkedLiteR60N257L2

private theorem checkedLengthR60N259L2 : sharedBalancedRowBlock 60 259 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 60 259 2 (by omega) (by omega)]
  exact checkedLiteR60N259L2

private theorem checkedLengthR60N261L2 : sharedBalancedRowBlock 60 261 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 60 261 2 (by omega) (by omega)]
  exact checkedLiteR60N261L2

private theorem checkedLengthR60N263L2 : sharedBalancedRowBlock 60 263 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 60 263 2 (by omega) (by omega)]
  exact checkedLiteR60N263L2

private theorem checkedLengthR60N265L2 : sharedBalancedRowBlock 60 265 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 60 265 2 (by omega) (by omega)]
  exact checkedLiteR60N265L2

private theorem checkedLengthR60N267L1 : sharedBalancedRowBlock 60 267 1 = true := by
  rw [← kernelWindow_lengthBlock_eq 60 267 1 (by omega) (by omega)]
  exact checkedLiteR60N267L1

private theorem checkedRadius60 : sharedBalancedCheckBlock 60 1 = true := by
  apply sharedFiniteRadius_of_rows 60 (by omega)
  show sharedBalancedRowBlock 60 255 13 = true
  exact (sharedBalancedRowBlock_join 60 255 6 7 (by omega) (by omega)
    (sharedBalancedRowBlock_join 60 255 2 4 (by omega) (by omega)
    checkedLengthR60N255L2
    (show sharedBalancedRowBlock 60 (255 + 2) 4 = true from (sharedBalancedRowBlock_join 60 257 2 2 (by omega) (by omega)
    checkedLengthR60N257L2
    (show sharedBalancedRowBlock 60 (257 + 2) 2 = true from checkedLengthR60N259L2))))
    (show sharedBalancedRowBlock 60 (255 + 6) 7 = true from (sharedBalancedRowBlock_join 60 261 4 3 (by omega) (by omega)
    (sharedBalancedRowBlock_join 60 261 2 2 (by omega) (by omega)
    checkedLengthR60N261L2
    (show sharedBalancedRowBlock 60 (261 + 2) 2 = true from checkedLengthR60N263L2))
    (show sharedBalancedRowBlock 60 (261 + 4) 3 = true from (sharedBalancedRowBlock_join 60 265 2 1 (by omega) (by omega)
    checkedLengthR60N265L2
    (show sharedBalancedRowBlock 60 (265 + 2) 1 = true from checkedLengthR60N267L1))))))

private theorem checkedLengthR61N259L2 : sharedBalancedRowBlock 61 259 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 61 259 2 (by omega) (by omega)]
  exact checkedLiteR61N259L2

private theorem checkedLengthR61N261L2 : sharedBalancedRowBlock 61 261 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 61 261 2 (by omega) (by omega)]
  exact checkedLiteR61N261L2

private theorem checkedLengthR61N263L2 : sharedBalancedRowBlock 61 263 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 61 263 2 (by omega) (by omega)]
  exact checkedLiteR61N263L2

private theorem checkedLengthR61N265L2 : sharedBalancedRowBlock 61 265 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 61 265 2 (by omega) (by omega)]
  exact checkedLiteR61N265L2

private theorem checkedLengthR61N267L2 : sharedBalancedRowBlock 61 267 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 61 267 2 (by omega) (by omega)]
  exact checkedLiteR61N267L2

private theorem checkedLengthR61N269L2 : sharedBalancedRowBlock 61 269 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 61 269 2 (by omega) (by omega)]
  exact checkedLiteR61N269L2

private theorem checkedLengthR61N271L1 : sharedBalancedRowBlock 61 271 1 = true := by
  rw [← kernelWindow_lengthBlock_eq 61 271 1 (by omega) (by omega)]
  exact checkedLiteR61N271L1

private theorem checkedRadius61 : sharedBalancedCheckBlock 61 1 = true := by
  apply sharedFiniteRadius_of_rows 61 (by omega)
  show sharedBalancedRowBlock 61 259 13 = true
  exact (sharedBalancedRowBlock_join 61 259 6 7 (by omega) (by omega)
    (sharedBalancedRowBlock_join 61 259 2 4 (by omega) (by omega)
    checkedLengthR61N259L2
    (show sharedBalancedRowBlock 61 (259 + 2) 4 = true from (sharedBalancedRowBlock_join 61 261 2 2 (by omega) (by omega)
    checkedLengthR61N261L2
    (show sharedBalancedRowBlock 61 (261 + 2) 2 = true from checkedLengthR61N263L2))))
    (show sharedBalancedRowBlock 61 (259 + 6) 7 = true from (sharedBalancedRowBlock_join 61 265 4 3 (by omega) (by omega)
    (sharedBalancedRowBlock_join 61 265 2 2 (by omega) (by omega)
    checkedLengthR61N265L2
    (show sharedBalancedRowBlock 61 (265 + 2) 2 = true from checkedLengthR61N267L2))
    (show sharedBalancedRowBlock 61 (265 + 4) 3 = true from (sharedBalancedRowBlock_join 61 269 2 1 (by omega) (by omega)
    checkedLengthR61N269L2
    (show sharedBalancedRowBlock 61 (269 + 2) 1 = true from checkedLengthR61N271L1))))))

private theorem checkedLengthR62N263L2 : sharedBalancedRowBlock 62 263 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 62 263 2 (by omega) (by omega)]
  exact checkedLiteR62N263L2

private theorem checkedLengthR62N265L2 : sharedBalancedRowBlock 62 265 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 62 265 2 (by omega) (by omega)]
  exact checkedLiteR62N265L2

private theorem checkedLengthR62N267L2 : sharedBalancedRowBlock 62 267 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 62 267 2 (by omega) (by omega)]
  exact checkedLiteR62N267L2

private theorem checkedLengthR62N269L2 : sharedBalancedRowBlock 62 269 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 62 269 2 (by omega) (by omega)]
  exact checkedLiteR62N269L2

private theorem checkedLengthR62N271L2 : sharedBalancedRowBlock 62 271 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 62 271 2 (by omega) (by omega)]
  exact checkedLiteR62N271L2

private theorem checkedLengthR62N273L2 : sharedBalancedRowBlock 62 273 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 62 273 2 (by omega) (by omega)]
  exact checkedLiteR62N273L2

private theorem checkedLengthR62N275L2 : sharedBalancedRowBlock 62 275 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 62 275 2 (by omega) (by omega)]
  exact checkedLiteR62N275L2

private theorem checkedRadius62 : sharedBalancedCheckBlock 62 1 = true := by
  apply sharedFiniteRadius_of_rows 62 (by omega)
  show sharedBalancedRowBlock 62 263 14 = true
  exact (sharedBalancedRowBlock_join 62 263 6 8 (by omega) (by omega)
    (sharedBalancedRowBlock_join 62 263 2 4 (by omega) (by omega)
    checkedLengthR62N263L2
    (show sharedBalancedRowBlock 62 (263 + 2) 4 = true from (sharedBalancedRowBlock_join 62 265 2 2 (by omega) (by omega)
    checkedLengthR62N265L2
    (show sharedBalancedRowBlock 62 (265 + 2) 2 = true from checkedLengthR62N267L2))))
    (show sharedBalancedRowBlock 62 (263 + 6) 8 = true from (sharedBalancedRowBlock_join 62 269 4 4 (by omega) (by omega)
    (sharedBalancedRowBlock_join 62 269 2 2 (by omega) (by omega)
    checkedLengthR62N269L2
    (show sharedBalancedRowBlock 62 (269 + 2) 2 = true from checkedLengthR62N271L2))
    (show sharedBalancedRowBlock 62 (269 + 4) 4 = true from (sharedBalancedRowBlock_join 62 273 2 2 (by omega) (by omega)
    checkedLengthR62N273L2
    (show sharedBalancedRowBlock 62 (273 + 2) 2 = true from checkedLengthR62N275L2))))))

private theorem checkedLengthR63N267L2 : sharedBalancedRowBlock 63 267 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 63 267 2 (by omega) (by omega)]
  exact checkedLiteR63N267L2

private theorem checkedLengthR63N269L2 : sharedBalancedRowBlock 63 269 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 63 269 2 (by omega) (by omega)]
  exact checkedLiteR63N269L2

private theorem checkedLengthR63N271L2 : sharedBalancedRowBlock 63 271 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 63 271 2 (by omega) (by omega)]
  exact checkedLiteR63N271L2

private theorem checkedLengthR63N273L2 : sharedBalancedRowBlock 63 273 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 63 273 2 (by omega) (by omega)]
  exact checkedLiteR63N273L2

private theorem checkedLengthR63N275L2 : sharedBalancedRowBlock 63 275 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 63 275 2 (by omega) (by omega)]
  exact checkedLiteR63N275L2

private theorem checkedLengthR63N277L2 : sharedBalancedRowBlock 63 277 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 63 277 2 (by omega) (by omega)]
  exact checkedLiteR63N277L2

private theorem checkedLengthR63N279L2 : sharedBalancedRowBlock 63 279 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 63 279 2 (by omega) (by omega)]
  exact checkedLiteR63N279L2

private theorem checkedRadius63 : sharedBalancedCheckBlock 63 1 = true := by
  apply sharedFiniteRadius_of_rows 63 (by omega)
  show sharedBalancedRowBlock 63 267 14 = true
  exact (sharedBalancedRowBlock_join 63 267 6 8 (by omega) (by omega)
    (sharedBalancedRowBlock_join 63 267 2 4 (by omega) (by omega)
    checkedLengthR63N267L2
    (show sharedBalancedRowBlock 63 (267 + 2) 4 = true from (sharedBalancedRowBlock_join 63 269 2 2 (by omega) (by omega)
    checkedLengthR63N269L2
    (show sharedBalancedRowBlock 63 (269 + 2) 2 = true from checkedLengthR63N271L2))))
    (show sharedBalancedRowBlock 63 (267 + 6) 8 = true from (sharedBalancedRowBlock_join 63 273 4 4 (by omega) (by omega)
    (sharedBalancedRowBlock_join 63 273 2 2 (by omega) (by omega)
    checkedLengthR63N273L2
    (show sharedBalancedRowBlock 63 (273 + 2) 2 = true from checkedLengthR63N275L2))
    (show sharedBalancedRowBlock 63 (273 + 4) 4 = true from (sharedBalancedRowBlock_join 63 277 2 2 (by omega) (by omega)
    checkedLengthR63N277L2
    (show sharedBalancedRowBlock 63 (277 + 2) 2 = true from checkedLengthR63N279L2))))))

private theorem checkedLengthR64N272L2 : sharedBalancedRowBlock 64 272 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 64 272 2 (by omega) (by omega)]
  exact checkedLiteR64N272L2

private theorem checkedLengthR64N274L2 : sharedBalancedRowBlock 64 274 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 64 274 2 (by omega) (by omega)]
  exact checkedLiteR64N274L2

private theorem checkedLengthR64N276L2 : sharedBalancedRowBlock 64 276 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 64 276 2 (by omega) (by omega)]
  exact checkedLiteR64N276L2

private theorem checkedLengthR64N278L2 : sharedBalancedRowBlock 64 278 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 64 278 2 (by omega) (by omega)]
  exact checkedLiteR64N278L2

private theorem checkedLengthR64N280L2 : sharedBalancedRowBlock 64 280 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 64 280 2 (by omega) (by omega)]
  exact checkedLiteR64N280L2

private theorem checkedLengthR64N282L2 : sharedBalancedRowBlock 64 282 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 64 282 2 (by omega) (by omega)]
  exact checkedLiteR64N282L2

private theorem checkedLengthR64N284L2 : sharedBalancedRowBlock 64 284 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 64 284 2 (by omega) (by omega)]
  exact checkedLiteR64N284L2

private theorem checkedRadius64 : sharedBalancedCheckBlock 64 1 = true := by
  apply sharedFiniteRadius_of_rows 64 (by omega)
  show sharedBalancedRowBlock 64 272 14 = true
  exact (sharedBalancedRowBlock_join 64 272 6 8 (by omega) (by omega)
    (sharedBalancedRowBlock_join 64 272 2 4 (by omega) (by omega)
    checkedLengthR64N272L2
    (show sharedBalancedRowBlock 64 (272 + 2) 4 = true from (sharedBalancedRowBlock_join 64 274 2 2 (by omega) (by omega)
    checkedLengthR64N274L2
    (show sharedBalancedRowBlock 64 (274 + 2) 2 = true from checkedLengthR64N276L2))))
    (show sharedBalancedRowBlock 64 (272 + 6) 8 = true from (sharedBalancedRowBlock_join 64 278 4 4 (by omega) (by omega)
    (sharedBalancedRowBlock_join 64 278 2 2 (by omega) (by omega)
    checkedLengthR64N278L2
    (show sharedBalancedRowBlock 64 (278 + 2) 2 = true from checkedLengthR64N280L2))
    (show sharedBalancedRowBlock 64 (278 + 4) 4 = true from (sharedBalancedRowBlock_join 64 282 2 2 (by omega) (by omega)
    checkedLengthR64N282L2
    (show sharedBalancedRowBlock 64 (282 + 2) 2 = true from checkedLengthR64N284L2))))))

private theorem checkedLengthR65N276L2 : sharedBalancedRowBlock 65 276 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 65 276 2 (by omega) (by omega)]
  exact checkedLiteR65N276L2

private theorem checkedLengthR65N278L2 : sharedBalancedRowBlock 65 278 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 65 278 2 (by omega) (by omega)]
  exact checkedLiteR65N278L2

private theorem checkedLengthR65N280L2 : sharedBalancedRowBlock 65 280 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 65 280 2 (by omega) (by omega)]
  exact checkedLiteR65N280L2

private theorem checkedLengthR65N282L2 : sharedBalancedRowBlock 65 282 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 65 282 2 (by omega) (by omega)]
  exact checkedLiteR65N282L2

private theorem checkedLengthR65N284L2 : sharedBalancedRowBlock 65 284 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 65 284 2 (by omega) (by omega)]
  exact checkedLiteR65N284L2

private theorem checkedLengthR65N286L2 : sharedBalancedRowBlock 65 286 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 65 286 2 (by omega) (by omega)]
  exact checkedLiteR65N286L2

private theorem checkedLengthR65N288L2 : sharedBalancedRowBlock 65 288 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 65 288 2 (by omega) (by omega)]
  exact checkedLiteR65N288L2

private theorem checkedRadius65 : sharedBalancedCheckBlock 65 1 = true := by
  apply sharedFiniteRadius_of_rows 65 (by omega)
  show sharedBalancedRowBlock 65 276 14 = true
  exact (sharedBalancedRowBlock_join 65 276 6 8 (by omega) (by omega)
    (sharedBalancedRowBlock_join 65 276 2 4 (by omega) (by omega)
    checkedLengthR65N276L2
    (show sharedBalancedRowBlock 65 (276 + 2) 4 = true from (sharedBalancedRowBlock_join 65 278 2 2 (by omega) (by omega)
    checkedLengthR65N278L2
    (show sharedBalancedRowBlock 65 (278 + 2) 2 = true from checkedLengthR65N280L2))))
    (show sharedBalancedRowBlock 65 (276 + 6) 8 = true from (sharedBalancedRowBlock_join 65 282 4 4 (by omega) (by omega)
    (sharedBalancedRowBlock_join 65 282 2 2 (by omega) (by omega)
    checkedLengthR65N282L2
    (show sharedBalancedRowBlock 65 (282 + 2) 2 = true from checkedLengthR65N284L2))
    (show sharedBalancedRowBlock 65 (282 + 4) 4 = true from (sharedBalancedRowBlock_join 65 286 2 2 (by omega) (by omega)
    checkedLengthR65N286L2
    (show sharedBalancedRowBlock 65 (286 + 2) 2 = true from checkedLengthR65N288L2))))))

private theorem checkedLengthR66N280L2 : sharedBalancedRowBlock 66 280 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 66 280 2 (by omega) (by omega)]
  exact checkedLiteR66N280L2

private theorem checkedLengthR66N282L2 : sharedBalancedRowBlock 66 282 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 66 282 2 (by omega) (by omega)]
  exact checkedLiteR66N282L2

private theorem checkedLengthR66N284L2 : sharedBalancedRowBlock 66 284 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 66 284 2 (by omega) (by omega)]
  exact checkedLiteR66N284L2

private theorem checkedLengthR66N286L2 : sharedBalancedRowBlock 66 286 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 66 286 2 (by omega) (by omega)]
  exact checkedLiteR66N286L2

private theorem checkedLengthR66N288L2 : sharedBalancedRowBlock 66 288 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 66 288 2 (by omega) (by omega)]
  exact checkedLiteR66N288L2

private theorem checkedLengthR66N290L2 : sharedBalancedRowBlock 66 290 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 66 290 2 (by omega) (by omega)]
  exact checkedLiteR66N290L2

private theorem checkedLengthR66N292L2 : sharedBalancedRowBlock 66 292 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 66 292 2 (by omega) (by omega)]
  exact checkedLiteR66N292L2

private theorem checkedLengthR66N294L1 : sharedBalancedRowBlock 66 294 1 = true := by
  rw [← kernelWindow_lengthBlock_eq 66 294 1 (by omega) (by omega)]
  exact checkedLiteR66N294L1

private theorem checkedRadius66 : sharedBalancedCheckBlock 66 1 = true := by
  apply sharedFiniteRadius_of_rows 66 (by omega)
  show sharedBalancedRowBlock 66 280 15 = true
  exact (sharedBalancedRowBlock_join 66 280 8 7 (by omega) (by omega)
    (sharedBalancedRowBlock_join 66 280 4 4 (by omega) (by omega)
    (sharedBalancedRowBlock_join 66 280 2 2 (by omega) (by omega)
    checkedLengthR66N280L2
    (show sharedBalancedRowBlock 66 (280 + 2) 2 = true from checkedLengthR66N282L2))
    (show sharedBalancedRowBlock 66 (280 + 4) 4 = true from (sharedBalancedRowBlock_join 66 284 2 2 (by omega) (by omega)
    checkedLengthR66N284L2
    (show sharedBalancedRowBlock 66 (284 + 2) 2 = true from checkedLengthR66N286L2))))
    (show sharedBalancedRowBlock 66 (280 + 8) 7 = true from (sharedBalancedRowBlock_join 66 288 4 3 (by omega) (by omega)
    (sharedBalancedRowBlock_join 66 288 2 2 (by omega) (by omega)
    checkedLengthR66N288L2
    (show sharedBalancedRowBlock 66 (288 + 2) 2 = true from checkedLengthR66N290L2))
    (show sharedBalancedRowBlock 66 (288 + 4) 3 = true from (sharedBalancedRowBlock_join 66 292 2 1 (by omega) (by omega)
    checkedLengthR66N292L2
    (show sharedBalancedRowBlock 66 (292 + 2) 1 = true from checkedLengthR66N294L1))))))

private theorem checkedLengthR67N284L2 : sharedBalancedRowBlock 67 284 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 67 284 2 (by omega) (by omega)]
  exact checkedLiteR67N284L2

private theorem checkedLengthR67N286L2 : sharedBalancedRowBlock 67 286 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 67 286 2 (by omega) (by omega)]
  exact checkedLiteR67N286L2

private theorem checkedLengthR67N288L2 : sharedBalancedRowBlock 67 288 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 67 288 2 (by omega) (by omega)]
  exact checkedLiteR67N288L2

private theorem checkedLengthR67N290L2 : sharedBalancedRowBlock 67 290 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 67 290 2 (by omega) (by omega)]
  exact checkedLiteR67N290L2

private theorem checkedLengthR67N292L2 : sharedBalancedRowBlock 67 292 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 67 292 2 (by omega) (by omega)]
  exact checkedLiteR67N292L2

private theorem checkedLengthR67N294L2 : sharedBalancedRowBlock 67 294 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 67 294 2 (by omega) (by omega)]
  exact checkedLiteR67N294L2

private theorem checkedLengthR67N296L2 : sharedBalancedRowBlock 67 296 2 = true := by
  rw [← kernelWindow_lengthBlock_eq 67 296 2 (by omega) (by omega)]
  exact checkedLiteR67N296L2

private theorem checkedLengthR67N298L1 : sharedBalancedRowBlock 67 298 1 = true := by
  rw [← kernelWindow_lengthBlock_eq 67 298 1 (by omega) (by omega)]
  exact checkedLiteR67N298L1

private theorem checkedRadius67 : sharedBalancedCheckBlock 67 1 = true := by
  apply sharedFiniteRadius_of_rows 67 (by omega)
  show sharedBalancedRowBlock 67 284 15 = true
  exact (sharedBalancedRowBlock_join 67 284 8 7 (by omega) (by omega)
    (sharedBalancedRowBlock_join 67 284 4 4 (by omega) (by omega)
    (sharedBalancedRowBlock_join 67 284 2 2 (by omega) (by omega)
    checkedLengthR67N284L2
    (show sharedBalancedRowBlock 67 (284 + 2) 2 = true from checkedLengthR67N286L2))
    (show sharedBalancedRowBlock 67 (284 + 4) 4 = true from (sharedBalancedRowBlock_join 67 288 2 2 (by omega) (by omega)
    checkedLengthR67N288L2
    (show sharedBalancedRowBlock 67 (288 + 2) 2 = true from checkedLengthR67N290L2))))
    (show sharedBalancedRowBlock 67 (284 + 8) 7 = true from (sharedBalancedRowBlock_join 67 292 4 3 (by omega) (by omega)
    (sharedBalancedRowBlock_join 67 292 2 2 (by omega) (by omega)
    checkedLengthR67N292L2
    (show sharedBalancedRowBlock 67 (292 + 2) 2 = true from checkedLengthR67N294L2))
    (show sharedBalancedRowBlock 67 (292 + 4) 3 = true from (sharedBalancedRowBlock_join 67 296 2 1 (by omega) (by omega)
    checkedLengthR67N296L2
    (show sharedBalancedRowBlock 67 (296 + 2) 1 = true from checkedLengthR67N298L1))))))

theorem sharedFinitePart60_8 : sharedBalancedCheckBlock 60 8 = true :=
  sharedBalancedCheckBlock_join 60 1 7 checkedRadius60
    (sharedBalancedCheckBlock_join 61 1 6 checkedRadius61
    (sharedBalancedCheckBlock_join 62 1 5 checkedRadius62
    (sharedBalancedCheckBlock_join 63 1 4 checkedRadius63
    (sharedBalancedCheckBlock_join 64 1 3 checkedRadius64
    (sharedBalancedCheckBlock_join 65 1 2 checkedRadius65
    (sharedBalancedCheckBlock_join 66 1 1 checkedRadius66
    (checkedRadius67)))))))

theorem exactFinitePart60_8 : finiteQutritCheckBlock 60 8 = true := by
  rw [← sharedBalancedCheckBlock_eq]
  exact sharedFinitePart60_8

#print axioms exactFinitePart60_8
