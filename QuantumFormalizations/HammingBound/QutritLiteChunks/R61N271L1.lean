module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R61N269L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR61N271L1 : HammingKernelLiteWindow.rowBlock 61 271 1 = true := by
  decide +kernel

#print axioms checkedLiteR61N271L1
