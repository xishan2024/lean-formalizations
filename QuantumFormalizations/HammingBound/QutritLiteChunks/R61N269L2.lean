module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R61N267L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR61N269L2 : HammingKernelLiteWindow.rowBlock 61 269 2 = true := by
  decide +kernel

#print axioms checkedLiteR61N269L2
