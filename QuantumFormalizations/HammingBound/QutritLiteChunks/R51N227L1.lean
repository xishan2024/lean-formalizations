module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R51N225L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR51N227L1 : HammingKernelLiteWindow.rowBlock 51 227 1 = true := by
  decide +kernel

#print axioms checkedLiteR51N227L1
