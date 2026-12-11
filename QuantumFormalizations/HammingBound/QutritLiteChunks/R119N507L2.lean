module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R119N505L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR119N507L2 : HammingKernelLiteWindow.rowBlock 119 507 2 = true := by
  decide +kernel

#print axioms checkedLiteR119N507L2
