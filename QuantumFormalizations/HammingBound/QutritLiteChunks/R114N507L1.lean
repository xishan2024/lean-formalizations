module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R114N505L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR114N507L1 : HammingKernelLiteWindow.rowBlock 114 507 1 = true := by
  decide +kernel

#print axioms checkedLiteR114N507L1
