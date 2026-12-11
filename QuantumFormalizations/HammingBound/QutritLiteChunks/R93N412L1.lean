module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R93N411L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR93N412L1 : HammingKernelLiteWindow.rowBlock 93 412 1 = true := by
  decide +kernel

#print axioms checkedLiteR93N412L1
