module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R182N807L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR182N809L1 : HammingKernelLiteWindow.rowBlock 182 809 1 = true := by
  decide +kernel

#print axioms checkedLiteR182N809L1
