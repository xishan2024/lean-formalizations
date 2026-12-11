module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R120N521L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR120N523L2 : HammingKernelLiteWindow.rowBlock 120 523 2 = true := by
  decide +kernel

#print axioms checkedLiteR120N523L2
