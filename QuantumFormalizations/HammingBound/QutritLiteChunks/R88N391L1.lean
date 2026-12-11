module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R88N390L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR88N391L1 : HammingKernelLiteWindow.rowBlock 88 391 1 = true := by
  decide +kernel

#print axioms checkedLiteR88N391L1
