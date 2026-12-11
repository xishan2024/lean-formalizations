module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R14N60L4
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR15N64L4 : HammingKernelLiteWindow.rowBlock 15 64 4 = true := by
  decide +kernel

#print axioms checkedLiteR15N64L4
