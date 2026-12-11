module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R120N517L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR120N519L2 : HammingKernelLiteWindow.rowBlock 120 519 2 = true := by
  decide +kernel

#print axioms checkedLiteR120N519L2
