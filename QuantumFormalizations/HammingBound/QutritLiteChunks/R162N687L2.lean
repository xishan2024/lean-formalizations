module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R161N714L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR162N687L2 : HammingKernelLiteWindow.rowBlock 162 687 2 = true := by
  decide +kernel

#print axioms checkedLiteR162N687L2
