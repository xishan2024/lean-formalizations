module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R161N712L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR161N714L2 : HammingKernelLiteWindow.rowBlock 161 714 2 = true := by
  decide +kernel

#print axioms checkedLiteR161N714L2
