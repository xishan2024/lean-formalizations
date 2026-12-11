module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R167N712L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR167N714L2 : HammingKernelLiteWindow.rowBlock 167 714 2 = true := by
  decide +kernel

#print axioms checkedLiteR167N714L2
