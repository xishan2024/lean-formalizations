module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R197N863L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR197N865L2 : HammingKernelLiteWindow.rowBlock 197 865 2 = true := by
  decide +kernel

#print axioms checkedLiteR197N865L2
