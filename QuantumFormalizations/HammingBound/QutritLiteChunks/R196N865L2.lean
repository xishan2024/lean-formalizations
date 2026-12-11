module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R196N863L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR196N865L2 : HammingKernelLiteWindow.rowBlock 196 865 2 = true := by
  decide +kernel

#print axioms checkedLiteR196N865L2
