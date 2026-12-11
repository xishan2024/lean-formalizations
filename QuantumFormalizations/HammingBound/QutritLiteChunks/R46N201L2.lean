module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R46N199L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR46N201L2 : HammingKernelLiteWindow.rowBlock 46 201 2 = true := by
  decide +kernel

#print axioms checkedLiteR46N201L2
