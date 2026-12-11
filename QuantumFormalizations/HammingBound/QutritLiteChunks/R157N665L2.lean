module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R156N693L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR157N665L2 : HammingKernelLiteWindow.rowBlock 157 665 2 = true := by
  decide +kernel

#print axioms checkedLiteR157N665L2
