module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R223N979L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR223N981L2 : HammingKernelLiteWindow.rowBlock 223 981 2 = true := by
  decide +kernel

#print axioms checkedLiteR223N981L2
