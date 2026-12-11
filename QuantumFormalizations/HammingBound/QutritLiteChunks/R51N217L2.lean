module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R50N222L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR51N217L2 : HammingKernelLiteWindow.rowBlock 51 217 2 = true := by
  decide +kernel

#print axioms checkedLiteR51N217L2
