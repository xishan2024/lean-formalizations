module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R196N871L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR197N835L2 : HammingKernelLiteWindow.rowBlock 197 835 2 = true := by
  decide +kernel

#print axioms checkedLiteR197N835L2
