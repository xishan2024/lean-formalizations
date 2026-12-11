module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R74N324L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR74N325L1 : HammingKernelLiteWindow.rowBlock 74 325 1 = true := by
  decide +kernel

#print axioms checkedLiteR74N325L1
