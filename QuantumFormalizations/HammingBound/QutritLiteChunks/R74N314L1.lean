module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R73N325L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR74N314L1 : HammingKernelLiteWindow.rowBlock 74 314 1 = true := by
  decide +kernel

#print axioms checkedLiteR74N314L1
