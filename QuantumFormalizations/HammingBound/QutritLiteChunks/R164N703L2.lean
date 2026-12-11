module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R164N701L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR164N703L2 : HammingKernelLiteWindow.rowBlock 164 703 2 = true := by
  decide +kernel

#print axioms checkedLiteR164N703L2
