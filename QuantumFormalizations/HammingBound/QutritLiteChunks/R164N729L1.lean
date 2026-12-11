module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R164N727L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR164N729L1 : HammingKernelLiteWindow.rowBlock 164 729 1 = true := by
  decide +kernel

#print axioms checkedLiteR164N729L1
