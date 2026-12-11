module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R164N715L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR164N717L2 : HammingKernelLiteWindow.rowBlock 164 717 2 = true := by
  decide +kernel

#print axioms checkedLiteR164N717L2
