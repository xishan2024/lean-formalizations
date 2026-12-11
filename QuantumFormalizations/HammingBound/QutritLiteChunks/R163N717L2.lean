module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R163N715L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR163N717L2 : HammingKernelLiteWindow.rowBlock 163 717 2 = true := by
  decide +kernel

#print axioms checkedLiteR163N717L2
