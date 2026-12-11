module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R193N840L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR193N842L2 : HammingKernelLiteWindow.rowBlock 193 842 2 = true := by
  decide +kernel

#print axioms checkedLiteR193N842L2
