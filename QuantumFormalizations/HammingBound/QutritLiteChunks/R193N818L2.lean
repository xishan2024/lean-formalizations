module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R192N852L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR193N818L2 : HammingKernelLiteWindow.rowBlock 193 818 2 = true := by
  decide +kernel

#print axioms checkedLiteR193N818L2
