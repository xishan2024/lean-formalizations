module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R202N896L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR203N860L2 : HammingKernelLiteWindow.rowBlock 203 860 2 = true := by
  decide +kernel

#print axioms checkedLiteR203N860L2
