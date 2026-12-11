module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R203N860L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR203N862L2 : HammingKernelLiteWindow.rowBlock 203 862 2 = true := by
  decide +kernel

#print axioms checkedLiteR203N862L2
