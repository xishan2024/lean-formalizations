module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R67N284L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR67N286L2 : HammingKernelLiteWindow.rowBlock 67 286 2 = true := by
  decide +kernel

#print axioms checkedLiteR67N286L2
