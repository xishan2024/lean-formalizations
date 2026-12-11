module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R67N296L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR67N298L1 : HammingKernelLiteWindow.rowBlock 67 298 1 = true := by
  decide +kernel

#print axioms checkedLiteR67N298L1
