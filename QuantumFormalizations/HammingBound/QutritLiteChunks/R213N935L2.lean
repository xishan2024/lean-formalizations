module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R213N933L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR213N935L2 : HammingKernelLiteWindow.rowBlock 213 935 2 = true := by
  decide +kernel

#print axioms checkedLiteR213N935L2
