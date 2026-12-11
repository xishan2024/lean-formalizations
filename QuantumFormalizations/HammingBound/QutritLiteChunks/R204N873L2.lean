module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R204N871L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR204N873L2 : HammingKernelLiteWindow.rowBlock 204 873 2 = true := by
  decide +kernel

#print axioms checkedLiteR204N873L2
