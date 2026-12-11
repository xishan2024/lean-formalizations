module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R44N189L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR44N191L2 : HammingKernelLiteWindow.rowBlock 44 191 2 = true := by
  decide +kernel

#print axioms checkedLiteR44N191L2
