module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R140N607L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR140N609L2 : HammingKernelLiteWindow.rowBlock 140 609 2 = true := by
  decide +kernel

#print axioms checkedLiteR140N609L2
