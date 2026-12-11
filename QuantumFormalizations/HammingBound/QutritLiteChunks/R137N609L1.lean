module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R137N607L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR137N609L1 : HammingKernelLiteWindow.rowBlock 137 609 1 = true := by
  decide +kernel

#print axioms checkedLiteR137N609L1
