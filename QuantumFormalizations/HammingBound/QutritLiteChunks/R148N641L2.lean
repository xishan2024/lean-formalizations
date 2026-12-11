module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R148N639L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR148N641L2 : HammingKernelLiteWindow.rowBlock 148 641 2 = true := by
  decide +kernel

#print axioms checkedLiteR148N641L2
