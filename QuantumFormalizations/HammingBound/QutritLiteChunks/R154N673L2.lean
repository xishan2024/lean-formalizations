module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R154N671L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR154N673L2 : HammingKernelLiteWindow.rowBlock 154 673 2 = true := by
  decide +kernel

#print axioms checkedLiteR154N673L2
