module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R90N385L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR90N386L1 : HammingKernelLiteWindow.rowBlock 90 386 1 = true := by
  decide +kernel

#print axioms checkedLiteR90N386L1
