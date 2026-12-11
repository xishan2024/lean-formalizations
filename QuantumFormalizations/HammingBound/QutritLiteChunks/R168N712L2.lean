module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R167N742L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR168N712L2 : HammingKernelLiteWindow.rowBlock 168 712 2 = true := by
  decide +kernel

#print axioms checkedLiteR168N712L2
