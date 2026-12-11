module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R168N744L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR168N746L1 : HammingKernelLiteWindow.rowBlock 168 746 1 = true := by
  decide +kernel

#print axioms checkedLiteR168N746L1
