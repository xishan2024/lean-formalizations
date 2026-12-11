module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R168N742L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR168N744L2 : HammingKernelLiteWindow.rowBlock 168 744 2 = true := by
  decide +kernel

#print axioms checkedLiteR168N744L2
