module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R182N801L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR182N803L2 : HammingKernelLiteWindow.rowBlock 182 803 2 = true := by
  decide +kernel

#print axioms checkedLiteR182N803L2
