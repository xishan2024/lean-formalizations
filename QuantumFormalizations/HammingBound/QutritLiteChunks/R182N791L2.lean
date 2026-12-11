module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R182N789L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR182N791L2 : HammingKernelLiteWindow.rowBlock 182 791 2 = true := by
  decide +kernel

#print axioms checkedLiteR182N791L2
