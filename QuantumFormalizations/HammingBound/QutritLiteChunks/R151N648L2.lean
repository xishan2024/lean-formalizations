module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R151N646L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR151N648L2 : HammingKernelLiteWindow.rowBlock 151 648 2 = true := by
  decide +kernel

#print axioms checkedLiteR151N648L2
