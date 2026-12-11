module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R153N659L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR153N661L2 : HammingKernelLiteWindow.rowBlock 153 661 2 = true := by
  decide +kernel

#print axioms checkedLiteR153N661L2
