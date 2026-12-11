module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R199N879L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR199N881L2 : HammingKernelLiteWindow.rowBlock 199 881 2 = true := by
  decide +kernel

#print axioms checkedLiteR199N881L2
