module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R152N662L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR152N664L2 : HammingKernelLiteWindow.rowBlock 152 664 2 = true := by
  decide +kernel

#print axioms checkedLiteR152N664L2
