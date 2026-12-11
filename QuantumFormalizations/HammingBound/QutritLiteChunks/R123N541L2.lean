module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R123N539L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR123N541L2 : HammingKernelLiteWindow.rowBlock 123 541 2 = true := by
  decide +kernel

#print axioms checkedLiteR123N541L2
