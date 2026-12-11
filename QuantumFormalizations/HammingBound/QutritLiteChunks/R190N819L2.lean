module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R190N817L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR190N819L2 : HammingKernelLiteWindow.rowBlock 190 819 2 = true := by
  decide +kernel

#print axioms checkedLiteR190N819L2
