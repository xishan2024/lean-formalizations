module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R187N819L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR187N821L2 : HammingKernelLiteWindow.rowBlock 187 821 2 = true := by
  decide +kernel

#print axioms checkedLiteR187N821L2
