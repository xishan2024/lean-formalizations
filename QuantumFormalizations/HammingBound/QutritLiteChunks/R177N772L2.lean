module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R177N770L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR177N772L2 : HammingKernelLiteWindow.rowBlock 177 772 2 = true := by
  decide +kernel

#print axioms checkedLiteR177N772L2
