module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R173N753L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR173N755L2 : HammingKernelLiteWindow.rowBlock 173 755 2 = true := by
  decide +kernel

#print axioms checkedLiteR173N755L2
