module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R173N767L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR173N769L1 : HammingKernelLiteWindow.rowBlock 173 769 1 = true := by
  decide +kernel

#print axioms checkedLiteR173N769L1
