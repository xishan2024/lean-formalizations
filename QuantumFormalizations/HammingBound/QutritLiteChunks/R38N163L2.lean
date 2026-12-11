module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R38N161L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR38N163L2 : HammingKernelLiteWindow.rowBlock 38 163 2 = true := by
  decide +kernel

#print axioms checkedLiteR38N163L2
