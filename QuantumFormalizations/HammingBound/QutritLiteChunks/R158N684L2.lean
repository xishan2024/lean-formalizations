module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R158N682L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR158N684L2 : HammingKernelLiteWindow.rowBlock 158 684 2 = true := by
  decide +kernel

#print axioms checkedLiteR158N684L2
