module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R50N214L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR50N216L2 : HammingKernelLiteWindow.rowBlock 50 216 2 = true := by
  decide +kernel

#print axioms checkedLiteR50N216L2
