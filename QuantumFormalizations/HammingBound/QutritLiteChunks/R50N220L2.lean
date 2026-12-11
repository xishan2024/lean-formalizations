module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R50N218L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR50N220L2 : HammingKernelLiteWindow.rowBlock 50 220 2 = true := by
  decide +kernel

#print axioms checkedLiteR50N220L2
