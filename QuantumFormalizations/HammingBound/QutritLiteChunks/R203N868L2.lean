module

public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR203N868L2 : HammingKernelLiteWindow.rowBlock 203 868 2 = true := by
  decide +kernel

#print axioms checkedLiteR203N868L2
