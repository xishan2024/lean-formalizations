module

public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR168N726L2 : HammingKernelLiteWindow.rowBlock 168 726 2 = true := by
  decide +kernel

#print axioms checkedLiteR168N726L2
