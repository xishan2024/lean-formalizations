module

public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR83N362L1 : HammingKernelLiteWindow.rowBlock 83 362 1 = true := by
  decide +kernel

#print axioms checkedLiteR83N362L1
