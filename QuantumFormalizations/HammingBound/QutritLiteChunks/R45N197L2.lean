module

public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR45N197L2 : HammingKernelLiteWindow.rowBlock 45 197 2 = true := by
  decide +kernel

#print axioms checkedLiteR45N197L2
