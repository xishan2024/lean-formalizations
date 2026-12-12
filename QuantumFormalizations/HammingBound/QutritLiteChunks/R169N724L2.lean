module

public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR169N724L2 : HammingKernelLiteWindow.rowBlock 169 724 2 = true := by
  decide +kernel

#print axioms checkedLiteR169N724L2
