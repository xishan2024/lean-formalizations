module

public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR203N890L2 : HammingKernelLiteWindow.rowBlock 203 890 2 = true := by
  decide +kernel

#print axioms checkedLiteR203N890L2
