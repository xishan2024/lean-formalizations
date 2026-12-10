import QuantumFormalizations.HammingBound.BalancedIncrement

namespace QuantumFormalizations.HammingBound

-- Small cases independently checked by direct enumeration of all words.
example : (List.range 4).map (fun s => intersection 1 5 s 1 1) = [11,3,2,0] := by decide
example : (List.range 6).map (fun s => intersection 2 6 s 2 2) = [154,64,40,18,6,0] := by decide

-- Figure 1 parameters: local dimension q = 3, alphabet Q = q² = 9.
example : (List.range 6).map (fun s => intersection 7 9 s 2 2) = [2377,585,193,48,6,0] := by decide
example : (List.range 5).map (fun s => balancedCoefficient 7 9 s 2 2) = [1792,392,145,42,6] := by decide

end QuantumFormalizations.HammingBound
