module

public import QuantumFormalizations.HammingBound.SharedFiniteCert2x8
public import QuantumFormalizations.HammingBound.SharedFiniteCert10x8
public import QuantumFormalizations.HammingBound.SharedFiniteCert18x8
public import QuantumFormalizations.HammingBound.SharedFiniteCert26x8
public import QuantumFormalizations.HammingBound.SharedFiniteCert34x8
public import QuantumFormalizations.HammingBound.SharedFiniteCert42x8
public import QuantumFormalizations.HammingBound.SharedFiniteCert50x4
public import QuantumFormalizations.HammingBound.SharedFiniteCert54
public import QuantumFormalizations.HammingBound.SharedFiniteCert56
public import QuantumFormalizations.HammingBound.SharedFiniteCert58
public import QuantumFormalizations.HammingBound.SharedFiniteCert60x8
public import QuantumFormalizations.HammingBound.SharedFiniteCert68x8
public import QuantumFormalizations.HammingBound.SharedFiniteCert76x8
public import QuantumFormalizations.HammingBound.SharedFiniteCert84x8
public import QuantumFormalizations.HammingBound.SharedFiniteCert92x6
public import QuantumFormalizations.HammingBound.SharedFiniteCert98
public import QuantumFormalizations.HammingBound.SharedFiniteCert100x8
public import QuantumFormalizations.HammingBound.SharedFiniteCert108x8
public import QuantumFormalizations.HammingBound.SharedFiniteCert116x8
public import QuantumFormalizations.HammingBound.SharedFiniteCert124x8
public import QuantumFormalizations.HammingBound.SharedFiniteCert132x8
public import QuantumFormalizations.HammingBound.SharedFiniteCert140x8
public import QuantumFormalizations.HammingBound.SharedFiniteCert148x8
public import QuantumFormalizations.HammingBound.SharedFiniteCert156x8
public import QuantumFormalizations.HammingBound.SharedFiniteCert164x8
public import QuantumFormalizations.HammingBound.SharedFiniteCert172x8
public import QuantumFormalizations.HammingBound.SharedFiniteCert180x8
public import QuantumFormalizations.HammingBound.SharedFiniteCert188x8
public import QuantumFormalizations.HammingBound.SharedFiniteCert196x8
public import QuantumFormalizations.HammingBound.SharedFiniteCert204x8
public import QuantumFormalizations.HammingBound.SharedFiniteCert212x8
public import QuantumFormalizations.HammingBound.SharedFiniteCert220x3
public import QuantumFormalizations.HammingBound.SharedFiniteCert223

@[expose] public section

namespace QuantumFormalizations.HammingBound
set_option maxHeartbeats 0
theorem qutritFiniteChecks_all (t : ℕ) (ht : 2≤t) (hu : t≤224) : finiteQutritCheckRadius t = true := by
  by_cases h2 : t<10
  · exact finiteQutritCheckBlock_sound 2 8 t (by omega) (by omega) exactFinitePart2_8
  by_cases h10 : t<18
  · exact finiteQutritCheckBlock_sound 10 8 t (by omega) (by omega) exactFinitePart10_8
  by_cases h18 : t<26
  · exact finiteQutritCheckBlock_sound 18 8 t (by omega) (by omega) exactFinitePart18_8
  by_cases h26 : t<34
  · exact finiteQutritCheckBlock_sound 26 8 t (by omega) (by omega) exactFinitePart26_8
  by_cases h34 : t<42
  · exact finiteQutritCheckBlock_sound 34 8 t (by omega) (by omega) exactFinitePart34_8
  by_cases h42 : t<50
  · exact finiteQutritCheckBlock_sound 42 8 t (by omega) (by omega) exactFinitePart42_8
  by_cases h50 : t<54
  · exact finiteQutritCheckBlock_sound 50 4 t (by omega) (by omega) exactFinitePart50_4
  by_cases h54 : t<56
  · exact finiteQutritCheckBlock_sound 54 2 t (by omega) (by omega) exactFinitePart54_2
  by_cases h56 : t<58
  · exact finiteQutritCheckBlock_sound 56 2 t (by omega) (by omega) exactFinitePart56_2
  by_cases h58 : t<60
  · exact finiteQutritCheckBlock_sound 58 2 t (by omega) (by omega) exactFinitePart58_2
  by_cases h60 : t<68
  · exact finiteQutritCheckBlock_sound 60 8 t (by omega) (by omega) exactFinitePart60_8
  by_cases h68 : t<76
  · exact finiteQutritCheckBlock_sound 68 8 t (by omega) (by omega) exactFinitePart68_8
  by_cases h76 : t<84
  · exact finiteQutritCheckBlock_sound 76 8 t (by omega) (by omega) exactFinitePart76_8
  by_cases h84 : t<92
  · exact finiteQutritCheckBlock_sound 84 8 t (by omega) (by omega) exactFinitePart84_8
  by_cases h92 : t<98
  · exact finiteQutritCheckBlock_sound 92 6 t (by omega) (by omega) exactFinitePart92_6
  by_cases h98 : t<100
  · exact finiteQutritCheckBlock_sound 98 2 t (by omega) (by omega) exactFinitePart98_2
  by_cases h100 : t<108
  · exact finiteQutritCheckBlock_sound 100 8 t (by omega) (by omega) exactFinitePart100_8
  by_cases h108 : t<116
  · exact finiteQutritCheckBlock_sound 108 8 t (by omega) (by omega) exactFinitePart108_8
  by_cases h116 : t<124
  · exact finiteQutritCheckBlock_sound 116 8 t (by omega) (by omega) exactFinitePart116_8
  by_cases h124 : t<132
  · exact finiteQutritCheckBlock_sound 124 8 t (by omega) (by omega) exactFinitePart124_8
  by_cases h132 : t<140
  · exact finiteQutritCheckBlock_sound 132 8 t (by omega) (by omega) exactFinitePart132_8
  by_cases h140 : t<148
  · exact finiteQutritCheckBlock_sound 140 8 t (by omega) (by omega) exactFinitePart140_8
  by_cases h148 : t<156
  · exact finiteQutritCheckBlock_sound 148 8 t (by omega) (by omega) exactFinitePart148_8
  by_cases h156 : t<164
  · exact finiteQutritCheckBlock_sound 156 8 t (by omega) (by omega) exactFinitePart156_8
  by_cases h164 : t<172
  · exact finiteQutritCheckBlock_sound 164 8 t (by omega) (by omega) exactFinitePart164_8
  by_cases h172 : t<180
  · exact finiteQutritCheckBlock_sound 172 8 t (by omega) (by omega) exactFinitePart172_8
  by_cases h180 : t<188
  · exact finiteQutritCheckBlock_sound 180 8 t (by omega) (by omega) exactFinitePart180_8
  by_cases h188 : t<196
  · exact finiteQutritCheckBlock_sound 188 8 t (by omega) (by omega) exactFinitePart188_8
  by_cases h196 : t<204
  · exact finiteQutritCheckBlock_sound 196 8 t (by omega) (by omega) exactFinitePart196_8
  by_cases h204 : t<212
  · exact finiteQutritCheckBlock_sound 204 8 t (by omega) (by omega) exactFinitePart204_8
  by_cases h212 : t<220
  · exact finiteQutritCheckBlock_sound 212 8 t (by omega) (by omega) exactFinitePart212_8
  by_cases h220 : t<223
  · exact finiteQutritCheckBlock_sound 220 3 t (by omega) (by omega) exactFinitePart220_3
  exact finiteQutritCheckBlock_sound 223 2 t (by omega) (by omega) exactFinitePart223_2

#print axioms qutritFiniteChecks_all
end QuantumFormalizations.HammingBound
