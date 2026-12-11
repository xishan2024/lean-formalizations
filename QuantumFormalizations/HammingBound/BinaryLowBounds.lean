module

public import QuantumFormalizations.HammingBound.BinarySmallSupport
public import QuantumFormalizations.HammingBound.JacobiVolumeTail

@[expose] public section

namespace QuantumFormalizations.HammingBound

/-- Exact adjacent weight ratio at the bottom of a fixed-support tail. -/
theorem binary_previous_weight (N j : ℕ) (hj : j+1≤N) :
    (binomialWeight 3 N j:ℝ) =
      tailZeta 3 N (j+1)*(binomialWeight 3 N (j+1):ℝ) := by
  have h := binomialWeight_succ_mul 3 N j
  have h' : (binomialWeight 3 N (j+1):ℝ)*((j:ℝ)+1) =
      (binomialWeight 3 N j:ℝ)*3*((N-j:ℕ):ℝ) := by exact_mod_cast h
  unfold tailZeta
  rw [show N-(j+1)+1=N-j by omega]
  have hh : 0<(3:ℝ)*((N-j:ℕ):ℝ) := by
    have ha : (0:ℝ)<((N-j:ℕ):ℝ) := by exact_mod_cast (show 0<N-j by omega)
    positivity
  push_cast
  rw [div_mul_eq_mul_div,eq_div_iff hh.ne']
  linarith only [h']

/-- Lemma 1 in the real-valued, signed-radius conventions used in the
overlap formulas. -/
theorem binary_volume_tail (N r j : ℕ) (hr : r≤N) (hj : j≤r)
    (hz : tailZeta 3 N r<1) :
    (alignedVolume 2 (N+1) ((r:ℤ)-j):ℝ) ≤
      ((1+3*tailZeta 3 N r)/(1-tailZeta 3 N r))*
        (tailZeta 3 N r)^j*(binomialWeight 3 N r:ℝ) := by
  rw [←Nat.cast_sub hj,alignedVolume_eq_binomialVolume]
  push_cast
  have h := volume_to_shell_geometric 3 N r j (by decide) hr hj hz
  convert h using 1
  ring

/-- Compare a volume-tail polynomial and a shell-weight affine form
without dividing by either actual sum. -/
theorem binary_small_family_combine (C I W D a L U V : ℝ)
    (ha : 0≤a) (ha1 : a<1) (hW : 0≤W) (hD : 0<D) (hL : 0≤L) (hV : 0<V)
    (hC : C≤((1+3*a)/(1-a))*U*W) (hI : V*W≤I)
    (hscalar : ((1+3*a)/(1-a))*U/V ≤ D^2/L) (hLp : 0<L) :
    L*C≤D^2*I := by
  have hh := (div_le_div_iff₀ hV hLp).mp hscalar
  have hc := mul_le_mul_of_nonneg_left hC hL
  have hu := mul_le_mul_of_nonneg_right hh hW
  have hi := mul_le_mul_of_nonneg_left hI (sq_nonneg D)
  nlinarith only [hc,hu,hi]

#print axioms binary_previous_weight
#print axioms binary_volume_tail
#print axioms binary_small_family_combine
end QuantumFormalizations.HammingBound
