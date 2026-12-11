module

public import QuantumFormalizations.HammingBound.BinaryCritical
public import QuantumFormalizations.HammingBound.JacobiSupport

@[expose] public section

namespace QuantumFormalizations.HammingBound

/-- The terminal family at separation (2t-1) has only one node
and the odd boundary contribution. -/
theorem binary_nodeEdge_terminal (m : ℕ) (hm : 1≤m) :
    BinaryNodeEdge (m+1) (2*m+1) := by
  let t : ℝ := (m:ℝ)+1
  let n := 6*(m+1)-1
  let C := overlapAt 2 n (2*m+1) (↑(m+1):ℤ) (↑(m+1):ℤ)
  let I := balancedCoefficient 2 n (2*m+1) (↑(m+1):ℤ) (↑(m+1):ℤ)
  have hn : n=(4*m+3)+(2*m+1)+1 := by dsimp [n]; omega
  have hratio : (C:ℝ)/(I:ℝ)=1+2/(2*t) := by
    dsimp [C,I,t]
    rw [hn]
    norm_num only [Nat.cast_ofNat] at *
    exact terminal_overlap_ratio_exact 2 _ m (by omega)
  have hI : 0<(I:ℝ) := by
    dsimp only [I]
    rw [hn,terminal_balanced_exact 2 (4*m+3) m]
    have hchoose : 0<((2*m).choose m:ℝ) := by
      exact_mod_cast Nat.choose_pos (show m≤2*m by omega)
    positivity
  have ht : 2≤t := by dsimp [t]; exact_mod_cast (show 2≤m+1 by omega)
  have htpos : 0<t := by linarith
  have hq : (C:ℝ)*t=(t+1)*(I:ℝ) := by
    have he : 1+2/(2*t)=(t+1)/t := by field_simp [htpos.ne']
    rw [he] at hratio
    exact (div_eq_div_iff hI.ne' htpos.ne').mp hratio
  have hpoly : 0 ≤ t^2-t-1 := by nlinarith only [ht,sq_nonneg (t-2)]
  have hscalar : (3*t+2)*(t+1)≤(2*t+1)^2 := by nlinarith only [hpoly]
  have hprod := mul_le_mul_of_nonneg_right hscalar hI.le
  have hbound : 16*t*(3*t+2)*(C:ℝ)≤16*(2*t+1)^2*(I:ℝ) := by
    nlinarith only [hprod,congrArg (fun x : ℝ => (3*t+2)*x) hq]
  unfold BinaryNodeEdge
  dsimp only
  change _ * _ * C ≤ _ * I
  have hz : (2*m+1:ℕ) = 2*(m+1)-1 := by omega
  have hfinal :
      (4*((m+1:ℕ):ℝ))*(2*(18*((m+1:ℕ):ℝ)-5*((2*m+1:ℕ):ℝ)-1)-
        4*((m+1:ℕ):ℝ))*(C:ℝ) ≤
      (18*((m+1:ℕ):ℝ)-5*((2*m+1:ℕ):ℝ)-1)^2*(I:ℝ) := by
    push_cast
    dsimp [t] at hbound
    nlinarith only [hbound]
  exact_mod_cast hfinal

#print axioms binary_nodeEdge_terminal
end QuantumFormalizations.HammingBound
