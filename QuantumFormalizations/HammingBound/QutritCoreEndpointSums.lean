module

public import QuantumFormalizations.HammingBound.QutritCoreParitySums

@[expose] public section

namespace QuantumFormalizations.HammingBound

private theorem coreParityWeight_diagonal (s N j : ℕ) :
    coreParityWeight s N s j = (7:ℤ)^s*(binomialWeight 8 N j:ℤ) := by
  simp [coreParityWeight,typeWeight]

/-- The additional s+1 endpoint is exactly the stated multiple of D_s. -/
theorem qutrit_plus_one_endpoint_ratio (s r N : ℕ)
    (hr : s+2≤r) (hN : 1≤N) :
    (coreParityWeight (s+1) (N-1) (s+1) ((r-s-2)/2):ℝ) =
      (7*(((r-s)/2:ℕ):ℝ)/(8*(N:ℝ))) *
        (coreParityWeight s N s ((r-s)/2):ℝ) := by
  let ell := (r-s-2)/2
  have hℓ : ell+1=(r-s)/2 := by dsimp [ell]; omega
  have hNs : N-1+1=N := by omega
  have hNZ : ((N-1:ℕ):ℤ)+1=(N:ℤ) := by exact_mod_cast hNs
  have h := qutrit_extra_plus_one s (N-1) ell
  rw [hNZ,hNs,hℓ] at h
  have hℓZ : (ell:ℤ)+1=(((r-s)/2:ℕ):ℤ) := by exact_mod_cast hℓ
  rw [hℓZ] at h
  have hR : 8*(N:ℝ)*(((7:ℤ)^(s+1)*(binomialWeight 8 (N-1) ell:ℤ):ℤ):ℝ) =
      7*(((r-s)/2:ℕ):ℝ)*(((7:ℤ)^s*(binomialWeight 8 N ((r-s)/2):ℤ):ℤ):ℝ) := by
    have hc := congrArg (fun x : ℤ => (x:ℝ)) h
    push_cast at hc ⊢
    exact hc
  have hNp : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hden : (8:ℝ)*N ≠ 0 := by positivity
  rw [coreParityWeight_diagonal,coreParityWeight_diagonal,div_mul_eq_mul_div,eq_div_iff hden]
  simpa only [mul_comm ((8:ℝ)*N)] using hR

private theorem coreParityWeight_degree_zero (s N c : ℕ) :
    coreParityWeight s N c 0 = typeWeight s c * (7:ℤ)^c := by
  simp [coreParityWeight,binomialWeight]

/-- The additional s−1 endpoint is exactly the stated multiple of D_r. -/
theorem qutrit_minus_one_endpoint_ratio (s r N : ℕ)
    (hr : r+2≤s) (hpar : s%2=r%2) :
    (coreParityWeight (s-1) (N+1) (r+1) 0:ℝ) =
      (7*((s:ℝ)-r)^2/(4*(s:ℝ)*((r:ℝ)+1))) *
        (coreParityWeight s N r 0:ℝ) := by
  let m := (s-r-2)/2
  have hsm : r+2*m+2=s := by dsimp [m]; omega
  have h := qutrit_extra_minus_one r m
  dsimp only at h
  rw [hsm] at h
  rw [←coreParityWeight_degree_zero (s-1) (N+1) (r+1),
    ←coreParityWeight_degree_zero s N r] at h
  have hR : ((s:ℝ)*((r:ℝ)+1))*(coreParityWeight (s-1) (N+1) (r+1) 0:ℝ) =
      7*((m:ℝ)+1)^2*(coreParityWeight s N r 0:ℝ) := by exact_mod_cast h
  have hs : 0<(s:ℝ) := by exact_mod_cast (show 0<s by omega)
  have hden : 4*(s:ℝ)*((r:ℝ)+1) ≠ 0 := by positivity
  have hmR : (s:ℝ)=(r:ℝ)+2*(m:ℝ)+2 := by exact_mod_cast hsm.symm
  rw [div_mul_eq_mul_div,eq_div_iff hden]
  rw [show 7*((s:ℝ)-r)^2=4*(7*((m:ℝ)+1)^2) by rw [hmR]; ring]
  linear_combination 4*hR

#print axioms qutrit_plus_one_endpoint_ratio
#print axioms qutrit_minus_one_endpoint_ratio
end QuantumFormalizations.HammingBound
