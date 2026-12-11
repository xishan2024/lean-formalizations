module

public import QuantumFormalizations.HammingBound.QutritCoreParitySupport
public import QuantumFormalizations.HammingBound.QutritCoreParityTransfer

@[expose] public section

namespace QuantumFormalizations.HammingBound
open scoped BigOperators

private theorem core_node_mem (s r c : ℕ) :
    c ∈ coreNodeIndices s r ↔ c≤s ∧ c≤r ∧ (s-c)%2=0 := by
  simp only [coreNodeIndices, Finset.mem_filter, Finset.mem_range]
  omega

private theorem core_edge_mem (s r e : ℕ) :
    e ∈ coreCommonEdgeIndices s r ↔ e≤s ∧ e≤r-1 ∧ (s-e)%2=1 := by
  simp only [coreCommonEdgeIndices, Finset.mem_filter, Finset.mem_range]
  omega

def coreParityWeight (s N c j : ℕ) : ℤ :=
  typeWeight s c * (7:ℤ)^c * (binomialWeight 8 N j:ℤ)

private theorem core_balancedNode (n s t c : ℕ) (hs : s≤2*t)
    (hc : c ∈ coreNodeIndices s (2*t-s)) :
    balancedNode 7 n s t c = coreParityWeight s (n-s-1) c ((2*t-s-c)/2) := by
  obtain ⟨hcs,hcr,hp⟩ := (core_node_mem ..).1 hc
  have hj : t-c-(s-c)/2 = (2*t-s-c)/2 := by omega
  unfold balancedNode coreParityWeight typeWeight
  rw [if_pos ⟨hp, by omega⟩, hj]
  ring

/-- The physical increment is exactly the sum of the parity-supported nodes. -/
theorem qutrit_increment_parity_sum (n s t : ℕ) (hn : s<n) (hs : s≤2*t) :
    balancedCoefficient 7 n s (t:ℤ) (t:ℤ) =
      ∑ c ∈ coreNodeIndices s (2*t-s),
        coreParityWeight s (n-s-1) c ((2*t-s-c)/2) := by
  rw [←fastIncrement_eq 7 n s t hn]
  unfold fastIncrement coreNodeIndices
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro c hc
  have hcr := Finset.mem_range.mp hc
  by_cases hp : (s-c)%2=0
  · rw [if_pos hp]
    have hmem : c ∈ coreNodeIndices s (2*t-s) := (core_node_mem ..).2 ⟨by omega, by omega, hp⟩
    rw [←core_balancedNode n s t c hs hmem]
    simp only [fastBalancedNode, balancedNode, fastChoose_eq, fastBinomialWeight, binomialWeight]
  · rw [if_neg hp]
    simp [fastBalancedNode,hp]

/-- The s−1 increment has exactly the transported common edges and,
when r+2≤s, its additional right endpoint of radial degree zero. -/
theorem qutrit_increment_minus_one_sum (n s t : ℕ)
    (hn : s<n) (hs : 1≤s) (hr : 1≤2*t-s) :
    let r := 2*t-s
    let N := n-s-1
    balancedCoefficient 7 n (s-1) (t:ℤ) (t:ℤ) =
      (∑ e ∈ coreCommonEdgeIndices s r,
        coreParityWeight (s-1) (N+1) e (((r-e-1)/2)+1)) +
      if r+2≤s then coreParityWeight (s-1) (N+1) (r+1) 0 else 0 := by
  dsimp only
  let r := 2*t-s
  let N := n-s-1
  have hp : s%2=r%2 := by dsimp [r]; omega
  have hr' : 2*t-(s-1)=r+1 := by dsimp [r]; omega
  have hN : n-(s-1)-1=N+1 := by dsimp [N]; omega
  rw [qutrit_increment_parity_sum n (s-1) t (by omega) (by omega),hr',hN,
    qutrit_minus_one_support s r hs hr hp]
  have hd : Disjoint (coreCommonEdgeIndices s r) (if r+2≤s then {r+1} else ∅) := by
    split_ifs with hh
    · rw [Finset.disjoint_singleton_right]
      intro h
      have := (core_edge_mem ..).1 h
      omega
    · simp
  rw [Finset.sum_union hd]
  congr 1
  · apply Finset.sum_congr rfl
    intro e he
    have := (core_edge_mem ..).1 he
    rw [show (r+1-e)/2=(r-e-1)/2+1 by omega]
  · change (∑ c ∈ (if r+2≤s then {r+1} else ∅), coreParityWeight (s-1) (N+1) c ((r+1-c)/2)) =
      if r+2≤s then coreParityWeight (s-1) (N+1) (r+1) 0 else 0
    split_ifs with hh <;> simp


/-- The s+1 increment on the same edge support, including its complementary
right endpoint of the lowest parity when the shell exits at c=s. -/
theorem qutrit_increment_plus_one_sum (n s t : ℕ)
    (hn : s+1<n) (hs : 1≤s) (hr : 1≤2*t-s) :
    let r := 2*t-s
    let N := n-s-1
    balancedCoefficient 7 n (s+1) (t:ℤ) (t:ℤ) =
      (∑ e ∈ coreCommonEdgeIndices s r,
        coreParityWeight (s+1) (N-1) e ((r-e-1)/2)) +
      if s+2≤r then coreParityWeight (s+1) (N-1) (s+1) ((r-s-2)/2) else 0 := by
  dsimp only
  let r := 2*t-s
  let N := n-s-1
  have hp : s%2=r%2 := by dsimp [r]; omega
  have hr' : 2*t-(s+1)=r-1 := by dsimp [r]; omega
  have hN : n-(s+1)-1=N-1 := by dsimp [N]; omega
  rw [qutrit_increment_parity_sum n (s+1) t hn (by omega),hr',hN,
    qutrit_plus_one_support s r hs hr hp]
  have hd : Disjoint (coreCommonEdgeIndices s r) (if s+2≤r then {s+1} else ∅) := by
    split_ifs with hh
    · rw [Finset.disjoint_singleton_right]
      intro h
      have := (core_edge_mem ..).1 h
      omega
    · simp
  rw [Finset.sum_union hd]
  change _ = (∑ e ∈ coreCommonEdgeIndices s r, coreParityWeight (s+1) (N-1) e ((r-e-1)/2)) +
      if s+2≤r then coreParityWeight (s+1) (N-1) (s+1) ((r-s-2)/2) else 0
  congr 1
  · apply Finset.sum_congr rfl
    intro e he
    rw [show r-1-e=r-e-1 by omega]
  · split_ifs <;> simp [show r-1-(s+1)=r-s-2 by omega]

/-- The s−2 increment uses the same nodes except ones with zero transfer
coefficient; its extra endpoint is nonnegative. -/
theorem qutrit_increment_minus_two_sum (n s t : ℕ)
    (hn : s<n) (hs : 2≤s) (hst : s≤2*t) :
    let r := 2*t-s
    let N := n-s-1
    balancedCoefficient 7 n (s-2) (t:ℤ) (t:ℤ) =
      (∑ c ∈ (coreNodeIndices s r).filter (fun c => c≤s-2),
        coreParityWeight (s-2) (N+2) c (((r-c)/2)+1)) +
      if r+4≤s then coreParityWeight (s-2) (N+2) (r+2) 0 else 0 := by
  dsimp only
  let r := 2*t-s
  let N := n-s-1
  have hp : s%2=r%2 := by dsimp [r]; omega
  have hr' : 2*t-(s-2)=r+2 := by dsimp [r]; omega
  have hN : n-(s-2)-1=N+2 := by dsimp [N]; omega
  rw [qutrit_increment_parity_sum n (s-2) t (by omega) (by omega),hr',hN,
    qutrit_minus_two_support s r hs hp]
  have hd : Disjoint ((coreNodeIndices s r).filter (fun c => c≤s-2))
      (if r+4≤s then {r+2} else ∅) := by
    split_ifs with hh
    · rw [Finset.disjoint_singleton_right]
      intro h
      have := (core_node_mem ..).1 (Finset.mem_filter.mp h).1
      omega
    · simp
  rw [Finset.sum_union hd]
  change _ = (∑ c ∈ (coreNodeIndices s r).filter (fun c => c≤s-2),
      coreParityWeight (s-2) (N+2) c ((r-c)/2+1)) +
      if r+4≤s then coreParityWeight (s-2) (N+2) (r+2) 0 else 0
  congr 1
  · apply Finset.sum_congr rfl
    intro c hc
    have := (core_node_mem ..).1 (Finset.mem_filter.mp hc).1
    rw [show (r+2-c)/2=(r-c)/2+1 by omega]
  · split_ifs <;> simp

#print axioms qutrit_increment_parity_sum
#print axioms qutrit_increment_minus_one_sum
#print axioms qutrit_increment_plus_one_sum
#print axioms qutrit_increment_minus_two_sum


/-- On every common edge (including e=0), the summand in the actual
s−1 increment equals the S-transfer ratio times the common edge weight. -/
theorem qutrit_minus_one_summand (s N r e : ℕ)
    (he : e ∈ coreCommonEdgeIndices s r) :
    let ρ := (r-e-1)/2
    (coreParityWeight (s-1) (N+1) e (ρ+1):ℝ) =
      (4*((s:ℝ)-e+1)*((N:ℝ)+1) / ((s:ℝ)*((ρ:ℝ)+1))) *
        (coreParityWeight s N e ρ:ℝ) := by
  dsimp only
  obtain ⟨hes,her,hodd⟩ := (core_edge_mem ..).1 he
  let ρ := (r-e-1)/2
  let m := (s-e)/2
  have hsm : e+2*m+1=s := by dsimp [m]; omega
  have h := qutrit_edge_to_minus_one e m N ρ
  dsimp only at h
  rw [hsm] at h
  change ((s:ℤ)*((ρ:ℤ)+1))*coreParityWeight (s-1) (N+1) e (ρ+1) =
    8*((m:ℤ)+1)*((N:ℤ)+1)*coreParityWeight s N e ρ at h
  have hR : ((s:ℝ)*((ρ:ℝ)+1))*(coreParityWeight (s-1) (N+1) e (ρ+1):ℝ) =
      8*((m:ℝ)+1)*((N:ℝ)+1)*(coreParityWeight s N e ρ:ℝ) := by exact_mod_cast h
  have hmR : (s:ℝ)=(e:ℝ)+2*(m:ℝ)+1 := by exact_mod_cast hsm.symm
  have hsp : 0<(s:ℝ) := by exact_mod_cast (show 0<s by omega)
  have hden : (s:ℝ)*((ρ:ℝ)+1) ≠ 0 := by positivity
  change (coreParityWeight (s-1) (N+1) e (ρ+1):ℝ) = _
  rw [div_mul_eq_mul_div,eq_div_iff hden]
  rw [show 4*((s:ℝ)-e+1)=8*((m:ℝ)+1) by linarith only [hmR]]
  simpa only [mul_comm ((s:ℝ)*((ρ:ℝ)+1))] using hR

/-- The manuscript's actual s−1 increment written using the common edge
weights and the precise endpoint, not an abstract finite-sum premise. -/
theorem qutrit_increment_minus_one_ratio (n s t : ℕ)
    (hn : s<n) (hs : 1≤s) (hr : 1≤2*t-s) :
    let r := 2*t-s
    let N := n-s-1
    (balancedCoefficient 7 n (s-1) (t:ℤ) (t:ℤ):ℝ) =
      (∑ e ∈ coreCommonEdgeIndices s r,
        let ρ := (r-e-1)/2
        (4*((s:ℝ)-e+1)*((N:ℝ)+1) / ((s:ℝ)*((ρ:ℝ)+1))) *
          (coreParityWeight s N e ρ:ℝ)) +
      if r+2≤s then (coreParityWeight (s-1) (N+1) (r+1) 0:ℝ) else 0 := by
  dsimp only
  rw [qutrit_increment_minus_one_sum n s t hn hs hr]
  push_cast
  congr 1
  · exact Finset.sum_congr rfl (fun e he => qutrit_minus_one_summand _ _ _ e he)

#print axioms qutrit_increment_minus_one_ratio

/-- Common summands in the s+1 increment are transported by the
second opposite-parity ratio. -/
theorem qutrit_plus_one_summand (s N r e : ℕ)
    (he : e ∈ coreCommonEdgeIndices s r)
    (hN : 1≤N) (hρ : (r-e-1)/2≤N) :
    let ρ := (r-e-1)/2
    (coreParityWeight (s+1) (N-1) e ρ:ℝ) =
      (2*((s:ℝ)+1)*((N:ℝ)-ρ) / ((N:ℝ)*((s:ℝ)-e+1))) *
        (coreParityWeight s N e ρ:ℝ) := by
  dsimp only
  obtain ⟨hes,her,hodd⟩ := (core_edge_mem ..).1 he
  let ρ := (r-e-1)/2
  let m := (s-e)/2
  have hsm : e+2*m+1=s := by dsimp [m]; omega
  have hNs : N-1+1=N := by omega
  have h := qutrit_edge_to_plus_one e m (N-1) ρ (by rwa [hNs])
  dsimp only at h
  rw [hsm,hNs] at h
  have hNZ : ((N-1:ℕ):ℤ)+1=(N:ℤ) := by exact_mod_cast hNs
  rw [hNZ] at h
  change ((N:ℤ)*(2*(m:ℤ)+2))*coreParityWeight (s+1) (N-1) e ρ =
    2*((s:ℤ)+1)*((N:ℤ)-ρ)*coreParityWeight s N e ρ at h
  have hR : ((N:ℝ)*(2*(m:ℝ)+2))*(coreParityWeight (s+1) (N-1) e ρ:ℝ) =
      2*((s:ℝ)+1)*((N:ℝ)-ρ)*(coreParityWeight s N e ρ:ℝ) := by exact_mod_cast h
  have hmR : (s:ℝ)=(e:ℝ)+2*(m:ℝ)+1 := by exact_mod_cast hsm.symm
  have hNp : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  change (coreParityWeight (s+1) (N-1) e ρ:ℝ) = _
  rw [show (s:ℝ)-e+1=2*(m:ℝ)+2 by linarith only [hmR]]
  have hden : (N:ℝ)*(2*(m:ℝ)+2) ≠ 0 := by positivity
  rw [div_mul_eq_mul_div,eq_div_iff hden]
  simpa only [mul_comm ((N:ℝ)*(2*(m:ℝ)+2))] using hR

/-- Apply the s+1 ratio to the actual adjacent increment, with no
premise on its combinatorial decomposition. -/
theorem qutrit_increment_plus_one_ratio (n s t : ℕ)
    (hn : 2*t+2≤n) (hs : 1≤s) (hr : 1≤2*t-s) :
    let r := 2*t-s
    let N := n-s-1
    (balancedCoefficient 7 n (s+1) (t:ℤ) (t:ℤ):ℝ) =
      (∑ e ∈ coreCommonEdgeIndices s r,
        let ρ := (r-e-1)/2
        (2*((s:ℝ)+1)*((N:ℝ)-ρ) / ((N:ℝ)*((s:ℝ)-e+1))) *
          (coreParityWeight s N e ρ:ℝ)) +
      if s+2≤r then (coreParityWeight (s+1) (N-1) (s+1) ((r-s-2)/2):ℝ) else 0 := by
  dsimp only
  rw [qutrit_increment_plus_one_sum n s t (by omega) hs hr]
  push_cast
  congr 1
  apply Finset.sum_congr rfl
  intro e he
  exact qutrit_plus_one_summand _ _ _ e he (by omega) (by omega)

#print axioms qutrit_increment_plus_one_ratio

/-- The common s−2 summand is transported by the balanced ratio. -/
theorem qutrit_minus_two_summand (s N r c : ℕ)
    (hc : c ∈ (coreNodeIndices s r).filter (fun c => c≤s-2))
    (hs : 2≤s) (hρ : (r-c)/2≤N) :
    let ρ := (r-c)/2
    (coreParityWeight (s-2) (N+2) c (ρ+1):ℝ) =
      (2*((s:ℝ)-c)^2*((N:ℝ)+1)*((N:ℝ)+2) /
        ((s:ℝ)*((s:ℝ)-1)*((ρ:ℝ)+1)*((N:ℝ)-ρ+1))) *
        (coreParityWeight s N c ρ:ℝ) := by
  dsimp only
  obtain ⟨hmemb,hc2⟩ := Finset.mem_filter.mp hc
  obtain ⟨hcs,hcr,heven⟩ := (core_node_mem ..).1 hmemb
  let ρ := (r-c)/2
  let m := (s-c-2)/2
  have hsm : c+2*m+2=s := by dsimp [m]; omega
  have h := qutrit_node_to_minus_two c m N ρ (by omega)
  dsimp only at h
  rw [hsm] at h
  change ((s:ℤ)*((s:ℤ)-1)*((ρ:ℤ)+1)*((N:ℤ)-ρ+1))*coreParityWeight (s-2) (N+2) c (ρ+1) =
      8*((m:ℤ)+1)^2*((N:ℤ)+1)*((N:ℤ)+2)*coreParityWeight s N c ρ at h
  have hR : ((s:ℝ)*((s:ℝ)-1)*((ρ:ℝ)+1)*((N:ℝ)-ρ+1))*
      (coreParityWeight (s-2) (N+2) c (ρ+1):ℝ) =
      8*((m:ℝ)+1)^2*((N:ℝ)+1)*((N:ℝ)+2)*(coreParityWeight s N c ρ:ℝ) := by
    exact_mod_cast h
  have hmR : (s:ℝ)=(c:ℝ)+2*(m:ℝ)+2 := by exact_mod_cast hsm.symm
  have hsR : (2:ℝ)≤s := by exact_mod_cast hs
  have hρR : (ρ:ℝ)≤N := by exact_mod_cast hρ
  have h1 : 0<(s:ℝ)-1 := by linarith
  have h2 : 0<(N:ℝ)-ρ+1 := by linarith
  change (coreParityWeight (s-2) (N+2) c (ρ+1):ℝ) = _
  have hden : (s:ℝ)*((s:ℝ)-1)*((ρ:ℝ)+1)*((N:ℝ)-ρ+1) ≠ 0 :=
    ne_of_gt (mul_pos (mul_pos (mul_pos (by linarith) h1) (by positivity)) h2)
  rw [div_mul_eq_mul_div,eq_div_iff hden]
  rw [show 2*((s:ℝ)-c)^2=8*((m:ℝ)+1)^2 by rw [hmR]; ring]
  simpa only [mul_comm ((s:ℝ)*((s:ℝ)-1)*((ρ:ℝ)+1)*((N:ℝ)-ρ+1))] using hR

theorem qutrit_increment_minus_two_ratio (n s t : ℕ)
    (hn : 2*t+2≤n) (hs : 2≤s) (hst : s≤2*t) :
    let r := 2*t-s
    let N := n-s-1
    (balancedCoefficient 7 n (s-2) (t:ℤ) (t:ℤ):ℝ) =
      (∑ c ∈ (coreNodeIndices s r).filter (fun c => c≤s-2),
        let ρ := (r-c)/2
        (2*((s:ℝ)-c)^2*((N:ℝ)+1)*((N:ℝ)+2) /
          ((s:ℝ)*((s:ℝ)-1)*((ρ:ℝ)+1)*((N:ℝ)-ρ+1))) *
          (coreParityWeight s N c ρ:ℝ)) +
      if r+4≤s then (coreParityWeight (s-2) (N+2) (r+2) 0:ℝ) else 0 := by
  dsimp only
  rw [qutrit_increment_minus_two_sum n s t (by omega) hs hst]
  push_cast
  congr 1
  apply Finset.sum_congr rfl
  intro c hc
  exact qutrit_minus_two_summand _ _ _ c hc hs (by omega)

#print axioms qutrit_increment_minus_two_ratio
end QuantumFormalizations.HammingBound
