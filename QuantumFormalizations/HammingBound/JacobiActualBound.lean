module

public import QuantumFormalizations.HammingBound.JacobiCoefficients

@[expose] public section

/-! The Jacobi chain majorant for the actual two Hamming-ball intersection. -/
namespace QuantumFormalizations.HammingBound
open scoped BigOperators

def jacobiRadius (s t c : ℕ) : ℕ := t-c-(s-c+1)/2

noncomputable def jacobiScale (η L : ℝ) : ℝ := (jacobiLocalB η L/4)*Real.sqrt (2*η)

noncomputable def jacobiBoundary (k s : ℕ) (η L : ℝ) : ℝ :=
  if s%2=1 then jacobiLocalB η L*(2/((k:ℝ)*((s:ℝ)+1))) else 0

theorem overlap_jacobi_actual_bound (k N s t : ℕ) (η L extra : ℝ)
    (hk : 0<k) (hs : s≤2*t) (hNr : 2*t-s≤N)
    (hη : 0≤η) (hη1 : η<1) (hL0 : 0≤L) (hExtra : 0≤extra)
    (hz : ∀ c≤min s (2*t-s), tailZeta (k+1) N (jacobiRadius s t c)≤η)
    (hL : ∀ c≤min s (2*t-s), 1+((k:ℝ)+1)*tailZeta (k+1) N (jacobiRadius s t c)≤L)
    (hδ : jacobiBoundary k s η L ≤ (if s%2=1 then jacobiScale η L else 0)+extra) :
    (overlapAt k (N+s+1) s (t:ℤ) (t:ℤ):ℝ) ≤
      (jacobiLocalA η L+3*jacobiScale η L+extra)*
        (balancedCoefficient k (N+s+1) s (t:ℤ) (t:ℤ):ℝ) := by
  let n := jacobiCount s t
  let e := s%2
  let D (j : ℕ) : ℝ := balancedNode k (N+s+1) s t (2*j+e)
  let f := localContribution k N s t
  let B := jacobiLocalB η L
  let A := jacobiLocalA η L
  let T := jacobiScale η L
  let δ := jacobiBoundary k s η L
  have he : e≤1 := by dsimp [e]; omega
  have hD (j : ℕ) : 0≤D j := jacobiNode_nonneg _ _ _ _ _
  have hB : 0≤B := by dsimp [B,jacobiLocalB]; positivity
  have hT : 0≤T := by dsimp [T,jacobiScale]; positivity
  have hlocal (c : ℕ) (hc : c≤min s (2*t-s)) :
      c+(s-c+1)/2≤t ∧ jacobiRadius s t c≤N := by
    unfold jacobiRadius
    omega
  have hnodes (j : ℕ) (hj : j≤n) : f (2*j+e)≤A*D j := by
    let c := 2*j+e
    let m := (s-c)/2
    have hc : c≤min s (2*t-s) := jacobiCount_node_le s t j hs hj
    have hpar : s=c+2*m := by dsimp [m,c,e] at *; omega
    have hρ : jacobiRadius s t c=t-c-m := by unfold jacobiRadius; omega
    have h := hlocal c hc
    exact jacobiNode_contribution_bound k N s t c m η L hpar (by omega) (by omega)
      hη hη1 (by simpa only [←hρ] using hz c hc) (by simpa only [←hρ] using hL c hc)
  have hedgeL (c : ℕ) (hc : c≤min s (2*t-s)) (ho : (s-c)%2=1) :
      f c≤B*jacobiEdgeWeight k N s t c := by
    let m := (s-c)/2
    have hpar : s=c+2*m+1 := by dsimp [m]; omega
    have hρ : jacobiRadius s t c=t-c-(m+1) := by unfold jacobiRadius; omega
    have h := hlocal c hc
    exact jacobiEdge_contribution_bound k N s t c m η L hpar (by omega) (by omega)
      hη hη1 (by simpa only [←hρ] using hz c hc) (by simpa only [←hρ] using hL c hc)
  have hedges (j : ℕ) (hj : j<n) :
      f (2*j+e+1) ≤ 2*T*jacobiEdgeScaled (decide (e=1)) j*
        Real.sqrt (D j)*Real.sqrt (D (j+1)) := by
    let i := 2*j+e
    have hb := jacobiCount_node_le s t (j+1) hs (show j+1≤n by omega)
    have hi : i+2≤min s (2*t-s) := by dsimp [i,e]; omega
    have hp : (s-i)%2=0 := by dsimp [i,e]; omega
    have hc : i≤min s (2*t-s) := by omega
    have hρ : jacobiRadius s t i=t-i-(s-i)/2 := by unfold jacobiRadius; omega
    have hh := jacobiOrdinaryEdge_geom k N s t i hi hp (by rw [←hρ]; exact (hlocal i hc).2)
      η hη (by simpa only [←hρ] using hz i hc)
    have hr := hedgeL (i+1) (by omega) (by omega)
    have hprod := hr.trans (mul_le_mul_of_nonneg_left hh hB)
    rw [jacobi_scaled_edge e j he]
    have hstep : 2*(j+1)+e=i+2 := by dsimp [i]; omega
    change f (i+1)≤2*T*(Real.sqrt 2*Real.sqrt (((i:ℝ)+2)/((i:ℝ)+1)))*
      Real.sqrt (D j)*Real.sqrt (D (j+1))
    unfold T jacobiScale
    rw [Real.sqrt_mul (by norm_num : 0≤(2:ℝ))]
    dsimp only [D]
    rw [hstep]
    convert hprod using 1
    change _ = jacobiLocalB η L * _
    have hsq : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
    ring_nf
    rw [hsq]
    simp only [i, Nat.mul_comm 2 j]
    ring
  have hboundary : (if e=1 then f 0 else 0) ≤ δ*D 0 := by
    by_cases ho : e=1
    · rw [if_pos ho]
      have hsodd : s%2=1 := ho
      have hbs := hedgeL 0 (by omega) (by simpa using hsodd)
      rw [jacobiOddBoundary_weight k N s t hsodd hs hk] at hbs
      dsimp [δ,jacobiBoundary,D]
      rw [if_pos hsodd]
      simp only [mul_zero,zero_add,ho]
      convert hbs using 1 <;> ring
    · rw [if_neg ho]
      dsimp [δ,jacobiBoundary]
      rw [if_neg ho,zero_mul]
  have hdiag : (∑ j ∈ Finset.range (n+1), f (2*j+e))≤A*(∑ j ∈ Finset.range (n+1),D j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun j hj => hnodes j (by have h := Finset.mem_range.mp hj; omega))
  have hd0 : D 0≤∑ j ∈ Finset.range (n+1),D j :=
    Finset.single_le_sum (fun j _ => hD j) (by simp)
  have hδ' : δ-extra≤(if decide (e=1) then T else 0) := by
    have hh : δ≤(if e=1 then T else 0)+extra := hδ
    by_cases he1 : e=1 <;> simp [he1] at hh ⊢ <;> linarith
  have hchain := jacobi_node_edge_bound (decide (e=1)) A T (δ-extra) D
    (fun j => f (2*j+e+1)) n hT hD hδ' hedges
  have hsumextra := mul_le_mul_of_nonneg_left hd0 hExtra
  rw [overlap_jacobi_parity k N s t hs,increment_jacobi_parity k N s t hs]
  change (∑ j ∈ Finset.range (n+1), f (2*j+e)) +
      (∑ j ∈ Finset.range n, f (2*j+e+1)) + (if e=1 then f 0 else 0) ≤
      (A+3*T+extra)*(∑ j ∈ Finset.range (n+1),D j)
  nlinarith only [hdiag,hboundary,hchain,hsumextra]

#print axioms QuantumFormalizations.HammingBound.overlap_jacobi_actual_bound
end QuantumFormalizations.HammingBound
