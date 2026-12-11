module

public import QuantumFormalizations.HammingBound.BinaryCritical
public import QuantumFormalizations.HammingBound.JacobiCoefficients

@[expose] public section

namespace QuantumFormalizations.HammingBound

open scoped BigOperators

/-- Charge each ordinary edge half to its neighboring nodes; the only
extra term is the left boundary edge. -/
theorem binary_charge_sum (n : ℕ) (D E : ℕ → ℝ) (A G H T : ℝ)
    (hD : ∀ i, 0 ≤ D i) (hG : 0 ≤ G)
    (hedge : ∀ i<n, E i ≤ (G/2)*(D i+D (i+1)))
    (hload : A+G≤T) (hboundary : A+G/2+H≤T) :
    A*(∑ i ∈ Finset.range (n+1), D i) +
      (∑ i ∈ Finset.range n, E i)+H*D 0 ≤ T*(∑ i ∈ Finset.range (n+1), D i) := by
  let S := ∑ i ∈ Finset.range (n+1), D i
  have hs := Finset.sum_range_succ D n
  have hs' := Finset.sum_range_succ' D n
  have hsum : (∑ i ∈ Finset.range n, (D i+D (i+1))) = 2*S-D 0-D n := by
    rw [Finset.sum_add_distrib]
    dsimp [S]
    linarith only [hs,hs']
  have he : (∑ i ∈ Finset.range n, E i)≤(G/2)*(2*S-D 0-D n) := by
    rw [←hsum,Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => hedge i (Finset.mem_range.mp hi)
  have h₀ : D 0 ≤ S := by
    dsimp [S]
    exact Finset.single_le_sum (fun i _ => hD i) (by simp)
  have h₁ := mul_nonneg (sub_nonneg.mpr hload) (sub_nonneg.mpr h₀)
  have h₂ := mul_nonneg (sub_nonneg.mpr hboundary) (hD 0)
  have h₃ := mul_nonneg (show 0≤G/2 by positivity) (hD n)
  change A*S+_+H*D 0≤T*S
  nlinarith only [he,h₁,h₂,h₃]

/-- AM--GM transfer of an ordinary-edge bound to its two adjacent nodes. -/
theorem binary_charge_AMGM (D E G u v : ℝ) (hD : 0≤D) (hE : 0≤E)
    (hG : 0≤G) (h₁ : u≤v) (h₂ : v≤G*Real.sqrt D*Real.sqrt E) :
    u≤(G/2)*(D+E) := by
  have hq : 2*(Real.sqrt D*Real.sqrt E)≤D+E := by
    nlinarith only [sq_nonneg (Real.sqrt D-Real.sqrt E), Real.sq_sqrt hD, Real.sq_sqrt hE]
  have hp := mul_le_mul_of_nonneg_left hq hG
  nlinarith only [h₁,h₂,hp]

/-- Apply the half-charge argument to the exact quaternary intersection
sums, keeping separate tail bounds for nodes, ordinary edges and edge zero. -/
theorem binary_actual_charge (N s t : ℕ)
    (η ηE η0 H T : ℝ) (hs : s ≤ 2*t) (hN : 2*t-s ≤ N)
    (hη : 0 ≤ η) (hη1 : η < 1) (hE : 0 ≤ ηE) (hE1 : ηE < 1)
    (h0 : 0 ≤ η0) (h01 : η0 < 1) (hH : 0 ≤ H)
    (hnode : ∀ c : ℕ, c ≤ min s (2*t-s) → (s-c)%2=0 →
        tailZeta 3 N (t-c-(s-c)/2) ≤ η)
    (hedge : ∀ c : ℕ, 1 ≤ c → c ≤ min s (2*t-s) → (s-c)%2=1 →
        tailZeta 3 N (t-c-((s-c+1)/2)) ≤ ηE)
    (hzero : s%2=1 → tailZeta 3 N (t-((s+1)/2)) ≤ η0)
    (hleft : s%2=1 → jacobiLocalB η0 (1+3*η0)/((s:ℝ)+1) ≤ H)
    (hload : jacobiLocalA η (1+3*η)+jacobiLocalB ηE (1+3*ηE)*Real.sqrt (2*η) ≤ T)
    (hboundary : jacobiLocalA η (1+3*η)+jacobiLocalB ηE (1+3*ηE)*Real.sqrt (2*η)/2+H ≤ T) :
    (overlapAt 2 (N+s+1) s (t:ℤ) (t:ℤ):ℝ) ≤
      T*(balancedCoefficient 2 (N+s+1) s (t:ℤ) (t:ℤ):ℝ) := by
  let n := jacobiCount s t
  let e := s%2
  let D (j : ℕ) : ℝ := balancedNode 2 (N+s+1) s t (2*j+e)
  let f := localContribution 2 N s t
  let A := jacobiLocalA η (1+3*η)
  let B := jacobiLocalB ηE (1+3*ηE)
  let G := B*Real.sqrt (2*η)
  have hD (j : ℕ) : 0 ≤ D j := jacobiNode_nonneg _ _ _ _ _
  have hB : 0≤B := by dsimp [B,jacobiLocalB]; positivity
  have hG : 0≤G := by dsimp [G]; positivity
  have hnodes (j : ℕ) (hj : j≤n) : f (2*j+e)≤A*D j := by
    let c := 2*j+e
    let m := (s-c)/2
    have hc : c≤min s (2*t-s) := jacobiCount_node_le s t j hs hj
    have hpar : s=c+2*m := by dsimp [m,c,e] at *; omega
    have hz := hnode c hc (by omega)
    change tailZeta 3 N (t-c-m) ≤ η at hz
    exact jacobiNode_contribution_bound 2 N s t c m η (1+3*η) hpar
      (by omega) (by omega) hη hη1 hz (by norm_num; linarith)
  have hedgeL (c : ℕ) (hc : c≤min s (2*t-s)) (ho : (s-c)%2=1)
      (u : ℝ) (hu : 0≤u) (hu1 : u<1)
      (hz : tailZeta 3 N (t-c-((s-c+1)/2)) ≤ u) :
      f c≤jacobiLocalB u (1+3*u)*jacobiEdgeWeight 2 N s t c := by
    let m := (s-c)/2
    have hpar : s=c+2*m+1 := by dsimp [m]; omega
    rw [show (s-c+1)/2=m+1 by dsimp [m]; omega] at hz
    exact jacobiEdge_contribution_bound 2 N s t c m u (1+3*u) hpar
      (by omega) (by omega) hu hu1 hz (by norm_num; linarith)
  have hedges (j : ℕ) (hj : j<n) : f (2*j+e+1) ≤ (G/2)*(D j+D (j+1)) := by
    let i := 2*j+e
    have hb := jacobiCount_node_le s t (j+1) hs (show j+1≤n by omega)
    have hi : i+2≤min s (2*t-s) := by dsimp [i,e] at *; omega
    have hp : (s-i)%2=0 := by dsimp [i,e]; omega
    have ho : (s-(i+1))%2=1 := by omega
    have hgeom := jacobiOrdinaryEdge_geom 2 N s t i hi hp (by omega)
        η hη (hnode i (by omega) hp)
    have hstep : 2*(j+1)+e=i+2 := by dsimp [i]; omega
    have hgeom' : jacobiEdgeWeight 2 N s t (i+1) ≤
        Real.sqrt (((i:ℝ)+2)/((i:ℝ)+1))*Real.sqrt η*Real.sqrt (D j)*Real.sqrt (D (j+1)) := by
      dsimp only [D]
      rw [hstep]
      exact hgeom
    have hsq : Real.sqrt (((i:ℝ)+2)/((i:ℝ)+1)) ≤ Real.sqrt 2 := by
      apply Real.sqrt_le_sqrt
      exact (div_le_iff₀ (by positivity)).2 (by linarith [Nat.cast_nonneg (α:=ℝ) i])
    have hprod := mul_le_mul_of_nonneg_left hgeom' hB
    have hsqrt : Real.sqrt 2*Real.sqrt η=Real.sqrt (2*η) := (Real.sqrt_mul (by norm_num) _).symm
    have hweight : B*jacobiEdgeWeight 2 N s t (i+1) ≤
        G*Real.sqrt (D j)*Real.sqrt (D (j+1)) := by
      refine hprod.trans ?_
      have hh := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg η))
          (Real.sqrt_nonneg (D j))) (Real.sqrt_nonneg (D (j+1)))
      have hh' := mul_le_mul_of_nonneg_left hh hB
      dsimp [G]
      rw [←hsqrt]
      convert hh' using 1 <;> ring
    apply binary_charge_AMGM (D j) (D (j+1)) G _ _ (hD _) (hD _) hG
    · exact hedgeL (i+1) (by omega) ho ηE hE hE1 (hedge (i+1) (by omega) (by omega) ho)
    · exact hweight
  have hboundary' : (if e=1 then f 0 else 0) ≤ H*D 0 := by
    by_cases ho : e=1
    · rw [if_pos ho]
      have ht := hzero ho
      have hble := hedgeL 0 (by omega) (by simpa using ho) η0 h0 h01 (by simpa using ht)
      rw [jacobiOddBoundary_weight 2 N s t ho hs (by decide)] at hble
      dsimp only [D]
      rw [show 2*0+e=1 by omega]
      have hh := mul_le_mul_of_nonneg_right (hleft ho) (jacobiNode_nonneg 2 (N+s+1) s t 1)
      refine le_trans hble ?_
      convert hh using 1
      push_cast
      field_simp
      <;> ring
    · rw [if_neg ho]
      exact mul_nonneg hH (hD 0)
  have hdiag : (∑ j ∈ Finset.range (n+1), f (2*j+e))≤A*(∑ j ∈ Finset.range (n+1),D j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun j hj => hnodes j (by have h := Finset.mem_range.mp hj; omega))
  have hchain := binary_charge_sum n D (fun j => f (2*j+e+1)) A G H T
    hD hG hedges hload hboundary
  rw [overlap_jacobi_parity 2 N s t hs,increment_jacobi_parity 2 N s t hs]
  change (∑ j ∈ Finset.range (n+1), f (2*j+e)) +
      (∑ j ∈ Finset.range n, f (2*j+e+1)) + (if e=1 then f 0 else 0) ≤
      T*(∑ j ∈ Finset.range (n+1),D j)
  linarith only [hdiag,hboundary',hchain]

#print axioms binary_actual_charge
#print axioms binary_charge_sum
#print axioms binary_charge_AMGM
end QuantumFormalizations.HammingBound
