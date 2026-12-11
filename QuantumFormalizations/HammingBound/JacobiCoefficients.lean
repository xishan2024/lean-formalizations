module

public import QuantumFormalizations.HammingBound.JacobiParity

@[expose] public section

/-! Apply the local tail bound directly to the actual intersection contributions. -/
namespace QuantumFormalizations.HammingBound

noncomputable def jacobiLocalA (η L : ℝ) : ℝ := L*(1+η)/(1-η)^2
noncomputable def jacobiLocalB (η L : ℝ) : ℝ := 2*L/(1-η)^2

noncomputable def jacobiEdgeWeight (k N s t e : ℕ) : ℝ :=
  (s.choose e:ℝ)*(k:ℝ)^e*((s-e).choose ((s-e)/2):ℝ)*
    (binomialWeight (k+1) N (t-e-(s-e+1)/2):ℝ)

theorem jacobiNode_contribution_bound (k N s t c m : ℕ) (η L : ℝ)
    (hpar : s=c+2*m) (ht : c+m≤t) (hN : t-c-m≤N)
    (hη : 0≤η) (hη1 : η<1)
    (hz : tailZeta (k+1) N (t-c-m)≤η)
    (hL : 1+((k:ℝ)+1)*tailZeta (k+1) N (t-c-m)≤L) :
    localContribution k N s t c ≤
      jacobiLocalA η L*(balancedNode k (N+s+1) s t c:ℝ) := by
  have hd : 0<1-η := by linarith
  have hm : s-c=2*m := by omega
  have hL0 : 0≤L := le_trans (by unfold tailZeta; positivity) hL
  have hlocal := localOverlapInner_bound k N (2*m) c t η L
  simp only [show (2*m+1)/2=m by omega,show 2*m/2=m by omega] at hlocal
  specialize hlocal ht hN hη hη1 hz hL
  have hgeom := imbalanceSum_even_bound η m hη hη1
  have hnon : 0≤((2*m).choose m:ℝ)*(binomialWeight (k+1) N (t-c-m):ℝ)*(L/(1-η)) :=
    mul_nonneg (by positivity) (div_nonneg hL0 hd.le)
  have hb := hlocal.trans (mul_le_mul_of_nonneg_left hgeom hnon)
  unfold localContribution balancedNode
  rw [hm,show (2*m)%2=0 by omega,show 2*m/2=m by omega,if_pos ⟨rfl,ht⟩,
    show N+s+1-s-1=N by omega]
  push_cast
  have hmul := mul_le_mul_of_nonneg_left hb (show 0≤(s.choose c:ℝ)*(k:ℝ)^c by positivity)
  convert hmul using 1
  unfold jacobiLocalA
  field_simp [hd.ne']

theorem jacobiEdge_contribution_bound (k N s t e m : ℕ) (η L : ℝ)
    (hpar : s=e+2*m+1) (ht : e+m+1≤t) (hN : t-e-(m+1)≤N)
    (hη : 0≤η) (hη1 : η<1)
    (hz : tailZeta (k+1) N (t-e-(m+1))≤η)
    (hL : 1+((k:ℝ)+1)*tailZeta (k+1) N (t-e-(m+1))≤L) :
    localContribution k N s t e ≤ jacobiLocalB η L*jacobiEdgeWeight k N s t e := by
  have hd : 0<1-η := by linarith
  have hm : s-e=2*m+1 := by omega
  have hL0 : 0≤L := le_trans (by unfold tailZeta; positivity) hL
  have hlocal := localOverlapInner_bound k N (2*m+1) e t η L
  simp only [show (2*m+1+1)/2=m+1 by omega,show (2*m+1)/2=m by omega] at hlocal
  specialize hlocal (by omega) hN hη hη1 hz hL
  have hgeom := imbalanceSum_odd_bound η m hη hη1
  have hnon : 0≤((2*m+1).choose m:ℝ)*(binomialWeight (k+1) N (t-e-(m+1)):ℝ)*(L/(1-η)) :=
    mul_nonneg (by positivity) (div_nonneg hL0 hd.le)
  have hb := hlocal.trans (mul_le_mul_of_nonneg_left hgeom hnon)
  unfold localContribution jacobiEdgeWeight
  rw [hm,show (2*m+1+1)/2=m+1 by omega,show (2*m+1)/2=m by omega]
  have hmul := mul_le_mul_of_nonneg_left hb (show 0≤(s.choose e:ℝ)*(k:ℝ)^e by positivity)
  convert hmul using 1
  unfold jacobiLocalB
  field_simp [hd.ne']

theorem jacobiOrdinaryEdge_square (k N s t i : ℕ) (hi : i+2≤min s (2*t-s))
    (hp : (s-i)%2=0) :
    let w := jacobiEdgeWeight k N s t (i+1)
    let dL := (balancedNode k (N+s+1) s t i:ℝ)
    let dR := (balancedNode k (N+s+1) s t (i+2):ℝ)
    ((i:ℝ)+1)*((k:ℝ)+1)*((N-(t-i-(s-i)/2-1):ℕ):ℝ)*w^2 =
      ((i:ℝ)+2)*((t-i-(s-i)/2:ℕ):ℝ)*dL*dR := by
  let m := (s-i-2)/2
  let ρ := t-i-(s-i)/2-1
  have hsi : s=i+2*m+2 := by dsimp [m]; omega
  have hzL : t-i-(s-i)/2=ρ+1 := by dsimp [ρ]; omega
  have hzR : t-(i+2)-(s-(i+2))/2=ρ := by dsimp [ρ]; omega
  have hzE : t-(i+1)-(s-(i+1)+1)/2=ρ := by dsimp [ρ]; omega
  have hL : i+(s-i)/2≤t := by omega
  have hR : i+2+(s-(i+2))/2≤t := by omega
  have hpR : (s-(i+2))%2=0 := by omega
  have h := edge_ratio_cleared k N i m ρ
  dsimp only at h
  rw [← hsi] at h
  unfold typeWeight at h
  have hreal := congrArg (fun x : ℤ => (x:ℝ)) h
  push_cast at hreal
  clear h
  dsimp only
  unfold balancedNode jacobiEdgeWeight
  rw [if_pos ⟨hp,hL⟩,if_pos ⟨hpR,hR⟩,show N+s+1-s-1=N by omega,
    hzL,hzR,hzE]
  push_cast
  convert hreal using 1 <;> ring

theorem jacobiNode_nonneg (k n s t c : ℕ) : 0≤(balancedNode k n s t c:ℝ) := by
  unfold balancedNode
  split <;> push_cast <;> positivity

theorem jacobiOrdinaryEdge_geom (k N s t i : ℕ) (hi : i+2≤min s (2*t-s))
    (hp : (s-i)%2=0) (hN : t-i-(s-i)/2≤N) (η : ℝ) (hη : 0≤η)
    (hz : tailZeta (k+1) N (t-i-(s-i)/2)≤η) :
    jacobiEdgeWeight k N s t (i+1) ≤
      Real.sqrt (((i:ℝ)+2)/((i:ℝ)+1))*Real.sqrt η*
        Real.sqrt (balancedNode k (N+s+1) s t i:ℝ)*
        Real.sqrt (balancedNode k (N+s+1) s t (i+2):ℝ) := by
  let l := t-i-(s-i)/2
  have hl : 0<l := by dsimp [l]; omega
  let a : ℝ := (i:ℝ)+1
  let b : ℝ := (i:ℝ)+2
  let F : ℝ := ((k:ℝ)+1)*(((N-l:ℕ):ℝ)+1)
  let DL : ℝ := balancedNode k (N+s+1) s t i
  let DR : ℝ := balancedNode k (N+s+1) s t (i+2)
  let W := jacobiEdgeWeight k N s t (i+1)
  have hF : 0<F := by dsimp [F]; positivity
  have ha : 0<a := by dsimp [a]; positivity
  have hb : 0≤b := by dsimp [b]; positivity
  have hDL : 0≤DL := jacobiNode_nonneg _ _ _ _ _
  have hDR : 0≤DR := jacobiNode_nonneg _ _ _ _ _
  have hW : 0≤W := by unfold W jacobiEdgeWeight; positivity
  have hh := jacobiOrdinaryEdge_square k N s t i hi hp
  dsimp only at hh
  change a*((k:ℝ)+1)*((N-(l-1):ℕ):ℝ)*W^2=b*(l:ℝ)*DL*DR at hh
  have he : N-(l-1)=N-l+1 := by omega
  rw [he] at hh
  push_cast at hh
  change (l:ℝ)/(((k+1:ℕ):ℝ)*((N-l+1:ℕ):ℝ)) ≤ η at hz
  push_cast at hz
  change (l:ℝ)/F≤η at hz
  have hz' := (div_le_iff₀ hF).mp hz
  have h1 := mul_le_mul_of_nonneg_right hz' (show 0≤b*DL*DR by positivity)
  have hsq : W^2≤(b/a)*η*DL*DR := by
    apply le_of_mul_le_mul_left _ (mul_pos ha hF)
    have hr : (a*F)*((b/a)*η*DL*DR)=η*F*(b*DL*DR) := by field_simp [ha.ne']<;> ring
    rw [hr]
    dsimp [F] at *
    nlinarith only [h1,hh]
  have hprod : 0≤Real.sqrt (b/a)*Real.sqrt η*Real.sqrt DL*Real.sqrt DR := by positivity
  change W≤Real.sqrt (b/a)*Real.sqrt η*Real.sqrt DL*Real.sqrt DR
  rw [← sq_le_sq₀ hW hprod]
  simpa only [mul_pow,Real.sq_sqrt (div_nonneg hb ha.le),Real.sq_sqrt hη,
    Real.sq_sqrt hDL,Real.sq_sqrt hDR] using hsq

/-- Exact one-sided weight (S69), on the actual balanced node. -/
theorem jacobiOddBoundary_weight (k N s t : ℕ) (hs : s%2=1) (ht : s≤2*t)
    (hk : 0<k) :
    jacobiEdgeWeight k N s t 0 =
      (2/((k:ℝ)*((s:ℝ)+1)))*(balancedNode k (N+s+1) s t 1:ℝ) := by
  let m := s/2
  have h : s=2*m+1 := by dsimp [m]; omega
  have hkR : (0:ℝ)<k := by exact_mod_cast hk
  have hc : ((m:ℝ)+1)*((2*m+1).choose m:ℝ) =
      (2*(m:ℝ)+1)*((2*m).choose m:ℝ) := by exact_mod_cast central_odd_cast m
  rw [h]
  unfold jacobiEdgeWeight balancedNode
  simp only [Nat.choose_zero_right,Nat.choose_one_right,Nat.sub_zero,pow_zero,pow_one,
    Nat.cast_one,one_mul,show (2*m+1+1)/2=m+1 by omega,show (2*m+1)/2=m by omega,
    show 2*m+1-1=2*m by omega,show (2*m)%2=0 by omega,show 2*m/2=m by omega]
  rw [if_pos ⟨trivial,by omega⟩,show N+(2*m+1)+1-(2*m+1)-1=N by omega,
    show t-1-m=t-(m+1) by omega]
  push_cast
  have hm : 0<(m:ℝ)+1 := by positivity
  have hhpos : 0<2*(m:ℝ)+1+1 := by positivity
  field_simp [hkR.ne',hm.ne',hhpos.ne']
  linear_combination 2*(binomialWeight (k+1) N (t-(m+1)):ℝ)*hc

theorem jacobi_scaled_edge (e j : ℕ) (he : e≤1) :
    jacobiEdgeScaled (decide (e=1)) j =
      Real.sqrt 2 * Real.sqrt ((((2*j+e:ℕ):ℝ)+2)/(((2*j+e:ℕ):ℝ)+1)) := by
  rcases (show e=0 ∨ e=1 by omega) with rfl | rfl
  · simp only [jacobiEdgeScaled,decide_eq_false (by decide : ¬ (0:ℕ)=1),Bool.false_eq_true,if_false,evenEdgeScaled]
    rw [← Real.sqrt_mul (by norm_num : 0≤(2:ℝ))]
    push_cast
    congr 1
    ring
  · simp only [jacobiEdgeScaled,decide_true,if_true,oddEdgeScaled]
    rw [← Real.sqrt_mul (by norm_num : 0≤(2:ℝ))]
    push_cast
    congr 1
    ring

#print axioms QuantumFormalizations.HammingBound.jacobiOrdinaryEdge_geom
#print axioms QuantumFormalizations.HammingBound.jacobiOddBoundary_weight
#print axioms QuantumFormalizations.HammingBound.jacobiNode_contribution_bound
#print axioms QuantumFormalizations.HammingBound.jacobiEdge_contribution_bound
end QuantumFormalizations.HammingBound
