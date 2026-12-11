module

public import QuantumFormalizations.HammingBound.BinaryLowBounds
public import QuantumFormalizations.HammingBound.BinaryLowScalar

@[expose] public section

namespace QuantumFormalizations.HammingBound

/-- Critical charge at separation 2, on its symbolic radius range. -/
theorem binary_small_nodeEdge_2 (t : ℕ) (ht : 2≤t) : BinaryNodeEdge t 2 := by
  let N := 6*t-2-2
  let r := t-1
  let a := tailZeta 3 N r
  let W : ℝ := binomialWeight 3 N r
  let T : ℝ := t
  let C : ℝ := overlapAt 2 (6*t-1) 2 (t:ℤ) (t:ℤ)
  let I : ℝ := balancedCoefficient 2 (6*t-1) 2 (t:ℤ) (t:ℤ)
  let L := 8*T*(16*T-5*2-1)
  let D := 18*T-5*2-1
  have htR : (2:ℝ)≤T := by dsimp [T]; exact_mod_cast ht
  have hr : r≤N := by dsimp [r,N]; omega
  have hr₁ : 1≤r := by dsimp [r]; omega
  have haeq : a=(T-1)/(3*(5*T-2)) := by
    unfold a tailZeta
    have hN : N-r+1=5*t-2 := by dsimp [N,r]; omega
    rw [hN]
    dsimp [r,T]
    rw [Nat.cast_sub (by omega : 1≤t),Nat.cast_sub (by omega : 2≤5*t)]
    push_cast
    rfl
  have ha : 0≤a := by dsimp [a,tailZeta]; positivity
  have ha1 : a<1 := by rw [haeq]; apply (div_lt_iff₀ (by linarith)).2; linarith
  have hD : 0<D := by dsimp [D]; linarith
  have hL : 0<L := by dsimp [L]; apply mul_pos (by linarith); linarith
  have hW : 0≤W := by dsimp [W]; positivity
  have heN : N+2+1=6*t-1 := by dsimp [N]; omega
  have hCeq : C = 2*(alignedVolume 2 (N+1) ((t:ℤ)-1):ℝ) + 14*(alignedVolume 2 (N+1) ((t:ℤ)-2):ℝ) := by
    have hh := binary_low_overlap_exact_two N t ht
    rw [heN] at hh
    exact hh
  have hIeq : I = 2*(binomialWeight 3 N (t-1):ℝ)+4*(binomialWeight 3 N (t-2):ℝ) := by
    have hh := congrArg (fun z : ℤ => (z:ℝ)) (binary_low_increment_exact_two N t ht)
    rw [heN] at hh
    push_cast at hh
    exact hh
  have prev : (binomialWeight 3 N (t-2):ℝ)=a*W := by
    have hh := binary_previous_weight N (r-1) (by omega)
    rw [show r-1+1=r by omega,show r-1=t-2 by dsimp [r]; omega] at hh
    exact hh
  have hV (k : ℕ) (hk : k≤r) :
      (alignedVolume 2 (N+1) ((t:ℤ)-1-(k:ℤ)):ℝ)≤
        ((1+3*a)/(1-a))*a^k*W := by
    have hh := binary_volume_tail N r k hr hk ha1
    change _ ≤ ((1+3*a)/(1-a))*a^k*W at hh
    dsimp [r] at hh
    rw [Nat.cast_sub (by omega : 1≤t)] at hh
    simpa only [Nat.cast_ofNat, Nat.cast_one] using hh
  have hv0 := hV 0 (by omega)
  have hv1 := hV 1 (by omega)
  norm_num at hv0 hv1
  rw [show (t:ℤ)-1-1=(t:ℤ)-2 by omega] at hv1

  have hCn : C ≤ ((1+3*a)/(1-a))*(2+14*a+0*a^2)*W := by
    nlinarith only [hCeq,hv0,hv1]
  have hIn : (2+4*a)*W ≤ I := by
    have hWprev : (binomialWeight 3 N (t-1):ℝ)=W := rfl

    nlinarith only [hIeq,hWprev,prev]
  have hcert : ((1+3*a)/(1-a))*(2+14*a+0*a^2)/(2+4*a) ≤ D^2/L := by
    rw [haeq]
    exact binary_low_scalar_2 T htR
  have hw := binary_small_family_combine C I W D a L _ _ ha ha1 hW hD hL.le
    (by positivity) hCn hIn hcert hL
  have hz : (4*T)*(2*D-4*T)*C≤D^2*I := by
    have he : 4*T*(2*D-4*T)=L := by dsimp [L,D]; ring
    rwa [he]
  dsimp [T,D,C,I] at hz
  unfold BinaryNodeEdge
  dsimp only
  exact_mod_cast hz

/-- Critical charge at separation 3, on its symbolic radius range. -/
theorem binary_small_nodeEdge_3 (t : ℕ) (ht : 3≤t) : BinaryNodeEdge t 3 := by
  let N := 6*t-3-2
  let r := t-2
  let a := tailZeta 3 N r
  let W : ℝ := binomialWeight 3 N r
  let T : ℝ := t
  let C : ℝ := overlapAt 2 (6*t-1) 3 (t:ℤ) (t:ℤ)
  let I : ℝ := balancedCoefficient 2 (6*t-1) 3 (t:ℤ) (t:ℤ)
  let L := 8*T*(16*T-5*3-1)
  let D := 18*T-5*3-1
  have htR : (3:ℝ)≤T := by dsimp [T]; exact_mod_cast ht
  have hr : r≤N := by dsimp [r,N]; omega
  have hr₁ : 1≤r := by dsimp [r]; omega
  have haeq : a=(T-2)/(3*(5*T-2)) := by
    unfold a tailZeta
    have hN : N-r+1=5*t-2 := by dsimp [N,r]; omega
    rw [hN]
    dsimp [r,T]
    rw [Nat.cast_sub (by omega : 2≤t),Nat.cast_sub (by omega : 2≤5*t)]
    push_cast
    rfl
  have ha : 0≤a := by dsimp [a,tailZeta]; positivity
  have ha1 : a<1 := by rw [haeq]; apply (div_lt_iff₀ (by linarith)).2; linarith
  have hD : 0<D := by dsimp [D]; linarith
  have hL : 0<L := by dsimp [L]; apply mul_pos (by linarith); linarith
  have hW : 0≤W := by dsimp [W]; positivity
  have heN : N+3+1=6*t-1 := by dsimp [N]; omega
  have hCeq : C = 18*(alignedVolume 2 (N+1) ((t:ℤ)-2):ℝ) + 46*(alignedVolume 2 (N+1) ((t:ℤ)-3):ℝ) := by
    have hh := binary_low_overlap_exact_three N t ht
    rw [heN] at hh
    exact hh
  have hIeq : I = 12*(binomialWeight 3 N (t-2):ℝ)+8*(binomialWeight 3 N (t-3):ℝ) := by
    have hh := congrArg (fun z : ℤ => (z:ℝ)) (binary_low_increment_exact_three N t ht)
    rw [heN] at hh
    push_cast at hh
    exact hh
  have prev : (binomialWeight 3 N (t-3):ℝ)=a*W := by
    have hh := binary_previous_weight N (r-1) (by omega)
    rw [show r-1+1=r by omega,show r-1=t-3 by dsimp [r]; omega] at hh
    exact hh
  have hV (k : ℕ) (hk : k≤r) :
      (alignedVolume 2 (N+1) ((t:ℤ)-2-(k:ℤ)):ℝ)≤
        ((1+3*a)/(1-a))*a^k*W := by
    have hh := binary_volume_tail N r k hr hk ha1
    change _ ≤ ((1+3*a)/(1-a))*a^k*W at hh
    dsimp [r] at hh
    rw [Nat.cast_sub (by omega : 2≤t)] at hh
    simpa only [Nat.cast_ofNat] using hh
  have hv0 := hV 0 (by omega)
  have hv1 := hV 1 (by omega)
  norm_num at hv0 hv1
  rw [show (t:ℤ)-2-1=(t:ℤ)-3 by omega] at hv1

  have hCn : C ≤ ((1+3*a)/(1-a))*(18+46*a+0*a^2)*W := by
    nlinarith only [hCeq,hv0,hv1]
  have hIn : (12+8*a)*W ≤ I := by
    have hWprev : (binomialWeight 3 N (t-2):ℝ)=W := rfl

    nlinarith only [hIeq,hWprev,prev]
  have hcert : ((1+3*a)/(1-a))*(18+46*a+0*a^2)/(12+8*a) ≤ D^2/L := by
    rw [haeq]
    exact binary_low_scalar_3 T htR
  have hw := binary_small_family_combine C I W D a L _ _ ha ha1 hW hD hL.le
    (by positivity) hCn hIn hcert hL
  have hz : (4*T)*(2*D-4*T)*C≤D^2*I := by
    have he : 4*T*(2*D-4*T)=L := by dsimp [L,D]; ring
    rwa [he]
  dsimp [T,D,C,I] at hz
  unfold BinaryNodeEdge
  dsimp only
  exact_mod_cast hz

/-- Critical charge at separation 5, on its symbolic radius range. -/
theorem binary_small_nodeEdge_5 (t : ℕ) (ht : 5≤t) : BinaryNodeEdge t 5 := by
  let N := 6*t-5-2
  let r := t-3
  let a := tailZeta 3 N r
  let W : ℝ := binomialWeight 3 N r
  let T : ℝ := t
  let C : ℝ := overlapAt 2 (6*t-1) 5 (t:ℤ) (t:ℤ)
  let I : ℝ := balancedCoefficient 2 (6*t-1) 5 (t:ℤ) (t:ℤ)
  let L := 8*T*(16*T-5*5-1)
  let D := 18*T-5*5-1
  have htR : (5:ℝ)≤T := by dsimp [T]; exact_mod_cast ht
  have hr : r≤N := by dsimp [r,N]; omega
  have hr₁ : 1≤r := by dsimp [r]; omega
  have haeq : a=(T-3)/(3*(5*T-3)) := by
    unfold a tailZeta
    have hN : N-r+1=5*t-3 := by dsimp [N,r]; omega
    rw [hN]
    dsimp [r,T]
    rw [Nat.cast_sub (by omega : 3≤t),Nat.cast_sub (by omega : 3≤5*t)]
    push_cast
    rfl
  have ha : 0≤a := by dsimp [a,tailZeta]; positivity
  have ha1 : a<1 := by rw [haeq]; apply (div_lt_iff₀ (by linarith)).2; linarith
  have hD : 0<D := by dsimp [D]; linarith
  have hL : 0<L := by dsimp [L]; apply mul_pos (by linarith); linarith
  have hW : 0≤W := by dsimp [W]; positivity
  have heN : N+5+1=6*t-1 := by dsimp [N]; omega
  have hCeq : C = 80*(alignedVolume 2 (N+1) ((t:ℤ)-3):ℝ) + 490*(alignedVolume 2 (N+1) ((t:ℤ)-4):ℝ) + 454*(alignedVolume 2 (N+1) ((t:ℤ)-5):ℝ) := by
    have hh := binary_low_overlap_exact_five N t ht
    rw [heN] at hh
    exact hh
  have hIeq : I = 60*(binomialWeight 3 N (t-3):ℝ)+160*(binomialWeight 3 N (t-4):ℝ)+32*(binomialWeight 3 N (t-5):ℝ) := by
    have hh := congrArg (fun z : ℤ => (z:ℝ)) (binary_low_increment_exact_five N t ht)
    rw [heN] at hh
    push_cast at hh
    exact hh
  have prev : (binomialWeight 3 N (t-4):ℝ)=a*W := by
    have hh := binary_previous_weight N (r-1) (by omega)
    rw [show r-1+1=r by omega,show r-1=t-4 by dsimp [r]; omega] at hh
    exact hh
  have hV (k : ℕ) (hk : k≤r) :
      (alignedVolume 2 (N+1) ((t:ℤ)-3-(k:ℤ)):ℝ)≤
        ((1+3*a)/(1-a))*a^k*W := by
    have hh := binary_volume_tail N r k hr hk ha1
    change _ ≤ ((1+3*a)/(1-a))*a^k*W at hh
    dsimp [r] at hh
    rw [Nat.cast_sub (by omega : 3≤t)] at hh
    simpa only [Nat.cast_ofNat] using hh
  have hv0 := hV 0 (by omega)
  have hv1 := hV 1 (by omega)
  norm_num at hv0 hv1
  rw [show (t:ℤ)-3-1=(t:ℤ)-4 by omega] at hv1
  have hv2 := hV 2 (by dsimp [r]; omega)
  norm_num at hv2
  rw [show (t:ℤ)-3-2=(t:ℤ)-5 by omega] at hv2
  have hCn : C ≤ ((1+3*a)/(1-a))*(80+490*a+454*a^2)*W := by
    nlinarith only [hCeq,hv0,hv1,hv2]
  have hIn : (60+160*a)*W ≤ I := by
    have hWprev : (binomialWeight 3 N (t-3):ℝ)=W := rfl
    have hp : 0≤(binomialWeight 3 N (t-5):ℝ) := by positivity
    nlinarith only [hIeq,hWprev,prev,hp]
  have hcert : ((1+3*a)/(1-a))*(80+490*a+454*a^2)/(60+160*a) ≤ D^2/L := by
    rw [haeq]
    exact binary_low_scalar_5 T htR
  have hw := binary_small_family_combine C I W D a L _ _ ha ha1 hW hD hL.le
    (by positivity) hCn hIn hcert hL
  have hz : (4*T)*(2*D-4*T)*C≤D^2*I := by
    have he : 4*T*(2*D-4*T)=L := by dsimp [L,D]; ring
    rwa [he]
  dsimp [T,D,C,I] at hz
  unfold BinaryNodeEdge
  dsimp only
  exact_mod_cast hz

#print axioms binary_small_nodeEdge_2
#print axioms binary_small_nodeEdge_3
#print axioms binary_small_nodeEdge_5
end QuantumFormalizations.HammingBound
