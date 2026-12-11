module

public import QuantumFormalizations.HammingBound.QutritFastLloyd
public import QuantumFormalizations.HammingBound.KernelVolume
public import QuantumFormalizations.HammingBound.KernelChunks
public import QuantumFormalizations.HammingBound.KernelStencil

@[expose] public section

namespace QuantumFormalizations.HammingBound

private def central (a : ℕ) := (2*a).choose a

private theorem central_cross (a : ℕ) :
    central (a+1)*(a+1)^2=central a*((2*a+1)*(2*a+2)) := by
  have h1 := Nat.choose_mul_succ_eq (2*a) a
  have h2 := Nat.choose_mul_succ_eq (2*a+1) a
  have h3 := Nat.choose_succ_right_eq (2*a+2) a
  rw [show 2*a+1-a=a+1 by omega] at h1
  rw [show 2*a+1+1=2*a+2 by omega,show 2*a+2-a=a+2 by omega] at h2
  rw [show 2*a+2-a=a+2 by omega] at h3
  unfold central
  rw [show 2*(a+1)=2*a+2 by omega]
  calc
    _ = ((2*a+2).choose (a+1)*(a+1))*(a+1) := by ring
    _ = ((2*a+2).choose a*(a+2))*(a+1) := by rw [h3]
    _ = ((2*a+1).choose a*(2*a+2))*(a+1) := by rw [←h2]
    _ = ((2*a+1).choose a*(a+1))*(2*a+2) := by ring
    _ = _ := by rw [←h1]; ring

private theorem choose_drop_two (a c : ℕ) :
    a.choose (c+2)*(c+1)*(c+2)=a.choose c*(a-c)*(a-(c+1)) := by
  calc
    _ = (a.choose (c+2)*(c+2))*(c+1) := by ring
    _ = (a.choose (c+1)*(a-(c+1)))*(c+1) := by rw [Nat.choose_succ_right_eq a (c+1)]
    _ = (a.choose (c+1)*(c+1))*(a-(c+1)) := by ring
    _ = _ := by rw [Nat.choose_succ_right_eq]

private def wTerm (s N k c j : ℕ) :=
  s.choose c*7^c*central k*(N.choose j*8^j)

private theorem wTerm_cross (N k c j : ℕ) :
    wTerm (2*k+c+2) N (k+1) c (j+1)*(49*(k+1)^2*(j+1)) =
      wTerm (2*k+c+2) N k (c+2) j*(8*(c+2)*(c+1)*(N-j)) := by
  let s := 2*k+c+2
  have hb := choose_drop_two s c
  have hcs : s-c=2*k+2 := by dsimp [s]; omega
  have hcs' : s-(c+1)=2*k+1 := by dsimp [s]; omega
  rw [hcs,hcs'] at hb
  change wTerm s N (k+1) c (j+1)*_ = wTerm s N k (c+2) j*_
  unfold wTerm
  rw [pow_succ 8 j,pow_add 7 c 2]
  calc
    _ = (s.choose c)*7^c*49*(central (k+1)*(k+1)^2)*(N.choose (j+1)*(j+1))*8^j*8 := by ring
    _ = (s.choose c)*7^c*49*(central k*((2*k+1)*(2*k+2)))*(N.choose j*(N-j))*8^j*8 := by
        rw [central_cross,Nat.choose_succ_right_eq]
    _ = (s.choose c*(2*k+2)*(2*k+1))*7^c*49*central k*(N.choose j*8^j)*(N-j)*8 := by ring
    _ = _ := by rw [←hb]; ring

open scoped BigOperators

/-- Eliminate the zero parity nodes and use the contiguous balanced index. -/
private theorem increment_balanced_sum (n t s : ℕ) (hs : s≤2*t) :
    fastIncrementUsing fastChoose 7 n s t =
      ∑ k ∈ Finset.Icc (s-t) (s/2), (wTerm s (n-s-1) k (s-2*k) (t+k-s):ℤ) := by
  classical
  unfold fastIncrementUsing
  let P := fun c : ℕ => (s-c)%2=0 ∧ c+(s-c)/2≤t
  let R := Finset.range (min s (2*t-s)+1)
  have he : (∑ c ∈ R, fastBalancedNodeUsing fastChoose 7 n s t c) =
      ∑ c ∈ R.filter P, fastBalancedNodeUsing fastChoose 7 n s t c := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro c _
    by_cases hc : P c
    · exact (if_pos hc).symm
    · have hd : ¬((s-c)%2=0 ∧ c+(s-c)/2≤t) := hc
      rw [if_neg hc]
      exact if_neg hd
  rw [he]
  refine Finset.sum_bij (fun c _ => (s-c)/2) ?_ ?_ ?_ ?_
  · intro c hc
    simp only [Finset.mem_filter,Finset.mem_range,R,P] at hc
    simp only [Finset.mem_Icc]
    omega
  · intro c hc e heq hh
    simp only [Finset.mem_filter,Finset.mem_range,R,P] at hc heq
    change (s-c)/2=(s-e)/2 at hh
    omega
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    have hm : s-2*k ∈ R.filter P := by
      simp only [Finset.mem_filter,Finset.mem_range,R,P]
      omega
    refine ⟨s-2*k,hm,?_⟩
    change (s-(s-2*k))/2=k
    omega
  · intro c hc
    simp only [Finset.mem_filter,Finset.mem_range,R,P] at hc
    have h1 : s-2*((s-c)/2)=c := by omega
    have h2 : t+(s-c)/2-s=t-c-(s-c)/2 := by omega
    have h3 : 2*((s-c)/2)=s-c := by omega
    simp only [fastBalancedNodeUsing,hc.2,if_true,wTerm,h1,h2,central,h3,
      fastChoose_eq,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    norm_num [show s-(s-c)=c by omega]

def nextBalanced (s N t k w : ℕ) : ℕ :=
  let j := t+k-s
  w*(8*(s-2*k)*(s-2*k-1)*(N-j))/(49*(k+1)^2*(j+1))

private theorem nextBalanced_eq (s N t k : ℕ) (hk : s-t≤k) (h : k<s/2) :
    nextBalanced s N t k (wTerm s N k (s-2*k) (t+k-s)) =
      wTerm s N (k+1) (s-2*(k+1)) (t+(k+1)-s) := by
  let c := s-2*(k+1)
  let j := t+k-s
  have hc : 2*k+c+2=s := by dsimp [c]; omega
  have hc' : c+2=s-2*k := by dsimp [c]; omega
  have hc'' : c+1=s-2*k-1 := by dsimp [c]; omega
  have hj : j+1=t+(k+1)-s := by dsimp [j]; omega
  have he := wTerm_cross N k c j
  rw [hc,hc',hc'',hj] at he
  unfold nextBalanced
  change _ / (49*(k+1)^2*(j+1)) = _
  rw [←he,←hj]
  apply Nat.mul_div_cancel
  exact Nat.mul_pos (by positivity) (by omega)

def balancedForward (s N t : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | m+1, k, w => w + balancedForward s N t m (k+1) (nextBalanced s N t k w)

private theorem balancedForward_eq (s N t m k : ℕ) (hk : s-t≤k)
    (hm : k+m≤s/2+1) :
    balancedForward s N t m k (wTerm s N k (s-2*k) (t+k-s)) =
      ∑ i ∈ Finset.Ico k (k+m), wTerm s N i (s-2*i) (t+i-s) := by
  induction m generalizing k with
  | zero => simp [balancedForward]
  | succ m ih =>
    by_cases he : m=0
    · subst m
      have hs : Finset.Ico k (k+1) = {k} := by ext; simp
      simp [balancedForward,hs]
    · rw [balancedForward,nextBalanced_eq s N t k hk (by omega),ih (k+1) (by omega) (by omega)]
      have hg : Finset.Ico k (k+(m+1))=insert k (Finset.Ico (k+1) (k+1+m)) := by
        ext i
        simp only [Finset.mem_Ico,Finset.mem_insert]
        omega
      rw [hg,Finset.sum_insert (by simp)]

def fastBalancedIncrement (n t s : ℕ) : ℤ :=
  let k := s-t
  let N := n-s-1
  let c := s-2*k
  let j := t+k-s
  let seed := fastChoose s c*7^c*(fastChoose (2*k) k)*(fastChoose N j*8^j)
  (balancedForward s N t (s/2+1-k) k seed : ℤ)

theorem fastBalancedIncrement_eq (n t s : ℕ) (hs : s≤2*t) :
    fastBalancedIncrement n t s=fastIncrementUsing fastChoose 7 n s t := by
  rw [increment_balanced_sum n t s hs]
  unfold fastBalancedIncrement
  simp only [fastChoose_eq]
  change (↑(balancedForward s (n-s-1) t (s/2+1-(s-t)) (s-t)
    (wTerm s (n-s-1) (s-t) (s-2*(s-t)) (t+(s-t)-s))) : ℤ) = _
  rw [balancedForward_eq _ _ _ _ _ (by omega) (by omega),Nat.cast_sum]
  congr 1
  ext i
  simp only [Finset.mem_Icc,Finset.mem_Ico]
  omega

def balancedSuffix (n t : ℕ) : ℕ → List ℤ
  | 0 => [0]
  | r+1 =>
    let L := balancedSuffix n t r
    (fastBalancedIncrement n t (2*t-r) + L.headD 0)::L

private theorem balancedSuffix_eq (n t j : ℕ) :
    balancedSuffix n t j=fastOverlapSuffixUsing fastChoose 7 n t j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [balancedSuffix,fastOverlapSuffixUsing,ih,
      fastBalancedIncrement_eq n t (2*t-j) (by omega)]

def balancedOverlap (n t j : ℕ) : ℤ → ℤ :=
  let O := (balancedSuffix n t (2*t+1-j)).toArray
  fun r => if 0≤r ∧ r≤(n:ℤ) then O[r.toNat-j]?.getD 0 else 0

private theorem balancedOverlap_eq (n t j : ℕ) :
    balancedOverlap n t j=trimmedOverlapUsing fastChoose n t j := by
  unfold balancedOverlap trimmedOverlapUsing
  rw [balancedSuffix_eq]

def balancedCachedDefect (n t j : ℕ) : ℕ → ℤ :=
  let O := balancedOverlap n t j
  let V : ℤ := fastBinomialVolume 8 n t
  let L := fastLloydRow n t
  fun s => 9*((n:ℤ)-(s:ℤ))*(9*(s:ℤ)+(n:ℤ)+7*(t:ℤ)-1)*(L[s]?.getD 0)^2-
    V*fastQutritGammaNine n t O (s:ℤ)

private theorem balancedCachedDefect_eq (n t j s : ℕ)
    (ht : 1≤t) (hn : 2*t≤n) (hs : s≤2*t) :
    balancedCachedDefect n t j s=trimmedDefectUsing fastChoose n t j s := by
  unfold balancedCachedDefect trimmedDefectUsing fastQutritDefectWith
  simp only [fastLloydRow_eq n t s ht hn hs,balancedOverlap_eq]

def balancedCheckRadius (t : ℕ) : Bool :=
  (List.range (5*t+2)).all (fun n => if bridgeValid t n then
    let eval := balancedCachedDefect n t (finiteBridgeStart t)
    (List.range (2*t+1)).all (fun s => if finiteShellValid t s then decide (0≤eval s) else true)
    else true)

private theorem balancedCheckRadius_eq (t : ℕ) :
    balancedCheckRadius t=finiteQutritCheckRadius t := by
  rw [←trimmedCheckRadius_eq,←trimmedCheckRadiusUsing_eq]
  unfold balancedCheckRadius trimmedCheckRadiusUsing
  congr 1
  funext n
  split
  · rename_i hn
    dsimp only
    congr 1
    funext s
    split
    · rename_i hs
      unfold bridgeValid at hn
      unfold finiteShellValid at hs
      rw [balancedCachedDefect_eq _ _ _ _ (by omega) (by omega) hs.2.1]
    · rfl
  · rfl

def balancedFiniteCheckBlock (start len : ℕ) : Bool :=
  (List.range len).all (fun i => balancedCheckRadius (start+i))

theorem balancedFiniteCheckBlock_eq (start len : ℕ) :
    balancedFiniteCheckBlock start len=finiteQutritCheckBlock start len := by
  unfold balancedFiniteCheckBlock finiteQutritCheckBlock
  simp only [balancedCheckRadius_eq]

#print axioms QuantumFormalizations.HammingBound.balancedFiniteCheckBlock_eq
#print axioms QuantumFormalizations.HammingBound.fastBalancedIncrement_eq
#print axioms QuantumFormalizations.HammingBound.increment_balanced_sum
#print axioms QuantumFormalizations.HammingBound.wTerm_cross
end QuantumFormalizations.HammingBound

namespace QuantumFormalizations.HammingBound

/-- Allocate the overlap table as data, before creating the shell predicate.
A partially applied function returning the same overlaps need not share them. -/
@[noinline] def sharedBalancedOverlapTable (n t start : ℕ) : Array ℤ :=
  (balancedSuffix n t (2*t+1-start)).toArray

def sharedBalancedOverlapGet (n start : ℕ) (O : Array ℤ) (r : ℤ) : ℤ :=
  if 0≤r ∧ r≤(n:ℤ) then O[r.toNat-start]?.getD 0 else 0

def sharedBalancedCheckLength (t n : ℕ) : Bool :=
    let j := finiteBridgeStart t
    let O := sharedBalancedOverlapTable n t j
    let V : ℤ := fastBinomialVolume 8 n t
    let L := fastLloydRow n t
    (List.range (2*t+1)).all (fun s => if finiteShellValid t s then
      decide (0≤9*((n:ℤ)-(s:ℤ))*(9*(s:ℤ)+(n:ℤ)+7*(t:ℤ)-1)*(L[s]?.getD 0)^2-
        V*fastQutritGammaNine n t (sharedBalancedOverlapGet n j O) (s:ℤ))
      else true)

def sharedBalancedCheckRadius (t : ℕ) : Bool :=
  (List.range (5*t+2)).all (fun n => if bridgeValid t n then
    sharedBalancedCheckLength t n else true)

theorem sharedBalancedCheckRadius_eq (t : ℕ) :
    sharedBalancedCheckRadius t = finiteQutritCheckRadius t := by
  rw [← balancedCheckRadius_eq]
  rfl

def fastGammaFive (n t : ℕ) (C : ℤ → ℤ) (s : ℤ) : ℤ :=
  let h := 8*(n:ℤ)+7*(t:ℤ)-1
  let c := (n:ℤ)*(9*(n:ℤ)+7*(t:ℤ)-1)
  let b := (n:ℤ)-s
  (-s*(s-1)*C (s-2)+s*(h-7*(2*s-1))*C (s-1)+
    (c+7*s*h-8*s*(b+1)-49*s^2-8*b*(s+1))*C s+
    8*b*(h-7*(2*s+1))*C (s+1)-64*b*(b-1)*C (s+2))

private theorem fastGammaFive_eq (n t : ℕ) (C : ℤ → ℤ) (s : ℤ) :
    fastGammaFive n t C s = fastQutritGammaNine n t C s :=
  (HammingKernelStencil.gammaFivePoint (n:ℤ) _ _ s C).symm

def seededBalancedCheckLength (t n : ℕ) (u : HammingKernelLength.RowSeed) : Bool :=
  let j := finiteBridgeStart t
  let O := sharedBalancedOverlapTable n t j
  let L := seededLloydRow n t u
  (List.range (2*t+1)).all (fun s => if finiteShellValid t s then
    decide (0≤9*((n:ℤ)-(s:ℤ))*(9*(s:ℤ)+(n:ℤ)+7*(t:ℤ)-1)*(L[s]?.getD 0)^2-
      (u.vol:ℤ)*fastGammaFive n t (sharedBalancedOverlapGet n j O) (s:ℤ))
    else true)

private theorem seededBalancedCheckLength_eq (t n : ℕ) (ht : 1≤t) (hn : 1≤n) :
    seededBalancedCheckLength t n (HammingKernelLength.rowSeed 8 n t) =
      sharedBalancedCheckLength t n := by
  unfold seededBalancedCheckLength sharedBalancedCheckLength
  rw [seededLloydRow_eq n t hn ht]
  have hv : (HammingKernelLength.rowSeed 8 n t).vol = fastBinomialVolume 8 n t := by
    simp only [HammingKernelLength.rowSeed, HammingKernelLength.volume,
      HammingKernelLength.weight, fastBinomialVolume_eq, binomialVolume, binomialWeight]
  simp only [hv, fastGammaFive_eq]

def firstRowSeed (n t : ℕ) : HammingKernelLength.RowSeed :=
  ⟨HammingKernelVolume.volumeLoop 8 n (t+1) 0 1,
     fastChoose n t * 8^t, fastChoose (n-1) t * 8^t⟩

private theorem firstRowSeed_eq (n t : ℕ) :
    firstRowSeed n t = HammingKernelLength.rowSeed 8 n t := by
  unfold firstRowSeed HammingKernelLength.rowSeed HammingKernelLength.volume
  rw [HammingKernelVolume.volume_eq, fastChoose_eq, fastChoose_eq]
  rfl

def optimizedBalancedCheckRadius (t : ℕ) : Bool :=
  if t = 0 then sharedBalancedCheckRadius t else
    let n := HammingKernelChunks.firstBridge t
    HammingKernelLength.checkRows 8 t (seededBalancedCheckLength t)
      (HammingKernelChunks.countBridge t) n (firstRowSeed n t)

private theorem optimizedBalancedCheckRadius_eq (t : ℕ) :
    optimizedBalancedCheckRadius t = sharedBalancedCheckRadius t := by
  unfold optimizedBalancedCheckRadius
  split
  · rfl
  · rename_i ht
    dsimp only
    have htn : t ≤ HammingKernelChunks.firstBridge t := by
      unfold HammingKernelChunks.firstBridge
      omega
    rw [firstRowSeed_eq, HammingKernelLength.checkRows_exact _ _ _ _ htn]
    have h := HammingKernelChunks.tightBridge_eq (sharedBalancedCheckLength t) t
    change sharedBalancedCheckRadius t = _ at h
    rw [h]
    unfold HammingKernelChunks.checkInterval
    apply congrArg ((List.range _).all)
    funext i
    exact seededBalancedCheckLength_eq t _ (by omega) (by omega)

def sharedBalancedCheckBlock (start len : ℕ) : Bool :=
  (List.range len).all (fun i => optimizedBalancedCheckRadius (start+i))

theorem sharedBalancedCheckBlock_eq (start len : ℕ) :
    sharedBalancedCheckBlock start len = finiteQutritCheckBlock start len := by
  unfold sharedBalancedCheckBlock finiteQutritCheckBlock
  simp only [optimizedBalancedCheckRadius_eq, sharedBalancedCheckRadius_eq]

#print axioms sharedBalancedCheckBlock_eq
end QuantumFormalizations.HammingBound
