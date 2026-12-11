module

public import QuantumFormalizations.HammingBound.LPAssembly

@[expose] public section

/-! Executable exact arithmetic for the bounded qutrit bridge ranges.
The efficient tables below are proved equal to the definitions used by the
analytic and Fourier arguments. -/
namespace QuantumFormalizations.HammingBound
open scoped BigOperators

def fastChoose (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => fastChoose n j*(n-j)/(j+1)

theorem fastChoose_eq (n j : ℕ) : fastChoose n j=n.choose j := by
  induction j with
  | zero => simp [fastChoose]
  | succ j ih =>
    rw [fastChoose,ih,←Nat.choose_succ_right_eq]
    simp

def fastBinomialWeight (b n j : ℕ) : ℕ := fastChoose n j*b^j

def fastBinomialVolume (b n t : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (t+1), fastBinomialWeight b n j

theorem fastBinomialVolume_eq (b n t : ℕ) : fastBinomialVolume b n t=binomialVolume b n t := by
  simp only [fastBinomialVolume,binomialVolume,fastBinomialWeight,binomialWeight,fastChoose_eq]

def fastBalancedNode (k n s t c : ℕ) : ℤ :=
  if (s-c)%2=0 ∧ c+(s-c)/2≤t then
    (fastChoose s c:ℤ)*(k:ℤ)^c*(fastChoose (s-c) ((s-c)/2):ℤ)*
      (fastBinomialWeight (k+1) (n-s-1) (t-c-(s-c)/2):ℤ)
  else 0

def fastIncrement (k n s t : ℕ) : ℤ :=
  ∑ c ∈ Finset.range (min s (2*t-s)+1), fastBalancedNode k n s t c

theorem fastIncrement_eq (k n s t : ℕ) (hn : s<n) :
    fastIncrement k n s t=balancedCoefficient k n s (t:ℤ) (t:ℤ) := by
  let N := n-s-1
  have hN : n=N+s+1 := by dsimp [N]; omega
  conv_rhs => rw [hN,balancedCoefficient_nodes_support]
  rw [← hN]
  simp only [fastIncrement,fastBalancedNode,balancedNode,fastBinomialWeight,binomialWeight,fastChoose_eq]

def fastOverlap (k n s t : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (2*t+1-s), fastIncrement k n (s+j) t

theorem fastOverlap_eq (k n s t : ℕ) (hn : 2*t+1≤n) (hs : s≤n) :
    fastOverlap k n s t=overlapAt k n s (t:ℤ) (t:ℤ) := by
  by_cases hst : 2*t<s
  · have hzero := overlapAt_far_zero k n s t hst
    simp [fastOverlap,show 2*t+1-s=0 by omega]
    exact_mod_cast hzero.symm
  let r := 2*t+1-s
  have h (r' s' : ℕ) (he : s'+r'=2*t+1) :
      (∑ j ∈ Finset.range r', fastIncrement k n (s'+j) t) =
        overlapAt k n s' (t:ℤ) (t:ℤ) := by
    induction r' generalizing s' with
    | zero =>
      simp only [Finset.range_zero,Finset.sum_empty]
      exact_mod_cast (overlapAt_far_zero k n s' t (by omega)).symm
    | succ p ih =>
      rw [Finset.sum_range_succ']
      have heq : (∑ j ∈ Finset.range p, fastIncrement k n (s'+(j+1)) t) =
          ∑ j ∈ Finset.range p, fastIncrement k n (s'+1+j) t := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [show s'+(j+1)=s'+1+j by omega]
      rw [heq,ih (s'+1) (by omega)]
      simp only [Nat.add_zero]
      rw [fastIncrement_eq k n s' t (by omega)]
      have hdiff := overlapAt_separation_diff k n s' (t:ℤ) (t:ℤ) (by omega)
      omega
  exact h r s (by dsimp [r]; omega)

/-- Both previous degrees maintained in one pass. Integer division is
exact by the proved degree recurrence. -/
def fastKrawPair (k n s : ℕ) : ℕ → ℤ × ℤ
  | 0 => (1,0)
  | j+1 =>
    let p := fastKrawPair k n s j
    let A := ((k:ℤ)+1)*(n:ℤ)-((k:ℤ)+2)*(s:ℤ)-(k:ℤ)*(j:ℤ)
    let B := ((k:ℤ)+1)*((n:ℤ)-(j:ℤ)+1)
    ((A*p.1-B*p.2)/((j:ℤ)+1),p.1)

theorem fastKrawPair_eq (k n s j : ℕ) (hs : s≤n) :
    fastKrawPair k n s j=(krawtchoukAt k n s (j:ℤ),krawtchoukAt k n s ((j:ℤ)-1)) := by
  induction j with
  | zero =>
    change (1,0)=(shellResponse k _ 0,shellResponse k _ (0-1))
    rw [shellResponse_zero,shellResponse_neg _ _ _ (by omega)]
  | succ j ih =>
    rw [fastKrawPair,ih]
    have h := krawtchoukAt_degree k n s hs (j:ℤ)
    have hdiv :
        (((k:ℤ)+1)*(n:ℤ)-((k:ℤ)+2)*(s:ℤ)-(k:ℤ)*(j:ℤ))*
          krawtchoukAt k n s (j:ℤ)-((k:ℤ)+1)*((n:ℤ)-(j:ℤ)+1)*
          krawtchoukAt k n s ((j:ℤ)-1) =
        krawtchoukAt k n s ((j:ℤ)+1)*((j:ℤ)+1) := by
      linarith only [h]
    push_cast
    simp only [show (j:ℤ)+1-1=(j:ℤ) by omega,hdiv,Int.mul_ediv_cancel _ (by omega : (j:ℤ)+1≠0)]

def fastLloyd (k n s t : ℕ) : ℤ :=
  if s=0 then fastBinomialVolume (k+1) n t else (fastKrawPair k (n-1) (s-1) t).1

theorem fastLloyd_eq (k n s t : ℕ) (hs : s≤n) :
    fastLloyd k n s t=lloydAt k n s (t:ℤ) := by
  unfold fastLloyd
  split
  · rename_i h
    subst s
    change (fastBinomialVolume (k+1) n t:ℤ)=alignedVolume k n (t:ℤ)
    rw [fastBinomialVolume_eq,alignedVolume_eq_binomialVolume]
  · rename_i h
    rw [fastKrawPair_eq _ _ _ _ (by omega)]
    have hh := lloydAt_shift k (n-1) (s-1) (t:ℤ)
    rw [show n-1+1=n by omega,show s-1+1=s by omega] at hh
    exact hh.symm

def fastQutritOverlap (n t : ℕ) (s : ℤ) : ℤ :=
  if 0≤s ∧ s≤(n:ℤ) then fastOverlap 7 n s.toNat t else 0

theorem fastQutritOverlap_eq (n t : ℕ) (hn : 2*t+1≤n) (s : ℤ) :
    (fastQutritOverlap n t s:ℝ)=qutritRadialOverlap n t s := by
  unfold fastQutritOverlap qutritRadialOverlap
  split
  · rename_i h
    rw [fastOverlap_eq 7 n s.toNat t hn (by omega)]
  · rename_i h
    exact Int.cast_zero

def fastQutritAdj (n : ℕ) (C : ℤ → ℤ) (s : ℤ) : ℤ :=
  s*C (s-1)+7*s*C s+8*((n:ℤ)-s)*C (s+1)

private theorem fastQutritAdj_eq (n : ℕ) (C : ℤ → ℤ) (s : ℤ) :
    (fastQutritAdj n C s:ℝ)=qutritAdj n (fun r => (C r:ℝ)) s := by
  unfold fastQutritAdj qutritAdj
  push_cast
  ring

def fastQutritGammaNine (n t : ℕ) (C : ℤ → ℤ) (s : ℤ) : ℤ :=
  (n:ℤ)*(9*(n:ℤ)+7*(t:ℤ)-1)*C s+
    (8*(n:ℤ)+7*(t:ℤ)-1)*fastQutritAdj n C s-fastQutritAdj n (fastQutritAdj n C) s

def fastQutritDefectNine (n t s : ℕ) : ℤ :=
  9*((n:ℤ)-(s:ℤ))*(9*(s:ℤ)+(n:ℤ)+7*(t:ℤ)-1)*(fastLloyd 7 n s t)^2-
    (fastBinomialVolume 8 n t:ℤ)*fastQutritGammaNine n t (fastQutritOverlap n t) (s:ℤ)

theorem fastQutritDefectNine_eq (n t s : ℕ) (hn : 2*t+1≤n) (hs : s≤n) :
    (fastQutritDefectNine n t s:ℝ)=9*(qutritFilter n t s*(lloydAt 7 n s (t:ℤ):ℝ)^2-
      (alignedVolume 7 n (t:ℤ):ℝ)*qutritFiltered n t (qutritRadialOverlap n t) (s:ℤ)) := by
  unfold fastQutritDefectNine fastQutritGammaNine
  rw [fastLloyd_eq 7 n s t hs,fastBinomialVolume_eq]
  push_cast
  simp only [fastQutritOverlap_eq n t hn,fastQutritAdj_eq]
  rw [← show (alignedVolume 7 n (t:ℤ):ℝ)=(binomialVolume 8 n t:ℝ) by
    exact_mod_cast alignedVolume_eq_binomialVolume 7 n t]
  unfold qutritFiltered qutritFilter
  ring

theorem qutritDefect_of_exact_check (n t s : ℕ) (hn : 2*t+1≤n) (hs : s≤n)
    (hc : 0≤fastQutritDefectNine n t s) :
    0≤qutritFilter n t s*(lloydAt 7 n s (t:ℤ):ℝ)^2-
      (alignedVolume 7 n (t:ℤ):ℝ)*qutritFiltered n t (qutritRadialOverlap n t) (s:ℤ) := by
  have h : 0≤(fastQutritDefectNine n t s:ℝ) := by exact_mod_cast hc
  rw [fastQutritDefectNine_eq n t s hn hs] at h
  linarith

/-- Representative exact, kernel-reduced bridge test, not the full bounded
parameter set. The bulk checker must prove its own covering statement. -/
example : 0≤fastQutritDefectNine 9 2 4 := by decide

def fastOverlapSuffix (k n t : ℕ) : ℕ → List ℤ
  | 0 => [0]
  | j+1 =>
    let xs := fastOverlapSuffix k n t j
    (fastIncrement k n (2*t-j) t + xs.headD 0)::xs

private theorem fastOverlapSuffix_length (k n t j : ℕ) :
    (fastOverlapSuffix k n t j).length=j+1 := by
  induction j with
  | zero => rfl
  | succ j ih => simp [fastOverlapSuffix,ih]

theorem fastOverlapSuffix_eq (k n t r i : ℕ) (hr : r≤2*t+1) (hi : i≤r) :
    (fastOverlapSuffix k n t r)[i]?.getD 0=fastOverlap k n (2*t+1-r+i) t := by
  induction r generalizing i with
  | zero =>
    have hh : i=0 := by omega
    subst i
    simp [fastOverlapSuffix,fastOverlap]
  | succ j ih =>
    have hj : j≤2*t := by omega
    cases i with
    | zero =>
      have hhead : (fastOverlapSuffix k n t j).headD 0 =
          fastOverlap k n (2*t+1-j) t := by
        have h := ih 0 (by omega) (by omega)
        cases hl : fastOverlapSuffix k n t j with
        | nil => simpa [hl] using h
        | cons x xs => simpa [hl] using h
      simp only [fastOverlapSuffix,List.getElem?_cons_zero,Option.getD_some,Nat.add_zero]
      rw [hhead,show 2*t+1-(j+1)=2*t-j by omega]
      unfold fastOverlap
      rw [show 2*t+1-(2*t-j)=j+1 by omega,Finset.sum_range_succ']
      rw [Nat.add_zero]
      have hx : (∑ i ∈ Finset.range j, fastIncrement k n (2*t-j+(i+1)) t) =
          ∑ i ∈ Finset.range (2*t+1-(2*t+1-j)), fastIncrement k n (2*t+1-j+i) t := by
        rw [show 2*t+1-(2*t+1-j)=j by omega]
        apply Finset.sum_congr rfl
        intro i _
        congr 1
        omega
      rw [hx,add_comm]
      simp only [Nat.add_zero]
    | succ i =>
      simp only [fastOverlapSuffix,List.getElem?_cons_succ]
      rw [ih i (by omega) (by omega),show 2*t+1-(j+1)+(i+1)=2*t+1-j+i by omega]

def fastOverlapArray (k n t : ℕ) : Array ℤ :=
  (fastOverlapSuffix k n t (2*t+1)).toArray

theorem fastOverlapArray_eq (k n t i : ℕ) :
    (fastOverlapArray k n t)[i]?.getD 0=fastOverlap k n i t := by
  unfold fastOverlapArray
  by_cases hi : i≤2*t+1
  · simpa using fastOverlapSuffix_eq k n t (2*t+1) i le_rfl hi
  · have hlen : (fastOverlapSuffix k n t (2*t+1)).length ≤ i := by
      rw [fastOverlapSuffix_length]
      omega
    have hnone : (fastOverlapSuffix k n t (2*t+1))[i]?=none := List.getElem?_eq_none hlen
    simp [fastOverlap,show 2*t+1-i=0 by omega,hnone]

def fastQutritDefectWith (n t s : ℕ) (V : ℤ) (C : ℤ → ℤ) : ℤ :=
  9*((n:ℤ)-(s:ℤ))*(9*(s:ℤ)+(n:ℤ)+7*(t:ℤ)-1)*(fastLloyd 7 n s t)^2-
    V*fastQutritGammaNine n t C (s:ℤ)

def fastQutritDefectCached (n t : ℕ) : ℕ → ℤ :=
  let arr := fastOverlapArray 7 n t
  let C := fun r : ℤ => if 0≤r ∧ r≤(n:ℤ) then arr[r.toNat]?.getD 0 else 0
  let V : ℤ := fastBinomialVolume 8 n t
  fun s => fastQutritDefectWith n t s V C

theorem fastQutritDefectCached_eq (n t s : ℕ) :
    fastQutritDefectCached n t s=fastQutritDefectNine n t s := by
  unfold fastQutritDefectCached fastQutritDefectWith fastQutritDefectNine fastQutritOverlap
  simp only [fastOverlapArray_eq]

/-- The exact finite domain in the appendix of v2. The loop visits a
larger integer box but evaluates the defect only on physical bridge shells. -/
def bridgeValid (t n : ℕ) : Prop := 72*t<17*n ∧ 84*n<84+373*t
instance (t n : ℕ) : Decidable (bridgeValid t n) := by unfold bridgeValid; infer_instance

def finiteShellValid (t s : ℕ) : Prop :=
  1≤s ∧ s≤2*t ∧ (t<100 ∨ 200*(2*t-s)<29*t)
instance (t s : ℕ) : Decidable (finiteShellValid t s) := by unfold finiteShellValid; infer_instance

def finiteQutritCheckRadius (t : ℕ) : Bool :=
  (List.range (5*t+2)).all (fun n => if bridgeValid t n then
    let eval := fastQutritDefectCached n t
    (List.range (2*t+1)).all (fun s => if finiteShellValid t s then decide (0≤eval s) else true)
    else true)

theorem finiteQutritCheckRadius_sound (t n s : ℕ)
    (hn : bridgeValid t n) (hs : finiteShellValid t s)
    (hc : finiteQutritCheckRadius t = true) : 0≤fastQutritDefectNine n t s := by
  have hnb : n<5*t+2 := by unfold bridgeValid at hn; omega
  have hsb : s<2*t+1 := by unfold finiteShellValid at hs; omega
  have hh := List.all_eq_true.mp hc n (List.mem_range.mpr hnb)
  rw [if_pos hn] at hh
  have hh' := List.all_eq_true.mp hh s (List.mem_range.mpr hsb)
  rw [if_pos hs,decide_eq_true_eq,fastQutritDefectCached_eq] at hh'
  exact hh'

/-- The qutrit bridge inequality at the smallest radius. -/
theorem qutrit_finite_radius_two : finiteQutritCheckRadius 2 = true := by decide

def finiteQutritCheckBlock (start len : ℕ) : Bool :=
  (List.range len).all (fun i => finiteQutritCheckRadius (start+i))

theorem finiteQutritCheckBlock_sound (start len t : ℕ)
    (ht0 : start≤t) (ht1 : t<start+len) (h : finiteQutritCheckBlock start len = true) :
    finiteQutritCheckRadius t = true := by
  have hh := List.all_eq_true.mp h (t-start) (List.mem_range.mpr (by omega))
  rwa [Nat.add_sub_of_le ht0] at hh

/-- Check that the first complete radius agrees with the stated exact
minimum-shell value, not only its sign. -/
theorem qutrit_finite_sample_exact : fastQutritDefectNine 9 2 4=673748898 := by decide

#print axioms QuantumFormalizations.HammingBound.qutrit_finite_sample_exact
#print axioms QuantumFormalizations.HammingBound.finiteQutritCheckRadius_sound
#print axioms QuantumFormalizations.HammingBound.fastQutritDefectCached_eq
#print axioms QuantumFormalizations.HammingBound.fastQutritDefectNine_eq
#print axioms QuantumFormalizations.HammingBound.fastOverlap_eq
#print axioms QuantumFormalizations.HammingBound.fastLloyd_eq
end QuantumFormalizations.HammingBound
