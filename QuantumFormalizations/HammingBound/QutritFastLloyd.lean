module

public import QuantumFormalizations.HammingBound.QutritPascalMemo
public import Mathlib.Algebra.Polynomial.Derivative
public import QuantumFormalizations.HammingBound.KernelLength

@[expose] public section

namespace QuantumFormalizations.HammingBound
open Polynomial

private noncomputable def lloydPoly (k : ℕ) : List Bool → Polynomial ℤ
  | [] => 1
  | b::xs => (1+C (nonzeroWeight k b)*X)*lloydPoly k xs

private theorem lloydPoly_coeff (k : ℕ) (xs : List Bool) (t : ℕ) :
    (lloydPoly k xs).coeff t = shellResponse k xs (t:ℤ) := by
  induction xs generalizing t with
  | nil =>
    cases t with
    | zero => simp [lloydPoly,shellResponse_nil]
    | succ t => simp [lloydPoly,shellResponse_nil,coeff_one,show (t:ℤ)+1≠0 by omega]
  | cons b xs ih =>
    rw [lloydPoly,shellResponse_cons,add_mul,one_mul,mul_assoc,coeff_add,coeff_C_mul,ih]
    cases t with
    | zero =>
      rw [coeff_X_mul_zero]
      simp [shellResponse_neg k xs (-1) (by omega)]
    | succ t =>
      rw [coeff_X_mul,ih]
      push_cast
      simp

private noncomputable def KP (k u m : ℕ) : Polynomial ℤ :=
  (1+C ((k:ℤ)+1)*X)^u*(1-X)^m

private theorem marked_replicate (k m : ℕ) :
    lloydPoly k (List.replicate m true) = (1-X)^m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ,lloydPoly,ih,pow_succ']
    simp [nonzeroWeight,sub_eq_add_neg]

private theorem KP_coeff (k u m t : ℕ) :
    (KP k u m).coeff t = krawtchoukAt k (u+m) m (t:ℤ) := by
  have he : lloydPoly k (List.replicate m true ++ List.replicate u false)=KP k u m := by
    have h (b : Bool) (r : ℕ) (xs : List Bool) :
        lloydPoly k (List.replicate r b ++ xs) =
          (1+C (nonzeroWeight k b)*X)^r * lloydPoly k xs := by
      induction r with
      | zero => simp
      | succ r ih => rw [List.replicate_succ,List.cons_append,lloydPoly,ih,pow_succ',mul_assoc]
    rw [h,show List.replicate u false = List.replicate u false ++ [] by simp,h,lloydPoly]
    simp [KP,nonzeroWeight,sub_eq_add_neg]
    ring
  rw [←he,lloydPoly_coeff]
  simp only [krawtchoukAt,lloydAt,shellResponse,distanceMask,Nat.add_sub_cancel_right]

private theorem KP_clear (k u m : ℕ) :
    KP k (u+1) m = (1+C ((k:ℤ)+1)*X)*KP k u m := by
  simp [KP,pow_succ']; ring

private theorem KP_mark (k u m : ℕ) :
    KP k u (m+1) = (1-X)*KP k u m := by
  simp [KP,pow_succ']; ring

private theorem KP_deriv (k u m : ℕ) :
    (KP k u m).derivative =
      C ((u:ℤ)*((k:ℤ)+1))*KP k (u-1) m - C (m:ℤ)*KP k u (m-1) := by
  unfold KP
  rw [derivative_mul,derivative_pow,derivative_pow]
  simp [derivative_add,derivative_sub,derivative_mul]
  ring

private theorem KP_eigen_succ (k u m : ℕ) :
    let N := (u:ℤ)+(m:ℤ)+2
    C ((m:ℤ)+1)*KP k (u+2) m +
      C ((k:ℤ)*((m:ℤ)+1))*KP k (u+1) (m+1) +
      C (((k:ℤ)+1)*((u:ℤ)+1))*KP k u (m+2) =
      C (((k:ℤ)+1)*N)*KP k (u+1) (m+1) -
        C ((k:ℤ)+2)*X*(KP k (u+1) (m+1)).derivative := by
  dsimp
  rw [KP_deriv]
  simp only [Nat.add_sub_cancel,Nat.cast_succ]
  simp only [show u+2=(u+1)+1 from rfl,show m+2=(m+1)+1 from rfl]
  simp only [KP_clear, KP_mark]
  simp only [show (2:ℤ)=1+1 by decide,map_add,map_mul,map_one]
  push_cast
  ring

private theorem KP_eigen_zero (k u : ℕ) :
    C (((k:ℤ)+1)*((u:ℤ)+1))*KP k u 1 =
      C (((k:ℤ)+1)*((u:ℤ)+1))*KP k (u+1) 0 -
        C ((k:ℤ)+2)*X*(KP k (u+1) 0).derivative := by
  rw [KP_deriv]
  simp only [Nat.add_sub_cancel,Nat.cast_zero,Nat.cast_succ,C_0,zero_mul,sub_zero]
  rw [show (1:ℕ)=0+1 from rfl,KP_mark,KP_clear]
  simp only [show (2:ℤ)=1+1 by decide,map_add,map_mul,map_one]
  ring

private theorem coeff_CXderiv (p : Polynomial ℤ) (a : ℤ) (t : ℕ) :
    ((C a * X) * p.derivative).coeff t = a*(t:ℤ)*p.coeff t := by
  rw [mul_assoc, coeff_C_mul]
  cases t with
  | zero => simp
  | succ t =>
    rw [coeff_X_mul,coeff_derivative]
    push_cast
    ring

/-- Radial eigenfunction recurrence, valid before the final site. -/
theorem krawtchoukAt_radial_step (k n s t : ℕ) (hs : s<n) :
    ((k:ℤ)+1)*((n:ℤ)-(s:ℤ))*krawtchoukAt k n (s+1) (t:ℤ) =
      (((k:ℤ)+1)*(n:ℤ)-((k:ℤ)+2)*(t:ℤ)-(k:ℤ)*(s:ℤ))*
        krawtchoukAt k n s (t:ℤ) - (s:ℤ)*krawtchoukAt k n (s-1) (t:ℤ) := by
  cases s with
  | zero =>
    obtain ⟨u,rfl⟩ : ∃ u, n=u+1 := ⟨n-1, by omega⟩
    have h := congrArg (fun p : Polynomial ℤ => p.coeff t) (KP_eigen_zero k u)
    simp only [coeff_C_mul,coeff_sub,coeff_CXderiv,KP_coeff] at h
    simp only [Nat.add_zero] at h
    simp only [Nat.zero_add,Nat.sub_zero,Nat.cast_zero,zero_mul,sub_zero,Nat.cast_succ]
    linear_combination h
  | succ s =>
    obtain ⟨u,rfl⟩ : ∃ u, n=u+s+2 := ⟨n-s-2,by omega⟩
    have h := congrArg (fun p : Polynomial ℤ => p.coeff t) (KP_eigen_succ k u s)
    try dsimp only at h
    simp only [coeff_add,coeff_C_mul,coeff_sub,coeff_CXderiv,KP_coeff] at h
    rw [show u+2+s=u+s+2 by omega,show u+1+(s+1)=u+s+2 by omega] at h
    simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_succ,Nat.cast_ofNat]
    rw [show s+1+1=s+2 by omega]
    rw [show u+(s+2)=u+s+2 by omega] at h
    linear_combination h

def lloydRadialUpdate (n t s : ℕ) (L Lprev : ℤ) : ℤ :=
  ((8*((n:ℤ)-1)-9*(t:ℤ)-7*((s:ℤ)-1))*L-((s:ℤ)-1)*Lprev)/
    (8*((n:ℤ)-(s:ℤ)))

private theorem lloydRadialUpdate_eq (n t s : ℕ) (h0 : 1≤s) (hn : s<n) :
    lloydRadialUpdate n t s (lloydAt 7 n s (t:ℤ)) (lloydAt 7 n (s-1) (t:ℤ)) =
      lloydAt 7 n (s+1) (t:ℤ) := by
  obtain ⟨x,rfl⟩ : ∃ x, s=x+1 := ⟨s-1,by omega⟩
  obtain ⟨N,rfl⟩ : ∃ N, n=N+1 := ⟨n-1,by omega⟩
  have h := krawtchoukAt_radial_step 7 N x t (by omega)
  rw [←lloydAt_shift,←lloydAt_shift] at h
  rw [show (x:ℤ)=((x:ℤ)+1)-1 by ring] at h
  by_cases hz : x=0
  · subst x
    simp only [Nat.zero_add,Nat.add_sub_cancel,Nat.cast_zero,zero_mul,sub_zero] at *
    rw [←lloydAt_shift] at h
    unfold lloydRadialUpdate
    push_cast
    have he : 8*((N:ℤ)+1-1)*lloydAt 7 (N+1) 2 (t:ℤ) =
        (8*((N:ℤ)+1-1)-9*t-7*(1-1))*lloydAt 7 (N+1) 1 (t:ℤ) -
          (1-1)*lloydAt 7 (N+1) 0 (t:ℤ) := by linear_combination h
    rw [show (1:ℤ)-1=0 by decide] at he
    simp only [mul_zero] at he
    rw [←he,mul_comm,Int.mul_ediv_cancel]
    omega
  · have hprev : x-1+1=x := by omega
    rw [←lloydAt_shift,hprev] at h
    unfold lloydRadialUpdate
    push_cast
    have he :
        8*((N:ℤ)+1-((x:ℤ)+1))*lloydAt 7 (N+1) (x+1+1) (t:ℤ) =
        (8*((N:ℤ)+1-1)-9*t-7*((x:ℤ)+1-1))*lloydAt 7 (N+1) (x+1) (t:ℤ) -
          ((x:ℤ)+1-1)*lloydAt 7 (N+1) x (t:ℤ) := by linear_combination h
    rw [←he,mul_comm,Int.mul_ediv_cancel]
    omega

def fastLloydRev (n t : ℕ) : ℕ → List ℤ
  | 0 => [fastLloyd 7 n 1 t, fastLloyd 7 n 0 t]
  | j+1 =>
    let L := fastLloydRev n t j
    lloydRadialUpdate n t (j+1) (L[0]?.getD 0) (L[1]?.getD 0)::L

private theorem fastLloydRev_length (n t j : ℕ) :
    (fastLloydRev n t j).length=j+2 := by
  induction j with
  | zero => rfl
  | succ j ih => simp [fastLloydRev,ih]

private theorem fastLloydRev_eq (n t j i : ℕ) (hj : j+1≤n) (hi : i≤j+1) :
    (fastLloydRev n t j)[i]?.getD 0 = lloydAt 7 n (j+1-i) (t:ℤ) := by
  induction j generalizing i with
  | zero =>
    interval_cases i
    · exact fastLloyd_eq 7 n 1 t (by omega)
    · exact fastLloyd_eq 7 n 0 t (by omega)
  | succ j ih =>
    cases i with
    | zero =>
      simp only [fastLloydRev,List.getElem?_cons_zero,Option.getD_some,Nat.sub_zero]
      rw [ih 0 (by omega) (by omega),ih 1 (by omega) (by omega),Nat.sub_zero]
      exact lloydRadialUpdate_eq n t (j+1) (by omega) (by omega)
    | succ i =>
      simp only [fastLloydRev,List.getElem?_cons_succ]
      rw [ih i (by omega) (by omega)]
      congr 1 <;> omega

def fastLloydRow (n t : ℕ) : Array ℤ :=
  (fastLloydRev n t (2*t-1)).reverse.toArray

theorem fastLloydRow_eq (n t s : ℕ) (ht : 1≤t) (hn : 2*t≤n) (hs : s≤2*t) :
    (fastLloydRow n t)[s]?.getD 0 = fastLloyd 7 n s t := by
  rw [fastLloyd_eq _ _ _ _ (by omega)]
  unfold fastLloydRow
  rw [List.getElem?_toArray,List.getElem?_reverse (by rw [fastLloydRev_length]; omega),fastLloydRev_length]
  rw [fastLloydRev_eq _ _ _ _ (by omega) (by omega)]
  congr 1
  omega

/-- The same Lloyd recurrence with supplied values for shells zero and one. -/
def seededLloydRev (n t : ℕ) (zero one : ℤ) : ℕ → List ℤ
  | 0 => [one, zero]
  | j+1 =>
    let L := seededLloydRev n t zero one j
    lloydRadialUpdate n t (j+1) (L[0]?.getD 0) (L[1]?.getD 0)::L

private theorem seededLloydRev_eq (n t j : ℕ) (zero one : ℤ)
    (hz : zero = fastLloyd 7 n 0 t) (ho : one = fastLloyd 7 n 1 t) :
    seededLloydRev n t zero one j = fastLloydRev n t j := by
  subst zero
  subst one
  induction j with
  | zero => rfl
  | succ j ih => simp only [seededLloydRev, fastLloydRev, ih]

/-- The seeded row uses the ball volume and the preceding length's top-shell weight. -/
def seededLloydRow (n t : ℕ) (u : HammingKernelLength.RowSeed) : Array ℤ :=
  (seededLloydRev n t u.vol u.prevEdge (2*t-1)).reverse.toArray

private theorem fastLloyd_at_zero (n t : ℕ) :
    fastLloyd 7 n 0 t = (HammingKernelLength.volume 8 n t : ℤ) := by
  simp [fastLloyd, fastBinomialVolume_eq, binomialVolume, binomialWeight,
    HammingKernelLength.volume, HammingKernelLength.weight]

private theorem fastLloyd_at_one (n t : ℕ) (hn : 1 ≤ n) (ht : 1 ≤ t) :
    fastLloyd 7 n 1 t = (HammingKernelLength.weight 8 (n-1) t : ℤ) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  rw [fastLloyd_eq 7 _ _ _ (by omega), lloydAt_one]
  have hs : (↑(t + 1) : ℤ) - 1 = (t : ℤ) := by omega
  rw [hs]
  simpa [HammingKernelLength.weight, binomialWeight] using aligned_weight_int 7 n t

theorem seededLloydRow_eq (n t : ℕ) (hn : 1 ≤ n) (ht : 1 ≤ t) :
    seededLloydRow n t (HammingKernelLength.rowSeed 8 n t) = fastLloydRow n t := by
  unfold seededLloydRow fastLloydRow
  simp only [HammingKernelLength.rowSeed]
  rw [seededLloydRev_eq _ _ _ _ _
    (fastLloyd_at_zero n t).symm (fastLloyd_at_one n t hn ht).symm]

def roundedDefect (C : ℕ→ℕ→ℕ) (n t j : ℕ) : ℕ → ℤ :=
  let O := trimmedOverlapUsing C n t j
  let V : ℤ := fastBinomialVolume 8 n t
  let L := fastLloydRow n t
  fun s => 9*((n:ℤ)-(s:ℤ))*(9*(s:ℤ)+(n:ℤ)+7*(t:ℤ)-1)*(L[s]?.getD 0)^2-
    V*fastQutritGammaNine n t O (s:ℤ)

private theorem roundedDefect_eq (C : ℕ→ℕ→ℕ) (n t j s : ℕ)
    (ht : 1≤t) (hn : 2*t≤n) (hs : s≤2*t) :
    roundedDefect C n t j s=trimmedDefectUsing C n t j s := by
  unfold roundedDefect trimmedDefectUsing fastQutritDefectWith
  simp only [fastLloydRow_eq n t s ht hn hs]

def roundedCheckRadius (C : ℕ→ℕ→ℕ) (t : ℕ) : Bool :=
  (List.range (5*t+2)).all (fun n => if bridgeValid t n then
    let eval := roundedDefect C n t (finiteBridgeStart t)
    (List.range (2*t+1)).all (fun s => if finiteShellValid t s then decide (0≤eval s) else true)
    else true)

private theorem roundedCheckRadius_eq (C : ℕ→ℕ→ℕ) (t : ℕ) :
    roundedCheckRadius C t=trimmedCheckRadiusUsing C t := by
  unfold roundedCheckRadius trimmedCheckRadiusUsing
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
      rw [roundedDefect_eq _ _ _ _ _ (by omega) (by omega) hs.2.1]
    · rfl
  · rfl

def roundedFiniteCheckBlock (start len : ℕ) : Bool :=
  let N := 5*(start+len)+2
  let J := 2*(start+len)+1
  let A := pascalMemo J N
  (List.range len).all (fun i => roundedCheckRadius (memoChoose N J A) (start+i))

theorem roundedFiniteCheckBlock_eq (start len : ℕ) :
    roundedFiniteCheckBlock start len=finiteQutritCheckBlock start len := by
  rw [←memoFiniteCheckBlock_eq]
  unfold roundedFiniteCheckBlock memoFiniteCheckBlock
  simp only [roundedCheckRadius_eq]

#print axioms QuantumFormalizations.HammingBound.roundedFiniteCheckBlock_eq
#print axioms QuantumFormalizations.HammingBound.fastLloydRow_eq
#print axioms QuantumFormalizations.HammingBound.krawtchoukAt_radial_step
#print axioms QuantumFormalizations.HammingBound.KP_eigen_succ
end QuantumFormalizations.HammingBound
