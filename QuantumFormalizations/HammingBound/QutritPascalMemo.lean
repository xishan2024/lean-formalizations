module

public import QuantumFormalizations.HammingBound.QutritFiniteTail
public import Mathlib.Tactic

@[expose] public section

/-! Executable Pascal tables for the exact finite qutrit bridge. -/
namespace QuantumFormalizations.HammingBound

def pascalRow0 (J : ℕ) : Array ℕ :=
  Array.ofFn (fun j : Fin (J+1) => if j.val=0 then 1 else 0)

def pascalRowStep (J : ℕ) (a : Array ℕ) : Array ℕ :=
  Array.ofFn (fun j : Fin (J+1) =>
    if j.val=0 then 1 else a[j.val]?.getD 0+a[j.val-1]?.getD 0)

def pascalMemo (J : ℕ) : ℕ → Array (Array ℕ)
  | 0 => #[pascalRow0 J]
  | n+1 =>
    let A := pascalMemo J n
    A.push (pascalRowStep J (A[n]?.getD #[]))

def pascalRead (A : Array (Array ℕ)) (n j : ℕ) : ℕ :=
  (A[n]?.getD #[])[j]?.getD 0

theorem pascalMemo_size (J N : ℕ) : (pascalMemo J N).size=N+1 := by
  induction N with
  | zero => rfl
  | succ n ih => simp [pascalMemo,ih]

private theorem pascalRowStep_read (J : ℕ) (a : Array ℕ) (j : ℕ) (hj : j≤J) :
    (pascalRowStep J a)[j]?.getD 0=
      if j=0 then 1 else a[j]?.getD 0+a[j-1]?.getD 0 := by
  have h : j<J+1 := Nat.lt_succ_iff.mpr hj
  simp [pascalRowStep,Array.getElem?_eq_getElem,h]

theorem pascalMemo_read (J N n j : ℕ) (hn : n≤N) (hj : j≤J) :
    pascalRead (pascalMemo J N) n j=n.choose j := by
  induction N generalizing n j with
  | zero =>
    have hz : n=0 := by omega
    subst n
    have h : j<J+1 := Nat.lt_succ_iff.mpr hj
    cases j <;> simp [pascalRead,pascalMemo,pascalRow0,Array.getElem?_eq_getElem,h]
  | succ N ih =>
    by_cases hN : n≤N
    · have hb : n<(pascalMemo J N).size := by rw [pascalMemo_size]; omega
      have hb' : n≠(pascalMemo J N).size := by omega
      unfold pascalRead
      rw [pascalMemo,Array.getElem?_push]
      simpa only [if_neg hb', pascalRead] using ih n j hN hj
    · have hne : n=N+1 := by omega
      subst n
      unfold pascalRead
      rw [pascalMemo,Array.getElem?_push,pascalMemo_size,if_pos rfl,Option.getD_some]
      rw [pascalRowStep_read J _ j hj]
      cases j with
      | zero => simp
      | succ j =>
        rw [if_neg (by omega),show j+1-1=j by omega]
        change pascalRead (pascalMemo J N) N (j+1) + pascalRead (pascalMemo J N) N j = _
        rw [ih N (j+1) le_rfl hj,ih N j le_rfl (by omega),Nat.choose_succ_succ,add_comm]

def memoChoose (N J : ℕ) (A : Array (Array ℕ)) : ℕ → ℕ → ℕ :=
  fun n j => if n≤N ∧ j≤J then pascalRead A n j else fastChoose n j

theorem memoChoose_eq (N J n j : ℕ) :
    memoChoose N J (pascalMemo J N) n j=fastChoose n j := by
  unfold memoChoose
  split
  · rename_i h
    rw [pascalMemo_read J N n j h.1 h.2,fastChoose_eq]
  · rfl

open scoped BigOperators

def fastBalancedNodeUsing (C : ℕ→ℕ→ℕ) (k n s t c : ℕ) : ℤ :=
  if (s-c)%2=0 ∧ c+(s-c)/2≤t then
    (C s c:ℤ)*(k:ℤ)^c*(C (s-c) ((s-c)/2):ℤ)*
      ((C (n-s-1) (t-c-(s-c)/2)*(k+1)^(t-c-(s-c)/2):ℕ):ℤ)
  else 0

def fastIncrementUsing (C : ℕ→ℕ→ℕ) (k n s t : ℕ) : ℤ :=
  ∑ c ∈ Finset.range (min s (2*t-s)+1), fastBalancedNodeUsing C k n s t c

def fastOverlapSuffixUsing (C : ℕ→ℕ→ℕ) (k n t : ℕ) : ℕ → List ℤ
  | 0 => [0]
  | j+1 =>
    let xs := fastOverlapSuffixUsing C k n t j
    (fastIncrementUsing C k n (2*t-j) t + xs.headD 0)::xs

theorem fastOverlapSuffixUsing_eq (k n t j : ℕ) :
    fastOverlapSuffixUsing fastChoose k n t j = fastOverlapSuffix k n t j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [fastOverlapSuffixUsing,fastOverlapSuffix,ih,fastIncrementUsing,fastIncrement,
      fastBalancedNodeUsing,fastBalancedNode,fastBinomialWeight]

def trimmedOverlapUsing (C : ℕ→ℕ→ℕ) (n t j : ℕ) : ℤ → ℤ :=
  let arr := (fastOverlapSuffixUsing C 7 n t (2*t+1-j)).toArray
  fun r => if 0≤r ∧ r≤(n:ℤ) then arr[r.toNat-j]?.getD 0 else 0

theorem trimmedOverlapUsing_eq (n t j : ℕ) :
    trimmedOverlapUsing fastChoose n t j = trimmedOverlap n t j := by
  simp only [trimmedOverlapUsing,trimmedOverlap,fastOverlapSuffixUsing_eq]

def trimmedDefectUsing (C : ℕ→ℕ→ℕ) (n t j : ℕ) : ℕ → ℤ :=
  let O := trimmedOverlapUsing C n t j
  let V : ℤ := fastBinomialVolume 8 n t
  fun s => fastQutritDefectWith n t s V O

def trimmedCheckRadiusUsing (C : ℕ→ℕ→ℕ) (t : ℕ) : Bool :=
  (List.range (5*t+2)).all (fun n => if bridgeValid t n then
    let eval := trimmedDefectUsing C n t (finiteBridgeStart t)
    (List.range (2*t+1)).all (fun s => if finiteShellValid t s then decide (0≤eval s) else true)
    else true)

theorem trimmedCheckRadiusUsing_eq (t : ℕ) :
    trimmedCheckRadiusUsing fastChoose t=trimmedCheckRadius t := by
  simp only [trimmedCheckRadiusUsing,trimmedCheckRadius,trimmedDefectUsing,
    trimmedDefect,trimmedOverlapUsing_eq] <;> rfl

def memoFiniteCheckBlock (start len : ℕ) : Bool :=
  let N := 5*(start+len)+2
  let J := 2*(start+len)+1
  let A := pascalMemo J N
  (List.range len).all (fun i => trimmedCheckRadiusUsing (memoChoose N J A) (start+i))

theorem memoFiniteCheckBlock_eq (start len : ℕ) :
    memoFiniteCheckBlock start len=finiteQutritCheckBlock start len := by
  unfold memoFiniteCheckBlock
  rw [←trimmedCheckBlock_eq]
  unfold trimmedCheckBlock
  dsimp only
  have he (N J : ℕ) : memoChoose N J (pascalMemo J N)=fastChoose := by
    funext n j
    exact memoChoose_eq N J n j
  simp only [he,trimmedCheckRadiusUsing_eq]

#print axioms QuantumFormalizations.HammingBound.memoFiniteCheckBlock_eq
#print axioms QuantumFormalizations.HammingBound.memoChoose_eq
end QuantumFormalizations.HammingBound
