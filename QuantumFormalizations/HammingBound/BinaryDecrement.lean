module

public import QuantumFormalizations.HammingBound.BinaryLloyd
public import QuantumFormalizations.HammingBound.CriticalLloyd
public import QuantumFormalizations.HammingBound.KrawtchoukPolynomial
public import Mathlib.Algebra.Polynomial.Derivative

@[expose] public section

namespace QuantumFormalizations.HammingBound

open Polynomial

private noncomputable def sameLetter : ℤ[X] := 1 + C 3 * X
private noncomputable def differentLetter : ℤ[X] := 1 - X

private theorem binary_derivative_shift (u v : ℕ) :
    derivative (differentLetter^(u+1)*sameLetter^(v+1)) =
      C (3*((v:ℤ)+1)-((u:ℤ)+1))*(differentLetter^(u+1)*sameLetter^v)
      - C (4*((u:ℤ)+1))*(X*(differentLetter^u*sameLetter^v)) := by
  have hd : derivative differentLetter = -1 := by simp [differentLetter]
  have hs : derivative sameLetter = C 3 := by simp [sameLetter, derivative_C_mul_X]
  rw [derivative_mul,derivative_pow_succ,derivative_pow_succ,hd,hs]
  simp only [Nat.cast_add,Nat.cast_one,C_sub,C_add,C_mul,map_one]
  rw [pow_succ differentLetter u, pow_succ sameLetter v]
  have ha : differentLetter = 1-X := rfl
  have hb : sameLetter = 1+C 3*X := rfl
  generalize differentLetter ^ u = U
  generalize sameLetter ^ v = V
  rw [ha,hb]
  norm_num
  ring

/-- Binary Krawtchouk derivative with one differing and one agreeing
coordinate singled out, the unsigned-radius form of (S18). -/
theorem krawtchouk_binary_decrement_identity (u v j : ℕ) :
    ((j:ℤ)+2)*krawtchoukAt 2 (u+v+2) (u+1) ((j+2:ℕ):ℤ) =
      (3*((v:ℤ)+1)-((u:ℤ)+1))*krawtchoukAt 2 (u+v+1) (u+1) ((j+1:ℕ):ℤ) -
        (4*((u:ℤ)+1))*krawtchoukAt 2 (u+v) u (j:ℤ) := by
  have h := congrArg (fun f : ℤ[X] => f.coeff (j+1)) (binary_derivative_shift u v)
  simp only [coeff_derivative,coeff_sub,coeff_C_mul,coeff_X_mul] at h
  have h1 := krawtchouk_generating_coeff 2 (u+v+2) (u+1) (j+2)
  have h2 := krawtchouk_generating_coeff 2 (u+v+1) (u+1) (j+1)
  have h3 := krawtchouk_generating_coeff 2 (u+v) u j
  rw [show u+v+2-(u+1)=v+1 by omega] at h1
  rw [show u+v+1-(u+1)=v by omega] at h2
  rw [show u+v-u=v by omega] at h3
  change ((differentLetter^(u+1)*sameLetter^(v+1)).coeff (j+2)) = _ at h1
  change ((differentLetter^(u+1)*sameLetter^v).coeff (j+1)) = _ at h2
  change ((differentLetter^u*sameLetter^v).coeff j) = _ at h3
  rw [h1,h2,h3] at h
  push_cast at h ⊢
  linear_combination h

private theorem krawtchoukAt_binary_inner_five (n s t j : ℕ)
    (ht : 2 ≤ t) (hn : 6*t-4 ≤ n) (hs : s ≤ 2*t-3) (hj : j ≤ t-1) :
    0 < krawtchoukAt 2 n s (j:ℤ) ∧
      5*krawtchoukAt 2 n s ((j:ℤ)-1) ≤ krawtchoukAt 2 n s (j:ℤ) := by
  have hsn : s ≤ n := by omega
  induction j with
  | zero =>
    change 0 < shellResponse 2 (distanceMask n s) 0 ∧
      5*shellResponse 2 (distanceMask n s) (0-1) ≤ shellResponse 2 (distanceMask n s) 0
    rw [shellResponse_zero, shellResponse_neg _ _ _ (by omega)]
    norm_num
  | succ j ih =>
    obtain ⟨hp,hbound⟩ := ih (by omega)
    let p := krawtchoukAt 2 n s (j:ℤ)
    let pprev := krawtchoukAt 2 n s ((j:ℤ)-1)
    let pnext := krawtchoukAt 2 n s ((j:ℤ)+1)
    let A := 3*(n:ℤ)-4*(s:ℤ)-2*(j:ℤ)
    let B := 3*((n:ℤ)-(j:ℤ)+1)
    change 0 < p at hp
    change 5*pprev ≤ p at hbound
    have hrec : ((j:ℤ)+1)*pnext = A*p - B*pprev := by
      simpa [p,pprev,pnext,A,B] using krawtchoukAt_degree 2 n s hsn (j:ℤ)
    have hB : 0 ≤ B := by dsimp [B]; omega
    have hcoef : 25*((j:ℤ)+1) ≤ 5*A-B := by dsimp [A,B]; omega
    have h1 := mul_le_mul_of_nonneg_left hbound hB
    have h2 := mul_le_mul_of_nonneg_right hcoef hp.le
    have hstep : 0 ≤ ((j:ℤ)+1)*(pnext - 5*p) := by
      nlinarith only [hrec,h1,h2]
    have hfinal : 5*p ≤ pnext := by
      have hh := nonneg_of_mul_nonneg_right hstep (by omega : 0 < (j:ℤ)+1)
      omega
    push_cast
    rw [show (j:ℤ)+1-1 = (j:ℤ) by omega]
    exact ⟨by omega,hfinal⟩

/-- Sharp initial decrement bound used in binary critical separation. -/
theorem binary_critical_decrement_bound (t s : ℕ)
    (ht : 2 ≤ t) (hs : 2 ≤ s) (hs' : s < 2*t) :
    let L := lloydAt 2 (6*t-1) s (t:ℤ)
    let M := krawtchoukAt 2 (6*t-3) (s-1) ((t:ℤ)-1)
    0 < M ∧ (18*(t:ℤ)-5*(s:ℤ)-1)*M ≤ (t:ℤ)*L := by
  dsimp only
  let L := lloydAt 2 (6*t-1) s (t:ℤ)
  let M := krawtchoukAt 2 (6*t-3) (s-1) ((t:ℤ)-1)
  let Q := krawtchoukAt 2 (6*t-4) (s-2) ((t:ℤ)-2)
  let P := krawtchoukAt 2 (6*t-4) (s-2) ((t:ℤ)-1)
  change 0 < M ∧ (18*(t:ℤ)-5*(s:ℤ)-1)*M ≤ (t:ℤ)*L
  have hL : L = krawtchoukAt 2 (6*t-2) (s-1) (t:ℤ) := by
    have hh := lloydAt_shift 2 (6*t-2) (s-1) (t:ℤ)
    rw [show 6*t-2+1=6*t-1 by omega,show s-1+1=s by omega] at hh
    exact hh
  have hMQ : M = P-Q := by
    have hh := krawtchoukAt_separation_diff 2 (6*t-4) (s-2) (by omega) ((t:ℤ)-1)
    rw [krawtchoukAt_succ_length 2 (6*t-4) (s-2) (by omega)] at hh
    rw [show 6*t-4+1=6*t-3 by omega,show s-2+1=s-1 by omega,
      show (t:ℤ)-1-1=(t:ℤ)-2 by omega] at hh
    push_cast at hh
    change M-(P+3*Q)=-4*Q at hh
    linarith only [hh]
  obtain ⟨hP, hPQ⟩ := krawtchoukAt_binary_inner_five (6*t-4) (s-2) t (t-1)
    ht le_rfl (by omega) le_rfl
  rw [Nat.cast_sub (by omega : 1≤t)] at hP hPQ
  simp only [Nat.cast_one] at hP hPQ
  rw [show (t:ℤ)-1-1=(t:ℤ)-2 by omega] at hPQ
  change 0<P at hP
  change 5*Q≤P at hPQ
  have hM : 0<M := by linarith only [hMQ,hP,hPQ]
  have hQ : 4*Q≤M := by linarith only [hMQ,hPQ]
  let u := s-2
  let v := 6*t-4-u
  have he : u+v=6*t-4 := by dsimp [u,v]; omega
  have hj := krawtchouk_binary_decrement_identity u v (t-2)
  have hug : u+1=s-1 := by dsimp [u]; omega
  rw [he,hug,show 6*t-4+2=6*t-2 by omega,show 6*t-4+1=6*t-3 by omega,
    show t-2+2=t by omega,show t-2+1=t-1 by omega,
    Nat.cast_sub ht,Nat.cast_sub (by omega : 1≤t)] at hj
  simp only [Nat.cast_ofNat] at hj
  have huR : (u:ℤ)+1 = (s:ℤ)-1 := by dsimp [u]; omega
  have hvR : (v:ℤ)+1 = 6*(t:ℤ)-(s:ℤ)-1 := by dsimp [v,u]; omega
  rw [huR,hvR,←hL] at hj
  have hj' : (t:ℤ)*L=(18*(t:ℤ)-4*(s:ℤ)-2)*M-4*((s:ℤ)-1)*Q := by
    change ((t:ℤ)-2+2)*L = (3*(6*(t:ℤ)-(s:ℤ)-1)-((s:ℤ)-1))*M - 4*((s:ℤ)-1)*Q at hj
    linear_combination hj
  refine ⟨hM,?_⟩
  have hmul := mul_le_mul_of_nonneg_left hQ (show 0≤(s:ℤ)-1 by omega)
  nlinarith only [hj',hmul]

#print axioms krawtchouk_binary_decrement_identity
#print axioms binary_critical_decrement_bound
end QuantumFormalizations.HammingBound
