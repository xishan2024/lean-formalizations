module

public import QuantumFormalizations.HammingBound.LPAssembly
public import Mathlib.Algebra.Polynomial.Roots
public import QuantumFormalizations.HammingBound.PhysicalFrameEnumerator
public import QuantumFormalizations.HammingBound.PhysicalMacWilliamsForward
public import QuantumFormalizations.HammingBound.LPEnumCoefficients

@[expose] public section

namespace QuantumFormalizations.HammingBound
open Matrix Polynomial
open scoped Matrix BigOperators Polynomial Finset

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ]

theorem sum_frame_shells (n : ℕ) {R : Type*} [AddCommMonoid R]
    (f : ℕ → (Fin n → Option (ι×ι)) → R) :
    (∑ s ∈ Finset.range (n+1), ∑ o ∈ frameShell ι n s, f s o) =
      ∑ o, f (frameSupport o).card o := by
  classical
  unfold frameShell
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro o _
  have h : (frameSupport o).card≤n := by
    unfold frameSupport
    simpa using Finset.card_filter_le (s:= (Finset.univ : Finset (Fin n)))
      (p:=fun j => (o j).isSome = true)
  rw [Finset.sum_eq_single (frameSupport o).card]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · intro hd
    exact False.elim (hd (Finset.mem_range.mpr (by omega)))

private theorem framePower_recast (n s : ℕ) (x y : ℝ) :
    (x:ℂ)^(n-s)*((y:ℂ)/(Fintype.card ι:ℂ))^s =
       (((1/(Fintype.card ι:ℝ))^s*(x^(n-s)*y^s):ℝ):ℂ) := by
  push_cast
  ring

private theorem complex_re_sum {η : Type*} (s : Finset η) (f : η→ℂ) :
    (∑ j∈s, f j).re = ∑ j∈s, (f j).re :=
  map_sum Complex.reAddGroupHom f s

theorem frameTraceA_shell_re (n : ℕ) (P : Matrix (Fin n → ι) (Fin n → ι) ℂ)
    (hP : Pᴴ=P) (x y : ℝ) :
    (frameTraceA n P P x y).re =
      ∑ s ∈ Finset.range (n+1), rawFrameA P (globalFrameMatrix n) canonicalFrameWeight
        (frameShell ι n s) * (x^(n-s)*y^s) := by
  classical
  rw [frameTraceA_weighted_traces]
  unfold rawFrameA
  simp only [Finset.sum_mul]
  rw [sum_frame_shells]
  rw [complex_re_sum]
  apply Finset.sum_congr rfl
  intro o _
  rw [trace_adjoint_mul_eq_star P (globalFrameMatrix n o) hP]
  have hm (z : ℂ) : z*star z=(Complex.normSq z:ℂ) := Complex.mul_conj z
  rw [mul_assoc,hm,framePower_recast (ι:=ι)]
  simp only [←Complex.ofReal_mul,Complex.ofReal_re,
    canonicalFrameWeight]
  ring

theorem frameTraceB_shell_re (n : ℕ) (P : Matrix (Fin n → ι) (Fin n → ι) ℂ)
    (x y : ℝ) :
    (frameTraceB n P P x y).re =
      ∑ s ∈ Finset.range (n+1), rawFrameB P (globalFrameMatrix n) canonicalFrameWeight
        (frameShell ι n s) * (x^(n-s)*y^s) := by
  classical
  rw [frameTraceB_weighted_traces]
  unfold rawFrameB
  simp only [Finset.sum_mul]
  rw [sum_frame_shells]
  rw [complex_re_sum]
  apply Finset.sum_congr rfl
  intro o _
  rw [Matrix.trace_mul_comm _ P,framePower_recast (ι:=ι)]
  simp only [Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,canonicalFrameWeight,Matrix.mul_assoc]
  ring

noncomputable def canonicalRawA (n : ℕ) (P : Matrix (Fin n → ι) (Fin n → ι) ℂ) (s : ℕ) : ℝ :=
  rawFrameA P (globalFrameMatrix n) canonicalFrameWeight (frameShell ι n s)

noncomputable def canonicalRawB (n : ℕ) (P : Matrix (Fin n → ι) (Fin n → ι) ℂ) (s : ℕ) : ℝ :=
  rawFrameB P (globalFrameMatrix n) canonicalFrameWeight (frameShell ι n s)

theorem canonical_frame_poly_forward (n : ℕ) (P : Matrix (Fin n → ι) (Fin n → ι) ℂ)
    (hq : 2≤Fintype.card ι) (hP : Pᴴ=P) :
    C ((Fintype.card ι:ℝ)^n)*enumPoly n (canonicalRawA n P) =
      enumForwardPoly ((Fintype.card ι)^2-2) n (canonicalRawB n P) := by
  apply Polynomial.funext
  intro z
  let q : ℝ := Fintype.card ι
  let k : ℕ := (Fintype.card ι)^2-2
  have hq2 : 2≤(Fintype.card ι)^2 := by
    nlinarith [Nat.zero_le (Fintype.card ι)]
  have hk : (k:ℝ)+1=q^2-1 := by
    dsimp [q,k]
    rw [Nat.cast_sub hq2]
    push_cast
    ring
  have hh := congrArg Complex.re (weighted_frame_macwilliams_forward n P P 1 (z:ℂ))
  have h1 : (1:ℂ)+((Fintype.card ι:ℂ)^2-1)*(z:ℂ)=((1+(q^2-1)*z:ℝ):ℂ) := by
    dsimp [q]; push_cast; rfl
  have h2 : (1:ℂ)-(z:ℂ)=((1-z:ℝ):ℂ) := by push_cast; rfl
  rw [h1,h2,frameTraceB_shell_re n P] at hh
  have he :
      ((Fintype.card ι:ℂ)^n * frameTraceA n P P 1 (z:ℂ)).re =
       q^n*(frameTraceA n P P (1:ℝ) z).re := by
    simp [q,Complex.mul_re,←Complex.ofReal_natCast,←Complex.ofReal_pow]
  rw [he,frameTraceA_shell_re n P hP 1 z] at hh
  simp only [one_pow,one_mul] at hh
  unfold enumPoly enumForwardPoly
  simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_finset_sum,
    Polynomial.eval_pow,Polynomial.eval_X]
  change q^n*(∑ i ∈ Finset.range (n+1), canonicalRawA n P i*z^i)=_
  unfold canonicalRawA
  rw [←hh]
  apply Finset.sum_congr rfl
  intro s _
  unfold krawRealPoly
  simp only [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_sub,Polynomial.eval_one,
    Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_X]
  change _ = canonicalRawB n P s*((1-z)^s*(1+((k:ℝ)+1)*z)^(n-s))
  rw [hk]
  unfold canonicalRawB
  ring

noncomputable def codeNormA (n : ℕ) (U : Matrix (Fin n → ι) κ ℂ) (s : ℕ) : ℝ :=
  normFrameA U (globalFrameMatrix n) canonicalFrameWeight (frameShell ι n s)

noncomputable def codeNormB (n : ℕ) (U : Matrix (Fin n → ι) κ ℂ) (s : ℕ) : ℝ :=
  normFrameB U (globalFrameMatrix n) canonicalFrameWeight (frameShell ι n s)

theorem normalized_code_macwilliams (n : ℕ) (U : Matrix (Fin n → ι) κ ℂ)
    (hq : 2≤Fintype.card ι) (i : ℕ) (hi : i≤n) :
    (Fintype.card κ:ℝ)*(Fintype.card ι:ℝ)^n*codeNormA n U i =
      ∑ s ∈ Finset.range (n+1),
        (krawtchoukAt ((Fintype.card ι)^2-2) n s (i:ℤ):ℝ)*codeNormB n U s := by
  let P := U*Uᴴ
  let qn : ℝ := (Fintype.card ι:ℝ)^n
  let K : ℝ := Fintype.card κ
  let k := (Fintype.card ι)^2-2
  have hP : Pᴴ=P := by simp [P,Matrix.conjTranspose_mul]
  have hpoly := canonical_frame_poly_forward n P hq hP
  have hraw : qn*canonicalRawA n P i =
      ∑ s ∈ Finset.range (n+1), (krawtchoukAt k n s (i:ℤ):ℝ)*canonicalRawB n P s := by
    have h := congrArg (fun f : ℝ[X] => f.coeff i) hpoly
    simpa only [Polynomial.coeff_C_mul,enumPoly_coeff n i _ hi,enumForwardPoly_coeff] using h
  change K*qn*(canonicalRawA n P i/K^2) =
      ∑ s ∈ Finset.range (n+1), (krawtchoukAt k n s (i:ℤ):ℝ)*(canonicalRawB n P s/K)
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div,←hraw]
  have hK : K≠0 := by dsimp [K]; exact_mod_cast Fintype.card_ne_zero
  field_simp [hK]

/-- Construct all Li–Xing LP hypotheses from a physical isometric
code and the exact, pointwise Knill–Laflamme distance condition. -/
noncomputable def codeQuantumLPData (n d : ℕ) (U : Matrix (Fin n → ι) κ ℂ)
    (hq : 2≤Fintype.card ι) (hU : Uᴴ*U=1)
    (hKL : ∀ e : Fin n → Option (ι×ι), (frameSupport e).card<d →
      ∃ c : ℂ, (U*Uᴴ)*globalFrameMatrix n e*(U*Uᴴ)=c • (U*Uᴴ)) :
    QuantumLPData n d ((Fintype.card ι:ℝ)^n) (Fintype.card κ:ℝ) where
  A := codeNormA n U
  B := codeNormB n U
  transform i s := krawtchoukAt ((Fintype.card ι)^2-2) n s (i:ℤ)
  A0 := (canonicalFrame_normalized_zero ι n U hU).1
  A_nonneg i _ := (normalized_frame_nonneg_le U (globalFrameMatrix n)
    canonicalFrameWeight (frameShell ι n i) (fun e _ => by unfold canonicalFrameWeight; positivity)).1
  B_nonneg i _ := by
    have h := normalized_frame_nonneg_le U (globalFrameMatrix n)
      canonicalFrameWeight (frameShell ι n i) (fun e _ => by unfold canonicalFrameWeight; positivity)
    exact h.1.trans h.2
  distance_eq i _ hid := by
    symm
    apply normalized_frame_eq_of_KL U hU
    intro e he
    have hw : (frameSupport e).card=i := (Finset.mem_filter.mp he).2
    exact hKL e (hw ▸ hid)
  macWilliams i hi := normalized_code_macwilliams n U hq i hi

/-- Supported on a coordinate set, in the ordinary tensor-product
sense: an arbitrary operator on those coordinates and identity elsewhere. -/
def supportedCodeOperator (n : ℕ) (S : Finset (Fin n))
    (E : Matrix (Fin n → ι) (Fin n → ι) ℂ) : Prop :=
  ∃ M : Matrix (S → ι) (S → ι) ℂ, ∀ a b : Fin n → ι,
    E a b=M (fun j => a j) (fun j => b j)*
      ∏ j ∈ Sᶜ, localDelta (a j) (b j)

theorem frameOperator_supported (n : ℕ) (e : Fin n → Option (ι×ι)) :
    supportedCodeOperator n (frameSupport e) (globalFrameMatrix n e) := by
  classical
  let S := frameSupport e
  refine ⟨Matrix.of (fun a b => ∏ j ∈ S.attach, frameEntry (e j) (a j) (b j)),?_⟩
  intro a b
  change globalFrameEntry n e a b =
    (∏ j ∈ S.attach, frameEntry (e j) (a j) (b j))*
      ∏ j ∈ Sᶜ, localDelta (a j) (b j)
  have hsort : (∏ j ∈ S.attach, frameEntry (e j) (a j) (b j)) =
      ∏ j ∈ S, frameEntry (e j) (a j) (b j) := Finset.prod_attach S (fun j => frameEntry (e j) (a j) (b j))
  rw [hsort]
  unfold globalFrameEntry
  have he (j : Fin n) (hj : j∈Sᶜ) : e j=none := by
    have hn : j∉S := Finset.mem_compl.mp hj
    cases hw : e j with
    | none => rfl
    | some a =>
      exfalso
      exact hn (by simpa [S,frameSupport,hw])
  have h := Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j => j∈S)
      (fun j => frameEntry (e j) (a j) (b j))
  have hs : Finset.univ.filter (·∈S)=S := by ext j; simp
  have hsc : Finset.univ.filter (·∉S)=Sᶜ := by ext j; simp
  rw [hs,hsc] at h
  rw [←h]
  apply congrArg ((∏ j ∈ S, frameEntry (e j) (a j) (b j))*·)
  apply Finset.prod_congr rfl
  intro j hj
  rw [he j hj]
  rfl

/-- Exact distance condition in the operator-compression formulation. -/
def quantumCodeDistanceAtLeast (n d : ℕ) (U : Matrix (Fin n → ι) κ ℂ) : Prop :=
  ∀ S : Finset (Fin n), S.card<d → ∀ E : Matrix (Fin n → ι) (Fin n → ι) ℂ,
    supportedCodeOperator n S E → ∃ c : ℂ, (U*Uᴴ)*E*(U*Uᴴ)=c • (U*Uᴴ)

noncomputable def physicalCodeLPData (n d : ℕ) (U : Matrix (Fin n → ι) κ ℂ)
    (hq : 2≤Fintype.card ι) (hU : Uᴴ*U=1) (hd : quantumCodeDistanceAtLeast n d U) :
    QuantumLPData n d ((Fintype.card ι:ℝ)^n) (Fintype.card κ:ℝ) :=
  codeQuantumLPData n d U hq hU
    (fun e he => hd (frameSupport e) he _ (frameOperator_supported n e))

/-- High-alphabet physical-code Hamming bound at the length threshold.
The separate quantum Singleton step removes the length hypothesis for
nontrivial codes of the stated distance. -/
theorem physicalCode_hamming_high (n d t : ℕ) (U : Matrix (Fin n → ι) κ ℂ)
    (hq : 4≤Fintype.card ι) (hU : Uᴴ*U=1)
    (hd : quantumCodeDistanceAtLeast n d U)
    (ht : 1≤t) (hn : 4*t+1≤n) (hcut : 2*t<d) :
    (Fintype.card κ:ℝ)*
      (binomialVolume ((Fintype.card ι)^2-1) n t:ℝ)≤(Fintype.card ι:ℝ)^n := by
  let q := Fintype.card ι
  let k := q^2-2
  have hq2 : 2≤q := by omega
  have hq16 : 16≤q^2 := by simpa [pow_two] using Nat.mul_le_mul hq hq
  have hk : k+2=q^2 := by dsimp [k]; omega
  have hk14 : 14≤k := by omega
  let D := physicalCodeLPData n d U hq2 hU hd
  have hh := hamming_of_raw (q:=q) (k:=k) (n:=n) (d:=d) (t:=t) D
    (fun i s => rfl) hq2 hk hcut (fun s hs hs' => by
      have h := high_alphabet_half_gap k n s t hk14 ht hn hs hs'
      exact ⟨h.1,h.2.trans (by norm_num)⟩)
  rw [alignedVolume_eq_binomialVolume,show k+1=q^2-1 by omega] at hh
  exact hh

#print axioms QuantumFormalizations.HammingBound.physicalCode_hamming_high
#print axioms QuantumFormalizations.HammingBound.physicalCodeLPData
#print axioms QuantumFormalizations.HammingBound.canonical_frame_poly_forward
#print axioms QuantumFormalizations.HammingBound.codeQuantumLPData
#print axioms QuantumFormalizations.HammingBound.frameTraceA_shell_re
#print axioms QuantumFormalizations.HammingBound.frameTraceB_shell_re
end QuantumFormalizations.HammingBound
