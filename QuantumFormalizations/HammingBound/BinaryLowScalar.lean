module

public import QuantumFormalizations.HammingBound.BinaryChargeAssembly

@[expose] public section
namespace QuantumFormalizations.HammingBound

/-- Positive-coefficient scalar certificate for support 2. -/
theorem binary_low_scalar_2 (t : ℝ) (ht : 2 ≤ t) :
    let a := (t-1)/(3*(5*t-2))
    ((1+3*a)/(1-a))*(2+14*a+0*a^2)/(2+4*a)
      ≤ binaryCriticalLoad t 2 := by
  let x := t-2
  have hx : 0≤x := by dsimp [x]; linarith
  have ht' : t=x+2 := by dsimp [x]; ring
  rw [ht']
  dsimp only
  let a : ℝ := (x + 1)/(3 * ((5 * x) + 8))
  have haeq : (x+2-1)/(3*(5*(x+2)-2))=a := by
    dsimp [a]
    congr 1 <;> ring
  simp only [haeq]
  have ha : 0≤a := by dsimp [a]; positivity
  have ha1 : 0<1-a := by
    dsimp [a]
    apply sub_pos.mpr
    apply (div_lt_iff₀ (by positivity)).2
    linarith
  have hI : (0:ℝ)<2+4*a := by positivity
  have hT : (0:ℝ)<8*(x+2)*(16*(x+2)-5*2-1) := by
    apply mul_pos (by positivity)
    linarith
  have hcert : binaryCriticalLoad (x+2) 2 -
        ((1+3*a)/(1-a))*(2+14*a+0*a^2)/(2+4*a) =
      ((26424 * (x^4)) + (143460 * (x^3)) + (293362 * (x^2)) + (268115 * x) + 92518)/(8 * (x + 2) * ((16 * x) + 21) * ((14 * x) + 23) * ((17 * x) + 26)) := by
    have hDe : (0:ℝ)<(8 * (x + 2) * ((16 * x) + 21) * ((14 * x) + 23) * ((17 * x) + 26)) := by positivity
    apply (eq_div_iff hDe.ne').2
    let u : ℝ := (x + 1)
    let v : ℝ := (3 * ((5 * x) + 8))
    have hv : 0<v := by dsimp [v]; positivity
    have huv : 0<v-u := by dsimp [u,v]; linarith
    have hdenI : 0<2*v+4*u := by dsimp [u,v]; positivity
    have htop : 1+3*a=(v+3*u)/v := by change 1+3*(u/v)=_; field_simp [hv.ne'] <;> ring
    have hbot : 1-a=(v-u)/v := by change 1-u/v=_; field_simp [hv.ne'] <;> ring
    have hpoly : 2+14*a+0*a^2=(2*v^2+14*u*v+0*u^2)/v^2 := by
      change 2+14*(u/v)+0*(u/v)^2=_
      field_simp [hv.ne']
      <;> ring
    have hbase : 2+4*a=(2*v+4*u)/v := by
      change 2+4*(u/v)=_
      field_simp [hv.ne']
      <;> ring
    rw [htop,hbot,hpoly,hbase]
    unfold binaryCriticalLoad
    field_simp [hv.ne',huv.ne',hdenI.ne',hT.ne']
    <;> dsimp [u,v]
    <;> ring
    field_simp [(by positivity : 0 < (21 + x * 16 : ℝ)).ne',
      (by positivity : 0 < (52 + x * 34 : ℝ)).ne'] <;> ring
  have hp : 0<((26424 * (x^4)) + (143460 * (x^3)) + (293362 * (x^2)) + (268115 * x) + 92518)/(8 * (x + 2) * ((16 * x) + 21) * ((14 * x) + 23) * ((17 * x) + 26)) := by positivity
  linarith only [hcert,hp]

/-- Positive-coefficient scalar certificate for support 3. -/
theorem binary_low_scalar_3 (t : ℝ) (ht : 3 ≤ t) :
    let a := (t-2)/(3*(5*t-2))
    ((1+3*a)/(1-a))*(18+46*a+0*a^2)/(12+8*a)
      ≤ binaryCriticalLoad t 3 := by
  let x := t-3
  have hx : 0≤x := by dsimp [x]; linarith
  have ht' : t=x+3 := by dsimp [x]; ring
  rw [ht']
  dsimp only
  let a : ℝ := (x + 1)/(3 * ((5 * x) + 13))
  have haeq : (x+3-2)/(3*(5*(x+3)-2))=a := by
    dsimp [a]
    congr 1 <;> ring
  simp only [haeq]
  have ha : 0≤a := by dsimp [a]; positivity
  have ha1 : 0<1-a := by
    dsimp [a]
    apply sub_pos.mpr
    apply (div_lt_iff₀ (by positivity)).2
    linarith
  have hI : (0:ℝ)<12+8*a := by positivity
  have hT : (0:ℝ)<8*(x+3)*(16*(x+3)-5*3-1) := by
    apply mul_pos (by positivity)
    linarith
  have hcert : binaryCriticalLoad (x+3) 3 -
        ((1+3*a)/(1-a))*(18+46*a+0*a^2)/(12+8*a) =
      ((3897 * (x^4)) + (31620 * (x^3)) + (95306 * (x^2)) + (126364 * x) + 62237)/(32 * (x + 2) * (x + 3) * ((7 * x) + 19) * ((47 * x) + 119)) := by
    have hDe : (0:ℝ)<(32 * (x + 2) * (x + 3) * ((7 * x) + 19) * ((47 * x) + 119)) := by positivity
    apply (eq_div_iff hDe.ne').2
    let u : ℝ := (x + 1)
    let v : ℝ := (3 * ((5 * x) + 13))
    have hv : 0<v := by dsimp [v]; positivity
    have huv : 0<v-u := by dsimp [u,v]; linarith
    have hdenI : 0<12*v+8*u := by dsimp [u,v]; positivity
    have htop : 1+3*a=(v+3*u)/v := by change 1+3*(u/v)=_; field_simp [hv.ne'] <;> ring
    have hbot : 1-a=(v-u)/v := by change 1-u/v=_; field_simp [hv.ne'] <;> ring
    have hpoly : 18+46*a+0*a^2=(18*v^2+46*u*v+0*u^2)/v^2 := by
      change 18+46*(u/v)+0*(u/v)^2=_
      field_simp [hv.ne']
      <;> ring
    have hbase : 12+8*a=(12*v+8*u)/v := by
      change 12+8*(u/v)=_
      field_simp [hv.ne']
      <;> ring
    rw [htop,hbot,hpoly,hbase]
    unfold binaryCriticalLoad
    field_simp [hv.ne',huv.ne',hdenI.ne',hT.ne']
    <;> dsimp [u,v]
    <;> ring
    field_simp [(by positivity : 0 < (32 + x * 16 : ℝ)).ne',
      (by positivity : 0 < (476 + x * 188 : ℝ)).ne'] <;> ring
  have hp : 0<((3897 * (x^4)) + (31620 * (x^3)) + (95306 * (x^2)) + (126364 * x) + 62237)/(32 * (x + 2) * (x + 3) * ((7 * x) + 19) * ((47 * x) + 119)) := by positivity
  linarith only [hcert,hp]

/-- Positive-coefficient scalar certificate for support 5. -/
theorem binary_low_scalar_5 (t : ℝ) (ht : 5 ≤ t) :
    let a := (t-3)/(3*(5*t-3))
    ((1+3*a)/(1-a))*(80+490*a+454*a^2)/(60+160*a)
      ≤ binaryCriticalLoad t 5 := by
  let x := t-5
  have hx : 0≤x := by dsimp [x]; linarith
  have ht' : t=x+5 := by dsimp [x]; ring
  rw [ht']
  dsimp only
  let a : ℝ := (x + 2)/(3 * ((5 * x) + 22))
  have haeq : (x+5-3)/(3*(5*(x+5)-3))=a := by
    dsimp [a]
    congr 1 <;> ring
  simp only [haeq]
  have ha : 0≤a := by dsimp [a]; positivity
  have ha1 : 0<1-a := by
    dsimp [a]
    apply sub_pos.mpr
    apply (div_lt_iff₀ (by positivity)).2
    linarith
  have hI : (0:ℝ)<60+160*a := by positivity
  have hT : (0:ℝ)<8*(x+5)*(16*(x+5)-5*5-1) := by
    apply mul_pos (by positivity)
    linarith
  have hcert : binaryCriticalLoad (x+5) 5 -
        ((1+3*a)/(1-a))*(80+490*a+454*a^2)/(60+160*a) =
      ((131979 * (x^5)) + (2477928 * (x^4)) + (18612008 * (x^3)) + (69931704 * (x^2)) + (131509536 * x) + 99097600)/(20 * (x + 5) * ((5 * x) + 22) * ((8 * x) + 27) * ((7 * x) + 32) * ((53 * x) + 214)) := by
    have hDe : (0:ℝ)<(20 * (x + 5) * ((5 * x) + 22) * ((8 * x) + 27) * ((7 * x) + 32) * ((53 * x) + 214)) := by positivity
    apply (eq_div_iff hDe.ne').2
    let u : ℝ := (x + 2)
    let v : ℝ := (3 * ((5 * x) + 22))
    have hv : 0<v := by dsimp [v]; positivity
    have huv : 0<v-u := by dsimp [u,v]; linarith
    have hdenI : 0<60*v+160*u := by dsimp [u,v]; positivity
    have htop : 1+3*a=(v+3*u)/v := by change 1+3*(u/v)=_; field_simp [hv.ne'] <;> ring
    have hbot : 1-a=(v-u)/v := by change 1-u/v=_; field_simp [hv.ne'] <;> ring
    have hpoly : 80+490*a+454*a^2=(80*v^2+490*u*v+454*u^2)/v^2 := by
      change 80+490*(u/v)+454*(u/v)^2=_
      field_simp [hv.ne']
      <;> ring
    have hbase : 60+160*a=(60*v+160*u)/v := by
      change 60+160*(u/v)=_
      field_simp [hv.ne']
      <;> ring
    rw [htop,hbot,hpoly,hbase]
    unfold binaryCriticalLoad
    field_simp [hv.ne',huv.ne',hdenI.ne',hT.ne']
    <;> dsimp [u,v]
    <;> ring
    field_simp [(by positivity : 0 < (54 + x * 16 : ℝ)).ne',
      (by positivity : 0 < (4280 + x * 1060 : ℝ)).ne'] <;> ring
  have hp : 0<((131979 * (x^5)) + (2477928 * (x^4)) + (18612008 * (x^3)) + (69931704 * (x^2)) + (131509536 * x) + 99097600)/(20 * (x + 5) * ((5 * x) + 22) * ((8 * x) + 27) * ((7 * x) + 32) * ((53 * x) + 214)) := by positivity
  linarith only [hcert,hp]

end QuantumFormalizations.HammingBound
