module

import QuantumFormalizations.HammingBound.QutritEarlyC0Value4
public import QuantumFormalizations.HammingBound.QutritMultiplierC0Grid
public import QuantumFormalizations.HammingBound.QutritSparseEarlyC0Data
public import QuantumFormalizations.HammingBound.QutritCoreMultiplierAlgebra

@[expose] public section
namespace QuantumFormalizations.HammingBound
open scoped BigOperators Matrix

set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

private theorem rowEarlyC0Value5I0 (Y : ℝ) :
    (∑ j ∈ Finset.range 12, (multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 0 j:ℝ)*Y^j) = (3806042164164015255480:ℝ)*Y^0 + (4046564166984995477360:ℝ)*Y^1 + (188021002546102473880:ℝ)*Y^2 + (3460518160793279537600:ℝ)*Y^3 + (3513019161068157285600:ℝ)*Y^4 := by
  have h0 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 0 0 = 3806042164164015255480 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 0 1 = 4046564166984995477360 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 0 2 = 188021002546102473880 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 0 3 = 3460518160793279537600 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 0 4 = 3513019161068157285600 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 0 5 = 0 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 0 6 = 0 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 0 7 = 0 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 0 8 = 0 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 0 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 0 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 0 11 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
  norm_num <;> ring

private theorem rowEarlyC0Value5I1 (Y : ℝ) :
    (∑ j ∈ Finset.range 12, (multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 1 j:ℝ)*Y^j) = (-5474100221280128206692:ℝ)*Y^0 + (5014829459201163439376:ℝ)*Y^1 + (13833055262717606256748:ℝ)*Y^2 + (1938113474991910086200:ℝ)*Y^3 + (9806880105036296193120:ℝ)*Y^4 + (11212892212280700717600:ℝ)*Y^5 := by
  have h0 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 1 0 = -5474100221280128206692 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 1 1 = 5014829459201163439376 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 1 2 = 13833055262717606256748 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 1 3 = 1938113474991910086200 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 1 4 = 9806880105036296193120 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 1 5 = 11212892212280700717600 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 1 6 = 0 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 1 7 = 0 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 1 8 = 0 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 1 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 1 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 1 11 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
  norm_num <;> ring

private theorem rowEarlyC0Value5I2 (Y : ℝ) :
    (∑ j ∈ Finset.range 12, (multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 2 j:ℝ)*Y^j) = (1715812636315312488450:ℝ)*Y^0 + (-11969195307412969115924:ℝ)*Y^1 + (-5550770630412924571272:ℝ)*Y^2 + (14676861974340025138308:ℝ)*Y^3 + (4660287564327860359486:ℝ)*Y^4 + (13227759038940667529280:ℝ)*Y^5 + (15110096135637475275000:ℝ)*Y^6 := by
  have h0 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 2 0 = 1715812636315312488450 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 2 1 = -11969195307412969115924 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 2 2 = -5550770630412924571272 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 2 3 = 14676861974340025138308 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 2 4 = 4660287564327860359486 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 2 5 = 13227759038940667529280 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 2 6 = 15110096135637475275000 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 2 7 = 0 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 2 8 = 0 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 2 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 2 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 2 11 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
  norm_num <;> ring

private theorem rowEarlyC0Value5I3 (Y : ℝ) :
    (∑ j ∈ Finset.range 12, (multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 3 j:ℝ)*Y^j) = (1059645765526195808205:ℝ)*Y^0 + (5030514111870296113120:ℝ)*Y^1 + (-8177601554725020823650:ℝ)*Y^2 + (-13332879250994690642808:ℝ)*Y^3 + (1991650831824153526229:ℝ)*Y^4 + (3588455370551992423112:ℝ)*Y^5 + (11524013327816271835840:ℝ)*Y^6 + (11111618139014002453200:ℝ)*Y^7 := by
  have h0 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 3 0 = 1059645765526195808205 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 3 1 = 5030514111870296113120 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 3 2 = -8177601554725020823650 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 3 3 = -13332879250994690642808 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 3 4 = 1991650831824153526229 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 3 5 = 3588455370551992423112 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 3 6 = 11524013327816271835840 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 3 7 = 11111618139014002453200 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 3 8 = 0 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 3 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 3 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 3 11 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
  norm_num <;> ring

private theorem rowEarlyC0Value5I4 (Y : ℝ) :
    (∑ j ∈ Finset.range 12, (multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 4 j:ℝ)*Y^j) = (-895643579108799700998:ℝ)*Y^0 + (735385933315457383428:ℝ)*Y^1 + (5062582656577438138356:ℝ)*Y^2 + (-212268067593860508216:ℝ)*Y^3 + (-7692729162377292148710:ℝ)*Y^4 + (-6239897399153772597516:ℝ)*Y^5 + (-85520341690116810792:ℝ)*Y^6 + (6901720975927247655360:ℝ)*Y^7 + (4796251869093842455200:ℝ)*Y^8 := by
  have h0 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 4 0 = -895643579108799700998 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 4 1 = 735385933315457383428 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 4 2 = 5062582656577438138356 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 4 3 = -212268067593860508216 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 4 4 = -7692729162377292148710 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 4 5 = -6239897399153772597516 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 4 6 = -85520341690116810792 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 4 7 = 6901720975927247655360 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 4 8 = 4796251869093842455200 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 4 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 4 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 4 11 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
  norm_num <;> ring

private theorem rowEarlyC0Value5I5 (Y : ℝ) :
    (∑ j ∈ Finset.range 12, (multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 5 j:ℝ)*Y^j) = (245166688831380188040:ℝ)*Y^0 + (-896884066459388411460:ℝ)*Y^1 + (-318500264090655999324:ℝ)*Y^2 + (1992356578742028724008:ℝ)*Y^3 + (1768609326560826968064:ℝ)*Y^4 + (-854536172618439555300:ℝ)*Y^5 + (-4288964406607578198060:ℝ)*Y^6 + (-1365268813255196111808:ℝ)*Y^7 + (2677232859963684664320:ℝ)*Y^8 + (1207876678248652977600:ℝ)*Y^9 := by
  have h0 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 5 0 = 245166688831380188040 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 5 1 = -896884066459388411460 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 5 2 = -318500264090655999324 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 5 3 = 1992356578742028724008 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 5 4 = 1768609326560826968064 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 5 5 = -854536172618439555300 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 5 6 = -4288964406607578198060 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 5 7 = -1365268813255196111808 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 5 8 = 2677232859963684664320 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 5 9 = 1207876678248652977600 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 5 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 5 11 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
  norm_num <;> ring

private theorem rowEarlyC0Value5I6 (Y : ℝ) :
    (∑ j ∈ Finset.range 12, (multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 6 j:ℝ)*Y^j) = (-29340406326828598848:ℝ)*Y^0 + (188428603057063029360:ℝ)*Y^1 + (-237669582802984017840:ℝ)*Y^2 + (-291735666202596454944:ℝ)*Y^3 + (227108996044877009952:ℝ)*Y^4 + (566095017619203360624:ℝ)*Y^5 + (497416238996505819984:ℝ)*Y^6 + (-1052028073752069032640:ℝ)*Y^7 + (-619931587828593091968:ℝ)*Y^8 + (589596399970739239680:ℝ)*Y^9 + (162772622609363020800:ℝ)*Y^10 := by
  have h0 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 6 0 = -29340406326828598848 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 6 1 = 188428603057063029360 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 6 2 = -237669582802984017840 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 6 3 = -291735666202596454944 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 6 4 = 227108996044877009952 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 6 5 = 566095017619203360624 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 6 6 = 497416238996505819984 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 6 7 = -1052028073752069032640 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 6 8 = -619931587828593091968 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 6 9 = 589596399970739239680 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 6 10 = 162772622609363020800 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 6 11 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
  norm_num <;> ring

private theorem rowEarlyC0Value5I7 (Y : ℝ) :
    (∑ j ∈ Finset.range 12, (multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 7 j:ℝ)*Y^j) = (1285084663899095808:ℝ)*Y^0 + (-12256798067943262848:ℝ)*Y^1 + (32588302160339912448:ℝ)*Y^2 + (-10198782235384025472:ℝ)*Y^3 + (-43058501006485837824:ℝ)*Y^4 + (-11910908895796374912:ℝ)*Y^5 + (38247227157009169152:ℝ)*Y^6 + (112263303904936394112:ℝ)*Y^7 + (-84186653428500989184:ℝ)*Y^8 + (-86803832014316282880:ℝ)*Y^9 + (55124540453738649600:ℝ)*Y^10 + (8907017308503552000:ℝ)*Y^11 := by
  have h0 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 7 0 = 1285084663899095808 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 7 1 = -12256798067943262848 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 7 2 = 32588302160339912448 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 7 3 = -10198782235384025472 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 7 4 = -43058501006485837824 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 7 5 = -11910908895796374912 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 7 6 = 38247227157009169152 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 7 7 = 112263303904936394112 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 7 8 = -84186653428500989184 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 7 9 = -86803832014316282880 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 7 10 = 55124540453738649600 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 7 11 = 8907017308503552000 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
  norm_num <;> ring

theorem multiplierEarlyC0Value5 (X Y : ℝ) :
    let q := Y/2
    let x := q*X
    let u := 2-X
    let lam := (72/17:ℝ)+(5:ℝ)*(373/84+x-72/17)
    (727103453755392:ℝ)*coreMultiplierNumerator x u 0 lam =
    X^5 * (∑ i ∈ Finset.range 8, ∑ j ∈ Finset.range 12,
      (multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 i j:ℝ)*X^i*Y^j) := by
  dsimp only
  have reorder (a : ℝ) (i j : ℕ) : a*X^i*Y^j = a*Y^j*X^i := by ring
  simp_rw [reorder, ←Finset.sum_mul]
  let row (i : ℕ) := ∑ j ∈ Finset.range 12,
    (multiplierC0GridCoefficient 5 multEarlyC0Coeff 5 i j:ℝ)*Y^j
  change _ = X^5 * (∑ i ∈ Finset.range 8,row i*X^i)
  simp (config := {zetaDelta := false}) only [Finset.sum_range_succ,Finset.sum_range_zero]
  simp only [row]
  norm_num only [Nat.reduceAdd]
  rw [rowEarlyC0Value5I0,rowEarlyC0Value5I1,rowEarlyC0Value5I2,rowEarlyC0Value5I3,rowEarlyC0Value5I4,rowEarlyC0Value5I5,rowEarlyC0Value5I6,rowEarlyC0Value5I7]
  unfold coreMultiplierNumerator coreMultBase coreMultEdge
  dsimp only
  norm_num <;> ring

#print axioms multiplierEarlyC0Value5
end QuantumFormalizations.HammingBound
