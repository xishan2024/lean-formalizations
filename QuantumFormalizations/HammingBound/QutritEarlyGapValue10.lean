module

import QuantumFormalizations.HammingBound.QutritEarlyGapValue09
public import QuantumFormalizations.HammingBound.QutritEarlyGapInterpolationCoefficients

@[expose] public section
namespace QuantumFormalizations.HammingBound
open scoped BigOperators Matrix
open Polynomial

set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

private theorem earlySpecialized10Row00 (P : ℝ) :
    earlyCollapsedZRow 10 0 P = (1023526447553154385935360000000000000:ℝ)*P^0 + (-1921414510894543995043840000000000000:ℝ)*P^1 + (782905125370083130813440000000000000:ℝ)*P^2 + (2797037864793585310105600000000000000:ℝ)*P^3 + (355381860265383540700160000000000000:ℝ)*P^4 + (-383485611307016657797120000000000000:ℝ)*P^5 + (13900241966674809267200000000000000:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 10 0 0 = 1023526447553154385935360000000000000 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 10 0 1 = -1921414510894543995043840000000000000 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 10 0 2 = 782905125370083130813440000000000000 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 10 0 3 = 2797037864793585310105600000000000000 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 10 0 4 = 355381860265383540700160000000000000 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 10 0 5 = -383485611307016657797120000000000000 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 10 0 6 = 13900241966674809267200000000000000 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized10Row01 (P : ℝ) :
    earlyCollapsedZRow 10 1 P = (2183105058470332417084440000000000000:ℝ)*P^0 + (-3173879910429240509564480000000000000:ℝ)*P^1 + (179228366018238801870200000000000000:ℝ)*P^2 + (-1331227451538265744615040000000000000:ℝ)*P^3 + (-464533921834230938246200000000000000:ℝ)*P^4 + (892039542053805228305600000000000000:ℝ)*P^5 + (-45852155793512653516120000000000000:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 10 1 0 = 2183105058470332417084440000000000000 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 10 1 1 = -3173879910429240509564480000000000000 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 10 1 2 = 179228366018238801870200000000000000 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 10 1 3 = -1331227451538265744615040000000000000 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 10 1 4 = -464533921834230938246200000000000000 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 10 1 5 = 892039542053805228305600000000000000 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 10 1 6 = -45852155793512653516120000000000000 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized10Row02 (P : ℝ) :
    earlyCollapsedZRow 10 2 P = (1407698589077040149500476250000000000:ℝ)*P^0 + (-1226372082918628799761270000000000000:ℝ)*P^1 + (-842168032550218569420138750000000000:ℝ)*P^2 + (-4828123820576777159148060000000000000:ℝ)*P^3 + (-496759551984543116692311250000000000:ℝ)*P^4 + (170778735313842821675410000000000000:ℝ)*P^5 + (24579890739730876930693750000000000:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 10 2 0 = 1407698589077040149500476250000000000 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 10 2 1 = -1226372082918628799761270000000000000 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 10 2 2 = -842168032550218569420138750000000000 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 10 2 3 = -4828123820576777159148060000000000000 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 10 2 4 = -496759551984543116692311250000000000 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 10 2 5 = 170778735313842821675410000000000000 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 10 2 6 = 24579890739730876930693750000000000 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized10Row03 (P : ℝ) :
    earlyCollapsedZRow 10 3 P = (515880135396634949886437187500000000:ℝ)*P^0 + (1767984222674703781844765000000000000:ℝ)*P^1 + (238034985574164382252083437500000000:ℝ)*P^2 + (308325747513240730179040000000000000:ℝ)*P^3 + (348603770595571315619151562500000000:ℝ)*P^4 + (-1455270589098417005392125000000000000:ℝ)*P^5 + (60861798246377150711447812500000000:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 10 3 0 = 515880135396634949886437187500000000 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 10 3 1 = 1767984222674703781844765000000000000 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 10 3 2 = 238034985574164382252083437500000000 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 10 3 3 = 308325747513240730179040000000000000 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 10 3 4 = 348603770595571315619151562500000000 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 10 3 5 = -1455270589098417005392125000000000000 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 10 3 6 = 60861798246377150711447812500000000 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized10Row04 (P : ℝ) :
    earlyCollapsedZRow 10 4 P = (566243930141843445940717500000000000:ℝ)*P^0 + (2819055163782828140618715625000000000:ℝ)*P^1 + (-183872308064307939143539375000000000:ℝ)*P^2 + (2695794742089710679448278750000000000:ℝ)*P^3 + (699673703050099569911096250000000000:ℝ)*P^4 + (132355071311244810996685625000000000:ℝ)*P^5 + (-57389721665574706613554375000000000:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 10 4 0 = 566243930141843445940717500000000000 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 10 4 1 = 2819055163782828140618715625000000000 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 10 4 2 = -183872308064307939143539375000000000 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 10 4 3 = 2695794742089710679448278750000000000 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 10 4 4 = 699673703050099569911096250000000000 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 10 4 5 = 132355071311244810996685625000000000 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 10 4 6 = -57389721665574706613554375000000000 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized10Row05 (P : ℝ) :
    earlyCollapsedZRow 10 5 P = (224721461671158774853289062500000000:ℝ)*P^0 + (1591530090815197963140436875000000000:ℝ)*P^1 + (-936633044505060815708666562500000000:ℝ)*P^2 + (1011860830505653217282238750000000000:ℝ)*P^3 + (13194766890122169693713437500000000:ℝ)*P^4 + (1031358495074451679847644375000000000:ℝ)*P^5 + (-34377084009516639650255937500000000:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 10 5 0 = 224721461671158774853289062500000000 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 10 5 1 = 1591530090815197963140436875000000000 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 10 5 2 = -936633044505060815708666562500000000 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 10 5 3 = 1011860830505653217282238750000000000 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 10 5 4 = 13194766890122169693713437500000000 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 10 5 5 = 1031358495074451679847644375000000000 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 10 5 6 = -34377084009516639650255937500000000 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized10Row06 (P : ℝ) :
    earlyCollapsedZRow 10 6 P = (-202272124586698013400210000000000000:ℝ)*P^0 + (266867484211687265791145000000000000:ℝ)*P^1 + (-122187931945715719951142500000000000:ℝ)*P^2 + (184954937201870922923802500000000000:ℝ)*P^3 + (-498206020568703810540297500000000000:ℝ)*P^4 + (-29829944323591428435667500000000000:ℝ)*P^5 + (39066626127859613653170000000000000:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 10 6 0 = -202272124586698013400210000000000000 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 10 6 1 = 266867484211687265791145000000000000 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 10 6 2 = -122187931945715719951142500000000000 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 10 6 3 = 184954937201870922923802500000000000 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 10 6 4 = -498206020568703810540297500000000000 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 10 6 5 = -29829944323591428435667500000000000 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 10 6 6 = 39066626127859613653170000000000000 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized10Row07 (P : ℝ) :
    earlyCollapsedZRow 10 7 P = (-148042374695821601181230625000000000:ℝ)*P^0 + (-65125231500776942580790000000000000:ℝ)*P^1 + (407638902760429096593749375000000000:ℝ)*P^2 + (-169759402045991774618717500000000000:ℝ)*P^3 + (-147328730403936929949269375000000000:ℝ)*P^4 + (-380891339648942497355612500000000000:ℝ)*P^5 + (13332157382342843688670625000000000:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 10 7 0 = -148042374695821601181230625000000000 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 10 7 1 = -65125231500776942580790000000000000 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 10 7 2 = 407638902760429096593749375000000000 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 10 7 3 = -169759402045991774618717500000000000 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 10 7 4 = -147328730403936929949269375000000000 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 10 7 5 = -380891339648942497355612500000000000 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 10 7 6 = 13332157382342843688670625000000000 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized10Row08 (P : ℝ) :
    earlyCollapsedZRow 10 8 P = (-14072357587354040208797500000000000:ℝ)*P^0 + (-21973183336103975830978750000000000:ℝ)*P^1 + (281247027274951594700221250000000000:ℝ)*P^2 + (-382092446953575328624920000000000000:ℝ)*P^3 + (130242245603979181589867500000000000:ℝ)*P^4 + (-57601040309746226933461250000000000:ℝ)*P^5 + (-11957161074929158511131250000000000:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 10 8 0 = -14072357587354040208797500000000000 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 10 8 1 = -21973183336103975830978750000000000 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 10 8 2 = 281247027274951594700221250000000000 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 10 8 3 = -382092446953575328624920000000000000 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 10 8 4 = 130242245603979181589867500000000000 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 10 8 5 = -57601040309746226933461250000000000 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 10 8 6 = -11957161074929158511131250000000000 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized10Row09 (P : ℝ) :
    earlyCollapsedZRow 10 9 P = (6094861151534760923985625000000000:ℝ)*P^0 + (-15038905451388087748831250000000000:ℝ)*P^1 + (132081096239634702164926875000000000:ℝ)*P^2 + (-227157534965914486189360000000000000:ℝ)*P^3 + (65395467884552534377531875000000000:ℝ)*P^4 + (56069532162867108462111250000000000:ℝ)*P^5 + (-4225123541121703911164375000000000:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 10 9 0 = 6094861151534760923985625000000000 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 10 9 1 = -15038905451388087748831250000000000 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 10 9 2 = 132081096239634702164926875000000000 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 10 9 3 = -227157534965914486189360000000000000 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 10 9 4 = 65395467884552534377531875000000000 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 10 9 5 = 56069532162867108462111250000000000 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 10 9 6 = -4225123541121703911164375000000000 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized10Row10 (P : ℝ) :
    earlyCollapsedZRow 10 10 P = (898816876323771458733750000000000:ℝ)*P^0 + (-14968933189796338140150000000000000:ℝ)*P^1 + (51390672878774619632756250000000000:ℝ)*P^2 + (-55216893714888406480582500000000000:ℝ)*P^3 + (-592628037665207041631250000000000:ℝ)*P^4 + (21870351432274556013772500000000000:ℝ)*P^5 + (1257677715977769263501250000000000:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 10 10 0 = 898816876323771458733750000000000 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 10 10 1 = -14968933189796338140150000000000000 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 10 10 2 = 51390672878774619632756250000000000 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 10 10 3 = -55216893714888406480582500000000000 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 10 10 4 = -592628037665207041631250000000000 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 10 10 5 = 21870351432274556013772500000000000 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 10 10 6 = 1257677715977769263501250000000000 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized10Row11 (P : ℝ) :
    earlyCollapsedZRow 10 11 P = (473402321367037425818437500000000:ℝ)*P^0 + (-5676778450883524394340000000000000:ℝ)*P^1 + (11330791805392371030147187500000000:ℝ)*P^2 + (-4646418208586031890362500000000000:ℝ)*P^3 + (-4407351250794733825107187500000000:ℝ)*P^4 + (2574625627097466892942500000000000:ℝ)*P^5 + (704638854079303055301562500000000:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 10 11 0 = 473402321367037425818437500000000 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 10 11 1 = -5676778450883524394340000000000000 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 10 11 2 = 11330791805392371030147187500000000 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 10 11 3 = -4646418208586031890362500000000000 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 10 11 4 = -4407351250794733825107187500000000 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 10 11 5 = 2574625627097466892942500000000000 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 10 11 6 = 704638854079303055301562500000000 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized10Row12 (P : ℝ) :
    earlyCollapsedZRow 10 12 P = (237848278235068773720000000000000:ℝ)*P^0 + (-930214438378120315861875000000000:ℝ)*P^1 + (995592377102173020883125000000000:ℝ)*P^2 + (210148558325557903721250000000000:ℝ)*P^3 + (-647204675799832680003750000000000:ℝ)*P^4 + (39057985675171610780625000000000:ℝ)*P^5 + (94771914839981686760625000000000:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 10 12 0 = 237848278235068773720000000000000 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 10 12 1 = -930214438378120315861875000000000 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 10 12 2 = 995592377102173020883125000000000 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 10 12 3 = 210148558325557903721250000000000 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 10 12 4 = -647204675799832680003750000000000 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 10 12 5 = 39057985675171610780625000000000 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 10 12 6 = 94771914839981686760625000000000 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized10Row13 (P : ℝ) :
    earlyCollapsedZRow 10 13 P = (28605437338429007260312500000000:ℝ)*P^0 + (-57210874676858014520625000000000:ℝ)*P^1 + (8756766532172145079687500000000:ℝ)*P^2 + (39697341612513724361250000000000:ℝ)*P^3 + (-16405534033742916700312500000000:ℝ)*P^4 + (-6886273545027890960625000000000:ℝ)*P^5 + (3443136772513945480312500000000:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 10 13 0 = 28605437338429007260312500000000 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 10 13 1 = -57210874676858014520625000000000 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 10 13 2 = 8756766532172145079687500000000 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 10 13 3 = 39697341612513724361250000000000 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 10 13 4 = -16405534033742916700312500000000 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 10 13 5 = -6886273545027890960625000000000 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 10 13 6 = 3443136772513945480312500000000 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

theorem earlyGapValue10 (Y P : ℝ) :
    eval (10:ℝ) (earlyGapPolynomial Y P) =
      eval (10:ℝ) (earlyGapCoefficientPolynomial Y P) := by
  rw [earlyGapPolynomial_eval,earlyGapCoefficientPolynomial_eval]
  have hc : (10:ℝ) = ((10:ℤ):ℝ) := by norm_num
  rw [show (∑ i ∈ Finset.range 14, (10:ℝ)^i * gapEarlyYRow i Y P) =
    ∑ i ∈ Finset.range 14, ((10:ℤ):ℝ)^i * gapEarlyYRow i Y P from by rw [←hc]]
  rw [earlyGapCoefficients_collapse]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [earlySpecialized10Row00,earlySpecialized10Row01,earlySpecialized10Row02,earlySpecialized10Row03,earlySpecialized10Row04,earlySpecialized10Row05,earlySpecialized10Row06,earlySpecialized10Row07,earlySpecialized10Row08,earlySpecialized10Row09,earlySpecialized10Row10,earlySpecialized10Row11,earlySpecialized10Row12,earlySpecialized10Row13]
  unfold gapEarlyExpr coreHalfGapNumerator coreHalfGapZ
  dsimp only
  norm_num [Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_zero, Matrix.cons_val_succ] <;> ring

#print axioms earlyGapValue10
end QuantumFormalizations.HammingBound
