module

import QuantumFormalizations.HammingBound.QutritEarlyGapValue00
public import QuantumFormalizations.HammingBound.QutritEarlyGapInterpolationCoefficients

@[expose] public section
namespace QuantumFormalizations.HammingBound
open scoped BigOperators Matrix
open Polynomial

set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

private theorem earlySpecialized01Row00 (P : ℝ) :
    earlyCollapsedZRow 1 0 P = (3868193788975152062212001449695552:ℝ)*P^0 + (-663461306516996111548300747336960:ℝ)*P^1 + (934350084920963853523857938449728:ℝ)*P^2 + (2181438988707161150646565911032320:ℝ)*P^3 + (1672836399023404198536660774891968:ℝ)*P^4 + (-53219244926429809712763631125760:ℝ)*P^5 + (235569850134811532376756105152:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 1 0 0 = 3868193788975152062212001449695552 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 1 0 1 = -663461306516996111548300747336960 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 1 0 2 = 934350084920963853523857938449728 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 1 0 3 = 2181438988707161150646565911032320 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 1 0 4 = 1672836399023404198536660774891968 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 1 0 5 = -53219244926429809712763631125760 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 1 0 6 = 235569850134811532376756105152 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized01Row01 (P : ℝ) :
    earlyCollapsedZRow 1 1 P = (8433378303943297181738059502433408:ℝ)*P^0 + (-3422084349596683229515015561528832:ℝ)*P^1 + (13547483790752863732266224754112640:ℝ)*P^2 + (30978328665467829069354306338274304:ℝ)*P^3 + (51349175628649530373812876083462528:ℝ)*P^4 + (-2056453380172182873172312187172352:ℝ)*P^5 + (10984071692311636068799094559104:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 1 1 0 = 8433378303943297181738059502433408 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 1 1 1 = -3422084349596683229515015561528832 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 1 1 2 = 13547483790752863732266224754112640 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 1 1 3 = 30978328665467829069354306338274304 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 1 1 4 = 51349175628649530373812876083462528 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 1 1 5 = -2056453380172182873172312187172352 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 1 1 6 = 10984071692311636068799094559104 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized01Row02 (P : ℝ) :
    earlyCollapsedZRow 1 2 P = (-14893297595426788809751942957060496:ℝ)*P^0 + (-31100063502200771468709198745118656:ℝ)*P^1 + (126787363118871872634171681265127280:ℝ)*P^2 + (-61101085846569708205420302895165056:ℝ)*P^3 + (573582780639574298498316092419496912:ℝ)*P^4 + (-31207459940458896209973589190195648:ℝ)*P^5 + (210810764311028171925648318723664:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 1 2 0 = -14893297595426788809751942957060496 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 1 2 1 = -31100063502200771468709198745118656 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 1 2 2 = 126787363118871872634171681265127280 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 1 2 3 = -61101085846569708205420302895165056 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 1 2 4 = 573582780639574298498316092419496912 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 1 2 5 = -31207459940458896209973589190195648 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 1 2 6 = 210810764311028171925648318723664 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized01Row03 (P : ℝ) :
    earlyCollapsedZRow 1 3 P = (86589817767408681093188636549112512:ℝ)*P^0 + (-499428592263979770503288426956166656:ℝ)*P^1 + (1159722012802173306424470227133593536:ℝ)*P^2 + (-2215858453283185767074594693727288320:ℝ)*P^3 + (2620869231432972454506292015880450112:ℝ)*P^4 + (-227780665186744966655339683960696320:ℝ)*P^5 + (2110529543631399720008065172387136:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 1 3 0 = 86589817767408681093188636549112512 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 1 3 1 = -499428592263979770503288426956166656 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 1 3 2 = 1159722012802173306424470227133593536 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 1 3 3 = -2215858453283185767074594693727288320 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 1 3 4 = 2620869231432972454506292015880450112 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 1 3 5 = -227780665186744966655339683960696320 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 1 3 6 = 2110529543631399720008065172387136 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized01Row04 (P : ℝ) :
    earlyCollapsedZRow 1 4 P = (35600866108020604026252921198983424:ℝ)*P^0 + (-596499097940531569380721809465300992:ℝ)*P^1 + (2979863339302976698843888281528743168:ℝ)*P^2 + (-5127912046385031471244011506655154176:ℝ)*P^3 + (2772529410204290257172733134287399680:ℝ)*P^4 + (-744689498054026202771499367452891136:ℝ)*P^5 + (11334405995474296235738360086898432:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 1 4 0 = 35600866108020604026252921198983424 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 1 4 1 = -596499097940531569380721809465300992 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 1 4 2 = 2979863339302976698843888281528743168 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 1 4 3 = -5127912046385031471244011506655154176 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 1 4 4 = 2772529410204290257172733134287399680 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 1 4 5 = -744689498054026202771499367452891136 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 1 4 6 = 11334405995474296235738360086898432 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized01Row05 (P : ℝ) :
    earlyCollapsedZRow 1 5 P = (-414397168701792120633471208088263680:ℝ)*P^0 + (3054001981551856559357032011106615296:ℝ)*P^1 + (-9156622814413626912739905353815165952:ℝ)*P^2 + (12781165413372060265642453029650104320:ℝ)*P^3 + (-6897316142544274849757786292667634688:ℝ)*P^4 + (-459425611737150001989540557967785984:ℝ)*P^5 + (28257068517372971415830426728741888:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 1 5 0 = -414397168701792120633471208088263680 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 1 5 1 = 3054001981551856559357032011106615296 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 1 5 2 = -9156622814413626912739905353815165952 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 1 5 3 = 12781165413372060265642453029650104320 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 1 5 4 = -6897316142544274849757786292667634688 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 1 5 5 = -459425611737150001989540557967785984 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 1 5 6 = 28257068517372971415830426728741888 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized01Row06 (P : ℝ) :
    earlyCollapsedZRow 1 6 P = (595121073614639103803224874870390784:ℝ)*P^0 + (-3635389506995710271613958369250492416:ℝ)*P^1 + (8892302523561808383584023084800770048:ℝ)*P^2 + (-10054817726803671886075998717032955904:ℝ)*P^3 + (3870527786874182971823038469222318080:ℝ)*P^4 + (1611583913435738768863047367420821504:ℝ)*P^5 + (8786983227915560726517323344379904:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 1 6 0 = 595121073614639103803224874870390784 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 1 6 1 = -3635389506995710271613958369250492416 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 1 6 2 = 8892302523561808383584023084800770048 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 1 6 3 = -10054817726803671886075998717032955904 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 1 6 4 = 3870527786874182971823038469222318080 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 1 6 5 = 1611583913435738768863047367420821504 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 1 6 6 = 8786983227915560726517323344379904 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized01Row07 (P : ℝ) :
    earlyCollapsedZRow 1 7 P = (-425569645518081391741896108688932864:ℝ)*P^0 + (2220553871265959694811900164071358464:ℝ)*P^1 + (-4540581908790943773357096379197423616:ℝ)*P^2 + (3987801836348335065958909110087581696:ℝ)*P^3 + (-694378685323926604502347551005081600:ℝ)*P^4 + (-1080534002674653282621454998809214976:ℝ)*P^5 + (-52318678910497518577407701192802304:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 1 7 0 = -425569645518081391741896108688932864 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 1 7 1 = 2220553871265959694811900164071358464 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 1 7 2 = -4540581908790943773357096379197423616 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 1 7 3 = 3987801836348335065958909110087581696 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 1 7 4 = -694378685323926604502347551005081600 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 1 7 5 = -1080534002674653282621454998809214976 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 1 7 6 = -52318678910497518577407701192802304 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized01Row08 (P : ℝ) :
    earlyCollapsedZRow 1 8 P = (182292052651690309362276048089120768:ℝ)*P^0 + (-815548380770005977345951371833114624:ℝ)*P^1 + (1387319100147341321681827972046127104:ℝ)*P^2 + (-868764469040478448535879444135411712:ℝ)*P^3 + (-118136105973925363896649922301132800:ℝ)*P^4 + (336665485406339458131845584453107712:ℝ)*P^5 + (37517375077602942184091283884081152:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 1 8 0 = 182292052651690309362276048089120768 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 1 8 1 = -815548380770005977345951371833114624 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 1 8 2 = 1387319100147341321681827972046127104 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 1 8 3 = -868764469040478448535879444135411712 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 1 8 4 = -118136105973925363896649922301132800 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 1 8 5 = 336665485406339458131845584453107712 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 1 8 6 = 37517375077602942184091283884081152 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized01Row09 (P : ℝ) :
    earlyCollapsedZRow 1 9 P = (-49690634437059474280278247407091712:ℝ)*P^0 + (190229597269665724430906454704128000:ℝ)*P^1 + (-263910532793481763707032746082697216:ℝ)*P^2 + (95671724809628367108356521399943168:ℝ)*P^3 + (75809003175682184232844375067983872:ℝ)*P^4 + (-55066265510323376068491668344537088:ℝ)*P^5 + (-12324823498114170860973440865665024:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 1 9 0 = -49690634437059474280278247407091712 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 1 9 1 = 190229597269665724430906454704128000 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 1 9 2 = -263910532793481763707032746082697216 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 1 9 3 = 95671724809628367108356521399943168 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 1 9 4 = 75809003175682184232844375067983872 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 1 9 5 = -55066265510323376068491668344537088 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 1 9 6 = -12324823498114170860973440865665024 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized01Row10 (P : ℝ) :
    earlyCollapsedZRow 1 10 P = (8707083441041881983647759418261504:ℝ)*P^0 + (-28418123409224937538298003098435584:ℝ)*P^1 + (30908000738518406649727754465968128:ℝ)*P^2 + (-1985157439690160795023114890117120:ℝ)*P^3 + (-14440288795921960672114378121674752:ℝ)*P^4 + (4449603336970326155079970348597248:ℝ)*P^5 + (2183437078314211977390244365336576:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 1 10 0 = 8707083441041881983647759418261504 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 1 10 1 = -28418123409224937538298003098435584 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 1 10 2 = 30908000738518406649727754465968128 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 1 10 3 = -1985157439690160795023114890117120 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 1 10 4 = -14440288795921960672114378121674752 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 1 10 5 = 4449603336970326155079970348597248 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 1 10 6 = 2183437078314211977390244365336576 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized01Row11 (P : ℝ) :
    earlyCollapsedZRow 1 11 P = (-950512867212592375735650764193792:ℝ)*P^0 + (2635978485683978187204252489744384:ℝ)*P^1 + (-2079800350664360341322928155000832:ℝ)*P^2 + (-687396147997103261590782688100352:ℝ)*P^3 + (1349415187163058465308670506827776:ℝ)*P^4 + (-98313722844034205804769501511680:ℝ)*P^5 + (-211891077250875878537004847202304:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 1 11 0 = -950512867212592375735650764193792 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 1 11 1 = 2635978485683978187204252489744384 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 1 11 2 = -2079800350664360341322928155000832 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 1 11 3 = -687396147997103261590782688100352 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 1 11 4 = 1349415187163058465308670506827776 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 1 11 5 = -98313722844034205804769501511680 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 1 11 6 = -211891077250875878537004847202304 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized01Row12 (P : ℝ) :
    earlyCollapsedZRow 1 12 P = (58805024034020066876404178878464:ℝ)*P^0 + (-138373647876482495023360317063168:ℝ)*P^1 + (66466883455483511736928152059904:ℝ)*P^2 + (70527334480806604593081914228736:ℝ)*P^3 + (-59958248072785773130045804511232:ℝ)*P^4 + (-7813113446983948589873428955136:ℝ)*P^5 + (10345767425942033536865305362432:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 1 12 0 = 58805024034020066876404178878464 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 1 12 1 = -138373647876482495023360317063168 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 1 12 2 = 66466883455483511736928152059904 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 1 12 3 = 70527334480806604593081914228736 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 1 12 4 = -59958248072785773130045804511232 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 1 12 5 = -7813113446983948589873428955136 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 1 12 6 = 10345767425942033536865305362432 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized01Row13 (P : ℝ) :
    earlyCollapsedZRow 1 13 P = (-1572600548561022338570095951872:ℝ)*P^0 + (3145201097122044677140191903744:ℝ)*P^1 + (-481408331192149695480641617920:ℝ)*P^2 + (-2182384434737745286178908667904:ℝ)*P^3 + (901903771498762082553528582144:ℝ)*P^4 + (378576891740221121071851503616:ℝ)*P^5 + (-189288445870110560535925751808:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 1 13 0 = -1572600548561022338570095951872 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 1 13 1 = 3145201097122044677140191903744 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 1 13 2 = -481408331192149695480641617920 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 1 13 3 = -2182384434737745286178908667904 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 1 13 4 = 901903771498762082553528582144 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 1 13 5 = 378576891740221121071851503616 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 1 13 6 = -189288445870110560535925751808 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

theorem earlyGapValue01 (Y P : ℝ) :
    eval (1:ℝ) (earlyGapPolynomial Y P) =
      eval (1:ℝ) (earlyGapCoefficientPolynomial Y P) := by
  rw [earlyGapPolynomial_eval,earlyGapCoefficientPolynomial_eval]
  have hc : (1:ℝ) = ((1:ℤ):ℝ) := by norm_num
  rw [show (∑ i ∈ Finset.range 14, (1:ℝ)^i * gapEarlyYRow i Y P) =
    ∑ i ∈ Finset.range 14, ((1:ℤ):ℝ)^i * gapEarlyYRow i Y P from by rw [←hc]]
  rw [earlyGapCoefficients_collapse]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [earlySpecialized01Row00,earlySpecialized01Row01,earlySpecialized01Row02,earlySpecialized01Row03,earlySpecialized01Row04,earlySpecialized01Row05,earlySpecialized01Row06,earlySpecialized01Row07,earlySpecialized01Row08,earlySpecialized01Row09,earlySpecialized01Row10,earlySpecialized01Row11,earlySpecialized01Row12,earlySpecialized01Row13]
  unfold gapEarlyExpr coreHalfGapNumerator coreHalfGapZ
  dsimp only
  norm_num [Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_zero, Matrix.cons_val_succ] <;> ring

#print axioms earlyGapValue01
end QuantumFormalizations.HammingBound
