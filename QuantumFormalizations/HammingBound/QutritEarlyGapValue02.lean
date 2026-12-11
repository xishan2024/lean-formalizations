module

import QuantumFormalizations.HammingBound.QutritEarlyGapValue01
public import QuantumFormalizations.HammingBound.QutritEarlyGapInterpolationCoefficients

@[expose] public section
namespace QuantumFormalizations.HammingBound
open scoped BigOperators Matrix
open Polynomial

set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

private theorem earlySpecialized02Row00 (P : ℝ) :
    earlyCollapsedZRow 2 0 P = (40922850317255982386965363672940544:ℝ)*P^0 + (-12266653005685863462415840405094400:ℝ)*P^1 + (7499709229223503300934643264454656:ℝ)*P^2 + (29062839268607537338050765961297920:ℝ)*P^3 + (19854474898557825289683806938791936:ℝ)*P^4 + (-1349556384618640786334602187243520:ℝ)*P^5 + (11659862943038593799340566052864:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 2 0 0 = 40922850317255982386965363672940544 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 2 0 1 = -12266653005685863462415840405094400 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 2 0 2 = 7499709229223503300934643264454656 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 2 0 3 = 29062839268607537338050765961297920 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 2 0 4 = 19854474898557825289683806938791936 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 2 0 5 = -1349556384618640786334602187243520 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 2 0 6 = 11659862943038593799340566052864 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized02Row01 (P : ℝ) :
    earlyCollapsedZRow 2 1 P = (-3570760665241951246890208012468224:ℝ)*P^0 + (-11997270337862361854260848760848384:ℝ)*P^1 + (20786180055610566786349139850362880:ℝ)*P^2 + (152840783528536261301529061120278528:ℝ)*P^3 + (217586886554937264039298819093364736:ℝ)*P^4 + (-18808658105093930024507386511622144:ℝ)*P^5 + (197380093710874274790374346129408:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 2 1 0 = -3570760665241951246890208012468224 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 2 1 1 = -11997270337862361854260848760848384 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 2 1 2 = 20786180055610566786349139850362880 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 2 1 3 = 152840783528536261301529061120278528 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 2 1 4 = 217586886554937264039298819093364736 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 2 1 5 = -18808658105093930024507386511622144 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 2 1 6 = 197380093710874274790374346129408 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized02Row02 (P : ℝ) :
    earlyCollapsedZRow 2 2 P = (-50056309373130823978622387886216192:ℝ)*P^0 + (17050168222122066750398963909173248:ℝ)*P^1 + (63490696729879049003989397425904640:ℝ)*P^2 + (-74296571635344589693747638750461952:ℝ)*P^3 + (832058909005584983805688849004381184:ℝ)*P^4 + (-100558182749634195340206166274727936:ℝ)*P^5 + (1354597431960345487322391154603008:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 2 2 0 = -50056309373130823978622387886216192 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 2 2 1 = 17050168222122066750398963909173248 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 2 2 2 = 63490696729879049003989397425904640 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 2 2 3 = -74296571635344589693747638750461952 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 2 2 4 = 832058909005584983805688849004381184 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 2 2 5 = -100558182749634195340206166274727936 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 2 2 6 = 1354597431960345487322391154603008 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized02Row03 (P : ℝ) :
    earlyCollapsedZRow 2 3 P = (65808833957006432620057612275665664:ℝ)*P^0 + (-186366321383727597291205677889892352:ℝ)*P^1 + (422976946479985121962564557246373632:ℝ)*P^2 + (-1138127259645018498279023478493839360:ℝ)*P^3 + (1122211486386787030071043598909063424:ℝ)*P^4 + (-244396209671568424229217802360934400:ℝ)*P^5 + (4706367728984743640808088782427392:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 2 3 0 = 65808833957006432620057612275665664 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 2 3 1 = -186366321383727597291205677889892352 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 2 3 2 = 422976946479985121962564557246373632 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 2 3 3 = -1138127259645018498279023478493839360 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 2 3 4 = 1122211486386787030071043598909063424 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 2 3 5 = -244396209671568424229217802360934400 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 2 3 6 = 4706367728984743640808088782427392 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized02Row04 (P : ℝ) :
    earlyCollapsedZRow 2 4 P = (-34113174513865018221313125963712512:ℝ)*P^0 + (82767956479894150671745049337340416:ℝ)*P^1 + (171929815577939772519548910440403456:ℝ)*P^2 + (-257011259103631532606538406917399552:ℝ)*P^3 + (-209395093196077859404202524767267840:ℝ)*P^4 + (-212802652543638126068375428815109632:ℝ)*P^5 + (8134009306201939267789278073496064:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 2 4 0 = -34113174513865018221313125963712512 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 2 4 1 = 82767956479894150671745049337340416 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 2 4 2 = 171929815577939772519548910440403456 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 2 4 3 = -257011259103631532606538406917399552 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 2 4 4 = -209395093196077859404202524767267840 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 2 4 5 = -212802652543638126068375428815109632 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 2 4 6 = 8134009306201939267789278073496064 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized02Row05 (P : ℝ) :
    earlyCollapsedZRow 2 5 P = (-20433790089368295309771813910275840:ℝ)*P^0 + (247905154451860928582677046401900032:ℝ)*P^1 + (-1070034743687574826085522972622614784:ℝ)*P^2 + (1688711626500365032770882991493975040:ℝ)*P^3 + (-879031093078965638528363523442012416:ℝ)*P^4 + (98340948271622664965266705171994112:ℝ)*P^5 + (4602102648742884928375907170765056:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 2 5 0 = -20433790089368295309771813910275840 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 2 5 1 = 247905154451860928582677046401900032 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 2 5 2 = -1070034743687574826085522972622614784 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 2 5 3 = 1688711626500365032770882991493975040 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 2 5 4 = -879031093078965638528363523442012416 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 2 5 5 = 98340948271622664965266705171994112 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 2 5 6 = 4602102648742884928375907170765056 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized02Row06 (P : ℝ) :
    earlyCollapsedZRow 2 6 P = (42563027938544205514903769811038208:ℝ)*P^0 + (-321681400740863089154084278443773952:ℝ)*P^1 + (953606640945327806352992796485093376:ℝ)*P^2 + (-1230893660990413749549527486623070208:ℝ)*P^3 + (518098995008564098694043678278400000:ℝ)*P^4 + (134043407661660789748783290463438848:ℝ)*P^5 + (-3734396124190093141696557291958272:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 2 6 0 = 42563027938544205514903769811038208 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 2 6 1 = -321681400740863089154084278443773952 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 2 6 2 = 953606640945327806352992796485093376 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 2 6 3 = -1230893660990413749549527486623070208 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 2 6 4 = 518098995008564098694043678278400000 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 2 6 5 = 134043407661660789748783290463438848 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 2 6 6 = -3734396124190093141696557291958272 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized02Row07 (P : ℝ) :
    earlyCollapsedZRow 2 7 P = (-28738760554005653943322457226951168:ℝ)*P^0 + (176597114372224913335491142854524928:ℝ)*P^1 + (-414120257823944424474706371762903552:ℝ)*P^2 + (417085572193170430984688088193001472:ℝ)*P^3 + (-97486195272967637246111583706007040:ℝ)*P^4 + (-98683181206627083785734610656438272:ℝ)*P^5 + (-2580716917354308952635583439021568:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 2 7 0 = -28738760554005653943322457226951168 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 2 7 1 = 176597114372224913335491142854524928 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 2 7 2 = -414120257823944424474706371762903552 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 2 7 3 = 417085572193170430984688088193001472 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 2 7 4 = -97486195272967637246111583706007040 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 2 7 5 = -98683181206627083785734610656438272 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 2 7 6 = -2580716917354308952635583439021568 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized02Row08 (P : ℝ) :
    earlyCollapsedZRow 2 8 P = (10821600358494379730148724550608896:ℝ)*P^0 + (-55236750269112744725200804811209728:ℝ)*P^1 + (104787776675738368212660189706503168:ℝ)*P^2 + (-76350893685185089034151930806943744:ℝ)*P^3 + (-3001163055407802572771919400519680:ℝ)*P^4 + (27059220838294641420345716363541504:ℝ)*P^5 + (2342078412809586315868336899677184:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 2 8 0 = 10821600358494379730148724550608896 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 2 8 1 = -55236750269112744725200804811209728 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 2 8 2 = 104787776675738368212660189706503168 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 2 8 3 = -76350893685185089034151930806943744 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 2 8 4 = -3001163055407802572771919400519680 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 2 8 5 = 27059220838294641420345716363541504 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 2 8 6 = 2342078412809586315868336899677184 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized02Row09 (P : ℝ) :
    earlyCollapsedZRow 2 9 P = (-2520803482919202661529964064740864:ℝ)*P^0 + (10693469357810535504575100400634880:ℝ)*P^1 + (-16282684656378304261574352867205632:ℝ)*P^2 + (7257082164439743804635204596678656:ℝ)*P^3 + (4051517213280184349994346012798464:ℝ)*P^4 + (-3700951353332014465810782639737856:ℝ)*P^5 + (-694062819654886490340435849819648:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 2 9 0 = -2520803482919202661529964064740864 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 2 9 1 = 10693469357810535504575100400634880 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 2 9 2 = -16282684656378304261574352867205632 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 2 9 3 = 7257082164439743804635204596678656 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 2 9 4 = 4051517213280184349994346012798464 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 2 9 5 = -3700951353332014465810782639737856 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 2 9 6 = -694062819654886490340435849819648 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized02Row10 (P : ℝ) :
    earlyCollapsedZRow 2 10 P = (371304593149475991522612511761408:ℝ)*P^0 + (-1305248835044254279872741341626368:ℝ)*P^1 + (1543255222891192408452382094969856:ℝ)*P^2 + (-212030094473395319718807348971520:ℝ)*P^3 + (-677471892434765939211687886961664:ℝ)*P^4 + (248594666303107652169199333902336:ℝ)*P^5 + (102872168262059669587564704893952:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 2 10 0 = 371304593149475991522612511761408 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 2 10 1 = -1305248835044254279872741341626368 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 2 10 2 = 1543255222891192408452382094969856 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 2 10 3 = -212030094473395319718807348971520 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 2 10 4 = -677471892434765939211687886961664 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 2 10 5 = 248594666303107652169199333902336 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 2 10 6 = 102872168262059669587564704893952 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized02Row11 (P : ℝ) :
    earlyCollapsedZRow 2 11 P = (-33669198440323351059347060523264:ℝ)*P^0 + (97868801362403318768427246133248:ℝ)*P^1 + (-83341626355561973377246988961024:ℝ)*P^2 + (-21249384774835398736636464850944:ℝ)*P^3 + (51994091705869753166198404576512:ℝ)*P^4 + (-5250033665240621632459274926080:ℝ)*P^5 + (-8091229844613670224180533653248:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 2 11 0 = -33669198440323351059347060523264 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 2 11 1 = 97868801362403318768427246133248 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 2 11 2 = -83341626355561973377246988961024 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 2 11 3 = -21249384774835398736636464850944 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 2 11 4 = 51994091705869753166198404576512 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 2 11 5 = -5250033665240621632459274926080 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 2 11 6 = -8091229844613670224180533653248 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized02Row12 (P : ℝ) :
    earlyCollapsedZRow 2 12 P = (1713285896377575608668745883648:ℝ)*P^0 + (-4121139267342693694363888498176:ℝ)*P^1 + (2112290565174061191846549600768:ℝ)*P^2 + (2036648562707838193705930171392:ℝ)*P^3 + (-1844765809740258583626345729024:ℝ)*P^4 + (-210545191367592976962047503872:ℝ)*P^5 + (314225244191070260731056075264:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 2 12 0 = 1713285896377575608668745883648 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 2 12 1 = -4121139267342693694363888498176 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 2 12 2 = 2112290565174061191846549600768 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 2 12 3 = 2036648562707838193705930171392 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 2 12 4 = -1844765809740258583626345729024 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 2 12 5 = -210545191367592976962047503872 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 2 12 6 = 314225244191070260731056075264 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized02Row13 (P : ℝ) :
    earlyCollapsedZRow 2 13 P = (-37360686427108270196558402304:ℝ)*P^0 + (74721372854216540393116804608:ℝ)*P^1 + (-11436944824624980672415837440:ℝ)*P^2 + (-51847483204966579048285129728:ℝ)*P^3 + (21426766018379045423015793408:ℝ)*P^4 + (8993951168208488202253542912:ℝ)*P^5 + (-4496975584104244101126771456:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 2 13 0 = -37360686427108270196558402304 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 2 13 1 = 74721372854216540393116804608 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 2 13 2 = -11436944824624980672415837440 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 2 13 3 = -51847483204966579048285129728 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 2 13 4 = 21426766018379045423015793408 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 2 13 5 = 8993951168208488202253542912 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 2 13 6 = -4496975584104244101126771456 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

theorem earlyGapValue02 (Y P : ℝ) :
    eval (2:ℝ) (earlyGapPolynomial Y P) =
      eval (2:ℝ) (earlyGapCoefficientPolynomial Y P) := by
  rw [earlyGapPolynomial_eval,earlyGapCoefficientPolynomial_eval]
  have hc : (2:ℝ) = ((2:ℤ):ℝ) := by norm_num
  rw [show (∑ i ∈ Finset.range 14, (2:ℝ)^i * gapEarlyYRow i Y P) =
    ∑ i ∈ Finset.range 14, ((2:ℤ):ℝ)^i * gapEarlyYRow i Y P from by rw [←hc]]
  rw [earlyGapCoefficients_collapse]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [earlySpecialized02Row00,earlySpecialized02Row01,earlySpecialized02Row02,earlySpecialized02Row03,earlySpecialized02Row04,earlySpecialized02Row05,earlySpecialized02Row06,earlySpecialized02Row07,earlySpecialized02Row08,earlySpecialized02Row09,earlySpecialized02Row10,earlySpecialized02Row11,earlySpecialized02Row12,earlySpecialized02Row13]
  unfold gapEarlyExpr coreHalfGapNumerator coreHalfGapZ
  dsimp only
  norm_num [Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_zero, Matrix.cons_val_succ] <;> ring

#print axioms earlyGapValue02
end QuantumFormalizations.HammingBound
