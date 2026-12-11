module

import QuantumFormalizations.HammingBound.QutritEarlyGapValue07
public import QuantumFormalizations.HammingBound.QutritEarlyGapInterpolationCoefficients

@[expose] public section
namespace QuantumFormalizations.HammingBound
open scoped BigOperators Matrix
open Polynomial

set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

private theorem earlySpecialized08Row00 (P : ℝ) :
    earlyCollapsedZRow 8 0 P = (887079690456731405283958401055850496:ℝ)*P^0 + (-1380858855519972785939138419611402240:ℝ)*P^1 + (298951583543343718257243305986228224:ℝ)*P^2 + (2009004089845307579979051715547627520:ℝ)*P^3 + (453532347046969969492971372039634944:ℝ)*P^4 + (-255530803152030680903912597728788480:ℝ)*P^5 + (7744120875180277770363888558145536:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 8 0 0 = 887079690456731405283958401055850496 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 8 0 1 = -1380858855519972785939138419611402240 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 8 0 2 = 298951583543343718257243305986228224 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 8 0 3 = 2009004089845307579979051715547627520 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 8 0 4 = 453532347046969969492971372039634944 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 8 0 5 = -255530803152030680903912597728788480 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 8 0 6 = 7744120875180277770363888558145536 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized08Row01 (P : ℝ) :
    earlyCollapsedZRow 8 1 P = (1039186450826329852367047145117712384:ℝ)*P^0 + (-1100220261581516355002076150362013696:ℝ)*P^1 + (73555902897011228964081638697861120:ℝ)*P^2 + (-1554487132849064100439821854365974528:ℝ)*P^3 + (-667972237443138650247766279314210816:ℝ)*P^4 + (594158625195139126172368988383739904:ℝ)*P^5 + (-23746765646503810959539280248045568:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 8 1 0 = 1039186450826329852367047145117712384 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 8 1 1 = -1100220261581516355002076150362013696 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 8 1 2 = 73555902897011228964081638697861120 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 8 1 3 = -1554487132849064100439821854365974528 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 8 1 4 = -667972237443138650247766279314210816 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 8 1 5 = 594158625195139126172368988383739904 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 8 1 6 = -23746765646503810959539280248045568 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized08Row02 (P : ℝ) :
    earlyCollapsedZRow 8 2 P = (476575316650391726916832438027026432:ℝ)*P^0 + (95599103092832822170262643274678272:ℝ)*P^1 + (43607271866025075939286489497600000:ℝ)*P^2 + (-1169424055338410897181813047115644928:ℝ)*P^3 + (-109576389884468350434788507998224384:ℝ)*P^4 + (-283655695534040764874973976266276864:ℝ)*P^5 + (21874771213794625728596684121833472:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 8 2 0 = 476575316650391726916832438027026432 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 8 2 1 = 95599103092832822170262643274678272 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 8 2 2 = 43607271866025075939286489497600000 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 8 2 3 = -1169424055338410897181813047115644928 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 8 2 4 = -109576389884468350434788507998224384 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 8 2 5 = -283655695534040764874973976266276864 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 8 2 6 = 21874771213794625728596684121833472 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized08Row03 (P : ℝ) :
    earlyCollapsedZRow 8 3 P = (151095748949934499179845355832344576:ℝ)*P^0 + (569706344989230851093737728871759872:ℝ)*P^1 + (-94071181443192139973212605819912192:ℝ)*P^2 + (422500813875006964022015999292211200:ℝ)*P^3 + (396336723105137863150449045034500096:ℝ)*P^4 + (-240797781223144550665192479003770880:ℝ)*P^5 + (1108342230946608175854476568035328:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 8 3 0 = 151095748949934499179845355832344576 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 8 3 1 = 569706344989230851093737728871759872 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 8 3 2 = -94071181443192139973212605819912192 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 8 3 3 = 422500813875006964022015999292211200 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 8 3 4 = 396336723105137863150449045034500096 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 8 3 5 = -240797781223144550665192479003770880 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 8 3 6 = 1108342230946608175854476568035328 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized08Row04 (P : ℝ) :
    earlyCollapsedZRow 8 4 P = (16587465366022653279657994682499072:ℝ)*P^0 + (334720525977913414291774377533374464:ℝ)*P^1 + (-181139620483457694987887514088636416:ℝ)*P^2 + (378446008244471908081233293991739392:ℝ)*P^3 + (57990227610789383546107996831088640:ℝ)*P^4 + (171947903688110981182685984985710592:ℝ)*P^5 + (-10760325813905793259619405968441344:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 8 4 0 = 16587465366022653279657994682499072 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 8 4 1 = 334720525977913414291774377533374464 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 8 4 2 = -181139620483457694987887514088636416 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 8 4 3 = 378446008244471908081233293991739392 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 8 4 4 = 57990227610789383546107996831088640 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 8 4 5 = 171947903688110981182685984985710592 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 8 4 6 = -10760325813905793259619405968441344 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized08Row05 (P : ℝ) :
    earlyCollapsedZRow 8 5 P = (-28580670193058172927279094004121600:ℝ)*P^0 + (73569531973448877071204949679669248:ℝ)*P^1 + (-47837857618067149833326425526501376:ℝ)*P^2 + (108716497820178718331101111000104960:ℝ)*P^3 + (-110244821179862587996590039077289984:ℝ)*P^4 + (55085345639606593111066466409381888:ℝ)*P^5 + (2182306102311443610087625242968064:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 8 5 0 = -28580670193058172927279094004121600 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 8 5 1 = 73569531973448877071204949679669248 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 8 5 2 = -47837857618067149833326425526501376 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 8 5 3 = 108716497820178718331101111000104960 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 8 5 4 = -110244821179862587996590039077289984 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 8 5 5 = 55085345639606593111066466409381888 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 8 5 6 = 2182306102311443610087625242968064 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized08Row06 (P : ℝ) :
    earlyCollapsedZRow 8 6 P = (-15475501991264386125515255624245248:ℝ)*P^0 + (1307220513030914170179513857605632:ℝ)*P^1 + (30010774499861093729371724540166144:ℝ)*P^2 + (-6242739062574247413371171451666432:ℝ)*P^3 + (-30582916382133664396922879350087680:ℝ)*P^4 + (-34344397767896947471060627055935488:ℝ)*P^5 + (2323773344221056432803798597763072:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 8 6 0 = -15475501991264386125515255624245248 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 8 6 1 = 1307220513030914170179513857605632 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 8 6 2 = 30010774499861093729371724540166144 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 8 6 3 = -6242739062574247413371171451666432 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 8 6 4 = -30582916382133664396922879350087680 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 8 6 5 = -34344397767896947471060627055935488 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 8 6 6 = 2323773344221056432803798597763072 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized08Row07 (P : ℝ) :
    earlyCollapsedZRow 8 7 P = (-2297096852403242159888709838344192:ℝ)*P^0 + (-2241953008766530034312260238450688:ℝ)*P^1 + (25845551794219051364880480194322432:ℝ)*P^2 + (-33439701490734009193202307739779072:ℝ)*P^3 + (11131734498556221166123369726341120:ℝ)*P^4 + (-11116420217522205960911043206504448:ℝ)*P^5 + (-436889624613864638310821466980352:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 8 7 0 = -2297096852403242159888709838344192 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 8 7 1 = -2241953008766530034312260238450688 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 8 7 2 = 25845551794219051364880480194322432 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 8 7 3 = -33439701490734009193202307739779072 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 8 7 4 = 11131734498556221166123369726341120 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 8 7 5 = -11116420217522205960911043206504448 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 8 7 6 = -436889624613864638310821466980352 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized08Row08 (P : ℝ) :
    earlyCollapsedZRow 8 8 P = (159030169365541195056064896036864:ℝ)*P^0 + (-1481783513585910204591805387825152:ℝ)*P^1 + (10832354160905555334062706593175552:ℝ)*P^2 + (-17008817418480787112085489468481536:ℝ)*P^3 + (5757879639163218074166435978608640:ℝ)*P^4 + (1996620500353844747299823360557056:ℝ)*P^5 + (-316686155694772912987795894093824:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 8 8 0 = 159030169365541195056064896036864 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 8 8 1 = -1481783513585910204591805387825152 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 8 8 2 = 10832354160905555334062706593175552 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 8 8 3 = -17008817418480787112085489468481536 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 8 8 4 = 5757879639163218074166435978608640 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 8 8 5 = 1996620500353844747299823360557056 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 8 8 6 = -316686155694772912987795894093824 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized08Row09 (P : ℝ) :
    earlyCollapsedZRow 8 9 P = (90545558631053435519610193127424:ℝ)*P^0 + (-830849246367267814657097216163840:ℝ)*P^1 + (3080286148188301961599924636419072:ℝ)*P^2 + (-3787883026769763311939726679945216:ℝ)*P^3 + (537037419049633815375860689084416:ℝ)*P^4 + (1188818873466431210945525910491136:ℝ)*P^5 + (8359286053115207724402265003008:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 8 9 0 = 90545558631053435519610193127424 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 8 9 1 = -830849246367267814657097216163840 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 8 9 2 = 3080286148188301961599924636419072 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 8 9 3 = -3787883026769763311939726679945216 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 8 9 4 = 537037419049633815375860689084416 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 8 9 5 = 1188818873466431210945525910491136 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 8 9 6 = 8359286053115207724402265003008 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized08Row10 (P : ℝ) :
    earlyCollapsedZRow 8 10 P = (25282259216065876595556196818432:ℝ)*P^0 + (-238053299764276062370869233743872:ℝ)*P^1 + (547774707349189409780663522625024:ℝ)*P^2 + (-388203818370007649045768013496320:ℝ)*P^3 + (-105446089193285229313691724903936:ℝ)*P^4 + (172479617977508241077386095704064:ℝ)*P^5 + (21801631858156532114880436228608:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 8 10 0 = 25282259216065876595556196818432 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 8 10 1 = -238053299764276062370869233743872 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 8 10 2 = 547774707349189409780663522625024 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 8 10 3 = -388203818370007649045768013496320 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 8 10 4 = -105446089193285229313691724903936 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 8 10 5 = 172479617977508241077386095704064 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 8 10 6 = 21801631858156532114880436228608 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized08Row11 (P : ℝ) :
    earlyCollapsedZRow 8 11 P = (6396245924137088521037440552704:ℝ)*P^0 + (-34843047129132213521357739283968:ℝ)*P^1 + (52706516285677058724339894023424:ℝ)*P^2 + (-11356559676456639747296865002496:ℝ)*P^3 + (-24326697168632485688175840483072:ℝ)*P^4 + (9099889457227052780353912773120:ℝ)*P^5 + (3718559526352628158679225119488:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 8 11 0 = 6396245924137088521037440552704 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 8 11 1 = -34843047129132213521357739283968 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 8 11 2 = 52706516285677058724339894023424 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 8 11 3 = -11356559676456639747296865002496 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 8 11 4 = -24326697168632485688175840483072 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 8 11 5 = 9099889457227052780353912773120 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 8 11 6 = 3718559526352628158679225119488 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized08Row12 (P : ℝ) :
    earlyCollapsedZRow 8 12 P = (816629422126977123951344228352:ℝ)*P^0 + (-2548940585450913017929124711424:ℝ)*P^1 + (2153463566542711122267246615552:ℝ)*P^2 + (852247892951164685050686793728:ℝ)*P^3 + (-1517809231978326483097363992576:ℝ)*P^4 + (11129252131192702846436877312:ℝ)*P^5 + (233279683677193866910774189056:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 8 12 0 = 816629422126977123951344228352 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 8 12 1 = -2548940585450913017929124711424 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 8 12 2 = 2153463566542711122267246615552 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 8 12 3 = 852247892951164685050686793728 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 8 12 4 = -1517809231978326483097363992576 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 8 12 5 = 11129252131192702846436877312 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 8 12 6 = 233279683677193866910774189056 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized08Row13 (P : ℝ) :
    earlyCollapsedZRow 8 13 P = (37360686427108270196558402304:ℝ)*P^0 + (-74721372854216540393116804608:ℝ)*P^1 + (11436944824624980672415837440:ℝ)*P^2 + (51847483204966579048285129728:ℝ)*P^3 + (-21426766018379045423015793408:ℝ)*P^4 + (-8993951168208488202253542912:ℝ)*P^5 + (4496975584104244101126771456:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 8 13 0 = 37360686427108270196558402304 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 8 13 1 = -74721372854216540393116804608 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 8 13 2 = 11436944824624980672415837440 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 8 13 3 = 51847483204966579048285129728 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 8 13 4 = -21426766018379045423015793408 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 8 13 5 = -8993951168208488202253542912 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 8 13 6 = 4496975584104244101126771456 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

theorem earlyGapValue08 (Y P : ℝ) :
    eval (8:ℝ) (earlyGapPolynomial Y P) =
      eval (8:ℝ) (earlyGapCoefficientPolynomial Y P) := by
  rw [earlyGapPolynomial_eval,earlyGapCoefficientPolynomial_eval]
  have hc : (8:ℝ) = ((8:ℤ):ℝ) := by norm_num
  rw [show (∑ i ∈ Finset.range 14, (8:ℝ)^i * gapEarlyYRow i Y P) =
    ∑ i ∈ Finset.range 14, ((8:ℤ):ℝ)^i * gapEarlyYRow i Y P from by rw [←hc]]
  rw [earlyGapCoefficients_collapse]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [earlySpecialized08Row00,earlySpecialized08Row01,earlySpecialized08Row02,earlySpecialized08Row03,earlySpecialized08Row04,earlySpecialized08Row05,earlySpecialized08Row06,earlySpecialized08Row07,earlySpecialized08Row08,earlySpecialized08Row09,earlySpecialized08Row10,earlySpecialized08Row11,earlySpecialized08Row12,earlySpecialized08Row13]
  unfold gapEarlyExpr coreHalfGapNumerator coreHalfGapZ
  dsimp only
  norm_num [Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_zero, Matrix.cons_val_succ] <;> ring

#print axioms earlyGapValue08
end QuantumFormalizations.HammingBound
