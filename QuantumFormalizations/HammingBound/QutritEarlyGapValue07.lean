module

import QuantumFormalizations.HammingBound.QutritEarlyGapValue06
public import QuantumFormalizations.HammingBound.QutritEarlyGapInterpolationCoefficients

@[expose] public section
namespace QuantumFormalizations.HammingBound
open scoped BigOperators Matrix
open Polynomial

set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

private theorem earlySpecialized07Row00 (P : ℝ) :
    earlyCollapsedZRow 7 0 P = (767289999951963390865364557120926324:ℝ)*P^0 + (-1029554965804179385804727346845011600:ℝ)*P^1 + (143157366202063960043768512203127476:ℝ)*P^2 + (1516467853053599351362361666363919520:ℝ)*P^3 + (437261005819746422787829850814375356:ℝ)*P^4 + (-180958019472641060336130859091771920:ℝ)*P^5 + (4901135877160482857240263228354844:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 7 0 0 = 767289999951963390865364557120926324 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 7 0 1 = -1029554965804179385804727346845011600 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 7 0 2 = 143157366202063960043768512203127476 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 7 0 3 = 1516467853053599351362361666363919520 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 7 0 4 = 437261005819746422787829850814375356 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 7 0 5 = -180958019472641060336130859091771920 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 7 0 6 = 4901135877160482857240263228354844 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized07Row01 (P : ℝ) :
    earlyCollapsedZRow 7 1 P = (589454140886013072109467254804458896:ℝ)*P^0 + (-470477774757975851774913764429005664:ℝ)*P^1 + (112376851405784381724945073232618480:ℝ)*P^2 + (-1075989041593998524163963567250056512:ℝ)*P^3 + (-580275630523603815895488323997568144:ℝ)*P^4 + (354274912453668935262888010090940576:ℝ)*P^5 + (-12372684047607952701822133127406832:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 7 1 0 = 589454140886013072109467254804458896 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 7 1 1 = -470477774757975851774913764429005664 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 7 1 2 = 112376851405784381724945073232618480 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 7 1 3 = -1075989041593998524163963567250056512 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 7 1 4 = -580275630523603815895488323997568144 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 7 1 5 = 354274912453668935262888010090940576 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 7 1 6 = -12372684047607952701822133127406832 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized07Row02 (P : ℝ) :
    earlyCollapsedZRow 7 2 P = (183247852177608671764468238206718068:ℝ)*P^0 + (121937082834173420364959285517316208:ℝ)*P^1 + (23354713439090838124020750890281140:ℝ)*P^2 + (-361364805893219106092494176028720992:ℝ)*P^3 + (60360819206788947773015143233029564:ℝ)*P^4 + (-185531958001919964540742804340573456:ℝ)*P^5 + (10447217034833304851614920647005468:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 7 2 0 = 183247852177608671764468238206718068 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 7 2 1 = 121937082834173420364959285517316208 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 7 2 2 = 23354713439090838124020750890281140 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 7 2 3 = -361364805893219106092494176028720992 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 7 2 4 = 60360819206788947773015143233029564 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 7 2 5 = -185531958001919964540742804340573456 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 7 2 6 = 10447217034833304851614920647005468 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized07Row03 (P : ℝ) :
    earlyCollapsedZRow 7 3 P = (27291791515943620578935071271538344:ℝ)*P^0 + (167131315261817257889795393864412608:ℝ)*P^1 + (-65606387997024194969683902208471928:ℝ)*P^2 + (155480636263294300306658544832608640:ℝ)*P^3 + (154891177875294592421116455459379704:ℝ)*P^4 + (-34795363960979084726442280995028800:ℝ)*P^5 + (-1873189689599199411093661195574568:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 7 3 0 = 27291791515943620578935071271538344 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 7 3 1 = 167131315261817257889795393864412608 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 7 3 2 = -65606387997024194969683902208471928 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 7 3 3 = 155480636263294300306658544832608640 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 7 3 4 = 154891177875294592421116455459379704 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 7 3 5 = -34795363960979084726442280995028800 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 7 3 6 = -1873189689599199411093661195574568 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized07Row04 (P : ℝ) :
    earlyCollapsedZRow 7 4 P = (-6990622311682709550271977334449552:ℝ)*P^0 + (54481877020276168264474844039671936:ℝ)*P^1 + (-39421562950116409266829502411097424:ℝ)*P^2 + (83779469072911828926165956295307008:ℝ)*P^3 + (-15553989247796052424929785674814640:ℝ)*P^4 + (43886926040759529618427919045836928:ℝ)*P^5 + (-1743226985962524171495008005791856:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 7 4 0 = -6990622311682709550271977334449552 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 7 4 1 = 54481877020276168264474844039671936 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 7 4 2 = -39421562950116409266829502411097424 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 7 4 3 = 83779469072911828926165956295307008 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 7 4 4 = -15553989247796052424929785674814640 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 7 4 5 = 43886926040759529618427919045836928 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 7 4 6 = -1743226985962524171495008005791856 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized07Row05 (P : ℝ) :
    earlyCollapsedZRow 7 5 P = (-5588339443328817007126350376215840:ℝ)*P^0 + (6549247198184770007915122681692672:ℝ)*P^1 + (-1825482407218159075977687871938464:ℝ)*P^2 + (15771250080519518351767359466275840:ℝ)*P^3 + (-22141574537548528919514062767069536:ℝ)*P^4 + (1631544375461592334826859259197952:ℝ)*P^5 + (630334955724122108548050583084576:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 7 5 0 = -5588339443328817007126350376215840 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 7 5 1 = 6549247198184770007915122681692672 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 7 5 2 = -1825482407218159075977687871938464 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 7 5 3 = 15771250080519518351767359466275840 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 7 5 4 = -22141574537548528919514062767069536 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 7 5 5 = 1631544375461592334826859259197952 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 7 5 6 = 630334955724122108548050583084576 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized07Row06 (P : ℝ) :
    earlyCollapsedZRow 7 6 P = (-1212470811630771287460975720882432:ℝ)*P^0 + (-88716633814428592417587086248192:ℝ)*P^1 + (4877687047102181122689948374391296:ℝ)*P^2 + (-4113165101744311637601368945939968:ℝ)*P^3 + (-847074607920240527049151180294400:ℝ)*P^4 + (-4326909733975232383659281258356992:ℝ)*P^5 + (145117742480791242505455870578688:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 7 6 0 = -1212470811630771287460975720882432 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 7 6 1 = -88716633814428592417587086248192 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 7 6 2 = 4877687047102181122689948374391296 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 7 6 3 = -4113165101744311637601368945939968 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 7 6 4 = -847074607920240527049151180294400 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 7 6 5 = -4326909733975232383659281258356992 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 7 6 6 = 145117742480791242505455870578688 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized07Row07 (P : ℝ) :
    earlyCollapsedZRow 7 7 P = (-65955321469810374460839242185728:ℝ)*P^0 + (-250120732575195559925704172710912:ℝ)*P^1 + (2400515949853355099344011411550208:ℝ)*P^2 + (-3633667547615118844871907255359488:ℝ)*P^3 + (1431362293877207893300019130434560:ℝ)*P^4 + (-412051603756038263033748143782912:ℝ)*P^5 + (-55479761373464699444704850556928:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 7 7 0 = -65955321469810374460839242185728 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 7 7 1 = -250120732575195559925704172710912 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 7 7 2 = 2400515949853355099344011411550208 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 7 7 3 = -3633667547615118844871907255359488 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 7 7 4 = 1431362293877207893300019130434560 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 7 7 5 = -412051603756038263033748143782912 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 7 7 6 = -55479761373464699444704850556928 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized07Row08 (P : ℝ) :
    earlyCollapsedZRow 7 8 P = (14301804714879239758565498556416:ℝ)*P^0 + (-133833785366844914700941084889088:ℝ)*P^1 + (659979753782442700465618514198528:ℝ)*P^2 + (-951595276514415505500876774580224:ℝ)*P^3 + (281878561516840852082311965675520:ℝ)*P^4 + (171500284158427301334003702083584:ℝ)*P^5 + (-11197665965294646622691349979136:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 7 8 0 = 14301804714879239758565498556416 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 7 8 1 = -133833785366844914700941084889088 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 7 8 2 = 659979753782442700465618514198528 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 7 8 3 = -951595276514415505500876774580224 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 7 8 4 = 281878561516840852082311965675520 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 7 8 5 = 171500284158427301334003702083584 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 7 8 6 = -11197665965294646622691349979136 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized07Row09 (P : ℝ) :
    earlyCollapsedZRow 7 9 P = (4230077072033755099427584147456:ℝ)*P^0 + (-38829206493735895418316199608320:ℝ)*P^1 + (114368853037489413190755999203328:ℝ)*P^2 + (-118924109530340066586282924212224:ℝ)*P^3 + (7134005205282569135609390137344:ℝ)*P^4 + (40459657696665144420769068826624:ℝ)*P^5 + (1522529567435072485059460513792:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 7 9 0 = 4230077072033755099427584147456 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 7 9 1 = -38829206493735895418316199608320 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 7 9 2 = 114368853037489413190755999203328 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 7 9 3 = -118924109530340066586282924212224 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 7 9 4 = 7134005205282569135609390137344 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 7 9 5 = 40459657696665144420769068826624 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 7 9 6 = 1522529567435072485059460513792 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized07Row10 (P : ℝ) :
    earlyCollapsedZRow 7 10 P = (840209418527925224865511047168:ℝ)*P^0 + (-5976571928019378086926583267328:ℝ)*P^1 + (11904455426477036265124650418176:ℝ)*P^2 + (-6923945950690509835620068229120:ℝ)*P^3 + (-2994332018044735956857643270144:ℝ)*P^4 + (3308972964030765448784551673856:ℝ)*P^5 + (538908204394745537970265915392:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 7 10 0 = 840209418527925224865511047168 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 7 10 1 = -5976571928019378086926583267328 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 7 10 2 = 11904455426477036265124650418176 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 7 10 3 = -6923945950690509835620068229120 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 7 10 4 = -2994332018044735956857643270144 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 7 10 5 = 3308972964030765448784551673856 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 7 10 6 = 538908204394745537970265915392 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized07Row11 (P : ℝ) :
    earlyCollapsedZRow 7 11 P = (110557071628539926043728019456:ℝ)*P^0 + (-499836230722955955349747924992:ℝ)*P^1 + (673381040866147489176652087296:ℝ)*P^2 + (-87861198324686878369368244224:ℝ)*P^3 + (-331352800303445784449454440448:ℝ)*P^4 + (101552355352606139975455211520:ℝ)*P^5 + (50348513020445706364457582592:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 7 11 0 = 110557071628539926043728019456 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 7 11 1 = -499836230722955955349747924992 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 7 11 2 = 673381040866147489176652087296 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 7 11 3 = -87861198324686878369368244224 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 7 11 4 = -331352800303445784449454440448 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 7 11 5 = 101552355352606139975455211520 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 7 11 6 = 50348513020445706364457582592 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized07Row12 (P : ℝ) :
    earlyCollapsedZRow 7 12 P = (7445853066387125190952747008:ℝ)*P^0 + (-21665148664690395854322794496:ℝ)*P^1 + (16544601061939041971368624128:ℝ)*P^2 + (8090001009987047163986706432:ℝ)*P^3 + (-12118276480867498471880392704:ℝ)*P^4 + (-198976625249348557143539712:ℝ)*P^5 + (1901946632494028557038649344:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 7 12 0 = 7445853066387125190952747008 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 7 12 1 = -21665148664690395854322794496 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 7 12 2 = 16544601061939041971368624128 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 7 12 3 = 8090001009987047163986706432 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 7 12 4 = -12118276480867498471880392704 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 7 12 5 = -198976625249348557143539712 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 7 12 6 = 1901946632494028557038649344 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized07Row13 (P : ℝ) :
    earlyCollapsedZRow 7 13 P = (191967840400515422188732416:ℝ)*P^0 + (-383935680801030844377464832:ℝ)*P^1 + (58765665428729210874101760:ℝ)*P^2 + (266404349943572422629261312:ℝ)*P^3 + (-110095675231782480780460032:ℝ)*P^4 + (-46212999480007461068341248:ℝ)*P^5 + (23106499740003730534170624:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 7 13 0 = 191967840400515422188732416 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 7 13 1 = -383935680801030844377464832 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 7 13 2 = 58765665428729210874101760 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 7 13 3 = 266404349943572422629261312 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 7 13 4 = -110095675231782480780460032 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 7 13 5 = -46212999480007461068341248 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 7 13 6 = 23106499740003730534170624 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

theorem earlyGapValue07 (Y P : ℝ) :
    eval (7:ℝ) (earlyGapPolynomial Y P) =
      eval (7:ℝ) (earlyGapCoefficientPolynomial Y P) := by
  rw [earlyGapPolynomial_eval,earlyGapCoefficientPolynomial_eval]
  have hc : (7:ℝ) = ((7:ℤ):ℝ) := by norm_num
  rw [show (∑ i ∈ Finset.range 14, (7:ℝ)^i * gapEarlyYRow i Y P) =
    ∑ i ∈ Finset.range 14, ((7:ℤ):ℝ)^i * gapEarlyYRow i Y P from by rw [←hc]]
  rw [earlyGapCoefficients_collapse]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [earlySpecialized07Row00,earlySpecialized07Row01,earlySpecialized07Row02,earlySpecialized07Row03,earlySpecialized07Row04,earlySpecialized07Row05,earlySpecialized07Row06,earlySpecialized07Row07,earlySpecialized07Row08,earlySpecialized07Row09,earlySpecialized07Row10,earlySpecialized07Row11,earlySpecialized07Row12,earlySpecialized07Row13]
  unfold gapEarlyExpr coreHalfGapNumerator coreHalfGapZ
  dsimp only
  norm_num [Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_zero, Matrix.cons_val_succ] <;> ring

#print axioms earlyGapValue07
end QuantumFormalizations.HammingBound
