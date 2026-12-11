module

import QuantumFormalizations.HammingBound.QutritEarlyGapValue10
public import QuantumFormalizations.HammingBound.QutritEarlyGapInterpolationCoefficients

@[expose] public section
namespace QuantumFormalizations.HammingBound
open scoped BigOperators Matrix
open Polynomial

set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

private theorem earlySpecialized11Row00 (P : ℝ) :
    earlyCollapsedZRow 11 0 P = (1029213213389233253482805675755719012:ℝ)*P^0 + (-2049915310797052051683179858095108560:ℝ)*P^1 + (1010340852791684066528502374353564068:ℝ)*P^2 + (2995683776464794403845458899529490720:ℝ)*P^3 + (281875475373529283407232752382858508:ℝ)*P^4 + (-416999697486871524938208990521332560:ℝ)*P^5 + (16227866850922782645982441072120812:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 11 0 0 = 1029213213389233253482805675755719012 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 11 0 1 = -2049915310797052051683179858095108560 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 11 0 2 = 1010340852791684066528502374353564068 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 11 0 3 = 2995683776464794403845458899529490720 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 11 0 4 = 281875475373529283407232752382858508 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 11 0 5 = -416999697486871524938208990521332560 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 11 0 6 = 16227866850922782645982441072120812 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized11Row01 (P : ℝ) :
    earlyCollapsedZRow 11 1 P = (2884722873903707817548511280658569248:ℝ)*P^0 + (-4419132483038582172496938554369056992:ℝ)*P^1 + (747518651906412059017877946707595840:ℝ)*P^2 + (-397166228037512788796319666006413376:ℝ)*P^3 + (-389303519688027867266513456145668832:ℝ)*P^4 + (846903134678204790755114434738790688:ℝ)*P^5 + (-49882353436798387633681403963899776:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 11 1 0 = 2884722873903707817548511280658569248 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 11 1 1 = -4419132483038582172496938554369056992 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 11 1 2 = 747518651906412059017877946707595840 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 11 1 3 = -397166228037512788796319666006413376 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 11 1 4 = -389303519688027867266513456145668832 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 11 1 5 = 846903134678204790755114434738790688 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 11 1 6 = -49882353436798387633681403963899776 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized11Row02 (P : ℝ) :
    earlyCollapsedZRow 11 2 P = (2193289779334705069263404215414097124:ℝ)*P^0 + (-2896225848168010710786083405849510736:ℝ)*P^1 + (-2066082673111317665731992383691613020:ℝ)*P^2 + (-7298284335416929641791117829492935136:ℝ)*P^3 + (-312203076279046339621298921891552628:ℝ)*P^4 + (822001601953790051754120363684190512:ℝ)*P^5 + (723161465779550881326143840251884:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 11 2 0 = 2193289779334705069263404215414097124 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 11 2 1 = -2896225848168010710786083405849510736 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 11 2 2 = -2066082673111317665731992383691613020 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 11 2 3 = -7298284335416929641791117829492935136 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 11 2 4 = -312203076279046339621298921891552628 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 11 2 5 = 822001601953790051754120363684190512 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 11 2 6 = 723161465779550881326143840251884 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized11Row03 (P : ℝ) :
    earlyCollapsedZRow 11 3 P = (306331695729117428437607105897449272:ℝ)*P^0 + (1773431335272077730142497126253203264:ℝ)*P^1 + (-259503272100472008899260368066815784:ℝ)*P^2 + (-1402226750352749069444051866905141120:ℝ)*P^3 + (786422092796816050093722400130472:ℝ)*P^4 + (-2127142226174040544322536451312195520:ℝ)*P^5 + (121161733288950010210604122610041416:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 11 3 0 = 306331695729117428437607105897449272 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 11 3 1 = 1773431335272077730142497126253203264 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 11 3 2 = -259503272100472008899260368066815784 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 11 3 3 = -1402226750352749069444051866905141120 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 11 3 4 = 786422092796816050093722400130472 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 11 3 5 = -2127142226174040544322536451312195520 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 11 3 6 = 121161733288950010210604122610041416 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized11Row04 (P : ℝ) :
    earlyCollapsedZRow 11 4 P = (848373170984311909638295140358586544:ℝ)*P^0 + (5270406510290991805019395465888837248:ℝ)*P^1 + (1145395616347476257869413680526375408:ℝ)*P^2 + (5254248308939804418085153911755084544:ℝ)*P^3 + (527364739247441473445564815461784080:ℝ)*P^4 + (-815414332174881305954406198525714816:ℝ)*P^5 + (-56141251072904058805158411180946608:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 11 4 0 = 848373170984311909638295140358586544 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 11 4 1 = 5270406510290991805019395465888837248 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 11 4 2 = 1145395616347476257869413680526375408 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 11 4 3 = 5254248308939804418085153911755084544 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 11 4 4 = 527364739247441473445564815461784080 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 11 4 5 = -815414332174881305954406198525714816 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 11 4 6 = -56141251072904058805158411180946608 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized11Row05 (P : ℝ) :
    earlyCollapsedZRow 11 5 P = (1163746819651254498523054233320937120:ℝ)*P^0 + (4406996360888236290191144583452760576:ℝ)*P^1 + (-1665352993829893601398741299791577312:ℝ)*P^2 + (2571864232771098318285951823860433920:ℝ)*P^3 + (784615962331354300821627549253666272:ℝ)*P^4 + (2153124194614191985540677145141879296:ℝ)*P^5 + (-124409270107351226919503247782304672:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 11 5 0 = 1163746819651254498523054233320937120 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 11 5 1 = 4406996360888236290191144583452760576 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 11 5 2 = -1665352993829893601398741299791577312 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 11 5 3 = 2571864232771098318285951823860433920 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 11 5 4 = 784615962331354300821627549253666272 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 11 5 5 = 2153124194614191985540677145141879296 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 11 5 6 = -124409270107351226919503247782304672 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized11Row06 (P : ℝ) :
    earlyCollapsedZRow 11 6 P = (-115940683591291227125279620906327296:ℝ)*P^0 + (1313560755168030704891705179953371904:ℝ)*P^1 + (-1231304972598585301029476652348083712:ℝ)*P^2 + (244796567531402448028930872596414976:ℝ)*P^3 + (-545045370474270782107304278164645120:ℝ)*P^4 + (689073883394088368462790144471393024:ℝ)*P^5 + (65175084541687136579676611711668224:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 11 6 0 = -115940683591291227125279620906327296 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 11 6 1 = 1313560755168030704891705179953371904 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 11 6 2 = -1231304972598585301029476652348083712 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 11 6 3 = 244796567531402448028930872596414976 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 11 6 4 = -545045370474270782107304278164645120 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 11 6 5 = 689073883394088368462790144471393024 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 11 6 6 = 65175084541687136579676611711668224 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized11Row07 (P : ℝ) :
    earlyCollapsedZRow 11 7 P = (-548759444476554338675894422771037184:ℝ)*P^0 + (-163771557017416693694074814583407616:ℝ)*P^1 + (866800015845644045261353950279880704:ℝ)*P^2 + (-37372382031618496641811901332506624:ℝ)*P^3 + (-788201564718362179836444576409728000:ℝ)*P^4 + (-1019206050294834605655719436415251456:ℝ)*P^5 + (72330631210181433993552832319870976:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 11 7 0 = -548759444476554338675894422771037184 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 11 7 1 = -163771557017416693694074814583407616 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 11 7 2 = 866800015845644045261353950279880704 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 11 7 3 = -37372382031618496641811901332506624 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 11 7 4 = -788201564718362179836444576409728000 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 11 7 5 = -1019206050294834605655719436415251456 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 11 7 6 = 72330631210181433993552832319870976 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized11Row08 (P : ℝ) :
    earlyCollapsedZRow 11 8 P = (-130778179252822120196396428922990592:ℝ)*P^0 + (-109984397184388939124030574662406144:ℝ)*P^1 + (903001132440244249812158804269645824:ℝ)*P^2 + (-795736278258850363292862029494198272:ℝ)*P^3 + (147664010982006246539521375017062400:ℝ)*P^4 + (-426663212812938013218811965037744128:ℝ)*P^5 + (-27483033598905241964273096663359488:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 11 8 0 = -130778179252822120196396428922990592 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 11 8 1 = -109984397184388939124030574662406144 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 11 8 2 = 903001132440244249812158804269645824 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 11 8 3 = -795736278258850363292862029494198272 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 11 8 4 = 147664010982006246539521375017062400 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 11 8 5 = -426663212812938013218811965037744128 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 11 8 6 = -27483033598905241964273096663359488 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized11Row09 (P : ℝ) :
    earlyCollapsedZRow 11 9 P = (30186499143601866727267415505174528:ℝ)*P^0 + (-15617726379304783361119647767347200:ℝ)*P^1 + (428489840366553599575212221479010304:ℝ)*P^2 + (-833887274815419578530860975358574592:ℝ)*P^3 + (290924153933730783231119517163487232:ℝ)*P^4 + (161154467228393869115543322066665472:ℝ)*P^5 + (-25247063532373308956516874220191744:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 11 9 0 = 30186499143601866727267415505174528 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 11 9 1 = -15617726379304783361119647767347200 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 11 9 2 = 428489840366553599575212221479010304 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 11 9 3 = -833887274815419578530860975358574592 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 11 9 4 = 290924153933730783231119517163487232 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 11 9 5 = 161154467228393869115543322066665472 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 11 9 6 = -25247063532373308956516874220191744 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized11Row10 (P : ℝ) :
    earlyCollapsedZRow 11 10 P = (5148234915326085118988525588250624:ℝ)*P^0 + (-45648895049989326772229744180527104:ℝ)*P^1 + (219468948200831120382758280569683968:ℝ)*P^2 + (-301764698005576131276118105362923520:ℝ)*P^3 + (32098644131158757841586220887769088:ℝ)*P^4 + (113804112805150720324053417946841088:ℝ)*P^5 + (2559135000811162798524007972601856:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 11 10 0 = 5148234915326085118988525588250624 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 11 10 1 = -45648895049989326772229744180527104 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 11 10 2 = 219468948200831120382758280569683968 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 11 10 3 = -301764698005576131276118105362923520 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 11 10 4 = 32098644131158757841586220887769088 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 11 10 5 = 113804112805150720324053417946841088 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 11 10 6 = 2559135000811162798524007972601856 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized11Row11 (P : ℝ) :
    earlyCollapsedZRow 11 11 P = (420668012092236628436429194395648:ℝ)*P^0 + (-30185245873908253924893803743543296:ℝ)*P^1 + (71779003698772748163376859652292608:ℝ)*P^2 + (-38094431718788175780239512803213312:ℝ)*P^3 + (-24549980350690129889569929770041344:ℝ)*P^4 + (18975915723271294463846910657822720:ℝ)*P^5 + (4158919553950977516638347566514176:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 11 11 0 = 420668012092236628436429194395648 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 11 11 1 = -30185245873908253924893803743543296 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 11 11 2 = 71779003698772748163376859652292608 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 11 11 3 = -38094431718788175780239512803213312 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 11 11 4 = -24549980350690129889569929770041344 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 11 11 5 = 18975915723271294463846910657822720 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 11 11 6 = 4158919553950977516638347566514176 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized11Row12 (P : ℝ) :
    earlyCollapsedZRow 11 12 P = (1508561653766872603003467369283584:ℝ)*P^0 + (-7220597737492572896099298582724608:ℝ)*P^1 + (8904909075361939814308229623578624:ℝ)*P^2 + (1065154797866303204241674669654016:ℝ)*P^3 + (-5547339542926788332883448317345792:ℝ)*P^4 + (499574677014878383106781462134784:ℝ)*P^5 + (789737076409367224322593775419392:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 11 12 0 = 1508561653766872603003467369283584 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 11 12 1 = -7220597737492572896099298582724608 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 11 12 2 = 8904909075361939814308229623578624 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 11 12 3 = 1065154797866303204241674669654016 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 11 12 4 = -5547339542926788332883448317345792 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 11 12 5 = 499574677014878383106781462134784 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 11 12 6 = 789737076409367224322593775419392 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized11Row13 (P : ℝ) :
    earlyCollapsedZRow 11 13 P = (306058743210870949450206431674368:ℝ)*P^0 + (-612117486421741898900412863348736:ℝ)*P^1 + (93691452003327841668430540308480:ℝ)*P^2 + (424734582415086215563551782731776:ℝ)*P^3 + (-175528067222561140105345379598336:ℝ)*P^4 + (-73678447969963935352861023535104:ℝ)*P^5 + (36839223984981967676430511767552:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 11 13 0 = 306058743210870949450206431674368 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 11 13 1 = -612117486421741898900412863348736 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 11 13 2 = 93691452003327841668430540308480 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 11 13 3 = 424734582415086215563551782731776 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 11 13 4 = -175528067222561140105345379598336 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 11 13 5 = -73678447969963935352861023535104 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 11 13 6 = 36839223984981967676430511767552 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

theorem earlyGapValue11 (Y P : ℝ) :
    eval (11:ℝ) (earlyGapPolynomial Y P) =
      eval (11:ℝ) (earlyGapCoefficientPolynomial Y P) := by
  rw [earlyGapPolynomial_eval,earlyGapCoefficientPolynomial_eval]
  have hc : (11:ℝ) = ((11:ℤ):ℝ) := by norm_num
  rw [show (∑ i ∈ Finset.range 14, (11:ℝ)^i * gapEarlyYRow i Y P) =
    ∑ i ∈ Finset.range 14, ((11:ℤ):ℝ)^i * gapEarlyYRow i Y P from by rw [←hc]]
  rw [earlyGapCoefficients_collapse]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [earlySpecialized11Row00,earlySpecialized11Row01,earlySpecialized11Row02,earlySpecialized11Row03,earlySpecialized11Row04,earlySpecialized11Row05,earlySpecialized11Row06,earlySpecialized11Row07,earlySpecialized11Row08,earlySpecialized11Row09,earlySpecialized11Row10,earlySpecialized11Row11,earlySpecialized11Row12,earlySpecialized11Row13]
  unfold gapEarlyExpr coreHalfGapNumerator coreHalfGapZ
  dsimp only
  norm_num [Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_zero, Matrix.cons_val_succ] <;> ring

#print axioms earlyGapValue11
end QuantumFormalizations.HammingBound
