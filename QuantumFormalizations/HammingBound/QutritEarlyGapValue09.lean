module

import QuantumFormalizations.HammingBound.QutritEarlyGapValue08
public import QuantumFormalizations.HammingBound.QutritEarlyGapInterpolationCoefficients

@[expose] public section
namespace QuantumFormalizations.HammingBound
open scoped BigOperators Matrix
open Polynomial

set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

private theorem earlySpecialized09Row00 (P : ℝ) :
    earlyCollapsedZRow 9 0 P = (974091314638191662808349180825663488:ℝ)*P^0 + (-1691070219298388650800999449580871680:ℝ)*P^1 + (524404138260520600248315772601137152:ℝ)*P^2 + (2454395085295958273069838617195397120:ℝ)*P^3 + (420979517344491252044023335078438912:ℝ)*P^4 + (-326681714750277690625474112400138240:ℝ)*P^5 + (10900193279218515347289050050357248:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 9 0 0 = 974091314638191662808349180825663488 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 9 0 1 = -1691070219298388650800999449580871680 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 9 0 2 = 524404138260520600248315772601137152 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 9 0 3 = 2454395085295958273069838617195397120 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 9 0 4 = 420979517344491252044023335078438912 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 9 0 5 = -326681714750277690625474112400138240 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 9 0 6 = 10900193279218515347289050050357248 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized09Row01 (P : ℝ) :
    earlyCollapsedZRow 9 1 P = (1568114775438456689827780250907490752:ℝ)*P^0 + (-2024076871788255451287787706853781248:ℝ)*P^1 + (31907506919202326773860829482663360:ℝ)*P^2 + (-1696835431652507431078378032690338304:ℝ)*P^3 + (-598981499489580275630186474929852608:ℝ)*P^4 + (794485717095385157963815598320634112:ℝ)*P^5 + (-36028115385641137348267252450371264:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 9 1 0 = 1568114775438456689827780250907490752 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 9 1 1 = -2024076871788255451287787706853781248 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 9 1 2 = 31907506919202326773860829482663360 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 9 1 3 = -1696835431652507431078378032690338304 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 9 1 4 = -598981499489580275630186474929852608 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 9 1 5 = 794485717095385157963815598320634112 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 9 1 6 = -36028115385641137348267252450371264 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized09Row02 (P : ℝ) :
    earlyCollapsedZRow 9 2 P = (882431733507090032285444412383978736:ℝ)*P^0 + (-275208706656835975124503433356261824:ℝ)*P^1 + (-152732540739590046012839467541210640:ℝ)*P^2 + (-2668927690808574660384921194833885824:ℝ)*P^3 + (-370030810489660893888980450748968112:ℝ)*P^4 + (-199596352042445575012846174763785152:ℝ)*P^5 + (29573300209999817442787301413092816:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 9 2 0 = 882431733507090032285444412383978736 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 9 2 1 = -275208706656835975124503433356261824 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 9 2 2 = -152732540739590046012839467541210640 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 9 2 3 = -2668927690808574660384921194833885824 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 9 2 4 = -370030810489660893888980450748968112 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 9 2 5 = -199596352042445575012846174763785152 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 9 2 6 = 29573300209999817442787301413092816 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized09Row03 (P : ℝ) :
    earlyCollapsedZRow 9 3 P = (372249204324029036144968703900689728:ℝ)*P^0 + (1197026487792382273100999137906546176:ℝ)*P^1 + (42914550050241102157300396580003904:ℝ)*P^2 + (643832047772660218629259005162716160:ℝ)*P^3 + (527834594394650617358276952648681408:ℝ)*P^4 + (-731282101890740469944071192091496960:ℝ)*P^5 + (19290151544596752814095958790779584:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 9 3 0 = 372249204324029036144968703900689728 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 9 3 1 = 1197026487792382273100999137906546176 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 9 3 2 = 42914550050241102157300396580003904 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 9 3 3 = 643832047772660218629259005162716160 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 9 3 4 = 527834594394650617358276952648681408 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 9 3 5 = -731282101890740469944071192091496960 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 9 3 6 = 19290151544596752814095958790779584 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized09Row04 (P : ℝ) :
    earlyCollapsedZRow 9 4 P = (184875758459892210473674419353723136:ℝ)*P^0 + (1160782295628681839329208927030863872:ℝ)*P^1 + (-374073230423175168766293514152592128:ℝ)*P^2 + (1135634981205859303982951546944598016:ℝ)*P^3 + (345279764073720854434967702908773120:ℝ)*P^4 + (306523105528370385044498913011460096:ℝ)*P^5 + (-32074242262863311901203246631059712:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 9 4 0 = 184875758459892210473674419353723136 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 9 4 1 = 1160782295628681839329208927030863872 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 9 4 2 = -374073230423175168766293514152592128 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 9 4 3 = 1135634981205859303982951546944598016 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 9 4 4 = 345279764073720854434967702908773120 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 9 4 5 = 306523105528370385044498913011460096 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 9 4 6 = -32074242262863311901203246631059712 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized09Row05 (P : ℝ) :
    earlyCollapsedZRow 9 5 P = (-28004659780742254328550388549493760:ℝ)*P^0 + (423679867145217645229766819172777984:ℝ)*P^1 + (-294503204089861954818653246233310208:ℝ)*P^2 + (377908491778122329792753566007623680:ℝ)*P^3 + (-199054503685440517613082182320499712:ℝ)*P^4 + (326368403654751076484496300519849984:ℝ)*P^5 + (-2183310324246367122110261570976768:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 9 5 0 = -28004659780742254328550388549493760 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 9 5 1 = 423679867145217645229766819172777984 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 9 5 2 = -294503204089861954818653246233310208 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 9 5 3 = 377908491778122329792753566007623680 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 9 5 4 = -199054503685440517613082182320499712 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 9 5 5 = 326368403654751076484496300519849984 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 9 5 6 = -2183310324246367122110261570976768 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized09Row06 (P : ℝ) :
    earlyCollapsedZRow 9 6 P = (-79554866746617609068136904096333824:ℝ)*P^0 + (31826171722476930621510368001540096:ℝ)*P^1 + (60833005679028031604344751691497472:ℝ)*P^2 + (46303344871394192028433009630347264:ℝ)*P^3 + (-184396902852078899047941564924149760:ℝ)*P^4 + (-96583160329272402783282734078214144:ℝ)*P^5 + (13085267093981685010977351836368896:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 9 6 0 = -79554866746617609068136904096333824 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 9 6 1 = 31826171722476930621510368001540096 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 9 6 2 = 60833005679028031604344751691497472 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 9 6 3 = 46303344871394192028433009630347264 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 9 6 4 = -184396902852078899047941564924149760 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 9 6 5 = -96583160329272402783282734078214144 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 9 6 6 = 13085267093981685010977351836368896 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized09Row07 (P : ℝ) :
    earlyCollapsedZRow 9 7 P = (-25311606090834627095584841104490496:ℝ)*P^0 + (-14285126996574745207501138069684224:ℝ)*P^1 + (127832716562453869885855270681706496:ℝ)*P^2 + (-112898141005059446825758426990903296:ℝ)*P^3 + (11576386787403989068979391963463680:ℝ)*P^4 + (-89912920266573395925028883126943744:ℝ)*P^5 + (211276333113755458673898936336384:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 9 7 0 = -25311606090834627095584841104490496 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 9 7 1 = -14285126996574745207501138069684224 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 9 7 2 = 127832716562453869885855270681706496 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 9 7 3 = -112898141005059446825758426990903296 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 9 7 4 = 11576386787403989068979391963463680 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 9 7 5 = -89912920266573395925028883126943744 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 9 7 6 = 211276333113755458673898936336384 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized09Row08 (P : ℝ) :
    earlyCollapsedZRow 9 8 P = (-170992823231761523709261678379008:ℝ)*P^0 + (-6096805663454640717002168526176256:ℝ)*P^1 + (69658088946278398569049419065327616:ℝ)*P^2 + (-110112405801513504809965971012845568:ℝ)*P^3 + (39836990573145431737439037303029760:ℝ)*P^4 + (2294655299974289773038616836046848:ℝ)*P^5 + (-2780287264841085020178088609185792:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 9 8 0 = -170992823231761523709261678379008 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 9 8 1 = -6096805663454640717002168526176256 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 9 8 2 = 69658088946278398569049419065327616 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 9 8 3 = -110112405801513504809965971012845568 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 9 8 4 = 39836990573145431737439037303029760 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 9 8 5 = 2294655299974289773038616836046848 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 9 8 6 = -2780287264841085020178088609185792 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized09Row09 (P : ℝ) :
    earlyCollapsedZRow 9 9 P = (870151847800272893210129200054272:ℝ)*P^0 + (-5356227746231723681143676951592960:ℝ)*P^1 + (27542264132795981403908035005382656:ℝ)*P^2 + (-40182123236540135419411198774345728:ℝ)*P^3 + (8749860695503275962248581252907008:ℝ)*P^4 + (11418767632435380113496566679994368:ℝ)*P^5 + (-323850644391089940512896362479616:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 9 9 0 = 870151847800272893210129200054272 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 9 9 1 = -5356227746231723681143676951592960 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 9 9 2 = 27542264132795981403908035005382656 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 9 9 3 = -40182123236540135419411198774345728 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 9 9 4 = 8749860695503275962248581252907008 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 9 9 5 = 11418767632435380113496566679994368 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 9 9 6 = -323850644391089940512896362479616 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized09Row10 (P : ℝ) :
    earlyCollapsedZRow 9 10 P = (205367997649373125134834085134336:ℝ)*P^0 + (-2737769700526120416302501153734656:ℝ)*P^1 + (7497495047656334235814704030154752:ℝ)*P^2 + (-6494460369494953419987242157342720:ℝ)*P^3 + (-872484453503789299202243426254848:ℝ)*P^4 + (2713783716206310534057823045681152:ℝ)*P^5 + (248756137210077142029207531945984:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 9 10 0 = 205367997649373125134834085134336 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 9 10 1 = -2737769700526120416302501153734656 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 9 10 2 = 7497495047656334235814704030154752 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 9 10 3 = -6494460369494953419987242157342720 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 9 10 4 = -872484453503789299202243426254848 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 9 10 5 = 2713783716206310534057823045681152 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 9 10 6 = 248756137210077142029207531945984 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized09Row11 (P : ℝ) :
    earlyCollapsedZRow 9 11 P = (89525071160348715878905106399232:ℝ)*P^0 + (-646300059791915438397106478383104:ℝ)*P^1 + (1112671621743869998512743469023232:ℝ)*P^2 + (-341950426586581491232695373529088:ℝ)*P^3 + (-475975135852659606868016114958336:ℝ)*P^4 + (219850943703936668048661644574720:ℝ)*P^5 + (73848972057158707453099763564544:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 9 11 0 = 89525071160348715878905106399232 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 9 11 1 = -646300059791915438397106478383104 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 9 11 2 = 1112671621743869998512743469023232 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 9 11 3 = -341950426586581491232695373529088 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 9 11 4 = -475975135852659606868016114958336 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 9 11 5 = 219850943703936668048661644574720 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 9 11 6 = 73848972057158707453099763564544 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized09Row12 (P : ℝ) :
    earlyCollapsedZRow 9 12 P = (21062610868555530750721876033536:ℝ)*P^0 + (-72196049281934983551288115986432:ℝ)*P^1 + (68199953447775250640658461884416:ℝ)*P^2 + (20673080688940392047225427984384:ℝ)*P^3 + (-46195864596582440611080849850368:ℝ)*P^4 + (1517693472966207276544558104576:ℝ)*P^5 + (6938575400280043447218641829888:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 9 12 0 = 21062610868555530750721876033536 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 9 12 1 = -72196049281934983551288115986432 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 9 12 2 = 68199953447775250640658461884416 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 9 12 3 = 20673080688940392047225427984384 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 9 12 4 = -46195864596582440611080849850368 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 9 12 5 = 1517693472966207276544558104576 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 9 12 6 = 6938575400280043447218641829888 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized09Row13 (P : ℝ) :
    earlyCollapsedZRow 9 13 P = (1572600548561022338570095951872:ℝ)*P^0 + (-3145201097122044677140191903744:ℝ)*P^1 + (481408331192149695480641617920:ℝ)*P^2 + (2182384434737745286178908667904:ℝ)*P^3 + (-901903771498762082553528582144:ℝ)*P^4 + (-378576891740221121071851503616:ℝ)*P^5 + (189288445870110560535925751808:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 9 13 0 = 1572600548561022338570095951872 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 9 13 1 = -3145201097122044677140191903744 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 9 13 2 = 481408331192149695480641617920 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 9 13 3 = 2182384434737745286178908667904 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 9 13 4 = -901903771498762082553528582144 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 9 13 5 = -378576891740221121071851503616 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 9 13 6 = 189288445870110560535925751808 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

theorem earlyGapValue09 (Y P : ℝ) :
    eval (9:ℝ) (earlyGapPolynomial Y P) =
      eval (9:ℝ) (earlyGapCoefficientPolynomial Y P) := by
  rw [earlyGapPolynomial_eval,earlyGapCoefficientPolynomial_eval]
  have hc : (9:ℝ) = ((9:ℤ):ℝ) := by norm_num
  rw [show (∑ i ∈ Finset.range 14, (9:ℝ)^i * gapEarlyYRow i Y P) =
    ∑ i ∈ Finset.range 14, ((9:ℤ):ℝ)^i * gapEarlyYRow i Y P from by rw [←hc]]
  rw [earlyGapCoefficients_collapse]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [earlySpecialized09Row00,earlySpecialized09Row01,earlySpecialized09Row02,earlySpecialized09Row03,earlySpecialized09Row04,earlySpecialized09Row05,earlySpecialized09Row06,earlySpecialized09Row07,earlySpecialized09Row08,earlySpecialized09Row09,earlySpecialized09Row10,earlySpecialized09Row11,earlySpecialized09Row12,earlySpecialized09Row13]
  unfold gapEarlyExpr coreHalfGapNumerator coreHalfGapZ
  dsimp only
  norm_num [Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_zero, Matrix.cons_val_succ] <;> ring

#print axioms earlyGapValue09
end QuantumFormalizations.HammingBound
