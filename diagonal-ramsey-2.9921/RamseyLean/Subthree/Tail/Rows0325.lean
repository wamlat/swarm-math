import Subthree.PriceTail

/-! Certified tail tests on the half-open index interval [325,355). -/
namespace Subthree.Regular.Enclose
set_option maxRecDepth 60000
set_option maxHeartbeats 4000000000

theorem tail_0325_0326 : Complete tail 325 326 :=
  of_batch [35991456475633232420449304537621901700453762190169] (by decide +kernel)

theorem tail_0326_0327 : Complete tail 326 327 :=
  of_batch [0] (by decide +kernel)

theorem tail_0327_0328 : Complete tail 327 328 :=
  of_batch [36081653691273677346530704482122814570448212281456] (by decide +kernel)

theorem tail_0328_0329 : Complete tail 328 329 :=
  of_batch [36126336402096953318220904454425062920445442506291] (by decide +kernel)

theorem tail_0329_0330 : Complete tail 329 330 :=
  of_batch [36170742306304315340273304426761442040442676144203] (by decide +kernel)

theorem tail_0330_0331 : Complete tail 330 331 :=
  of_batch [36214871743714869117263904399131656740439913165673] (by decide +kernel)

theorem tail_0331_0332 : Complete tail 331 332 :=
  of_batch [36258725051245330217490304371535413920437153541391] (by decide +kernel)

theorem tail_0332_0333 : Complete tail 332 333 :=
  of_batch [36302302562839899503886304343972422600434397242259] (by decide +kernel)

theorem tail_0333_0334 : Complete tail 333 334 :=
  of_batch [36345604609575814134666004316442393840431644239383] (by decide +kernel)

theorem tail_0334_0335 : Complete tail 334 335 :=
  of_batch [36388631519626162072139904288945040750428894504074] (by decide +kernel)

theorem tail_0335_0336 : Complete tail 335 336 :=
  of_batch [36431383618348981785137804261480078420426148007841] (by decide +kernel)

theorem tail_0336_0337 : Complete tail 336 337 :=
  of_batch [36473861228220070398134104234047223950423404722394] (by decide +kernel)

theorem tail_0337_0338 : Complete tail 337 338 :=
  of_batch [36516064668922425293444604206646196380420664619637] (by decide +kernel)

theorem tail_0338_0339 : Complete tail 338 339 :=
  of_batch [36557994257311535698991904179276716700417927671669] (by decide +kernel)

theorem tail_0339_0340 : Complete tail 339 340 :=
  of_batch [36599650307489044152280904151938507790415193850778] (by decide +kernel)

theorem tail_0340_0341 : Complete tail 340 341 :=
  of_batch [36641033130784238256207904124631294420412463129441] (by decide +kernel)

theorem tail_0341_0342 : Complete tail 341 342 :=
  of_batch [0] (by decide +kernel)

theorem tail_0342_0343 : Complete tail 342 343 :=
  of_batch [36722980328351245489220904070108762650407010876264] (by decide +kernel)

theorem tail_0343_0344 : Complete tail 343 344 :=
  of_batch [36763545311642194864821904042892902990404289290298] (by decide +kernel)

theorem tail_0344_0345 : Complete tail 344 345 :=
  of_batch [36803838286115914210633604015706956310401570695630] (by decide +kernel)

theorem tail_0345_0346 : Complete tail 345 346 :=
  of_batch [36843859549587062845377303988550656430398855065642] (by decide +kernel)

theorem tail_0346_0347 : Complete tail 346 347 :=
  of_batch [36883609397193470593243603961423738930396142373892] (by decide +kernel)

theorem tail_0347_0348 : Complete tail 347 348 :=
  of_batch [36923088121440101094707003934325941110393432594110] (by decide +kernel)

theorem tail_0348_0349 : Complete tail 348 349 :=
  of_batch [36962296012213427762789103907257001970390725700196] (by decide +kernel)

theorem tail_0349_0350 : Complete tail 349 350 :=
  of_batch [37001233356810452315536803880216662180388021666217] (by decide +kernel)

theorem tail_0350_0351 : Complete tail 350 351 :=
  of_batch [0] (by decide +kernel)

theorem tail_0351_0352 : Complete tail 351 352 :=
  of_batch [37078297543704181606770503826220751630382622075162] (by decide +kernel)

theorem tail_0352_0353 : Complete tail 352 353 :=
  of_batch [37116424947724017889627603799264670420379926467041] (by decide +kernel)

theorem tail_0353_0354 : Complete tail 353 354 :=
  of_batch [37154282929044124162537503772336167620377233616761] (by decide +kernel)

theorem tail_0354_0355 : Complete tail 354 355 :=
  of_batch [37191871762168610057413503745434992000374543499199] (by decide +kernel)

theorem tail_0325_0355 : Complete tail 325 355 :=
  (Complete.join (Complete.join (Complete.join (Complete.join tail_0325_0326 (Complete.join tail_0326_0327 tail_0327_0328)) (Complete.join (Complete.join tail_0328_0329 tail_0329_0330) (Complete.join tail_0330_0331 tail_0331_0332))) (Complete.join (Complete.join (Complete.join tail_0332_0333 tail_0333_0334) (Complete.join tail_0334_0335 tail_0335_0336)) (Complete.join (Complete.join tail_0336_0337 tail_0337_0338) (Complete.join tail_0338_0339 tail_0339_0340)))) (Complete.join (Complete.join (Complete.join tail_0340_0341 (Complete.join tail_0341_0342 tail_0342_0343)) (Complete.join (Complete.join tail_0343_0344 tail_0344_0345) (Complete.join tail_0345_0346 tail_0346_0347))) (Complete.join (Complete.join (Complete.join tail_0347_0348 tail_0348_0349) (Complete.join tail_0349_0350 tail_0350_0351)) (Complete.join (Complete.join tail_0351_0352 tail_0352_0353) (Complete.join tail_0353_0354 tail_0354_0355)))))

end Subthree.Regular.Enclose
