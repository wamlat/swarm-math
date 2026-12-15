import Subthree.PriceTail

/-! Certified tail tests on the half-open index interval [415,445). -/
namespace Subthree.Regular.Enclose
set_option maxRecDepth 60000
set_option maxHeartbeats 4000000000

theorem tail_0415_0416 : Complete tail 415 416 :=
  of_batch [38985246166523272601576002147015680020214701568001] (by decide +kernel)

theorem tail_0416_0417 : Complete tail 416 417 :=
  of_batch [39006588093141976827262702121371983180212137198317] (by decide +kernel)

theorem tail_0417_0418 : Complete tail 417 418 :=
  of_batch [39027673652660993470911502095742228900209574222889] (by decide +kernel)

theorem tail_0418_0419 : Complete tail 418 419 :=
  of_batch [39048502983581123271006102070126233860207012623385] (by decide +kernel)

theorem tail_0419_0420 : Complete tail 419 420 :=
  of_batch [39069076222594408944693802044523815370204452381536] (by decide +kernel)

theorem tail_0420_0421 : Complete tail 420 421 :=
  of_batch [39089393504542064888217502018934791420201893479141] (by decide +kernel)

theorem tail_0421_0422 : Complete tail 421 422 :=
  of_batch [39109454962461576373997601993358980620199335898061] (by decide +kernel)

theorem tail_0422_0423 : Complete tail 422 423 :=
  of_batch [39129260727592379932639901967796202190196779620218] (by decide +kernel)

theorem tail_0423_0424 : Complete tail 423 424 :=
  of_batch [39148810929351078303334701942246275990194224627598] (by decide +kernel)

theorem tail_0424_0425 : Complete tail 424 425 :=
  of_batch [39168105695353953957558601916709022490191670902248] (by decide +kernel)

theorem tail_0425_0426 : Complete tail 425 426 :=
  of_batch [39187145151445681089364001891184262730189118426272] (by decide +kernel)

theorem tail_0426_0427 : Complete tail 426 427 :=
  of_batch [39205929421660405697633601865671818370186567181836] (by decide +kernel)

theorem tail_0427_0428 : Complete tail 427 428 :=
  of_batch [39224458628272843459118001840171511620184017151161] (by decide +kernel)

theorem tail_0428_0429 : Complete tail 428 429 :=
  of_batch [39242732891760371024562101814683165290181468316528] (by decide +kernel)

theorem tail_0429_0430 : Complete tail 429 430 :=
  of_batch [39260752330852810364330301789206602720178920660271] (by decide +kernel)

theorem tail_0430_0431 : Complete tail 430 431 :=
  of_batch [39278517062509367970571301763741647810176374164780] (by decide +kernel)

theorem tail_0431_0432 : Complete tail 431 432 :=
  of_batch [39296027201918297912342801738288125020173828812501] (by decide +kernel)

theorem tail_0432_0433 : Complete tail 432 433 :=
  of_batch [39313282862530721370706101712845859320171284585931] (by decide +kernel)

theorem tail_0433_0434 : Complete tail 433 434 :=
  of_batch [39330284156045560899280701687414676210168741467620] (by decide +kernel)

theorem tail_0434_0435 : Complete tail 434 435 :=
  of_batch [39347031192415734406153101661994401710166199440170] (by decide +kernel)

theorem tail_0435_0436 : Complete tail 435 436 :=
  of_batch [39363524079860682315585701636584862340163658486233] (by decide +kernel)

theorem tail_0436_0437 : Complete tail 436 437 :=
  of_batch [39379762924871852053841801611185885110161118588510] (by decide +kernel)

theorem tail_0437_0438 : Complete tail 437 438 :=
  of_batch [39395747832199320914885301585797297540158579729753] (by decide +kernel)

theorem tail_0438_0439 : Complete tail 438 439 :=
  of_batch [39411478904876949440809201560418927620156041892761] (by decide +kernel)

theorem tail_0439_0440 : Complete tail 439 440 :=
  of_batch [39426956244233548633143201535050603790153505060378] (by decide +kernel)

theorem tail_0440_0441 : Complete tail 440 441 :=
  of_batch [39442179949873555537690001509692154970150969215496] (by decide +kernel)

theorem tail_0441_0442 : Complete tail 441 442 :=
  of_batch [39457150119683344105693101484343410550148434341054] (by decide +kernel)

theorem tail_0442_0443 : Complete tail 442 443 :=
  of_batch [39471866849866193172955801459004200330145900420032] (by decide +kernel)

theorem tail_0443_0444 : Complete tail 443 444 :=
  of_batch [39486330234906242675217901433674354580143367435457] (by decide +kernel)

theorem tail_0444_0445 : Complete tail 444 445 :=
  of_batch [39500540367603170509440401408353703980140835370397] (by decide +kernel)

theorem tail_0415_0445 : Complete tail 415 445 :=
  (Complete.join (Complete.join (Complete.join (Complete.join tail_0415_0416 (Complete.join tail_0416_0417 tail_0417_0418)) (Complete.join (Complete.join tail_0418_0419 tail_0419_0420) (Complete.join tail_0420_0421 tail_0421_0422))) (Complete.join (Complete.join (Complete.join tail_0422_0423 tail_0423_0424) (Complete.join tail_0424_0425 tail_0425_0426)) (Complete.join (Complete.join tail_0426_0427 tail_0427_0428) (Complete.join tail_0428_0429 tail_0429_0430)))) (Complete.join (Complete.join (Complete.join tail_0430_0431 (Complete.join tail_0431_0432 tail_0432_0433)) (Complete.join (Complete.join tail_0433_0434 tail_0434_0435) (Complete.join tail_0435_0436 tail_0436_0437))) (Complete.join (Complete.join (Complete.join tail_0437_0438 tail_0438_0439) (Complete.join tail_0439_0440 tail_0440_0441)) (Complete.join (Complete.join tail_0441_0442 tail_0442_0443) (Complete.join tail_0443_0444 tail_0444_0445)))))

end Subthree.Regular.Enclose
