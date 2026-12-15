import Subthree.PriceTail

/-! Certified tail tests on the half-open index interval [265,295). -/
namespace Subthree.Regular.Enclose
set_option maxRecDepth 60000
set_option maxHeartbeats 4000000000

theorem tail_0265_0266 : Complete tail 265 266 :=
  of_batch [32754353210271599522514606280060144380628006014437] (by decide +kernel)

theorem tail_0266_0267 : Complete tail 266 267 :=
  of_batch [32817001257601751937494206249559034950624955903494] (by decide +kernel)

theorem tail_0267_0268 : Complete tail 267 268 :=
  of_batch [32879344584405318030267606219115955810621911595580] (by decide +kernel)

theorem tail_0268_0269 : Complete tail 268 269 :=
  of_batch [32941383768478779217845306188730405490618873040548] (by decide +kernel)

theorem tail_0269_0270 : Complete tail 269 270 :=
  of_batch [33003119382629202279370406158401887480615840188747] (by decide +kernel)

theorem tail_0270_0271 : Complete tail 270 271 :=
  of_batch [33064551994696709385365306128129910170612812991016] (by decide +kernel)

theorem tail_0271_0272 : Complete tail 271 272 :=
  of_batch [33125682167660154443339206097913986750609791398674] (by decide +kernel)

theorem tail_0272_0273 : Complete tail 272 273 :=
  of_batch [33186510459663056180566806067753635150606775363514] (by decide +kernel)

theorem tail_0273_0274 : Complete tail 273 274 :=
  of_batch [33247037424021661161520206037648377990603764837798] (by decide +kernel)

theorem tail_0274_0275 : Complete tail 274 275 :=
  of_batch [33307263609295532426742406007597742500600759774249] (by decide +kernel)

theorem tail_0275_0276 : Complete tail 275 276 :=
  of_batch [33367189559379346299425105977601260430597760126042] (by decide +kernel)

theorem tail_0276_0277 : Complete tail 276 277 :=
  of_batch [33426815813476176225384305947658468020594765846801] (by decide +kernel)

theorem tail_0277_0278 : Complete tail 277 278 :=
  of_batch [0] (by decide +kernel)

theorem tail_0278_0279 : Complete tail 278 279 :=
  of_batch [33545171367516328493777505887932119110588793211910] (by decide +kernel)

theorem tail_0279_0280 : Complete tail 279 280 :=
  of_batch [0] (by decide +kernel)

theorem tail_0280_0281 : Complete tail 280 281 :=
  of_batch [33662334493566361622801505828415072720582841507271] (by decide +kernel)

theorem tail_0281_0282 : Complete tail 281 282 :=
  of_batch [33720470195880957303717105798733924280579873392427] (by decide +kernel)

theorem tail_0282_0283 : Complete tail 282 283 :=
  of_batch [33778309342044138762968005769103773340576910377333] (by decide +kernel)

theorem tail_0283_0284 : Complete tail 283 284 :=
  of_batch [33835852439888847563950205739524185690573952418568] (by decide +kernel)

theorem tail_0284_0285 : Complete tail 284 285 :=
  of_batch [0] (by decide +kernel)

theorem tail_0285_0286 : Complete tail 285 286 :=
  of_batch [33950052500208221418456705680514983390568051498338] (by decide +kernel)

theorem tail_0286_0287 : Complete tail 286 287 :=
  of_batch [34006710456822403711297805651084520070565108452006] (by decide +kernel)

theorem tail_0287_0288 : Complete tail 287 288 :=
  of_batch [34063074353494029752342205621702922580562170292257] (by decide +kernel)

theorem tail_0288_0289 : Complete tail 288 289 :=
  of_batch [34119144676783087143652105592369776120559236977611] (by decide +kernel)

theorem tail_0289_0290 : Complete tail 289 290 :=
  of_batch [34174921909148823984941105563084669590556308466958] (by decide +kernel)

theorem tail_0290_0291 : Complete tail 290 291 :=
  of_batch [34230406528944899878420305533847195560553384719555] (by decide +kernel)

theorem tail_0291_0292 : Complete tail 291 292 :=
  of_batch [34285599010473153943018605504656950210550465695020] (by decide +kernel)

theorem tail_0292_0293 : Complete tail 292 293 :=
  of_batch [34340499824038062181721505475513533270547551353326] (by decide +kernel)

theorem tail_0293_0294 : Complete tail 293 294 :=
  of_batch [34395109435926881547010005446416548000544641654799] (by decide +kernel)

theorem tail_0294_0295 : Complete tail 294 295 :=
  of_batch [34449428308466684946691205417365601130541736560112] (by decide +kernel)

theorem tail_0265_0295 : Complete tail 265 295 :=
  (Complete.join (Complete.join (Complete.join (Complete.join tail_0265_0266 (Complete.join tail_0266_0267 tail_0267_0268)) (Complete.join (Complete.join tail_0268_0269 tail_0269_0270) (Complete.join tail_0270_0271 tail_0271_0272))) (Complete.join (Complete.join (Complete.join tail_0272_0273 tail_0273_0274) (Complete.join tail_0274_0275 tail_0275_0276)) (Complete.join (Complete.join tail_0276_0277 tail_0277_0278) (Complete.join tail_0278_0279 tail_0279_0280)))) (Complete.join (Complete.join (Complete.join tail_0280_0281 (Complete.join tail_0281_0282 tail_0282_0283)) (Complete.join (Complete.join tail_0283_0284 tail_0284_0285) (Complete.join tail_0285_0286 tail_0286_0287))) (Complete.join (Complete.join (Complete.join tail_0287_0288 tail_0288_0289) (Complete.join tail_0289_0290 tail_0290_0291)) (Complete.join (Complete.join tail_0291_0292 tail_0292_0293) (Complete.join tail_0293_0294 tail_0294_0295)))))

end Subthree.Regular.Enclose
