import Subthree.PriceTail

/-! Certified tail tests on the half-open index interval [355,385). -/
namespace Subthree.Regular.Enclose
set_option maxRecDepth 60000
set_option maxHeartbeats 4000000000

theorem tail_0355_0356 : Complete tail 355 356 :=
  of_batch [0] (by decide +kernel)

theorem tail_0356_0357 : Complete tail 356 357 :=
  of_batch [37266243069471603514848003691713625040369171362503] (by decide +kernel)

theorem tail_0357_0358 : Complete tail 357 358 :=
  of_batch [37303026080246058522812803664892938900366489293889] (by decide +kernel)

theorem tail_0358_0359 : Complete tail 358 359 :=
  of_batch [37339541016049340602195003638098590300363809859029] (by decide +kernel)

theorem tail_0359_0360 : Complete tail 359 360 :=
  of_batch [37375788139028347501915903611330335580361133033557] (by decide +kernel)

theorem tail_0360_0361 : Complete tail 360 361 :=
  of_batch [37411767708925985446873503584587932520358458793251] (by decide +kernel)

theorem tail_0361_0362 : Complete tail 361 362 :=
  of_batch [37447479983056880149242503557871140350355787114034] (by decide +kernel)

theorem tail_0362_0363 : Complete tail 362 363 :=
  of_batch [37482925216311166245845703531179719740353117971973] (by decide +kernel)

theorem tail_0363_0364 : Complete tail 363 364 :=
  of_batch [37518103661224567816647703504513432740350451343273] (by decide +kernel)

theorem tail_0364_0365 : Complete tail 364 365 :=
  of_batch [37553015567954957778901403477872042790347787204278] (by decide +kernel)

theorem tail_0365_0366 : Complete tail 365 366 :=
  of_batch [37587661184286427532381003451255314710345125531470] (by decide +kernel)

theorem tail_0366_0367 : Complete tail 366 367 :=
  of_batch [37622040755672511561501603424663014660342466301465] (by decide +kernel)

theorem tail_0367_0368 : Complete tail 367 368 :=
  of_batch [37656154525227127207447203398094910140339809491013] (by decide +kernel)

theorem tail_0368_0369 : Complete tail 368 369 :=
  of_batch [37690002733754636455796003371550769960337155076995] (by decide +kernel)

theorem tail_0369_0370 : Complete tail 369 370 :=
  of_batch [37723585619741446089744603345030364240334503036423] (by decide +kernel)

theorem tail_0370_0371 : Complete tail 370 371 :=
  of_batch [37756903419398701673941203318533464370331853346436] (by decide +kernel)

theorem tail_0371_0372 : Complete tail 371 372 :=
  of_batch [37789956366629166143788803292059843030329205984302] (by decide +kernel)

theorem tail_0372_0373 : Complete tail 372 373 :=
  of_batch [37822744693094928569375103265609274130326560927412] (by decide +kernel)

theorem tail_0373_0374 : Complete tail 373 374 :=
  of_batch [37855268628197004553661903239181532820323918153281] (by decide +kernel)

theorem tail_0374_0375 : Complete tail 374 375 :=
  of_batch [37887528399105085222560503212776395460321277639545] (by decide +kernel)

theorem tail_0375_0376 : Complete tail 375 376 :=
  of_batch [37919524230714090733903703186393639650318639363964] (by decide +kernel)

theorem tail_0376_0377 : Complete tail 376 377 :=
  of_batch [37951256345759148761303703160033044130316003304412] (by decide +kernel)

theorem tail_0377_0378 : Complete tail 377 378 :=
  of_batch [37982724964735625892090103133694388840313369438883] (by decide +kernel)

theorem tail_0378_0379 : Complete tail 378 379 :=
  of_batch [38013930305941400390672703107377454880310737745487] (by decide +kernel)

theorem tail_0379_0380 : Complete tail 379 380 :=
  of_batch [38044872585506118680902103081082024480308108202447] (by decide +kernel)

theorem tail_0380_0381 : Complete tail 380 381 :=
  of_batch [38075552017384785931768003054807881000305480788099] (by decide +kernel)

theorem tail_0381_0382 : Complete tail 381 382 :=
  of_batch [38105968813363741573739903028554808920302855480891] (by decide +kernel)

theorem tail_0382_0383 : Complete tail 382 383 :=
  of_batch [38136123183089826099724303002322593810300232259380] (by decide +kernel)

theorem tail_0383_0384 : Complete tail 383 384 :=
  of_batch [38166015334053302199954602976111022340297611102233] (by decide +kernel)

theorem tail_0384_0385 : Complete tail 384 385 :=
  of_batch [38195645471639741795043302949919882230294991988222] (by decide +kernel)

theorem tail_0355_0385 : Complete tail 355 385 :=
  (Complete.join (Complete.join (Complete.join (Complete.join tail_0355_0356 (Complete.join tail_0356_0357 tail_0357_0358)) (Complete.join (Complete.join tail_0358_0359 tail_0359_0360) (Complete.join tail_0360_0361 tail_0361_0362))) (Complete.join (Complete.join (Complete.join tail_0362_0363 tail_0363_0364) (Complete.join tail_0364_0365 tail_0365_0366)) (Complete.join (Complete.join tail_0366_0367 tail_0367_0368) (Complete.join tail_0368_0369 tail_0369_0370)))) (Complete.join (Complete.join (Complete.join tail_0370_0371 (Complete.join tail_0371_0372 tail_0372_0373)) (Complete.join (Complete.join tail_0373_0374 tail_0374_0375) (Complete.join tail_0375_0376 tail_0376_0377))) (Complete.join (Complete.join (Complete.join tail_0377_0378 tail_0378_0379) (Complete.join tail_0379_0380 tail_0380_0381)) (Complete.join (Complete.join tail_0381_0382 tail_0382_0383) (Complete.join tail_0383_0384 tail_0384_0385)))))

end Subthree.Regular.Enclose
