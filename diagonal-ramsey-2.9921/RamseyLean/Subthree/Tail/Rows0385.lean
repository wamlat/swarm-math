import Subthree.PriceTail

/-! Certified tail tests on the half-open index interval [385,415). -/
namespace Subthree.Regular.Enclose
set_option maxRecDepth 60000
set_option maxHeartbeats 4000000000

theorem tail_0385_0386 : Complete tail 385 386 :=
  of_batch [38225013799101749322818402923748962270292374896226] (by decide +kernel)

theorem tail_0386_0387 : Complete tail 386 387 :=
  of_batch [38254120517587997447649202897598052290289759805228] (by decide +kernel)

theorem tail_0387_0388 : Complete tail 387 388 :=
  of_batch [38282965826149416558641402871466943150287146694314] (by decide +kernel)

theorem tail_0388_0389 : Complete tail 388 389 :=
  of_batch [38311549921756510707621102845355426720284535542671] (by decide +kernel)

theorem tail_0389_0390 : Complete tail 389 390 :=
  of_batch [38339872999294719642503902819263295880281926329587] (by decide +kernel)

theorem tail_0390_0391 : Complete tail 390 391 :=
  of_batch [38367935251603405635578202793190344480279319034447] (by decide +kernel)

theorem tail_0391_0392 : Complete tail 391 392 :=
  of_batch [38395736869439004551948602767136367370276713636736] (by decide +kernel)

theorem tail_0392_0393 : Complete tail 392 393 :=
  of_batch [38423278041514302217140502741101160360274110116035] (by decide +kernel)

theorem tail_0393_0394 : Complete tail 393 394 :=
  of_batch [38450558954536226337922302715084520180271508452017] (by decide +kernel)

theorem tail_0394_0395 : Complete tail 394 395 :=
  of_batch [38477579793138666598108302689086244540268908624453] (by decide +kernel)

theorem tail_0395_0396 : Complete tail 395 396 :=
  of_batch [38504340739962902874577402663106132050266310613204] (by decide +kernel)

theorem tail_0396_0397 : Complete tail 396 397 :=
  of_batch [38530841975652996716342402637143982220263714398221] (by decide +kernel)

theorem tail_0397_0398 : Complete tail 397 398 :=
  of_batch [38557083678821671766709402611199595490261119959548] (by decide +kernel)

theorem tail_0398_0399 : Complete tail 398 399 :=
  of_batch [38583066026108333278940902585272773170258527277316] (by decide +kernel)

theorem tail_0399_0400 : Complete tail 399 400 :=
  of_batch [38608789192175125792635402559363317440255936331743] (by decide +kernel)

theorem tail_0400_0401 : Complete tail 400 401 :=
  of_batch [38634253349693873819916602533471031360253347103135] (by decide +kernel)

theorem tail_0401_0402 : Complete tail 401 402 :=
  of_batch [38659458669382721280513602507595718830250759571882] (by decide +kernel)

theorem tail_0402_0403 : Complete tail 402 403 :=
  of_batch [38684405319993180559844302481737184600248173718459] (by decide +kernel)

theorem tail_0403_0404 : Complete tail 403 404 :=
  of_batch [38709093468345927390455902455895234230245589523422] (by decide +kernel)

theorem tail_0404_0405 : Complete tail 404 405 :=
  of_batch [38733523279317922997914902430069674100243006967409] (by decide +kernel)

theorem tail_0405_0406 : Complete tail 405 406 :=
  of_batch [38757694915821416930342502404260311430240426031142] (by decide +kernel)

theorem tail_0406_0407 : Complete tail 406 407 :=
  of_batch [38781608538895401391236002378466954180237846695417] (by decide +kernel)

theorem tail_0407_0408 : Complete tail 407 408 :=
  of_batch [38805264307618567623905502352689411140235268941113] (by decide +kernel)

theorem tail_0408_0409 : Complete tail 408 409 :=
  of_batch [38828662379190606355425102326927491840232692749183] (by decide +kernel)

theorem tail_0409_0410 : Complete tail 409 410 :=
  of_batch [38851802908901730217647602301181006580230118100657] (by decide +kernel)

theorem tail_0410_0411 : Complete tail 410 411 :=
  of_batch [38874686050139882946693702275449766420227544976641] (by decide +kernel)

theorem tail_0411_0412 : Complete tail 411 412 :=
  of_batch [38897311954424230897462802249733583140224973358313] (by decide +kernel)

theorem tail_0412_0413 : Complete tail 412 413 :=
  of_batch [38919680771367720581831302224032269280222403226927] (by decide +kernel)

theorem tail_0413_0414 : Complete tail 413 414 :=
  of_batch [38941792648745229480386302198345638060219834563805] (by decide +kernel)

theorem tail_0414_0415 : Complete tail 414 415 :=
  of_batch [38963647732456143981433502172673503420217267350341] (by decide +kernel)

theorem tail_0385_0415 : Complete tail 385 415 :=
  (Complete.join (Complete.join (Complete.join (Complete.join tail_0385_0386 (Complete.join tail_0386_0387 tail_0387_0388)) (Complete.join (Complete.join tail_0388_0389 tail_0389_0390) (Complete.join tail_0390_0391 tail_0391_0392))) (Complete.join (Complete.join (Complete.join tail_0392_0393 tail_0393_0394) (Complete.join tail_0394_0395 tail_0395_0396)) (Complete.join (Complete.join tail_0396_0397 tail_0397_0398) (Complete.join tail_0398_0399 tail_0399_0400)))) (Complete.join (Complete.join (Complete.join tail_0400_0401 (Complete.join tail_0401_0402 tail_0402_0403)) (Complete.join (Complete.join tail_0403_0404 tail_0404_0405) (Complete.join tail_0405_0406 tail_0406_0407))) (Complete.join (Complete.join (Complete.join tail_0407_0408 tail_0408_0409) (Complete.join tail_0409_0410 tail_0410_0411)) (Complete.join (Complete.join tail_0411_0412 tail_0412_0413) (Complete.join tail_0413_0414 tail_0414_0415)))))

end Subthree.Regular.Enclose
