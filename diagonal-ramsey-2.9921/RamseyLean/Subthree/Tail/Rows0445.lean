import Subthree.PriceTail

/-! Certified tail tests on the half-open index interval [445,475). -/
namespace Subthree.Regular.Enclose
set_option maxRecDepth 60000
set_option maxHeartbeats 4000000000

theorem tail_0445_0446 : Complete tail 445 446 :=
  of_batch [39514497339070989989069901383042079620138304207961] (by decide +kernel)

theorem tail_0446_0447 : Complete tail 446 447 :=
  of_batch [39528201238721178341575801357739313030135773931302] (by decide +kernel)

theorem tail_0447_0448 : Complete tail 447 448 :=
  of_batch [39541652154295420488774801332445236120133244523611] (by decide +kernel)

theorem tail_0448_0449 : Complete tail 448 449 :=
  of_batch [39554850171853882180915501307159681200130715968119] (by decide +kernel)

theorem tail_0449_0450 : Complete tail 449 450 :=
  of_batch [39567795375770157064243601281882480990128188248098] (by decide +kernel)

theorem tail_0450_0451 : Complete tail 450 451 :=
  of_batch [39580487848762042005149201256613468560125661346855] (by decide +kernel)

theorem tail_0451_0452 : Complete tail 451 452 :=
  of_batch [39592927671880186378570201231352477350123135247734] (by decide +kernel)

theorem tail_0452_0453 : Complete tail 452 453 :=
  of_batch [39605114924493559480015501206099341200120609934119] (by decide +kernel)

theorem tail_0453_0454 : Complete tail 453 454 :=
  of_batch [39617049684333243245172401180853894260118085389425] (by decide +kernel)

theorem tail_0454_0455 : Complete tail 454 455 :=
  of_batch [39628732027458038994680301155615971060115561597105] (by decide +kernel)

theorem tail_0455_0456 : Complete tail 455 456 :=
  of_batch [39640162028282873827059301130385406450113038540644] (by decide +kernel)

theorem tail_0456_0457 : Complete tail 456 457 :=
  of_batch [39651339759564620477804901105162035630110516203562] (by decide +kernel)

theorem tail_0457_0458 : Complete tail 457 458 :=
  of_batch [39662265292424362641443701079945694100107994569409] (by decide +kernel)

theorem tail_0458_0459 : Complete tail 458 459 :=
  of_batch [39672938696333620056773001054736217690105473621768] (by decide +kernel)

theorem tail_0459_0460 : Complete tail 459 460 :=
  of_batch [39683360039115005953381901029533442560102953344255] (by decide +kernel)

theorem tail_0460_0461 : Complete tail 460 461 :=
  of_batch [39693529386975173045414001004337205120100433720511] (by decide +kernel)

theorem tail_0461_0462 : Complete tail 461 462 :=
  of_batch [39703446804467312572892200979147342120097914734211] (by decide +kernel)

theorem tail_0462_0463 : Complete tail 462 463 :=
  of_batch [39713112354523793710561000953963690570095396369056] (by decide +kernel)

theorem tail_0463_0464 : Complete tail 463 464 :=
  of_batch [39722526098440164676424300928786087780092878608777] (by decide +kernel)

theorem tail_0464_0465 : Complete tail 464 465 :=
  of_batch [39731688095897820051262500903614371300090361437129] (by decide +kernel)

theorem tail_0465_0466 : Complete tail 465 466 :=
  of_batch [39740598404948572157548000878448378960087844837895] (by decide +kernel)

theorem tail_0466_0467 : Complete tail 466 467 :=
  of_batch [39749257082018943192146200853287948860085328794885] (by decide +kernel)

theorem tail_0467_0468 : Complete tail 467 468 :=
  of_batch [39757664181927412678296700828132919320082813291931] (by decide +kernel)

theorem tail_0468_0469 : Complete tail 468 469 :=
  of_batch [39765819757867132703579500802983128930080298312892] (by decide +kernel)

theorem tail_0469_0470 : Complete tail 469 470 :=
  of_batch [39773723861432217852458400777838416470077783841646] (by decide +kernel)

theorem tail_0470_0471 : Complete tail 470 471 :=
  of_batch [39781376542588735870703000752698621000075269862099] (by decide +kernel)

theorem tail_0471_0472 : Complete tail 471 472 :=
  of_batch [39788777849703547121887400727563581770072756358176] (by decide +kernel)

theorem tail_0472_0473 : Complete tail 472 473 :=
  of_batch [39795927829542987370889300702433138220070243313821] (by decide +kernel)

theorem tail_0473_0474 : Complete tail 473 474 :=
  of_batch [39802826527253047535123300677307130050067730713004] (by decide +kernel)

theorem tail_0474_0475 : Complete tail 474 475 :=
  of_batch [39809473986393431918332400652185397100065218539709] (by decide +kernel)

theorem tail_0445_0475 : Complete tail 445 475 :=
  (Complete.join (Complete.join (Complete.join (Complete.join tail_0445_0446 (Complete.join tail_0446_0447 tail_0447_0448)) (Complete.join (Complete.join tail_0448_0449 tail_0449_0450) (Complete.join tail_0450_0451 tail_0451_0452))) (Complete.join (Complete.join (Complete.join tail_0452_0453 tail_0453_0454) (Complete.join tail_0454_0455 tail_0455_0456)) (Complete.join (Complete.join tail_0456_0457 tail_0457_0458) (Complete.join tail_0458_0459 tail_0459_0460)))) (Complete.join (Complete.join (Complete.join tail_0460_0461 (Complete.join tail_0461_0462 tail_0462_0463)) (Complete.join (Complete.join tail_0463_0464 tail_0464_0465) (Complete.join tail_0465_0466 tail_0466_0467))) (Complete.join (Complete.join (Complete.join tail_0467_0468 tail_0468_0469) (Complete.join tail_0469_0470 tail_0470_0471)) (Complete.join (Complete.join tail_0471_0472 tail_0472_0473) (Complete.join tail_0473_0474 tail_0474_0475)))))

end Subthree.Regular.Enclose
