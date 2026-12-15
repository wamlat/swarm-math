import Subthree.PriceTail

/-! Certified tail tests on the half-open index interval [475,505). -/
namespace Subthree.Regular.Enclose
set_option maxRecDepth 60000
set_option maxHeartbeats 4000000000

theorem tail_0475_0476 : Complete tail 475 476 :=
  of_batch [39815870248912384132664800627067779440062706777943] (by decide +kernel)

theorem tail_0476_0477 : Complete tail 476 477 :=
  of_batch [39822015355168005816362400601954117290060195411728] (by decide +kernel)

theorem tail_0477_0478 : Complete tail 477 478 :=
  of_batch [39827909343912993458337400576844251080057684425107] (by decide +kernel)

theorem tail_0478_0479 : Complete tail 478 479 :=
  of_batch [39833552252309698046206400551738021390055173802138] (by decide +kernel)

theorem tail_0479_0480 : Complete tail 479 480 :=
  of_batch [39838944115929369559362300526635268950052663526894] (by decide +kernel)

theorem tail_0480_0481 : Complete tail 480 481 :=
  of_batch [39844084968749762406953700501535834650050153583464] (by decide +kernel)

theorem tail_0481_0482 : Complete tail 481 482 :=
  of_batch [39848974843153697887476200476439559550047643955954] (by decide +kernel)

theorem tail_0482_0483 : Complete tail 482 483 :=
  of_batch [39853613769941174812958400451346284820045134628481] (by decide +kernel)

theorem tail_0483_0484 : Complete tail 483 484 :=
  of_batch [39858001778322953838668200426255851770042625585176] (by decide +kernel)

theorem tail_0484_0485 : Complete tail 484 485 :=
  of_batch [39862138895921090839377500401168101850040116810184] (by decide +kernel)

theorem tail_0485_0486 : Complete tail 485 486 :=
  of_batch [39866025148774323166144600376082876620037608287661] (by decide +kernel)

theorem tail_0486_0487 : Complete tail 486 487 :=
  of_batch [39869660561340613126019200351000017730035100001772] (by decide +kernel)

theorem tail_0487_0488 : Complete tail 487 488 :=
  of_batch [39873045156489748808770200325919366970032591936696] (by decide +kernel)

theorem tail_0488_0489 : Complete tail 488 489 :=
  of_batch [39876178955512489656847700300840766210030084076620] (by decide +kernel)

theorem tail_0489_0490 : Complete tail 489 490 :=
  of_batch [39879061978119869014541600275764057400027576405739] (by decide +kernel)

theorem tail_0490_0491 : Complete tail 490 491 :=
  of_batch [39881694242440847458375000250689082590025068908258] (by decide +kernel)

theorem tail_0491_0492 : Complete tail 491 492 :=
  of_batch [39884075765025114763191800225615683910022561568390] (by decide +kernel)

theorem tail_0492_0493 : Complete tail 492 493 :=
  of_batch [39886206560846642038688200200543703530020054370352] (by decide +kernel)

theorem tail_0493_0494 : Complete tail 493 494 :=
  of_batch [39888086643297484534530600175472983730017547298372] (by decide +kernel)

theorem tail_0494_0495 : Complete tail 494 495 :=
  of_batch [39889716024196930600148900150403366790015040336678] (by decide +kernel)

theorem tail_0495_0496 : Complete tail 495 496 :=
  of_batch [39891094713783901099066900125334695090012533469508] (by decide +kernel)

theorem tail_0496_0497 : Complete tail 496 497 :=
  of_batch [39892222720723694865022800100266811010010026681100] (by decide +kernel)

theorem tail_0497_0498 : Complete tail 497 498 :=
  of_batch [39893100052104282501652100075199556990007519955698] (by decide +kernel)

theorem tail_0498_0499 : Complete tail 498 499 :=
  of_batch [39893726713438546768914200050132775490005013277548] (by decide +kernel)

theorem tail_0499_0500 : Complete tail 499 500 :=
  of_batch [39894102708663969949304600025066309000002506630899] (by decide +kernel)

theorem tail_0500_0501 : Complete tail 500 501 :=
  of_batch [39894228040143267794011400000000000010000000000000] (by decide +kernel)

theorem tail_0501_0502 : Complete tail 501 502 :=
  of_batch [39894102708663969949304600025066309000002506630899] (by decide +kernel)

theorem tail_0502_0503 : Complete tail 502 503 :=
  of_batch [39893726713438546768914200050132775490005013277548] (by decide +kernel)

theorem tail_0503_0504 : Complete tail 503 504 :=
  of_batch [39893100052104282501652100075199556990007519955698] (by decide +kernel)

theorem tail_0504_0505 : Complete tail 504 505 :=
  of_batch [39892222720723694865022800100266811010010026681100] (by decide +kernel)

theorem tail_0475_0505 : Complete tail 475 505 :=
  (Complete.join (Complete.join (Complete.join (Complete.join tail_0475_0476 (Complete.join tail_0476_0477 tail_0477_0478)) (Complete.join (Complete.join tail_0478_0479 tail_0479_0480) (Complete.join tail_0480_0481 tail_0481_0482))) (Complete.join (Complete.join (Complete.join tail_0482_0483 tail_0483_0484) (Complete.join tail_0484_0485 tail_0485_0486)) (Complete.join (Complete.join tail_0486_0487 tail_0487_0488) (Complete.join tail_0488_0489 tail_0489_0490)))) (Complete.join (Complete.join (Complete.join tail_0490_0491 (Complete.join tail_0491_0492 tail_0492_0493)) (Complete.join (Complete.join tail_0493_0494 tail_0494_0495) (Complete.join tail_0495_0496 tail_0496_0497))) (Complete.join (Complete.join (Complete.join tail_0497_0498 tail_0498_0499) (Complete.join tail_0499_0500 tail_0500_0501)) (Complete.join (Complete.join tail_0501_0502 tail_0502_0503) (Complete.join tail_0503_0504 tail_0504_0505)))))

end Subthree.Regular.Enclose
