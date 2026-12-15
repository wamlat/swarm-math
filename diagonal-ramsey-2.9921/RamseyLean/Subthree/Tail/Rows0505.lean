import Subthree.PriceTail

/-! Certified tail tests on the half-open index interval [505,535). -/
namespace Subthree.Regular.Enclose
set_option maxRecDepth 60000
set_option maxHeartbeats 4000000000

theorem tail_0505_0506 : Complete tail 505 506 :=
  of_batch [39891094713783901099066900125334695090012533469508] (by decide +kernel)

theorem tail_0506_0507 : Complete tail 506 507 :=
  of_batch [39889716024196930600148900150403366790015040336678] (by decide +kernel)

theorem tail_0507_0508 : Complete tail 507 508 :=
  of_batch [39888086643297484534530600175472983730017547298372] (by decide +kernel)

theorem tail_0508_0509 : Complete tail 508 509 :=
  of_batch [39886206560846642038688200200543703530020054370352] (by decide +kernel)

theorem tail_0509_0510 : Complete tail 509 510 :=
  of_batch [39884075765025114763191800225615683910022561568390] (by decide +kernel)

theorem tail_0510_0511 : Complete tail 510 511 :=
  of_batch [39881694242440847458375000250689082590025068908258] (by decide +kernel)

theorem tail_0511_0512 : Complete tail 511 512 :=
  of_batch [39879061978119869014541600275764057400027576405739] (by decide +kernel)

theorem tail_0512_0513 : Complete tail 512 513 :=
  of_batch [39876178955512489656847700300840766210030084076620] (by decide +kernel)

theorem tail_0513_0514 : Complete tail 513 514 :=
  of_batch [39873045156489748808770200325919366970032591936696] (by decide +kernel)

theorem tail_0514_0515 : Complete tail 514 515 :=
  of_batch [39869660561340613126019200351000017730035100001772] (by decide +kernel)

theorem tail_0515_0516 : Complete tail 515 516 :=
  of_batch [39866025148774323166144600376082876620037608287661] (by decide +kernel)

theorem tail_0516_0517 : Complete tail 516 517 :=
  of_batch [39862138895921090839377500401168101850040116810184] (by decide +kernel)

theorem tail_0517_0518 : Complete tail 517 518 :=
  of_batch [39858001778322953838668200426255851770042625585176] (by decide +kernel)

theorem tail_0518_0519 : Complete tail 518 519 :=
  of_batch [39853613769941174812958400451346284820045134628481] (by decide +kernel)

theorem tail_0519_0520 : Complete tail 519 520 :=
  of_batch [39848974843153697887476200476439559550047643955954] (by decide +kernel)

theorem tail_0520_0521 : Complete tail 520 521 :=
  of_batch [39844084968749762406953700501535834650050153583464] (by decide +kernel)

theorem tail_0521_0522 : Complete tail 521 522 :=
  of_batch [39838944115929369559362300526635268950052663526894] (by decide +kernel)

theorem tail_0522_0523 : Complete tail 522 523 :=
  of_batch [39833552252309698046206400551738021390055173802138] (by decide +kernel)

theorem tail_0523_0524 : Complete tail 523 524 :=
  of_batch [39827909343912993458337400576844251080057684425107] (by decide +kernel)

theorem tail_0524_0525 : Complete tail 524 525 :=
  of_batch [39822015355168005816362400601954117290060195411728] (by decide +kernel)

theorem tail_0525_0526 : Complete tail 525 526 :=
  of_batch [39815870248912384132664800627067779440062706777943] (by decide +kernel)

theorem tail_0526_0527 : Complete tail 526 527 :=
  of_batch [39809473986393431918332400652185397100065218539709] (by decide +kernel)

theorem tail_0527_0528 : Complete tail 527 528 :=
  of_batch [39802826527253047535123300677307130050067730713004] (by decide +kernel)

theorem tail_0528_0529 : Complete tail 528 529 :=
  of_batch [39795927829542987370889300702433138220070243313821] (by decide +kernel)

theorem tail_0529_0530 : Complete tail 529 530 :=
  of_batch [39788777849703547121887400727563581770072756358176] (by decide +kernel)

theorem tail_0530_0531 : Complete tail 530 531 :=
  of_batch [39781376542588735870703000752698621000075269862099] (by decide +kernel)

theorem tail_0531_0532 : Complete tail 531 532 :=
  of_batch [39773723861432217852458400777838416470077783841646] (by decide +kernel)

theorem tail_0532_0533 : Complete tail 532 533 :=
  of_batch [39765819757867132703579500802983128930080298312892] (by decide +kernel)

theorem tail_0533_0534 : Complete tail 533 534 :=
  of_batch [39757664181927412678296700828132919320082813291931] (by decide +kernel)

theorem tail_0534_0535 : Complete tail 534 535 :=
  of_batch [39749257082018943192146200853287948860085328794885] (by decide +kernel)

theorem tail_0505_0535 : Complete tail 505 535 :=
  (Complete.join (Complete.join (Complete.join (Complete.join tail_0505_0506 (Complete.join tail_0506_0507 tail_0507_0508)) (Complete.join (Complete.join tail_0508_0509 tail_0509_0510) (Complete.join tail_0510_0511 tail_0511_0512))) (Complete.join (Complete.join (Complete.join tail_0512_0513 tail_0513_0514) (Complete.join tail_0514_0515 tail_0515_0516)) (Complete.join (Complete.join tail_0516_0517 tail_0517_0518) (Complete.join tail_0518_0519 tail_0519_0520)))) (Complete.join (Complete.join (Complete.join tail_0520_0521 (Complete.join tail_0521_0522 tail_0522_0523)) (Complete.join (Complete.join tail_0523_0524 tail_0524_0525) (Complete.join tail_0525_0526 tail_0526_0527))) (Complete.join (Complete.join (Complete.join tail_0527_0528 tail_0528_0529) (Complete.join tail_0529_0530 tail_0530_0531)) (Complete.join (Complete.join tail_0531_0532 tail_0532_0533) (Complete.join tail_0533_0534 tail_0534_0535)))))

end Subthree.Regular.Enclose
