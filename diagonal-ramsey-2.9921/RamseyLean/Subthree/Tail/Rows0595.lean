import Subthree.PriceTail

/-! Certified tail tests on the half-open index interval [595,625). -/
namespace Subthree.Regular.Enclose
set_option maxRecDepth 60000
set_option maxHeartbeats 4000000000

theorem tail_0595_0596 : Complete tail 595 596 :=
  of_batch [38757694915821416930342502404260311430240426031142] (by decide +kernel)

theorem tail_0596_0597 : Complete tail 596 597 :=
  of_batch [38733523279317922997914902430069674100243006967409] (by decide +kernel)

theorem tail_0597_0598 : Complete tail 597 598 :=
  of_batch [38709093468345927390455902455895234230245589523422] (by decide +kernel)

theorem tail_0598_0599 : Complete tail 598 599 :=
  of_batch [38684405319993180559844302481737184600248173718459] (by decide +kernel)

theorem tail_0599_0600 : Complete tail 599 600 :=
  of_batch [38659458669382721280513602507595718830250759571882] (by decide +kernel)

theorem tail_0600_0601 : Complete tail 600 601 :=
  of_batch [38634253349693873819916602533471031360253347103135] (by decide +kernel)

theorem tail_0601_0602 : Complete tail 601 602 :=
  of_batch [38608789192175125792635402559363317440255936331743] (by decide +kernel)

theorem tail_0602_0603 : Complete tail 602 603 :=
  of_batch [38583066026108333278940902585272773170258527277316] (by decide +kernel)

theorem tail_0603_0604 : Complete tail 603 604 :=
  of_batch [38557083678821671766709402611199595490261119959548] (by decide +kernel)

theorem tail_0604_0605 : Complete tail 604 605 :=
  of_batch [38530841975652996716342402637143982220263714398221] (by decide +kernel)

theorem tail_0605_0606 : Complete tail 605 606 :=
  of_batch [38504340739962902874577402663106132050266310613204] (by decide +kernel)

theorem tail_0606_0607 : Complete tail 606 607 :=
  of_batch [38477579793138666598108302689086244540268908624453] (by decide +kernel)

theorem tail_0607_0608 : Complete tail 607 608 :=
  of_batch [38450558954536226337922302715084520180271508452017] (by decide +kernel)

theorem tail_0608_0609 : Complete tail 608 609 :=
  of_batch [38423278041514302217140502741101160360274110116035] (by decide +kernel)

theorem tail_0609_0610 : Complete tail 609 610 :=
  of_batch [38395736869439004551948602767136367370276713636736] (by decide +kernel)

theorem tail_0610_0611 : Complete tail 610 611 :=
  of_batch [38367935251603405635578202793190344480279319034447] (by decide +kernel)

theorem tail_0611_0612 : Complete tail 611 612 :=
  of_batch [38339872999294719642503902819263295880281926329587] (by decide +kernel)

theorem tail_0612_0613 : Complete tail 612 613 :=
  of_batch [38311549921756510707621102845355426720284535542671] (by decide +kernel)

theorem tail_0613_0614 : Complete tail 613 614 :=
  of_batch [38282965826149416558641402871466943150287146694314] (by decide +kernel)

theorem tail_0614_0615 : Complete tail 614 615 :=
  of_batch [38254120517587997447649202897598052290289759805228] (by decide +kernel)

theorem tail_0615_0616 : Complete tail 615 616 :=
  of_batch [38225013799101749322818402923748962270292374896226] (by decide +kernel)

theorem tail_0616_0617 : Complete tail 616 617 :=
  of_batch [38195645471639741795043302949919882230294991988222] (by decide +kernel)

theorem tail_0617_0618 : Complete tail 617 618 :=
  of_batch [38166015334053302199954602976111022340297611102233] (by decide +kernel)

theorem tail_0618_0619 : Complete tail 618 619 :=
  of_batch [38136123183089826099724303002322593810300232259380] (by decide +kernel)

theorem tail_0619_0620 : Complete tail 619 620 :=
  of_batch [38105968813363741573739903028554808920302855480891] (by decide +kernel)

theorem tail_0620_0621 : Complete tail 620 621 :=
  of_batch [38075552017384785931768003054807881000305480788099] (by decide +kernel)

theorem tail_0621_0622 : Complete tail 621 622 :=
  of_batch [38044872585506118680902103081082024480308108202447] (by decide +kernel)

theorem tail_0622_0623 : Complete tail 622 623 :=
  of_batch [38013930305941400390672703107377454880310737745487] (by decide +kernel)

theorem tail_0623_0624 : Complete tail 623 624 :=
  of_batch [37982724964735625892090103133694388840313369438883] (by decide +kernel)

theorem tail_0624_0625 : Complete tail 624 625 :=
  of_batch [37951256345759148761303703160033044130316003304412] (by decide +kernel)

theorem tail_0595_0625 : Complete tail 595 625 :=
  (Complete.join (Complete.join (Complete.join (Complete.join tail_0595_0596 (Complete.join tail_0596_0597 tail_0597_0598)) (Complete.join (Complete.join tail_0598_0599 tail_0599_0600) (Complete.join tail_0600_0601 tail_0601_0602))) (Complete.join (Complete.join (Complete.join tail_0602_0603 tail_0603_0604) (Complete.join tail_0604_0605 tail_0605_0606)) (Complete.join (Complete.join tail_0606_0607 tail_0607_0608) (Complete.join tail_0608_0609 tail_0609_0610)))) (Complete.join (Complete.join (Complete.join tail_0610_0611 (Complete.join tail_0611_0612 tail_0612_0613)) (Complete.join (Complete.join tail_0613_0614 tail_0614_0615) (Complete.join tail_0615_0616 tail_0616_0617))) (Complete.join (Complete.join (Complete.join tail_0617_0618 tail_0618_0619) (Complete.join tail_0619_0620 tail_0620_0621)) (Complete.join (Complete.join tail_0621_0622 tail_0622_0623) (Complete.join tail_0623_0624 tail_0624_0625)))))

end Subthree.Regular.Enclose
