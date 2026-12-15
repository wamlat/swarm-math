import Subthree.CheckedTree
import Subthree.Sides.Part002
import Subthree.Sides.Part014
import Subthree.Sides.Part015
import Subthree.Sides.Part016
import Subthree.Sides.Part017
import Subthree.Sides.Part018
import Subthree.Sides.Part019
import Subthree.Sides.Part020
import Subthree.Sides.Part021
import Subthree.Sides.Part022

/-! All 164 leaves for one intermediate bound. -/
noncomputable section
namespace Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R001
open Curve Tables Kernel

set_option maxHeartbeats 1500000000
set_option maxRecDepth 100000

def row : SoloRow := ⟨610,50,99665120,68401525308767⟩
theorem member : row ∈ solo := by decide +kernel
def gx : Grid := ⟨610,145,50,0⟩
def gy : Grid := ⟨0,145,0,0⟩

lemma gx_ok (h : row ∈ solo) : gx.Matches (soloForm row h) 145 false := by
  norm_num [Grid.Matches,Grid.param,Grid.offset,gx,soloForm,row,SoloRow.s,SoloRow.z]

def x0 : Box := ⟨0,0,0,1000000000000000000000000000,0,1000000000000000000000000000,false⟩
lemma x0_ok : x0.Matches (valid_unit.initial false) := by
  constructor <;> norm_num [x0,Cells.Valid.initial,unitRange,val,D]

lemma gy_ok (h : row ∈ solo) : gy.Matches (soloForm row h) 145 true := by
  norm_num [Grid.Matches,Grid.param,Grid.offset,gy,soloForm,row,SoloRow.s,SoloRow.z]

def y0 : Box := ⟨0,0,0,0,0,0,false⟩
lemma y0_ok : y0.Matches (valid_null.initial false) := by
  constructor <;> norm_num [y0,Cells.Valid.initial,nullRange,val,D]

def t00514 : Card gx false := ⟨Group014.side00514,Group014.side00514_sound⟩
def t00197 : Card gy true := ⟨Group002.side00197,Group002.side00197_sound⟩
def t00515 : Card gx false := ⟨Group014.side00515,Group014.side00515_sound⟩
def t00516 : Card gx false := ⟨Group014.side00516,Group014.side00516_sound⟩
def t00517 : Card gx false := ⟨Group014.side00517,Group014.side00517_sound⟩
def t00518 : Card gx false := ⟨Group015.side00518,Group015.side00518_sound⟩
def t00519 : Card gx false := ⟨Group015.side00519,Group015.side00519_sound⟩
def t00520 : Card gx false := ⟨Group015.side00520,Group015.side00520_sound⟩
def t00521 : Card gx false := ⟨Group015.side00521,Group015.side00521_sound⟩
def t00522 : Card gx false := ⟨Group015.side00522,Group015.side00522_sound⟩
def t00523 : Card gx false := ⟨Group015.side00523,Group015.side00523_sound⟩
def t00524 : Card gx false := ⟨Group015.side00524,Group015.side00524_sound⟩
def t00525 : Card gx false := ⟨Group015.side00525,Group015.side00525_sound⟩
def t00526 : Card gx false := ⟨Group015.side00526,Group015.side00526_sound⟩
def t00527 : Card gx false := ⟨Group015.side00527,Group015.side00527_sound⟩
def t00528 : Card gx false := ⟨Group015.side00528,Group015.side00528_sound⟩
def t00529 : Card gx false := ⟨Group015.side00529,Group015.side00529_sound⟩
def t00530 : Card gx false := ⟨Group015.side00530,Group015.side00530_sound⟩
def t00531 : Card gx false := ⟨Group015.side00531,Group015.side00531_sound⟩
def t00532 : Card gx false := ⟨Group015.side00532,Group015.side00532_sound⟩
def t00533 : Card gx false := ⟨Group015.side00533,Group015.side00533_sound⟩
def t00534 : Card gx false := ⟨Group015.side00534,Group015.side00534_sound⟩
def t00535 : Card gx false := ⟨Group015.side00535,Group015.side00535_sound⟩
def t00536 : Card gx false := ⟨Group015.side00536,Group015.side00536_sound⟩
def t00537 : Card gx false := ⟨Group015.side00537,Group015.side00537_sound⟩
def t00538 : Card gx false := ⟨Group015.side00538,Group015.side00538_sound⟩
def t00539 : Card gx false := ⟨Group015.side00539,Group015.side00539_sound⟩
def t00540 : Card gx false := ⟨Group016.side00540,Group016.side00540_sound⟩
def t00541 : Card gx false := ⟨Group016.side00541,Group016.side00541_sound⟩
def t00542 : Card gx false := ⟨Group016.side00542,Group016.side00542_sound⟩
def t00543 : Card gx false := ⟨Group016.side00543,Group016.side00543_sound⟩
def t00544 : Card gx false := ⟨Group016.side00544,Group016.side00544_sound⟩
def t00545 : Card gx false := ⟨Group016.side00545,Group016.side00545_sound⟩
def t00546 : Card gx false := ⟨Group016.side00546,Group016.side00546_sound⟩
def t00547 : Card gx false := ⟨Group016.side00547,Group016.side00547_sound⟩
def t00548 : Card gx false := ⟨Group016.side00548,Group016.side00548_sound⟩
def t00549 : Card gx false := ⟨Group016.side00549,Group016.side00549_sound⟩
def t00550 : Card gx false := ⟨Group016.side00550,Group016.side00550_sound⟩
def t00551 : Card gx false := ⟨Group016.side00551,Group016.side00551_sound⟩
def t00552 : Card gx false := ⟨Group016.side00552,Group016.side00552_sound⟩
def t00553 : Card gx false := ⟨Group016.side00553,Group016.side00553_sound⟩
def t00554 : Card gx false := ⟨Group016.side00554,Group016.side00554_sound⟩
def t00555 : Card gx false := ⟨Group016.side00555,Group016.side00555_sound⟩
def t00556 : Card gx false := ⟨Group016.side00556,Group016.side00556_sound⟩
def t00557 : Card gx false := ⟨Group017.side00557,Group017.side00557_sound⟩
def t00558 : Card gx false := ⟨Group017.side00558,Group017.side00558_sound⟩
def t00559 : Card gx false := ⟨Group017.side00559,Group017.side00559_sound⟩
def t00560 : Card gx false := ⟨Group017.side00560,Group017.side00560_sound⟩
def t00561 : Card gx false := ⟨Group017.side00561,Group017.side00561_sound⟩
def t00562 : Card gx false := ⟨Group017.side00562,Group017.side00562_sound⟩
def t00563 : Card gx false := ⟨Group017.side00563,Group017.side00563_sound⟩
def t00564 : Card gx false := ⟨Group017.side00564,Group017.side00564_sound⟩
def t00565 : Card gx false := ⟨Group017.side00565,Group017.side00565_sound⟩
def t00566 : Card gx false := ⟨Group017.side00566,Group017.side00566_sound⟩
def t00567 : Card gx false := ⟨Group017.side00567,Group017.side00567_sound⟩
def t00568 : Card gx false := ⟨Group017.side00568,Group017.side00568_sound⟩
def t00569 : Card gx false := ⟨Group017.side00569,Group017.side00569_sound⟩
def t00570 : Card gx false := ⟨Group017.side00570,Group017.side00570_sound⟩
def t00571 : Card gx false := ⟨Group017.side00571,Group017.side00571_sound⟩
def t00572 : Card gx false := ⟨Group017.side00572,Group017.side00572_sound⟩
def t00573 : Card gx false := ⟨Group017.side00573,Group017.side00573_sound⟩
def t00574 : Card gx false := ⟨Group017.side00574,Group017.side00574_sound⟩
def t00575 : Card gx false := ⟨Group017.side00575,Group017.side00575_sound⟩
def t00576 : Card gx false := ⟨Group017.side00576,Group017.side00576_sound⟩
def t00577 : Card gx false := ⟨Group017.side00577,Group017.side00577_sound⟩
def t00578 : Card gx false := ⟨Group017.side00578,Group017.side00578_sound⟩
def t00579 : Card gx false := ⟨Group017.side00579,Group017.side00579_sound⟩
def t00580 : Card gx false := ⟨Group017.side00580,Group017.side00580_sound⟩
def t00581 : Card gx false := ⟨Group017.side00581,Group017.side00581_sound⟩
def t00582 : Card gx false := ⟨Group017.side00582,Group017.side00582_sound⟩
def t00583 : Card gx false := ⟨Group017.side00583,Group017.side00583_sound⟩
def t00584 : Card gx false := ⟨Group017.side00584,Group017.side00584_sound⟩
def t00585 : Card gx false := ⟨Group018.side00585,Group018.side00585_sound⟩
def t00586 : Card gx false := ⟨Group018.side00586,Group018.side00586_sound⟩
def t00587 : Card gx false := ⟨Group018.side00587,Group018.side00587_sound⟩
def t00588 : Card gx false := ⟨Group018.side00588,Group018.side00588_sound⟩
def t00589 : Card gx false := ⟨Group018.side00589,Group018.side00589_sound⟩
def t00590 : Card gx false := ⟨Group018.side00590,Group018.side00590_sound⟩
def t00591 : Card gx false := ⟨Group018.side00591,Group018.side00591_sound⟩
def t00592 : Card gx false := ⟨Group018.side00592,Group018.side00592_sound⟩
def t00593 : Card gx false := ⟨Group018.side00593,Group018.side00593_sound⟩
def t00594 : Card gx false := ⟨Group018.side00594,Group018.side00594_sound⟩
def t00595 : Card gx false := ⟨Group018.side00595,Group018.side00595_sound⟩
def t00596 : Card gx false := ⟨Group019.side00596,Group019.side00596_sound⟩
def t00597 : Card gx false := ⟨Group019.side00597,Group019.side00597_sound⟩
def t00598 : Card gx false := ⟨Group019.side00598,Group019.side00598_sound⟩
def t00599 : Card gx false := ⟨Group019.side00599,Group019.side00599_sound⟩
def t00600 : Card gx false := ⟨Group019.side00600,Group019.side00600_sound⟩
def t00601 : Card gx false := ⟨Group019.side00601,Group019.side00601_sound⟩
def t00602 : Card gx false := ⟨Group019.side00602,Group019.side00602_sound⟩
def t00603 : Card gx false := ⟨Group019.side00603,Group019.side00603_sound⟩
def t00604 : Card gx false := ⟨Group019.side00604,Group019.side00604_sound⟩
def t00605 : Card gx false := ⟨Group019.side00605,Group019.side00605_sound⟩
def t00606 : Card gx false := ⟨Group019.side00606,Group019.side00606_sound⟩
def t00607 : Card gx false := ⟨Group019.side00607,Group019.side00607_sound⟩
def t00608 : Card gx false := ⟨Group019.side00608,Group019.side00608_sound⟩
def t00609 : Card gx false := ⟨Group019.side00609,Group019.side00609_sound⟩
def t00610 : Card gx false := ⟨Group019.side00610,Group019.side00610_sound⟩
def t00611 : Card gx false := ⟨Group019.side00611,Group019.side00611_sound⟩
def t00612 : Card gx false := ⟨Group019.side00612,Group019.side00612_sound⟩
def t00613 : Card gx false := ⟨Group020.side00613,Group020.side00613_sound⟩
def t00614 : Card gx false := ⟨Group020.side00614,Group020.side00614_sound⟩
def t00615 : Card gx false := ⟨Group020.side00615,Group020.side00615_sound⟩
def t00616 : Card gx false := ⟨Group020.side00616,Group020.side00616_sound⟩
def t00617 : Card gx false := ⟨Group020.side00617,Group020.side00617_sound⟩
def t00618 : Card gx false := ⟨Group020.side00618,Group020.side00618_sound⟩
def t00619 : Card gx false := ⟨Group020.side00619,Group020.side00619_sound⟩
def t00620 : Card gx false := ⟨Group020.side00620,Group020.side00620_sound⟩
def t00621 : Card gx false := ⟨Group020.side00621,Group020.side00621_sound⟩
def t00622 : Card gx false := ⟨Group020.side00622,Group020.side00622_sound⟩
def t00623 : Card gx false := ⟨Group021.side00623,Group021.side00623_sound⟩
def t00624 : Card gx false := ⟨Group021.side00624,Group021.side00624_sound⟩
def t00625 : Card gx false := ⟨Group021.side00625,Group021.side00625_sound⟩
def t00626 : Card gx false := ⟨Group021.side00626,Group021.side00626_sound⟩
def t00627 : Card gx false := ⟨Group021.side00627,Group021.side00627_sound⟩
def t00628 : Card gx false := ⟨Group021.side00628,Group021.side00628_sound⟩
def t00629 : Card gx false := ⟨Group021.side00629,Group021.side00629_sound⟩
def t00630 : Card gx false := ⟨Group021.side00630,Group021.side00630_sound⟩
def t00631 : Card gx false := ⟨Group021.side00631,Group021.side00631_sound⟩
def t00632 : Card gx false := ⟨Group021.side00632,Group021.side00632_sound⟩
def t00633 : Card gx false := ⟨Group021.side00633,Group021.side00633_sound⟩
def t00634 : Card gx false := ⟨Group021.side00634,Group021.side00634_sound⟩
def t00635 : Card gx false := ⟨Group021.side00635,Group021.side00635_sound⟩
def t00636 : Card gx false := ⟨Group021.side00636,Group021.side00636_sound⟩
def t00637 : Card gx false := ⟨Group021.side00637,Group021.side00637_sound⟩
def t00638 : Card gx false := ⟨Group021.side00638,Group021.side00638_sound⟩
def t00639 : Card gx false := ⟨Group021.side00639,Group021.side00639_sound⟩
def t00640 : Card gx false := ⟨Group021.side00640,Group021.side00640_sound⟩
def t00641 : Card gx false := ⟨Group021.side00641,Group021.side00641_sound⟩
def t00642 : Card gx false := ⟨Group021.side00642,Group021.side00642_sound⟩
def t00643 : Card gx false := ⟨Group021.side00643,Group021.side00643_sound⟩
def t00644 : Card gx false := ⟨Group021.side00644,Group021.side00644_sound⟩
def t00645 : Card gx false := ⟨Group021.side00645,Group021.side00645_sound⟩
def t00646 : Card gx false := ⟨Group022.side00646,Group022.side00646_sound⟩
def t00647 : Card gx false := ⟨Group022.side00647,Group022.side00647_sound⟩
def t00648 : Card gx false := ⟨Group022.side00648,Group022.side00648_sound⟩
def t00649 : Card gx false := ⟨Group022.side00649,Group022.side00649_sound⟩
def t00650 : Card gx false := ⟨Group022.side00650,Group022.side00650_sound⟩
def t00651 : Card gx false := ⟨Group022.side00651,Group022.side00651_sound⟩
def t00652 : Card gx false := ⟨Group022.side00652,Group022.side00652_sound⟩
def t00653 : Card gx false := ⟨Group022.side00653,Group022.side00653_sound⟩
def t00654 : Card gx false := ⟨Group022.side00654,Group022.side00654_sound⟩
def t00655 : Card gx false := ⟨Group022.side00655,Group022.side00655_sound⟩
def t00656 : Card gx false := ⟨Group022.side00656,Group022.side00656_sound⟩
def t00657 : Card gx false := ⟨Group022.side00657,Group022.side00657_sound⟩
def t00658 : Card gx false := ⟨Group022.side00658,Group022.side00658_sound⟩
def t00659 : Card gx false := ⟨Group022.side00659,Group022.side00659_sound⟩
def t00660 : Card gx false := ⟨Group022.side00660,Group022.side00660_sound⟩
def t00661 : Card gx false := ⟨Group022.side00661,Group022.side00661_sound⟩
def t00662 : Card gx false := ⟨Group022.side00662,Group022.side00662_sound⟩
def t00663 : Card gx false := ⟨Group022.side00663,Group022.side00663_sound⟩
def t00664 : Card gx false := ⟨Group022.side00664,Group022.side00664_sound⟩
def t00665 : Card gx false := ⟨Group022.side00665,Group022.side00665_sound⟩
def t00666 : Card gx false := ⟨Group022.side00666,Group022.side00666_sound⟩
def t00667 : Card gx false := ⟨Group022.side00667,Group022.side00667_sound⟩
def t00668 : Card gx false := ⟨Group022.side00668,Group022.side00668_sound⟩
def t00669 : Card gx false := ⟨Group022.side00669,Group022.side00669_sound⟩
def t00670 : Card gx false := ⟨Group022.side00670,Group022.side00670_sound⟩
def t00671 : Card gx false := ⟨Group022.side00671,Group022.side00671_sound⟩
def t00672 : Card gx false := ⟨Group022.side00672,Group022.side00672_sound⟩
def t00673 : Card gx false := ⟨Group022.side00673,Group022.side00673_sound⟩
def t00674 : Card gx false := ⟨Group022.side00674,Group022.side00674_sound⟩
def t00675 : Card gx false := ⟨Group022.side00675,Group022.side00675_sound⟩
def t00676 : Card gx false := ⟨Group022.side00676,Group022.side00676_sound⟩
def t00677 : Card gx false := ⟨Group022.side00677,Group022.side00677_sound⟩

def tree00 : Route gx gy :=
(.left false 500000000000000000000000000
(.left false 250000000000000000000000000
(.left true 125000000000000000000000000
(.left false 125000000000000000000000000
(.left true 15625000000000000000000000
(.left false 62500000000000000000000000
(.left false 31250000000000000000000000
(.left true 1953125000000000000000000
(.left false 15625000000000000000000000
(.left true 244140625000000000000000
(.stop 799 t00514 t00197)
(.stop 799 t00515 t00197))
(.left true 244140625000000000000000
(.stop 799 t00516 t00197)
(.left true 823974609375000000000000
(.stop 799 t00517 t00197)
(.stop 639 t00518 t00197))))
(.left true 6591796875000000000000000
(.stop 359 t00519 t00197)
(.stop 255 t00520 t00197)))
(.left true 1953125000000000000000000
(.left false 46875000000000000000000000
(.left true 244140625000000000000000
(.stop 799 t00521 t00197)
(.stop 799 t00522 t00197))
(.stop 999 t00523 t00197))
(.left true 6591796875000000000000000
(.left false 46875000000000000000000000
(.stop 479 t00524 t00197)
(.stop 639 t00525 t00197))
(.stop 319 t00526 t00197))))
(.left false 93750000000000000000000000
(.left true 1953125000000000000000000
(.stop 999 t00527 t00197)
(.left true 6591796875000000000000000
(.left true 3814697265625000000000000
(.stop 799 t00528 t00197)
(.stop 639 t00529 t00197))
(.left true 10467529296875000000000000
(.stop 479 t00530 t00197)
(.stop 319 t00531 t00197))))
(.left true 1953125000000000000000000
(.stop 799 t00532 t00197)
(.left true 6591796875000000000000000
(.left true 3814697265625000000000000
(.stop 799 t00533 t00197)
(.stop 639 t00534 t00197))
(.left true 10467529296875000000000000
(.stop 639 t00535 t00197)
(.stop 479 t00536 t00197))))))
(.left true 52734375000000000000000000
(.left false 62500000000000000000000000
(.left true 30517578125000000000000000
(.stop 255 t00537 t00197)
(.stop 191 t00538 t00197))
(.left true 30517578125000000000000000
(.left false 93750000000000000000000000
(.stop 319 t00539 t00197)
(.stop 1599 t00540 t00197))
(.left false 93750000000000000000000000
(.stop 191 t00541 t00197)
(.stop 255 t00542 t00197))))
(.left false 62500000000000000000000000
(.stop 159 t00543 t00197)
(.left true 83740234375000000000000000
(.stop 159 t00544 t00197)
(.stop 127 t00545 t00197)))))
(.left true 15625000000000000000000000
(.left false 187500000000000000000000000
(.left true 1953125000000000000000000
(.stop 999 t00546 t00197)
(.left true 6591796875000000000000000
(.left false 156250000000000000000000000
(.stop 799 t00547 t00197)
(.stop 999 t00548 t00197))
(.left false 156250000000000000000000000
(.left true 10467529296875000000000000
(.stop 639 t00549 t00197)
(.stop 639 t00550 t00197))
(.left true 10467529296875000000000000
(.stop 799 t00551 t00197)
(.stop 799 t00552 t00197)))))
(.left true 1953125000000000000000000
(.stop 999 t00553 t00197)
(.left true 6591796875000000000000000
(.stop 1399 t00554 t00197)
(.left true 10467529296875000000000000
(.stop 1399 t00555 t00197)
(.left false 218750000000000000000000000
(.stop 799 t00556 t00197)
(.stop 999 t00557 t00197))))))
(.left true 52734375000000000000000000
(.left false 187500000000000000000000000
(.left true 30517578125000000000000000
(.left false 156250000000000000000000000
(.left true 22247314453125000000000000
(.stop 479 t00558 t00197)
(.stop 479 t00559 t00197))
(.left true 22247314453125000000000000
(.stop 639 t00560 t00197)
(.stop 639 t00561 t00197)))
(.left false 156250000000000000000000000
(.stop 479 t00562 t00197)
(.left true 40618896484375000000000000
(.stop 479 t00563 t00197)
(.stop 255 t00564 t00197))))
(.left true 30517578125000000000000000
(.left true 22247314453125000000000000
(.left false 218750000000000000000000000
(.stop 799 t00565 t00197)
(.stop 999 t00566 t00197))
(.left false 218750000000000000000000000
(.stop 639 t00567 t00197)
(.stop 799 t00568 t00197)))
(.left true 40618896484375000000000000
(.left false 218750000000000000000000000
(.stop 479 t00569 t00197)
(.stop 639 t00570 t00197))
(.left false 218750000000000000000000000
(.stop 359 t00571 t00197)
(.stop 479 t00572 t00197)))))
(.left false 187500000000000000000000000
(.left true 83740234375000000000000000
(.left false 156250000000000000000000000
(.stop 159 t00573 t00197)
(.stop 191 t00574 t00197))
(.stop 127 t00575 t00197))
(.left true 83740234375000000000000000
(.left false 218750000000000000000000000
(.stop 319 t00576 t00197)
(.stop 359 t00577 t00197))
(.stop 127 t00578 t00197))))))
(.left true 421875000000000000000000000
(.left false 125000000000000000000000000
(.left true 244140625000000000000000000
(.stop 95 t00579 t00197)
(.stop 47 t00580 t00197))
(.left true 244140625000000000000000000
(.stop 319 t00581 t00197)
(.stop 47 t00582 t00197)))
(.stop 47 t00583 t00197)))
(.left true 125000000000000000000000000
(.left false 375000000000000000000000000
(.left true 15625000000000000000000000
(.left true 1953125000000000000000000
(.stop 999 t00584 t00197)
(.left true 6591796875000000000000000
(.left false 312500000000000000000000000
(.stop 999 t00585 t00197)
(.stop 999 t00586 t00197))
(.left false 312500000000000000000000000
(.left true 10467529296875000000000000
(.stop 999 t00587 t00197)
(.stop 1399 t00588 t00197))
(.left true 10467529296875000000000000
(.stop 999 t00589 t00197)
(.stop 1399 t00590 t00197)))))
(.left true 52734375000000000000000000
(.left false 312500000000000000000000000
(.left true 30517578125000000000000000
(.left true 22247314453125000000000000
(.left false 281250000000000000000000000
(.stop 1199 t00591 t00197)
(.stop 1199 t00592 t00197))
(.left false 281250000000000000000000000
(.stop 999 t00593 t00197)
(.stop 1199 t00594 t00197)))
(.left true 40618896484375000000000000
(.left false 281250000000000000000000000
(.stop 639 t00595 t00197)
(.stop 999 t00596 t00197))
(.left false 281250000000000000000000000
(.stop 479 t00597 t00197)
(.stop 639 t00598 t00197))))
(.left true 30517578125000000000000000
(.left true 22247314453125000000000000
(.left true 18741607666015625000000000
(.stop 1199 t00599 t00197)
(.stop 1199 t00600 t00197))
(.left true 26165008544921875000000000
(.stop 1199 t00601 t00197)
(.stop 1199 t00602 t00197)))
(.left true 40618896484375000000000000
(.left false 343750000000000000000000000
(.stop 999 t00603 t00197)
(.stop 999 t00604 t00197))
(.left false 343750000000000000000000000
(.stop 639 t00605 t00197)
(.stop 639 t00606 t00197)))))
(.left false 312500000000000000000000000
(.left true 83740234375000000000000000
(.left true 67047119140625000000000000
(.stop 479 t00607 t00197)
(.stop 255 t00608 t00197))
(.stop 159 t00609 t00197))
(.left true 83740234375000000000000000
(.left true 67047119140625000000000000
(.stop 479 t00610 t00197)
(.stop 319 t00611 t00197))
(.stop 191 t00612 t00197)))))
(.left true 15625000000000000000000000
(.left true 1953125000000000000000000
(.stop 999 t00613 t00197)
(.left true 6591796875000000000000000
(.stop 999 t00614 t00197)
(.left false 437500000000000000000000000
(.stop 1599 t00615 t00197)
(.stop 1399 t00616 t00197))))
(.left true 52734375000000000000000000
(.left true 30517578125000000000000000
(.left false 437500000000000000000000000
(.left true 22247314453125000000000000
(.stop 1399 t00617 t00197)
(.stop 1399 t00618 t00197))
(.left true 22247314453125000000000000
(.stop 1199 t00619 t00197)
(.stop 1199 t00620 t00197)))
(.left false 437500000000000000000000000
(.left true 40618896484375000000000000
(.stop 1199 t00621 t00197)
(.stop 999 t00622 t00197))
(.left true 40618896484375000000000000
(.stop 999 t00623 t00197)
(.stop 639 t00624 t00197))))
(.left true 83740234375000000000000000
(.left false 437500000000000000000000000
(.left true 67047119140625000000000000
(.stop 639 t00625 t00197)
(.stop 359 t00626 t00197))
(.left true 67047119140625000000000000
(.stop 639 t00627 t00197)
(.stop 359 t00628 t00197)))
(.left false 437500000000000000000000000
(.stop 255 t00629 t00197)
(.stop 255 t00630 t00197))))))
(.left true 421875000000000000000000000
(.left false 375000000000000000000000000
(.left true 244140625000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t00631 t00197)
(.stop 95 t00632 t00197))
(.stop 47 t00633 t00197))
(.left true 244140625000000000000000000
(.left true 177978515625000000000000000
(.stop 127 t00634 t00197)
(.stop 95 t00635 t00197))
(.stop 47 t00636 t00197)))
(.left false 375000000000000000000000000
(.stop 31 t00637 t00197)
(.stop 31 t00638 t00197)))))
(.left false 750000000000000000000000000
(.left true 125000000000000000000000000
(.left true 15625000000000000000000000
(.left false 625000000000000000000000000
(.left true 1953125000000000000000000
(.stop 799 t00639 t00197)
(.left true 6591796875000000000000000
(.stop 999 t00640 t00197)
(.stop 999 t00641 t00197)))
(.stop 999 t00642 t00197))
(.left false 625000000000000000000000000
(.left true 52734375000000000000000000
(.left true 30517578125000000000000000
(.left true 22247314453125000000000000
(.stop 1199 t00643 t00197)
(.stop 1199 t00644 t00197))
(.left true 40618896484375000000000000
(.stop 1399 t00645 t00197)
(.stop 1199 t00646 t00197)))
(.left true 83740234375000000000000000
(.left true 67047119140625000000000000
(.stop 639 t00647 t00197)
(.stop 479 t00648 t00197))
(.stop 359 t00649 t00197)))
(.left true 52734375000000000000000000
(.left true 30517578125000000000000000
(.stop 799 t00650 t00197)
(.stop 799 t00651 t00197))
(.left true 83740234375000000000000000
(.stop 639 t00652 t00197)
(.stop 191 t00653 t00197)))))
(.left true 421875000000000000000000000
(.left false 625000000000000000000000000
(.left true 244140625000000000000000000
(.left true 177978515625000000000000000
(.stop 127 t00654 t00197)
(.stop 95 t00655 t00197))
(.stop 47 t00656 t00197))
(.left true 244140625000000000000000000
(.stop 127 t00657 t00197)
(.stop 47 t00658 t00197)))
(.left false 625000000000000000000000000
(.stop 31 t00659 t00197)
(.stop 47 t00660 t00197))))
(.left false 875000000000000000000000000
(.left true 125000000000000000000000000
(.left true 15625000000000000000000000
(.stop 999 t00661 t00197)
(.left true 52734375000000000000000000
(.left true 30517578125000000000000000
(.stop 799 t00662 t00197)
(.stop 639 t00663 t00197))
(.left true 83740234375000000000000000
(.stop 479 t00664 t00197)
(.stop 159 t00665 t00197))))
(.left true 421875000000000000000000000
(.left true 244140625000000000000000000
(.stop 127 t00666 t00197)
(.stop 47 t00667 t00197))
(.stop 47 t00668 t00197)))
(.left true 125000000000000000000000000
(.left true 15625000000000000000000000
(.stop 999 t00669 t00197)
(.left true 52734375000000000000000000
(.left true 30517578125000000000000000
(.stop 799 t00670 t00197)
(.stop 639 t00671 t00197))
(.left true 83740234375000000000000000
(.stop 479 t00672 t00197)
(.stop 159 t00673 t00197))))
(.left true 421875000000000000000000000
(.left true 244140625000000000000000000
(.stop 159 t00674 t00197)
(.stop 63 t00675 t00197))
(.left false 937500000000000000000000000
(.stop 31 t00676 t00197)
(.stop 47 t00677 t00197)))))))

theorem tree00_ok : Route.test 145 1599 68401525308767 tree00 x0 y0 = true := by
  decide +kernel

theorem proved (h : row ∈ solo) : Packed.Proved valid_unit valid_null
    (soloForm row h) 145 1599 row.intermediate := by
  intro i j hi hj
  have ha : i = false := hi.resolve_right (by norm_num [unitRange])
  have hb : j = false := hj.resolve_right (by norm_num [nullRange])
  subst i j
  exact Route.sound (gx_ok h) (gy_ok h) x0_ok y0_ok tree00_ok

end Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R001
