import Subthree.CheckedTree
import Subthree.Sides.Part308
import Subthree.Sides.Part309
import Subthree.Sides.Part310
import Subthree.Sides.Part311
import Subthree.Sides.Part312
import Subthree.Sides.Part313
import Subthree.Sides.Part314

/-! All 3808 leaves for one intermediate bound. -/
noncomputable section
namespace Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R048
open Curve Tables Kernel

set_option maxHeartbeats 1500000000
set_option maxRecDepth 100000

def row : PairRow := ⟨.b3,13,12,0,88590372,62339938942785⟩
theorem member : row ∈ pairs := by decide +kernel
def gx : Grid := ⟨260,92,0,0⟩
def gy : Grid := ⟨240,92,0,0⟩

lemma gx_ok (h : row ∈ pairs) : gx.Matches (pairForm row h) 92 false := by
  norm_num [Grid.Matches,Grid.param,Grid.offset,gx,pairForm,row,PairRow.s,PairRow.t,PairRow.z]

def x0 : Box := ⟨0,235000000000000000000000000,0,5000000000000000000000000000,0,1000000000000000000000000000,false⟩
lemma x0_ok : x0.Matches ((valid_wide row.band).initial false) := by
  constructor <;> norm_num [x0,Cells.Valid.initial,wide,row,Band.L,val,D]

def x1 : Box := ⟨235000000000000000000000000,0,0,235000000000000000000000000,0,1000000000000000000000000000,true⟩
lemma x1_ok : x1.Matches ((valid_wide row.band).initial true) := by
  constructor <;> norm_num [x1,Cells.Valid.initial,wide,row,Band.L,val,D]

lemma gy_ok (h : row ∈ pairs) : gy.Matches (pairForm row h) 92 true := by
  norm_num [Grid.Matches,Grid.param,Grid.offset,gy,pairForm,row,PairRow.s,PairRow.t,PairRow.z]

def y0 : Box := ⟨0,235000000000000000000000000,0,285000000000000000000000000,0,755000000000000000000000000,false⟩
lemma y0_ok : y0.Matches ((valid_narrow row.band).initial false) := by
  constructor <;> norm_num [y0,Cells.Valid.initial,narrow,row,Band.L,Band.U,Band.cap,val,D]

def y1 : Box := ⟨235000000000000000000000000,0,0,235000000000000000000000000,0,755000000000000000000000000,true⟩
lemma y1_ok : y1.Matches ((valid_narrow row.band).initial true) := by
  constructor <;> norm_num [y1,Cells.Valid.initial,narrow,row,Band.L,Band.U,Band.cap,val,D]

def t24550 : Card gx false := ⟨Group308.side24550,Group308.side24550_sound⟩
def t24551 : Card gy true := ⟨Group308.side24551,Group308.side24551_sound⟩
def t24552 : Card gx false := ⟨Group308.side24552,Group308.side24552_sound⟩
def t24553 : Card gy true := ⟨Group308.side24553,Group308.side24553_sound⟩
def t24554 : Card gx false := ⟨Group308.side24554,Group308.side24554_sound⟩
def t24555 : Card gy true := ⟨Group308.side24555,Group308.side24555_sound⟩
def t24556 : Card gy true := ⟨Group308.side24556,Group308.side24556_sound⟩
def t24557 : Card gx false := ⟨Group308.side24557,Group308.side24557_sound⟩
def t24558 : Card gx false := ⟨Group308.side24558,Group308.side24558_sound⟩
def t24559 : Card gy true := ⟨Group308.side24559,Group308.side24559_sound⟩
def t24560 : Card gy true := ⟨Group308.side24560,Group308.side24560_sound⟩
def t24561 : Card gx false := ⟨Group308.side24561,Group308.side24561_sound⟩
def t24562 : Card gx false := ⟨Group308.side24562,Group308.side24562_sound⟩
def t24563 : Card gy true := ⟨Group308.side24563,Group308.side24563_sound⟩
def t24564 : Card gy true := ⟨Group308.side24564,Group308.side24564_sound⟩
def t24565 : Card gx false := ⟨Group308.side24565,Group308.side24565_sound⟩
def t24566 : Card gx false := ⟨Group308.side24566,Group308.side24566_sound⟩
def t24567 : Card gy true := ⟨Group308.side24567,Group308.side24567_sound⟩
def t24568 : Card gy true := ⟨Group308.side24568,Group308.side24568_sound⟩
def t24569 : Card gy true := ⟨Group308.side24569,Group308.side24569_sound⟩
def t24570 : Card gy true := ⟨Group308.side24570,Group308.side24570_sound⟩
def t24571 : Card gy true := ⟨Group308.side24571,Group308.side24571_sound⟩
def t24572 : Card gy true := ⟨Group308.side24572,Group308.side24572_sound⟩
def t24573 : Card gy true := ⟨Group308.side24573,Group308.side24573_sound⟩
def t24574 : Card gx false := ⟨Group308.side24574,Group308.side24574_sound⟩
def t24575 : Card gx false := ⟨Group308.side24575,Group308.side24575_sound⟩
def t24576 : Card gy true := ⟨Group308.side24576,Group308.side24576_sound⟩
def t24577 : Card gy true := ⟨Group308.side24577,Group308.side24577_sound⟩
def t24578 : Card gy true := ⟨Group308.side24578,Group308.side24578_sound⟩
def t24579 : Card gy true := ⟨Group308.side24579,Group308.side24579_sound⟩
def t24580 : Card gx false := ⟨Group308.side24580,Group308.side24580_sound⟩
def t24581 : Card gx false := ⟨Group308.side24581,Group308.side24581_sound⟩
def t24582 : Card gy true := ⟨Group308.side24582,Group308.side24582_sound⟩
def t24583 : Card gy true := ⟨Group308.side24583,Group308.side24583_sound⟩
def t24584 : Card gx false := ⟨Group308.side24584,Group308.side24584_sound⟩
def t24585 : Card gx false := ⟨Group308.side24585,Group308.side24585_sound⟩
def t24586 : Card gy true := ⟨Group308.side24586,Group308.side24586_sound⟩
def t24587 : Card gy true := ⟨Group308.side24587,Group308.side24587_sound⟩
def t24588 : Card gx false := ⟨Group308.side24588,Group308.side24588_sound⟩
def t24589 : Card gx false := ⟨Group308.side24589,Group308.side24589_sound⟩
def t24590 : Card gx false := ⟨Group308.side24590,Group308.side24590_sound⟩
def t24591 : Card gx false := ⟨Group308.side24591,Group308.side24591_sound⟩
def t24592 : Card gx false := ⟨Group308.side24592,Group308.side24592_sound⟩
def t24593 : Card gx false := ⟨Group308.side24593,Group308.side24593_sound⟩
def t24594 : Card gx false := ⟨Group308.side24594,Group308.side24594_sound⟩
def t24595 : Card gx false := ⟨Group308.side24595,Group308.side24595_sound⟩
def t24596 : Card gy true := ⟨Group308.side24596,Group308.side24596_sound⟩
def t24597 : Card gy true := ⟨Group308.side24597,Group308.side24597_sound⟩
def t24598 : Card gx false := ⟨Group308.side24598,Group308.side24598_sound⟩
def t24599 : Card gx false := ⟨Group308.side24599,Group308.side24599_sound⟩
def t24600 : Card gx false := ⟨Group308.side24600,Group308.side24600_sound⟩
def t24601 : Card gx false := ⟨Group308.side24601,Group308.side24601_sound⟩
def t24602 : Card gy true := ⟨Group308.side24602,Group308.side24602_sound⟩
def t24603 : Card gy true := ⟨Group308.side24603,Group308.side24603_sound⟩
def t24604 : Card gx false := ⟨Group308.side24604,Group308.side24604_sound⟩
def t24605 : Card gx false := ⟨Group308.side24605,Group308.side24605_sound⟩
def t24606 : Card gy true := ⟨Group308.side24606,Group308.side24606_sound⟩
def t24607 : Card gy true := ⟨Group308.side24607,Group308.side24607_sound⟩
def t24608 : Card gy true := ⟨Group308.side24608,Group308.side24608_sound⟩
def t24609 : Card gy true := ⟨Group308.side24609,Group308.side24609_sound⟩
def t24610 : Card gy true := ⟨Group308.side24610,Group308.side24610_sound⟩
def t24611 : Card gy true := ⟨Group308.side24611,Group308.side24611_sound⟩
def t24612 : Card gx false := ⟨Group308.side24612,Group308.side24612_sound⟩
def t24613 : Card gx false := ⟨Group308.side24613,Group308.side24613_sound⟩
def t24614 : Card gx false := ⟨Group308.side24614,Group308.side24614_sound⟩
def t24615 : Card gx false := ⟨Group308.side24615,Group308.side24615_sound⟩
def t24616 : Card gx false := ⟨Group308.side24616,Group308.side24616_sound⟩
def t24617 : Card gx false := ⟨Group308.side24617,Group308.side24617_sound⟩
def t24618 : Card gx false := ⟨Group308.side24618,Group308.side24618_sound⟩
def t24619 : Card gx false := ⟨Group308.side24619,Group308.side24619_sound⟩
def t24620 : Card gx false := ⟨Group308.side24620,Group308.side24620_sound⟩
def t24621 : Card gx false := ⟨Group308.side24621,Group308.side24621_sound⟩
def t24622 : Card gx false := ⟨Group308.side24622,Group308.side24622_sound⟩
def t24623 : Card gx false := ⟨Group309.side24623,Group309.side24623_sound⟩
def t24624 : Card gy true := ⟨Group309.side24624,Group309.side24624_sound⟩
def t24625 : Card gy true := ⟨Group309.side24625,Group309.side24625_sound⟩
def t24626 : Card gy true := ⟨Group309.side24626,Group309.side24626_sound⟩
def t24627 : Card gy true := ⟨Group309.side24627,Group309.side24627_sound⟩
def t24628 : Card gy true := ⟨Group309.side24628,Group309.side24628_sound⟩
def t24629 : Card gy true := ⟨Group309.side24629,Group309.side24629_sound⟩
def t24630 : Card gy true := ⟨Group309.side24630,Group309.side24630_sound⟩
def t24631 : Card gy true := ⟨Group309.side24631,Group309.side24631_sound⟩
def t24632 : Card gy true := ⟨Group309.side24632,Group309.side24632_sound⟩
def t24633 : Card gx false := ⟨Group309.side24633,Group309.side24633_sound⟩
def t24634 : Card gx false := ⟨Group309.side24634,Group309.side24634_sound⟩
def t24635 : Card gx false := ⟨Group309.side24635,Group309.side24635_sound⟩
def t24636 : Card gx false := ⟨Group309.side24636,Group309.side24636_sound⟩
def t24637 : Card gy true := ⟨Group309.side24637,Group309.side24637_sound⟩
def t24638 : Card gy true := ⟨Group309.side24638,Group309.side24638_sound⟩
def t24639 : Card gx false := ⟨Group309.side24639,Group309.side24639_sound⟩
def t24640 : Card gx false := ⟨Group309.side24640,Group309.side24640_sound⟩
def t24641 : Card gy true := ⟨Group309.side24641,Group309.side24641_sound⟩
def t24642 : Card gx false := ⟨Group309.side24642,Group309.side24642_sound⟩
def t24643 : Card gy true := ⟨Group309.side24643,Group309.side24643_sound⟩
def t24644 : Card gx false := ⟨Group309.side24644,Group309.side24644_sound⟩
def t24645 : Card gx false := ⟨Group309.side24645,Group309.side24645_sound⟩
def t24646 : Card gx false := ⟨Group309.side24646,Group309.side24646_sound⟩
def t24647 : Card gy true := ⟨Group309.side24647,Group309.side24647_sound⟩
def t24648 : Card gy true := ⟨Group309.side24648,Group309.side24648_sound⟩
def t24649 : Card gy true := ⟨Group309.side24649,Group309.side24649_sound⟩
def t24650 : Card gx false := ⟨Group309.side24650,Group309.side24650_sound⟩
def t24651 : Card gy true := ⟨Group309.side24651,Group309.side24651_sound⟩
def t24652 : Card gx false := ⟨Group309.side24652,Group309.side24652_sound⟩
def t24653 : Card gx false := ⟨Group309.side24653,Group309.side24653_sound⟩
def t24654 : Card gx false := ⟨Group309.side24654,Group309.side24654_sound⟩
def t24655 : Card gx false := ⟨Group309.side24655,Group309.side24655_sound⟩
def t24656 : Card gx false := ⟨Group309.side24656,Group309.side24656_sound⟩
def t24657 : Card gx false := ⟨Group309.side24657,Group309.side24657_sound⟩
def t24658 : Card gx false := ⟨Group309.side24658,Group309.side24658_sound⟩
def t24659 : Card gy true := ⟨Group309.side24659,Group309.side24659_sound⟩
def t24660 : Card gy true := ⟨Group309.side24660,Group309.side24660_sound⟩
def t24661 : Card gx false := ⟨Group309.side24661,Group309.side24661_sound⟩
def t24662 : Card gx false := ⟨Group309.side24662,Group309.side24662_sound⟩
def t24663 : Card gx false := ⟨Group309.side24663,Group309.side24663_sound⟩
def t24664 : Card gx false := ⟨Group309.side24664,Group309.side24664_sound⟩
def t24665 : Card gx false := ⟨Group309.side24665,Group309.side24665_sound⟩
def t24666 : Card gx false := ⟨Group309.side24666,Group309.side24666_sound⟩
def t24667 : Card gx false := ⟨Group309.side24667,Group309.side24667_sound⟩
def t24668 : Card gx false := ⟨Group309.side24668,Group309.side24668_sound⟩
def t24669 : Card gx false := ⟨Group309.side24669,Group309.side24669_sound⟩
def t24670 : Card gx false := ⟨Group309.side24670,Group309.side24670_sound⟩
def t24671 : Card gx false := ⟨Group309.side24671,Group309.side24671_sound⟩
def t24672 : Card gx false := ⟨Group309.side24672,Group309.side24672_sound⟩
def t24673 : Card gx false := ⟨Group309.side24673,Group309.side24673_sound⟩
def t24674 : Card gx false := ⟨Group309.side24674,Group309.side24674_sound⟩
def t24675 : Card gx false := ⟨Group309.side24675,Group309.side24675_sound⟩
def t24676 : Card gy true := ⟨Group309.side24676,Group309.side24676_sound⟩
def t24677 : Card gx false := ⟨Group309.side24677,Group309.side24677_sound⟩
def t24678 : Card gx false := ⟨Group309.side24678,Group309.side24678_sound⟩
def t24679 : Card gx false := ⟨Group309.side24679,Group309.side24679_sound⟩
def t24680 : Card gx false := ⟨Group309.side24680,Group309.side24680_sound⟩
def t24681 : Card gx false := ⟨Group309.side24681,Group309.side24681_sound⟩
def t24682 : Card gy true := ⟨Group309.side24682,Group309.side24682_sound⟩
def t24683 : Card gy true := ⟨Group309.side24683,Group309.side24683_sound⟩
def t24684 : Card gx false := ⟨Group309.side24684,Group309.side24684_sound⟩
def t24685 : Card gy true := ⟨Group309.side24685,Group309.side24685_sound⟩
def t24686 : Card gx false := ⟨Group309.side24686,Group309.side24686_sound⟩
def t24687 : Card gx false := ⟨Group309.side24687,Group309.side24687_sound⟩
def t24688 : Card gx false := ⟨Group309.side24688,Group309.side24688_sound⟩
def t24689 : Card gy true := ⟨Group309.side24689,Group309.side24689_sound⟩
def t24690 : Card gy true := ⟨Group309.side24690,Group309.side24690_sound⟩
def t24691 : Card gx false := ⟨Group309.side24691,Group309.side24691_sound⟩
def t24692 : Card gx false := ⟨Group309.side24692,Group309.side24692_sound⟩
def t24693 : Card gx false := ⟨Group309.side24693,Group309.side24693_sound⟩
def t24694 : Card gx false := ⟨Group309.side24694,Group309.side24694_sound⟩
def t24695 : Card gx false := ⟨Group309.side24695,Group309.side24695_sound⟩
def t24696 : Card gx false := ⟨Group309.side24696,Group309.side24696_sound⟩
def t24697 : Card gx false := ⟨Group309.side24697,Group309.side24697_sound⟩
def t24698 : Card gx false := ⟨Group309.side24698,Group309.side24698_sound⟩
def t24699 : Card gx false := ⟨Group309.side24699,Group309.side24699_sound⟩
def t24700 : Card gx false := ⟨Group309.side24700,Group309.side24700_sound⟩
def t24701 : Card gx false := ⟨Group309.side24701,Group309.side24701_sound⟩
def t24702 : Card gx false := ⟨Group309.side24702,Group309.side24702_sound⟩
def t24703 : Card gx false := ⟨Group309.side24703,Group309.side24703_sound⟩
def t24704 : Card gx false := ⟨Group309.side24704,Group309.side24704_sound⟩
def t24705 : Card gx false := ⟨Group309.side24705,Group309.side24705_sound⟩
def t24706 : Card gx false := ⟨Group309.side24706,Group309.side24706_sound⟩
def t24707 : Card gx false := ⟨Group309.side24707,Group309.side24707_sound⟩
def t24708 : Card gx false := ⟨Group309.side24708,Group309.side24708_sound⟩
def t24709 : Card gx false := ⟨Group309.side24709,Group309.side24709_sound⟩
def t24710 : Card gx false := ⟨Group309.side24710,Group309.side24710_sound⟩
def t24711 : Card gx false := ⟨Group309.side24711,Group309.side24711_sound⟩
def t24712 : Card gx false := ⟨Group309.side24712,Group309.side24712_sound⟩
def t24713 : Card gx false := ⟨Group310.side24713,Group310.side24713_sound⟩
def t24714 : Card gx false := ⟨Group310.side24714,Group310.side24714_sound⟩
def t24715 : Card gx false := ⟨Group310.side24715,Group310.side24715_sound⟩
def t24716 : Card gx false := ⟨Group310.side24716,Group310.side24716_sound⟩
def t24717 : Card gx false := ⟨Group310.side24717,Group310.side24717_sound⟩
def t24718 : Card gy true := ⟨Group310.side24718,Group310.side24718_sound⟩
def t24719 : Card gy true := ⟨Group310.side24719,Group310.side24719_sound⟩
def t24720 : Card gy true := ⟨Group310.side24720,Group310.side24720_sound⟩
def t24721 : Card gx false := ⟨Group310.side24721,Group310.side24721_sound⟩
def t24722 : Card gx false := ⟨Group310.side24722,Group310.side24722_sound⟩
def t24723 : Card gx false := ⟨Group310.side24723,Group310.side24723_sound⟩
def t24724 : Card gx false := ⟨Group310.side24724,Group310.side24724_sound⟩
def t24725 : Card gx false := ⟨Group310.side24725,Group310.side24725_sound⟩
def t24726 : Card gx false := ⟨Group310.side24726,Group310.side24726_sound⟩
def t24727 : Card gx false := ⟨Group310.side24727,Group310.side24727_sound⟩
def t24728 : Card gx false := ⟨Group310.side24728,Group310.side24728_sound⟩
def t24729 : Card gy true := ⟨Group310.side24729,Group310.side24729_sound⟩
def t24730 : Card gy true := ⟨Group310.side24730,Group310.side24730_sound⟩
def t24731 : Card gy true := ⟨Group310.side24731,Group310.side24731_sound⟩
def t24732 : Card gx false := ⟨Group310.side24732,Group310.side24732_sound⟩
def t24733 : Card gx false := ⟨Group310.side24733,Group310.side24733_sound⟩
def t24734 : Card gx false := ⟨Group310.side24734,Group310.side24734_sound⟩
def t24735 : Card gx false := ⟨Group310.side24735,Group310.side24735_sound⟩
def t24736 : Card gx false := ⟨Group310.side24736,Group310.side24736_sound⟩
def t24737 : Card gx false := ⟨Group310.side24737,Group310.side24737_sound⟩
def t24738 : Card gx false := ⟨Group310.side24738,Group310.side24738_sound⟩
def t24739 : Card gx false := ⟨Group310.side24739,Group310.side24739_sound⟩
def t24740 : Card gx false := ⟨Group310.side24740,Group310.side24740_sound⟩
def t24741 : Card gx false := ⟨Group310.side24741,Group310.side24741_sound⟩
def t24742 : Card gx false := ⟨Group310.side24742,Group310.side24742_sound⟩
def t24743 : Card gx false := ⟨Group310.side24743,Group310.side24743_sound⟩
def t24744 : Card gx false := ⟨Group310.side24744,Group310.side24744_sound⟩
def t24745 : Card gx false := ⟨Group310.side24745,Group310.side24745_sound⟩
def t24746 : Card gx false := ⟨Group310.side24746,Group310.side24746_sound⟩
def t24747 : Card gx false := ⟨Group310.side24747,Group310.side24747_sound⟩
def t24748 : Card gx false := ⟨Group310.side24748,Group310.side24748_sound⟩
def t24749 : Card gx false := ⟨Group310.side24749,Group310.side24749_sound⟩
def t24750 : Card gx false := ⟨Group310.side24750,Group310.side24750_sound⟩
def t24751 : Card gx false := ⟨Group310.side24751,Group310.side24751_sound⟩
def t24752 : Card gx false := ⟨Group310.side24752,Group310.side24752_sound⟩
def t24753 : Card gx false := ⟨Group310.side24753,Group310.side24753_sound⟩
def t24754 : Card gx false := ⟨Group310.side24754,Group310.side24754_sound⟩
def t24755 : Card gx false := ⟨Group310.side24755,Group310.side24755_sound⟩
def t24756 : Card gx false := ⟨Group310.side24756,Group310.side24756_sound⟩
def t24757 : Card gy true := ⟨Group310.side24757,Group310.side24757_sound⟩
def t24758 : Card gx false := ⟨Group310.side24758,Group310.side24758_sound⟩
def t24759 : Card gy true := ⟨Group310.side24759,Group310.side24759_sound⟩
def t24760 : Card gx false := ⟨Group310.side24760,Group310.side24760_sound⟩
def t24761 : Card gx false := ⟨Group310.side24761,Group310.side24761_sound⟩
def t24762 : Card gx false := ⟨Group310.side24762,Group310.side24762_sound⟩
def t24763 : Card gx false := ⟨Group310.side24763,Group310.side24763_sound⟩
def t24764 : Card gx false := ⟨Group310.side24764,Group310.side24764_sound⟩
def t24765 : Card gx false := ⟨Group310.side24765,Group310.side24765_sound⟩
def t24766 : Card gx false := ⟨Group310.side24766,Group310.side24766_sound⟩
def t24767 : Card gx false := ⟨Group310.side24767,Group310.side24767_sound⟩
def t24768 : Card gx false := ⟨Group310.side24768,Group310.side24768_sound⟩
def t24769 : Card gx false := ⟨Group310.side24769,Group310.side24769_sound⟩
def t24770 : Card gx false := ⟨Group310.side24770,Group310.side24770_sound⟩
def t24771 : Card gx false := ⟨Group310.side24771,Group310.side24771_sound⟩
def t24772 : Card gx false := ⟨Group310.side24772,Group310.side24772_sound⟩
def t24773 : Card gy true := ⟨Group310.side24773,Group310.side24773_sound⟩
def t24774 : Card gy true := ⟨Group310.side24774,Group310.side24774_sound⟩
def t24775 : Card gx false := ⟨Group310.side24775,Group310.side24775_sound⟩
def t24776 : Card gx false := ⟨Group310.side24776,Group310.side24776_sound⟩
def t24777 : Card gx false := ⟨Group310.side24777,Group310.side24777_sound⟩
def t24778 : Card gx false := ⟨Group310.side24778,Group310.side24778_sound⟩
def t24779 : Card gx false := ⟨Group310.side24779,Group310.side24779_sound⟩
def t24780 : Card gy true := ⟨Group310.side24780,Group310.side24780_sound⟩
def t24781 : Card gy true := ⟨Group310.side24781,Group310.side24781_sound⟩
def t24782 : Card gx false := ⟨Group310.side24782,Group310.side24782_sound⟩
def t24783 : Card gx false := ⟨Group310.side24783,Group310.side24783_sound⟩
def t24784 : Card gx false := ⟨Group310.side24784,Group310.side24784_sound⟩
def t24785 : Card gx false := ⟨Group310.side24785,Group310.side24785_sound⟩
def t24786 : Card gx false := ⟨Group310.side24786,Group310.side24786_sound⟩
def t24787 : Card gy true := ⟨Group310.side24787,Group310.side24787_sound⟩
def t24788 : Card gy true := ⟨Group310.side24788,Group310.side24788_sound⟩
def t24789 : Card gy true := ⟨Group310.side24789,Group310.side24789_sound⟩
def t24790 : Card gy true := ⟨Group310.side24790,Group310.side24790_sound⟩
def t24791 : Card gx false := ⟨Group310.side24791,Group310.side24791_sound⟩
def t24792 : Card gx false := ⟨Group310.side24792,Group310.side24792_sound⟩
def t24793 : Card gy true := ⟨Group310.side24793,Group310.side24793_sound⟩
def t24794 : Card gy true := ⟨Group310.side24794,Group310.side24794_sound⟩
def t24795 : Card gy true := ⟨Group310.side24795,Group310.side24795_sound⟩
def t24796 : Card gy true := ⟨Group310.side24796,Group310.side24796_sound⟩
def t24797 : Card gy true := ⟨Group310.side24797,Group310.side24797_sound⟩
def t24798 : Card gy true := ⟨Group310.side24798,Group310.side24798_sound⟩
def t24799 : Card gx false := ⟨Group310.side24799,Group310.side24799_sound⟩
def t24800 : Card gx false := ⟨Group311.side24800,Group311.side24800_sound⟩
def t24801 : Card gy true := ⟨Group311.side24801,Group311.side24801_sound⟩
def t24802 : Card gy true := ⟨Group311.side24802,Group311.side24802_sound⟩
def t24803 : Card gx false := ⟨Group311.side24803,Group311.side24803_sound⟩
def t24804 : Card gx false := ⟨Group311.side24804,Group311.side24804_sound⟩
def t24805 : Card gy true := ⟨Group311.side24805,Group311.side24805_sound⟩
def t24806 : Card gy true := ⟨Group311.side24806,Group311.side24806_sound⟩
def t24807 : Card gy true := ⟨Group311.side24807,Group311.side24807_sound⟩
def t24808 : Card gy true := ⟨Group311.side24808,Group311.side24808_sound⟩
def t24809 : Card gy true := ⟨Group311.side24809,Group311.side24809_sound⟩
def t24810 : Card gx false := ⟨Group311.side24810,Group311.side24810_sound⟩
def t24811 : Card gx false := ⟨Group311.side24811,Group311.side24811_sound⟩
def t24812 : Card gy true := ⟨Group311.side24812,Group311.side24812_sound⟩
def t24813 : Card gy true := ⟨Group311.side24813,Group311.side24813_sound⟩
def t24814 : Card gx false := ⟨Group311.side24814,Group311.side24814_sound⟩
def t24815 : Card gx false := ⟨Group311.side24815,Group311.side24815_sound⟩
def t24816 : Card gx false := ⟨Group311.side24816,Group311.side24816_sound⟩
def t24817 : Card gx false := ⟨Group311.side24817,Group311.side24817_sound⟩
def t24818 : Card gy true := ⟨Group311.side24818,Group311.side24818_sound⟩
def t24819 : Card gy true := ⟨Group311.side24819,Group311.side24819_sound⟩
def t24820 : Card gx false := ⟨Group311.side24820,Group311.side24820_sound⟩
def t24821 : Card gx false := ⟨Group311.side24821,Group311.side24821_sound⟩
def t24822 : Card gx false := ⟨Group311.side24822,Group311.side24822_sound⟩
def t24823 : Card gx false := ⟨Group311.side24823,Group311.side24823_sound⟩
def t24824 : Card gx false := ⟨Group311.side24824,Group311.side24824_sound⟩
def t24825 : Card gx false := ⟨Group311.side24825,Group311.side24825_sound⟩
def t24826 : Card gx false := ⟨Group311.side24826,Group311.side24826_sound⟩
def t24827 : Card gx false := ⟨Group311.side24827,Group311.side24827_sound⟩
def t24828 : Card gx false := ⟨Group311.side24828,Group311.side24828_sound⟩
def t24829 : Card gx false := ⟨Group311.side24829,Group311.side24829_sound⟩
def t24830 : Card gx false := ⟨Group311.side24830,Group311.side24830_sound⟩
def t24831 : Card gx false := ⟨Group311.side24831,Group311.side24831_sound⟩
def t24832 : Card gx false := ⟨Group311.side24832,Group311.side24832_sound⟩
def t24833 : Card gx false := ⟨Group311.side24833,Group311.side24833_sound⟩
def t24834 : Card gx false := ⟨Group311.side24834,Group311.side24834_sound⟩
def t24835 : Card gx false := ⟨Group311.side24835,Group311.side24835_sound⟩
def t24836 : Card gx false := ⟨Group311.side24836,Group311.side24836_sound⟩
def t24837 : Card gx false := ⟨Group311.side24837,Group311.side24837_sound⟩
def t24838 : Card gx false := ⟨Group311.side24838,Group311.side24838_sound⟩
def t24839 : Card gx false := ⟨Group311.side24839,Group311.side24839_sound⟩
def t24840 : Card gx false := ⟨Group311.side24840,Group311.side24840_sound⟩
def t24841 : Card gx false := ⟨Group311.side24841,Group311.side24841_sound⟩
def t24842 : Card gy true := ⟨Group311.side24842,Group311.side24842_sound⟩
def t24843 : Card gx false := ⟨Group311.side24843,Group311.side24843_sound⟩
def t24844 : Card gx false := ⟨Group311.side24844,Group311.side24844_sound⟩
def t24845 : Card gx false := ⟨Group311.side24845,Group311.side24845_sound⟩
def t24846 : Card gx false := ⟨Group311.side24846,Group311.side24846_sound⟩
def t24847 : Card gx false := ⟨Group311.side24847,Group311.side24847_sound⟩
def t24848 : Card gx false := ⟨Group311.side24848,Group311.side24848_sound⟩
def t24849 : Card gx false := ⟨Group311.side24849,Group311.side24849_sound⟩
def t24850 : Card gx false := ⟨Group311.side24850,Group311.side24850_sound⟩
def t24851 : Card gy true := ⟨Group311.side24851,Group311.side24851_sound⟩
def t24852 : Card gy true := ⟨Group311.side24852,Group311.side24852_sound⟩
def t24853 : Card gx false := ⟨Group311.side24853,Group311.side24853_sound⟩
def t24854 : Card gx false := ⟨Group311.side24854,Group311.side24854_sound⟩
def t24855 : Card gx false := ⟨Group311.side24855,Group311.side24855_sound⟩
def t24856 : Card gx false := ⟨Group311.side24856,Group311.side24856_sound⟩
def t24857 : Card gx false := ⟨Group311.side24857,Group311.side24857_sound⟩
def t24858 : Card gx false := ⟨Group311.side24858,Group311.side24858_sound⟩
def t24859 : Card gx false := ⟨Group311.side24859,Group311.side24859_sound⟩
def t24860 : Card gx false := ⟨Group311.side24860,Group311.side24860_sound⟩
def t24861 : Card gx false := ⟨Group311.side24861,Group311.side24861_sound⟩
def t24862 : Card gx false := ⟨Group311.side24862,Group311.side24862_sound⟩
def t24863 : Card gx false := ⟨Group311.side24863,Group311.side24863_sound⟩
def t24864 : Card gx false := ⟨Group311.side24864,Group311.side24864_sound⟩
def t24865 : Card gy true := ⟨Group311.side24865,Group311.side24865_sound⟩
def t24866 : Card gy true := ⟨Group311.side24866,Group311.side24866_sound⟩
def t24867 : Card gx false := ⟨Group311.side24867,Group311.side24867_sound⟩
def t24868 : Card gx false := ⟨Group311.side24868,Group311.side24868_sound⟩
def t24869 : Card gx false := ⟨Group311.side24869,Group311.side24869_sound⟩
def t24870 : Card gx false := ⟨Group311.side24870,Group311.side24870_sound⟩
def t24871 : Card gx false := ⟨Group311.side24871,Group311.side24871_sound⟩
def t24872 : Card gx false := ⟨Group311.side24872,Group311.side24872_sound⟩
def t24873 : Card gx false := ⟨Group311.side24873,Group311.side24873_sound⟩
def t24874 : Card gx false := ⟨Group311.side24874,Group311.side24874_sound⟩
def t24875 : Card gx false := ⟨Group311.side24875,Group311.side24875_sound⟩
def t24876 : Card gy true := ⟨Group311.side24876,Group311.side24876_sound⟩
def t24877 : Card gy true := ⟨Group311.side24877,Group311.side24877_sound⟩
def t24878 : Card gy true := ⟨Group311.side24878,Group311.side24878_sound⟩
def t24879 : Card gy true := ⟨Group311.side24879,Group311.side24879_sound⟩
def t24880 : Card gx false := ⟨Group311.side24880,Group311.side24880_sound⟩
def t24881 : Card gx false := ⟨Group311.side24881,Group311.side24881_sound⟩
def t24882 : Card gx false := ⟨Group311.side24882,Group311.side24882_sound⟩
def t24883 : Card gx false := ⟨Group311.side24883,Group311.side24883_sound⟩
def t24884 : Card gy true := ⟨Group311.side24884,Group311.side24884_sound⟩
def t24885 : Card gy true := ⟨Group311.side24885,Group311.side24885_sound⟩
def t24886 : Card gx false := ⟨Group311.side24886,Group311.side24886_sound⟩
def t24887 : Card gx false := ⟨Group311.side24887,Group311.side24887_sound⟩
def t24888 : Card gx false := ⟨Group312.side24888,Group312.side24888_sound⟩
def t24889 : Card gx false := ⟨Group312.side24889,Group312.side24889_sound⟩
def t24890 : Card gy true := ⟨Group312.side24890,Group312.side24890_sound⟩
def t24891 : Card gy true := ⟨Group312.side24891,Group312.side24891_sound⟩
def t24892 : Card gx false := ⟨Group312.side24892,Group312.side24892_sound⟩
def t24893 : Card gx false := ⟨Group312.side24893,Group312.side24893_sound⟩
def t24894 : Card gy true := ⟨Group312.side24894,Group312.side24894_sound⟩
def t24895 : Card gy true := ⟨Group312.side24895,Group312.side24895_sound⟩
def t24896 : Card gx false := ⟨Group312.side24896,Group312.side24896_sound⟩
def t24897 : Card gx false := ⟨Group312.side24897,Group312.side24897_sound⟩
def t24898 : Card gx false := ⟨Group312.side24898,Group312.side24898_sound⟩
def t24899 : Card gy true := ⟨Group312.side24899,Group312.side24899_sound⟩
def t24900 : Card gy true := ⟨Group312.side24900,Group312.side24900_sound⟩
def t24901 : Card gy true := ⟨Group312.side24901,Group312.side24901_sound⟩
def t24902 : Card gy true := ⟨Group312.side24902,Group312.side24902_sound⟩
def t24903 : Card gx false := ⟨Group312.side24903,Group312.side24903_sound⟩
def t24904 : Card gy true := ⟨Group312.side24904,Group312.side24904_sound⟩
def t24905 : Card gy true := ⟨Group312.side24905,Group312.side24905_sound⟩
def t24906 : Card gy true := ⟨Group312.side24906,Group312.side24906_sound⟩
def t24907 : Card gy true := ⟨Group312.side24907,Group312.side24907_sound⟩
def t24908 : Card gy true := ⟨Group312.side24908,Group312.side24908_sound⟩
def t24909 : Card gy true := ⟨Group312.side24909,Group312.side24909_sound⟩
def t24910 : Card gx false := ⟨Group312.side24910,Group312.side24910_sound⟩
def t24911 : Card gx false := ⟨Group312.side24911,Group312.side24911_sound⟩
def t24912 : Card gx false := ⟨Group312.side24912,Group312.side24912_sound⟩
def t24913 : Card gy true := ⟨Group312.side24913,Group312.side24913_sound⟩
def t24914 : Card gy true := ⟨Group312.side24914,Group312.side24914_sound⟩
def t24915 : Card gy true := ⟨Group312.side24915,Group312.side24915_sound⟩
def t24916 : Card gy true := ⟨Group312.side24916,Group312.side24916_sound⟩
def t24917 : Card gy true := ⟨Group312.side24917,Group312.side24917_sound⟩
def t24918 : Card gy true := ⟨Group312.side24918,Group312.side24918_sound⟩
def t24919 : Card gx false := ⟨Group312.side24919,Group312.side24919_sound⟩
def t24920 : Card gx false := ⟨Group312.side24920,Group312.side24920_sound⟩
def t24921 : Card gy true := ⟨Group312.side24921,Group312.side24921_sound⟩
def t24922 : Card gy true := ⟨Group312.side24922,Group312.side24922_sound⟩
def t24923 : Card gy true := ⟨Group312.side24923,Group312.side24923_sound⟩
def t24924 : Card gy true := ⟨Group312.side24924,Group312.side24924_sound⟩
def t24925 : Card gx false := ⟨Group312.side24925,Group312.side24925_sound⟩
def t24926 : Card gx false := ⟨Group312.side24926,Group312.side24926_sound⟩
def t24927 : Card gx false := ⟨Group312.side24927,Group312.side24927_sound⟩
def t24928 : Card gx false := ⟨Group312.side24928,Group312.side24928_sound⟩
def t24929 : Card gx false := ⟨Group312.side24929,Group312.side24929_sound⟩
def t24930 : Card gx false := ⟨Group312.side24930,Group312.side24930_sound⟩
def t24931 : Card gx false := ⟨Group312.side24931,Group312.side24931_sound⟩
def t24932 : Card gx false := ⟨Group312.side24932,Group312.side24932_sound⟩
def t24933 : Card gx false := ⟨Group312.side24933,Group312.side24933_sound⟩
def t24934 : Card gx false := ⟨Group312.side24934,Group312.side24934_sound⟩
def t24935 : Card gx false := ⟨Group312.side24935,Group312.side24935_sound⟩
def t24936 : Card gx false := ⟨Group312.side24936,Group312.side24936_sound⟩
def t24937 : Card gx false := ⟨Group312.side24937,Group312.side24937_sound⟩
def t24938 : Card gx false := ⟨Group312.side24938,Group312.side24938_sound⟩
def t24939 : Card gx false := ⟨Group312.side24939,Group312.side24939_sound⟩
def t24940 : Card gx false := ⟨Group312.side24940,Group312.side24940_sound⟩
def t24941 : Card gx false := ⟨Group312.side24941,Group312.side24941_sound⟩
def t24942 : Card gx false := ⟨Group312.side24942,Group312.side24942_sound⟩
def t24943 : Card gx false := ⟨Group312.side24943,Group312.side24943_sound⟩
def t24944 : Card gx false := ⟨Group312.side24944,Group312.side24944_sound⟩
def t24945 : Card gx false := ⟨Group312.side24945,Group312.side24945_sound⟩
def t24946 : Card gx false := ⟨Group312.side24946,Group312.side24946_sound⟩
def t24947 : Card gx false := ⟨Group312.side24947,Group312.side24947_sound⟩
def t24948 : Card gx false := ⟨Group312.side24948,Group312.side24948_sound⟩
def t24949 : Card gx false := ⟨Group312.side24949,Group312.side24949_sound⟩
def t24950 : Card gx false := ⟨Group312.side24950,Group312.side24950_sound⟩
def t24951 : Card gx false := ⟨Group312.side24951,Group312.side24951_sound⟩
def t24952 : Card gx false := ⟨Group312.side24952,Group312.side24952_sound⟩
def t24953 : Card gx false := ⟨Group312.side24953,Group312.side24953_sound⟩
def t24954 : Card gx false := ⟨Group312.side24954,Group312.side24954_sound⟩
def t24955 : Card gx false := ⟨Group312.side24955,Group312.side24955_sound⟩
def t24956 : Card gx false := ⟨Group312.side24956,Group312.side24956_sound⟩
def t24957 : Card gx false := ⟨Group312.side24957,Group312.side24957_sound⟩
def t24958 : Card gx false := ⟨Group312.side24958,Group312.side24958_sound⟩
def t24959 : Card gx false := ⟨Group312.side24959,Group312.side24959_sound⟩
def t24960 : Card gx false := ⟨Group312.side24960,Group312.side24960_sound⟩
def t24961 : Card gx false := ⟨Group312.side24961,Group312.side24961_sound⟩
def t24962 : Card gx false := ⟨Group312.side24962,Group312.side24962_sound⟩
def t24963 : Card gx false := ⟨Group312.side24963,Group312.side24963_sound⟩
def t24964 : Card gx false := ⟨Group312.side24964,Group312.side24964_sound⟩
def t24965 : Card gx false := ⟨Group312.side24965,Group312.side24965_sound⟩
def t24966 : Card gy true := ⟨Group312.side24966,Group312.side24966_sound⟩
def t24967 : Card gy true := ⟨Group312.side24967,Group312.side24967_sound⟩
def t24968 : Card gx false := ⟨Group312.side24968,Group312.side24968_sound⟩
def t24969 : Card gx false := ⟨Group312.side24969,Group312.side24969_sound⟩
def t24970 : Card gx false := ⟨Group312.side24970,Group312.side24970_sound⟩
def t24971 : Card gx false := ⟨Group312.side24971,Group312.side24971_sound⟩
def t24972 : Card gx false := ⟨Group312.side24972,Group312.side24972_sound⟩
def t24973 : Card gx false := ⟨Group312.side24973,Group312.side24973_sound⟩
def t24974 : Card gx false := ⟨Group312.side24974,Group312.side24974_sound⟩
def t24975 : Card gx false := ⟨Group312.side24975,Group312.side24975_sound⟩
def t24976 : Card gx false := ⟨Group313.side24976,Group313.side24976_sound⟩
def t24977 : Card gx false := ⟨Group313.side24977,Group313.side24977_sound⟩
def t24978 : Card gx false := ⟨Group313.side24978,Group313.side24978_sound⟩
def t24979 : Card gy true := ⟨Group313.side24979,Group313.side24979_sound⟩
def t24980 : Card gy true := ⟨Group313.side24980,Group313.side24980_sound⟩
def t24981 : Card gx false := ⟨Group313.side24981,Group313.side24981_sound⟩
def t24982 : Card gx false := ⟨Group313.side24982,Group313.side24982_sound⟩
def t24983 : Card gx false := ⟨Group313.side24983,Group313.side24983_sound⟩
def t24984 : Card gx false := ⟨Group313.side24984,Group313.side24984_sound⟩
def t24985 : Card gx false := ⟨Group313.side24985,Group313.side24985_sound⟩
def t24986 : Card gx false := ⟨Group313.side24986,Group313.side24986_sound⟩
def t24987 : Card gx false := ⟨Group313.side24987,Group313.side24987_sound⟩
def t24988 : Card gx false := ⟨Group313.side24988,Group313.side24988_sound⟩
def t24989 : Card gx false := ⟨Group313.side24989,Group313.side24989_sound⟩
def t24990 : Card gx false := ⟨Group313.side24990,Group313.side24990_sound⟩
def t24991 : Card gx false := ⟨Group313.side24991,Group313.side24991_sound⟩
def t24992 : Card gx false := ⟨Group313.side24992,Group313.side24992_sound⟩
def t24993 : Card gx false := ⟨Group313.side24993,Group313.side24993_sound⟩
def t24994 : Card gx false := ⟨Group313.side24994,Group313.side24994_sound⟩
def t24995 : Card gx false := ⟨Group313.side24995,Group313.side24995_sound⟩
def t24996 : Card gx false := ⟨Group313.side24996,Group313.side24996_sound⟩
def t24997 : Card gx false := ⟨Group313.side24997,Group313.side24997_sound⟩
def t24998 : Card gx false := ⟨Group313.side24998,Group313.side24998_sound⟩
def t24999 : Card gx false := ⟨Group313.side24999,Group313.side24999_sound⟩
def t25000 : Card gy true := ⟨Group313.side25000,Group313.side25000_sound⟩
def t25001 : Card gy true := ⟨Group313.side25001,Group313.side25001_sound⟩
def t25002 : Card gx false := ⟨Group313.side25002,Group313.side25002_sound⟩
def t25003 : Card gx false := ⟨Group313.side25003,Group313.side25003_sound⟩
def t25004 : Card gx false := ⟨Group313.side25004,Group313.side25004_sound⟩
def t25005 : Card gx false := ⟨Group313.side25005,Group313.side25005_sound⟩
def t25006 : Card gx false := ⟨Group313.side25006,Group313.side25006_sound⟩
def t25007 : Card gx false := ⟨Group313.side25007,Group313.side25007_sound⟩
def t25008 : Card gx false := ⟨Group313.side25008,Group313.side25008_sound⟩
def t25009 : Card gx false := ⟨Group313.side25009,Group313.side25009_sound⟩
def t25010 : Card gx false := ⟨Group313.side25010,Group313.side25010_sound⟩
def t25011 : Card gy true := ⟨Group313.side25011,Group313.side25011_sound⟩
def t25012 : Card gy true := ⟨Group313.side25012,Group313.side25012_sound⟩
def t25013 : Card gy true := ⟨Group313.side25013,Group313.side25013_sound⟩
def t25014 : Card gy true := ⟨Group313.side25014,Group313.side25014_sound⟩
def t25015 : Card gy true := ⟨Group313.side25015,Group313.side25015_sound⟩
def t25016 : Card gy true := ⟨Group313.side25016,Group313.side25016_sound⟩
def t25017 : Card gy true := ⟨Group313.side25017,Group313.side25017_sound⟩
def t25018 : Card gy true := ⟨Group313.side25018,Group313.side25018_sound⟩
def t25019 : Card gx false := ⟨Group313.side25019,Group313.side25019_sound⟩
def t25020 : Card gx false := ⟨Group313.side25020,Group313.side25020_sound⟩
def t25021 : Card gy true := ⟨Group313.side25021,Group313.side25021_sound⟩
def t25022 : Card gy true := ⟨Group313.side25022,Group313.side25022_sound⟩
def t25023 : Card gy true := ⟨Group313.side25023,Group313.side25023_sound⟩
def t25024 : Card gy true := ⟨Group313.side25024,Group313.side25024_sound⟩
def t25025 : Card gx false := ⟨Group313.side25025,Group313.side25025_sound⟩
def t25026 : Card gy true := ⟨Group313.side25026,Group313.side25026_sound⟩
def t25027 : Card gy true := ⟨Group313.side25027,Group313.side25027_sound⟩
def t25028 : Card gy true := ⟨Group313.side25028,Group313.side25028_sound⟩
def t25029 : Card gy true := ⟨Group313.side25029,Group313.side25029_sound⟩
def t25030 : Card gy true := ⟨Group313.side25030,Group313.side25030_sound⟩
def t25031 : Card gy true := ⟨Group313.side25031,Group313.side25031_sound⟩
def t25032 : Card gy true := ⟨Group313.side25032,Group313.side25032_sound⟩
def t25033 : Card gy true := ⟨Group313.side25033,Group313.side25033_sound⟩
def t25034 : Card gy true := ⟨Group313.side25034,Group313.side25034_sound⟩
def t25035 : Card gy true := ⟨Group313.side25035,Group313.side25035_sound⟩
def t25036 : Card gx false := ⟨Group313.side25036,Group313.side25036_sound⟩
def t25037 : Card gx false := ⟨Group313.side25037,Group313.side25037_sound⟩
def t25038 : Card gx false := ⟨Group313.side25038,Group313.side25038_sound⟩
def t25039 : Card gx false := ⟨Group313.side25039,Group313.side25039_sound⟩
def t25040 : Card gx false := ⟨Group313.side25040,Group313.side25040_sound⟩
def t25041 : Card gx false := ⟨Group313.side25041,Group313.side25041_sound⟩
def t25042 : Card gx false := ⟨Group313.side25042,Group313.side25042_sound⟩
def t25043 : Card gx false := ⟨Group313.side25043,Group313.side25043_sound⟩
def t25044 : Card gx false := ⟨Group313.side25044,Group313.side25044_sound⟩
def t25045 : Card gx false := ⟨Group313.side25045,Group313.side25045_sound⟩
def t25046 : Card gx false := ⟨Group313.side25046,Group313.side25046_sound⟩
def t25047 : Card gx false := ⟨Group313.side25047,Group313.side25047_sound⟩
def t25048 : Card gx false := ⟨Group313.side25048,Group313.side25048_sound⟩
def t25049 : Card gx false := ⟨Group313.side25049,Group313.side25049_sound⟩
def t25050 : Card gx false := ⟨Group313.side25050,Group313.side25050_sound⟩
def t25051 : Card gx false := ⟨Group313.side25051,Group313.side25051_sound⟩
def t25052 : Card gx false := ⟨Group313.side25052,Group313.side25052_sound⟩
def t25053 : Card gx false := ⟨Group313.side25053,Group313.side25053_sound⟩
def t25054 : Card gx false := ⟨Group313.side25054,Group313.side25054_sound⟩
def t25055 : Card gx false := ⟨Group313.side25055,Group313.side25055_sound⟩
def t25056 : Card gx false := ⟨Group313.side25056,Group313.side25056_sound⟩
def t25057 : Card gx false := ⟨Group313.side25057,Group313.side25057_sound⟩
def t25058 : Card gx false := ⟨Group313.side25058,Group313.side25058_sound⟩
def t25059 : Card gx false := ⟨Group313.side25059,Group313.side25059_sound⟩
def t25060 : Card gx false := ⟨Group313.side25060,Group313.side25060_sound⟩
def t25061 : Card gx false := ⟨Group313.side25061,Group313.side25061_sound⟩
def t25062 : Card gx false := ⟨Group313.side25062,Group313.side25062_sound⟩
def t25063 : Card gx false := ⟨Group313.side25063,Group313.side25063_sound⟩
def t25064 : Card gx false := ⟨Group313.side25064,Group313.side25064_sound⟩
def t25065 : Card gy true := ⟨Group313.side25065,Group313.side25065_sound⟩
def t25066 : Card gy true := ⟨Group313.side25066,Group313.side25066_sound⟩
def t25067 : Card gx false := ⟨Group313.side25067,Group313.side25067_sound⟩
def t25068 : Card gx false := ⟨Group313.side25068,Group313.side25068_sound⟩
def t25069 : Card gx false := ⟨Group313.side25069,Group313.side25069_sound⟩
def t25070 : Card gx false := ⟨Group313.side25070,Group313.side25070_sound⟩
def t25071 : Card gx false := ⟨Group313.side25071,Group313.side25071_sound⟩
def t25072 : Card gx false := ⟨Group313.side25072,Group313.side25072_sound⟩
def t25073 : Card gx false := ⟨Group313.side25073,Group313.side25073_sound⟩
def t25074 : Card gx false := ⟨Group313.side25074,Group313.side25074_sound⟩
def t25075 : Card gy true := ⟨Group313.side25075,Group313.side25075_sound⟩
def t25076 : Card gy true := ⟨Group313.side25076,Group313.side25076_sound⟩
def t25077 : Card gx false := ⟨Group313.side25077,Group313.side25077_sound⟩
def t25078 : Card gx false := ⟨Group313.side25078,Group313.side25078_sound⟩
def t25079 : Card gx false := ⟨Group313.side25079,Group313.side25079_sound⟩
def t25080 : Card gx false := ⟨Group313.side25080,Group313.side25080_sound⟩
def t25081 : Card gx false := ⟨Group313.side25081,Group313.side25081_sound⟩
def t25082 : Card gx false := ⟨Group313.side25082,Group313.side25082_sound⟩
def t25083 : Card gx false := ⟨Group313.side25083,Group313.side25083_sound⟩
def t25084 : Card gx false := ⟨Group313.side25084,Group313.side25084_sound⟩
def t25085 : Card gx false := ⟨Group313.side25085,Group313.side25085_sound⟩
def t25086 : Card gx false := ⟨Group314.side25086,Group314.side25086_sound⟩
def t25087 : Card gx false := ⟨Group314.side25087,Group314.side25087_sound⟩
def t25088 : Card gx false := ⟨Group314.side25088,Group314.side25088_sound⟩
def t25089 : Card gy true := ⟨Group314.side25089,Group314.side25089_sound⟩
def t25090 : Card gy true := ⟨Group314.side25090,Group314.side25090_sound⟩
def t25091 : Card gy true := ⟨Group314.side25091,Group314.side25091_sound⟩
def t25092 : Card gy true := ⟨Group314.side25092,Group314.side25092_sound⟩
def t25093 : Card gx false := ⟨Group314.side25093,Group314.side25093_sound⟩
def t25094 : Card gx false := ⟨Group314.side25094,Group314.side25094_sound⟩
def t25095 : Card gy true := ⟨Group314.side25095,Group314.side25095_sound⟩
def t25096 : Card gy true := ⟨Group314.side25096,Group314.side25096_sound⟩
def t25097 : Card gy true := ⟨Group314.side25097,Group314.side25097_sound⟩
def t25098 : Card gy true := ⟨Group314.side25098,Group314.side25098_sound⟩
def t25099 : Card gx false := ⟨Group314.side25099,Group314.side25099_sound⟩
def t25100 : Card gx false := ⟨Group314.side25100,Group314.side25100_sound⟩
def t25101 : Card gx false := ⟨Group314.side25101,Group314.side25101_sound⟩
def t25102 : Card gx false := ⟨Group314.side25102,Group314.side25102_sound⟩
def t25103 : Card gx false := ⟨Group314.side25103,Group314.side25103_sound⟩
def t25104 : Card gx false := ⟨Group314.side25104,Group314.side25104_sound⟩
def t25105 : Card gy true := ⟨Group314.side25105,Group314.side25105_sound⟩
def t25106 : Card gy true := ⟨Group314.side25106,Group314.side25106_sound⟩
def t25107 : Card gy true := ⟨Group314.side25107,Group314.side25107_sound⟩
def t25108 : Card gy true := ⟨Group314.side25108,Group314.side25108_sound⟩
def t25109 : Card gy true := ⟨Group314.side25109,Group314.side25109_sound⟩
def t25110 : Card gy true := ⟨Group314.side25110,Group314.side25110_sound⟩
def t25111 : Card gy true := ⟨Group314.side25111,Group314.side25111_sound⟩
def t25112 : Card gy true := ⟨Group314.side25112,Group314.side25112_sound⟩
def t25113 : Card gy true := ⟨Group314.side25113,Group314.side25113_sound⟩
def t25114 : Card gy true := ⟨Group314.side25114,Group314.side25114_sound⟩
def t25115 : Card gy true := ⟨Group314.side25115,Group314.side25115_sound⟩
def t25116 : Card gy true := ⟨Group314.side25116,Group314.side25116_sound⟩
def t25117 : Card gy true := ⟨Group314.side25117,Group314.side25117_sound⟩
def t25118 : Card gy true := ⟨Group314.side25118,Group314.side25118_sound⟩
def t25119 : Card gx false := ⟨Group314.side25119,Group314.side25119_sound⟩
def t25120 : Card gx false := ⟨Group314.side25120,Group314.side25120_sound⟩
def t25121 : Card gx false := ⟨Group314.side25121,Group314.side25121_sound⟩
def t25122 : Card gx false := ⟨Group314.side25122,Group314.side25122_sound⟩
def t25123 : Card gx false := ⟨Group314.side25123,Group314.side25123_sound⟩
def t25124 : Card gx false := ⟨Group314.side25124,Group314.side25124_sound⟩
def t25125 : Card gx false := ⟨Group314.side25125,Group314.side25125_sound⟩
def t25126 : Card gx false := ⟨Group314.side25126,Group314.side25126_sound⟩
def t25127 : Card gx false := ⟨Group314.side25127,Group314.side25127_sound⟩

def tree11 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 377500000000000000000000000
(.left false 250000000000000000000000000
(.right false 188750000000000000000000000
(.stop 95 t24550 t24551)
(.left false 125000000000000000000000000
(.stop 95 t24552 t24553)
(.right false 283125000000000000000000000
(.stop 63 t24554 t24555)
(.stop 95 t24554 t24556))))
(.right false 188750000000000000000000000
(.left false 375000000000000000000000000
(.stop 95 t24557 t24551)
(.right false 94375000000000000000000000
(.stop 63 t24558 t24559)
(.stop 95 t24558 t24560)))
(.left false 375000000000000000000000000
(.right false 283125000000000000000000000
(.left true 176250000000000000000000000
(.stop 63 t24562 t24555)
(.stop 95 t24561 t24555))
(.left true 176250000000000000000000000
(.stop 95 t24562 t24556)
(.right true 176250000000000000000000000
(.stop 95 t24561 t24564)
(.stop 95 t24561 t24563))))
(.right false 283125000000000000000000000
(.left true 176250000000000000000000000
(.stop 95 t24566 t24555)
(.stop 127 t24565 t24555))
(.left true 176250000000000000000000000
(.stop 95 t24566 t24556)
(.right true 176250000000000000000000000
(.stop 95 t24565 t24564)
(.stop 95 t24565 t24563)))))))
(.left false 250000000000000000000000000
(.right false 566250000000000000000000000
(.left false 125000000000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t24552 t24567)
(.stop 95 t24552 t24568))
(.right true 176250000000000000000000000
(.stop 95 t24554 t24571)
(.right false 471875000000000000000000000
(.stop 95 t24554 t24569)
(.stop 127 t24554 t24570))))
(.left false 125000000000000000000000000
(.right true 176250000000000000000000000
(.stop 63 t24552 t24573)
(.stop 95 t24552 t24572))
(.right true 176250000000000000000000000
(.stop 127 t24554 t24573)
(.left false 187500000000000000000000000
(.stop 127 t24574 t24572)
(.right false 660625000000000000000000000
(.stop 95 t24575 t24576)
(.stop 95 t24575 t24577))))))
(.right false 566250000000000000000000000
(.left false 375000000000000000000000000
(.right true 176250000000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t24557 t24578)
(.left true 176250000000000000000000000
(.stop 63 t24562 t24579)
(.stop 95 t24561 t24579)))
(.right false 471875000000000000000000000
(.left true 176250000000000000000000000
(.stop 95 t24562 t24569)
(.stop 95 t24561 t24569))
(.left true 176250000000000000000000000
(.stop 95 t24562 t24570)
(.stop 127 t24561 t24570))))
(.right true 176250000000000000000000000
(.left true 176250000000000000000000000
(.stop 95 t24566 t24571)
(.right true 102812500000000000000000000
(.stop 95 t24565 t24583)
(.stop 127 t24565 t24582)))
(.left true 176250000000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t24566 t24569)
(.stop 95 t24566 t24570))
(.right false 471875000000000000000000000
(.stop 127 t24565 t24569)
(.left false 437500000000000000000000000
(.stop 95 t24580 t24570)
(.stop 95 t24581 t24570))))))
(.left false 375000000000000000000000000
(.right true 176250000000000000000000000
(.left true 176250000000000000000000000
(.stop 95 t24562 t24573)
(.right true 102812500000000000000000000
(.stop 63 t24561 t24587)
(.stop 95 t24561 t24586)))
(.left true 176250000000000000000000000
(.right false 660625000000000000000000000
(.stop 95 t24562 t24576)
(.stop 127 t24562 t24577))
(.left false 312500000000000000000000000
(.stop 127 t24584 t24572)
(.right false 660625000000000000000000000
(.stop 95 t24585 t24576)
(.stop 95 t24585 t24577)))))
(.right true 176250000000000000000000000
(.left true 176250000000000000000000000
(.stop 95 t24566 t24573)
(.right true 102812500000000000000000000
(.stop 95 t24565 t24587)
(.stop 95 t24565 t24586)))
(.left true 176250000000000000000000000
(.left true 102812500000000000000000000
(.stop 95 t24589 t24572)
(.stop 127 t24588 t24572))
(.right false 660625000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t24580 t24576)
(.stop 95 t24581 t24576))
(.left false 437500000000000000000000000
(.stop 95 t24580 t24577)
(.stop 95 t24581 t24577)))))))))
(.right false 377500000000000000000000000
(.left false 750000000000000000000000000
(.right false 188750000000000000000000000
(.left false 625000000000000000000000000
(.right false 94375000000000000000000000
(.stop 95 t24590 t24559)
(.left true 176250000000000000000000000
(.stop 63 t24592 t24560)
(.stop 95 t24591 t24560)))
(.right false 94375000000000000000000000
(.stop 95 t24593 t24559)
(.left true 176250000000000000000000000
(.stop 63 t24595 t24560)
(.stop 95 t24594 t24560))))
(.right false 283125000000000000000000000
(.left false 625000000000000000000000000
(.left true 176250000000000000000000000
(.stop 95 t24592 t24555)
(.right true 176250000000000000000000000
(.stop 95 t24591 t24597)
(.stop 95 t24591 t24596)))
(.left true 176250000000000000000000000
(.stop 95 t24595 t24555)
(.right true 176250000000000000000000000
(.stop 95 t24594 t24597)
(.stop 95 t24594 t24596))))
(.left true 176250000000000000000000000
(.left false 625000000000000000000000000
(.right true 176250000000000000000000000
(.stop 95 t24592 t24564)
(.stop 95 t24592 t24563))
(.right true 176250000000000000000000000
(.stop 95 t24595 t24564)
(.stop 95 t24595 t24563)))
(.left false 625000000000000000000000000
(.right true 176250000000000000000000000
(.stop 95 t24591 t24564)
(.stop 95 t24591 t24563))
(.right true 176250000000000000000000000
(.stop 95 t24594 t24564)
(.stop 127 t24594 t24563))))))
(.right false 188750000000000000000000000
(.left false 875000000000000000000000000
(.left true 176250000000000000000000000
(.stop 95 t24599 t24551)
(.right false 94375000000000000000000000
(.stop 95 t24598 t24559)
(.stop 95 t24598 t24560)))
(.left true 176250000000000000000000000
(.stop 95 t24601 t24551)
(.right false 94375000000000000000000000
(.stop 95 t24600 t24559)
(.stop 95 t24600 t24560))))
(.right false 283125000000000000000000000
(.left true 176250000000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t24599 t24555)
(.stop 95 t24601 t24555))
(.left false 875000000000000000000000000
(.right true 176250000000000000000000000
(.stop 95 t24598 t24597)
(.stop 95 t24598 t24596))
(.right true 176250000000000000000000000
(.stop 95 t24600 t24597)
(.stop 95 t24600 t24596))))
(.left true 176250000000000000000000000
(.left false 875000000000000000000000000
(.right true 176250000000000000000000000
(.stop 95 t24599 t24564)
(.stop 95 t24599 t24563))
(.right true 176250000000000000000000000
(.stop 95 t24601 t24564)
(.stop 95 t24601 t24563)))
(.right true 176250000000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t24598 t24564)
(.stop 95 t24600 t24564))
(.left false 875000000000000000000000000
(.stop 127 t24598 t24563)
(.stop 127 t24600 t24563)))))))
(.left false 750000000000000000000000000
(.right false 566250000000000000000000000
(.left true 176250000000000000000000000
(.right true 176250000000000000000000000
(.left false 625000000000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t24592 t24578)
(.stop 95 t24592 t24579))
(.right true 102812500000000000000000000
(.stop 63 t24595 t24583)
(.stop 95 t24595 t24582)))
(.left false 625000000000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t24592 t24569)
(.stop 95 t24592 t24570))
(.right false 471875000000000000000000000
(.stop 95 t24595 t24569)
(.stop 127 t24595 t24570))))
(.right true 176250000000000000000000000
(.left false 625000000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t24591 t24583)
(.stop 127 t24591 t24582))
(.right true 102812500000000000000000000
(.stop 95 t24594 t24583)
(.stop 127 t24594 t24582)))
(.left false 625000000000000000000000000
(.right false 471875000000000000000000000
(.stop 127 t24591 t24569)
(.right true 220312500000000000000000000
(.stop 127 t24591 t24603)
(.stop 127 t24591 t24602)))
(.right false 471875000000000000000000000
(.left true 220312500000000000000000000
(.stop 95 t24605 t24569)
(.stop 127 t24604 t24569))
(.right true 220312500000000000000000000
(.stop 95 t24594 t24603)
(.stop 127 t24594 t24602))))))
(.left true 176250000000000000000000000
(.right true 176250000000000000000000000
(.left false 625000000000000000000000000
(.stop 127 t24592 t24573)
(.stop 159 t24595 t24573))
(.left true 102812500000000000000000000
(.left false 625000000000000000000000000
(.stop 95 t24614 t24572)
(.stop 95 t24615 t24572))
(.left false 625000000000000000000000000
(.stop 127 t24612 t24572)
(.stop 127 t24613 t24572))))
(.right true 176250000000000000000000000
(.left false 625000000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t24591 t24587)
(.stop 95 t24591 t24586))
(.right true 102812500000000000000000000
(.stop 95 t24594 t24587)
(.stop 95 t24594 t24586)))
(.left false 625000000000000000000000000
(.right false 660625000000000000000000000
(.right true 220312500000000000000000000
(.stop 127 t24591 t24607)
(.stop 127 t24591 t24606))
(.right true 220312500000000000000000000
(.stop 127 t24591 t24609)
(.stop 127 t24591 t24608)))
(.right true 220312500000000000000000000
(.stop 191 t24594 t24611)
(.left true 220312500000000000000000000
(.stop 159 t24605 t24610)
(.stop 159 t24604 t24610)))))))
(.right false 566250000000000000000000000
(.left true 176250000000000000000000000
(.right true 176250000000000000000000000
(.left false 875000000000000000000000000
(.right true 102812500000000000000000000
(.stop 63 t24599 t24583)
(.stop 95 t24599 t24582))
(.right true 102812500000000000000000000
(.stop 63 t24601 t24583)
(.stop 95 t24601 t24582)))
(.left true 102812500000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t24621 t24569)
(.stop 95 t24621 t24570))
(.right false 471875000000000000000000000
(.stop 159 t24620 t24569)
(.stop 159 t24620 t24570))))
(.right true 176250000000000000000000000
(.left false 875000000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t24598 t24583)
(.stop 127 t24598 t24582))
(.right true 102812500000000000000000000
(.stop 95 t24600 t24583)
(.stop 127 t24600 t24582)))
(.right false 471875000000000000000000000
(.left false 875000000000000000000000000
(.left true 220312500000000000000000000
(.stop 95 t24617 t24569)
(.stop 127 t24616 t24569))
(.left true 220312500000000000000000000
(.stop 95 t24619 t24569)
(.stop 127 t24618 t24569)))
(.left false 875000000000000000000000000
(.right true 220312500000000000000000000
(.stop 95 t24598 t24603)
(.stop 127 t24598 t24602))
(.right true 220312500000000000000000000
(.stop 95 t24600 t24603)
(.stop 127 t24600 t24602))))))
(.left true 176250000000000000000000000
(.right true 176250000000000000000000000
(.left false 875000000000000000000000000
(.stop 127 t24599 t24573)
(.stop 127 t24601 t24573))
(.left true 102812500000000000000000000
(.right false 660625000000000000000000000
(.stop 95 t24621 t24576)
(.stop 95 t24621 t24577))
(.left false 875000000000000000000000000
(.stop 127 t24622 t24572)
(.stop 127 t24623 t24572))))
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t24598 t24587)
(.stop 95 t24600 t24587))
(.left false 875000000000000000000000000
(.stop 95 t24598 t24586)
(.stop 95 t24600 t24586)))
(.left false 875000000000000000000000000
(.right true 220312500000000000000000000
(.stop 159 t24598 t24611)
(.left true 220312500000000000000000000
(.stop 159 t24617 t24610)
(.stop 159 t24616 t24610)))
(.right true 220312500000000000000000000
(.stop 159 t24600 t24611)
(.left true 220312500000000000000000000
(.stop 127 t24619 t24610)
(.stop 159 t24618 t24610))))))))))

theorem tree11_ok : Route.test 92 359 62339938942785 tree11 x1 y1 = true := by
  decide +kernel

def tree10 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 377500000000000000000000000
(.left false 250000000000000000000000000
(.right false 188750000000000000000000000
(.left false 125000000000000000000000000
(.stop 63 t24552 t24624)
(.stop 63 t24554 t24624))
(.right false 283125000000000000000000000
(.left false 125000000000000000000000000
(.stop 63 t24552 t24625)
(.stop 63 t24554 t24625))
(.left false 125000000000000000000000000
(.stop 63 t24552 t24626)
(.stop 127 t24554 t24626))))
(.right false 188750000000000000000000000
(.left false 375000000000000000000000000
(.right false 94375000000000000000000000
(.stop 63 t24557 t24627)
(.stop 95 t24557 t24628))
(.right false 94375000000000000000000000
(.stop 95 t24558 t24627)
(.left true 176250000000000000000000000
(.stop 63 t24566 t24628)
(.stop 95 t24565 t24628))))
(.left false 375000000000000000000000000
(.right false 283125000000000000000000000
(.left true 176250000000000000000000000
(.stop 63 t24562 t24625)
(.stop 95 t24561 t24625))
(.left true 176250000000000000000000000
(.stop 95 t24562 t24626)
(.left false 312500000000000000000000000
(.stop 95 t24584 t24626)
(.stop 95 t24585 t24626))))
(.right false 283125000000000000000000000
(.left true 176250000000000000000000000
(.stop 95 t24566 t24625)
(.right false 235937500000000000000000000
(.stop 95 t24565 t24629)
(.stop 95 t24565 t24630)))
(.left true 176250000000000000000000000
(.stop 127 t24566 t24626)
(.left false 437500000000000000000000000
(.stop 127 t24580 t24626)
(.stop 127 t24581 t24626)))))))
(.right false 566250000000000000000000000
(.left false 250000000000000000000000000
(.left false 125000000000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t24552 t24631)
(.stop 95 t24552 t24632))
(.right false 471875000000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t24574 t24631)
(.stop 127 t24575 t24631))
(.left false 187500000000000000000000000
(.stop 95 t24574 t24632)
(.left true 176250000000000000000000000
(.stop 95 t24634 t24632)
(.stop 95 t24633 t24632)))))
(.left false 375000000000000000000000000
(.right false 471875000000000000000000000
(.left true 176250000000000000000000000
(.left true 102812500000000000000000000
(.stop 95 t24636 t24631)
(.stop 95 t24635 t24631))
(.left false 312500000000000000000000000
(.stop 95 t24584 t24631)
(.stop 127 t24585 t24631)))
(.left true 176250000000000000000000000
(.left true 102812500000000000000000000
(.stop 95 t24636 t24632)
(.stop 127 t24635 t24632))
(.left false 312500000000000000000000000
(.stop 127 t24584 t24632)
(.stop 127 t24585 t24632))))
(.right false 471875000000000000000000000
(.left true 176250000000000000000000000
(.left true 102812500000000000000000000
(.stop 95 t24589 t24631)
(.stop 95 t24588 t24631))
(.left false 437500000000000000000000000
(.stop 127 t24580 t24631)
(.right false 424687500000000000000000000
(.stop 127 t24581 t24637)
(.stop 127 t24581 t24638))))
(.left true 176250000000000000000000000
(.left true 102812500000000000000000000
(.stop 95 t24589 t24632)
(.stop 127 t24588 t24632))
(.left false 437500000000000000000000000
(.stop 159 t24580 t24632)
(.left true 220312500000000000000000000
(.stop 127 t24640 t24632)
(.stop 159 t24639 t24632)))))))
(.left false 250000000000000000000000000
(.left false 125000000000000000000000000
(.right false 660625000000000000000000000
(.stop 127 t24552 t24641)
(.left false 62500000000000000000000000
(.stop 95 t24642 t24643)
(.stop 95 t24644 t24643)))
(.right false 660625000000000000000000000
(.left false 187500000000000000000000000
(.stop 127 t24574 t24641)
(.left true 176250000000000000000000000
(.stop 95 t24634 t24641)
(.stop 127 t24633 t24641)))
(.left false 187500000000000000000000000
(.stop 127 t24574 t24643)
(.left true 176250000000000000000000000
(.stop 95 t24634 t24643)
(.stop 127 t24633 t24643)))))
(.left false 375000000000000000000000000
(.left true 176250000000000000000000000
(.right false 660625000000000000000000000
(.left true 102812500000000000000000000
(.stop 95 t24636 t24641)
(.stop 159 t24635 t24641))
(.left true 102812500000000000000000000
(.stop 95 t24636 t24643)
(.left false 312500000000000000000000000
(.stop 95 t24645 t24643)
(.stop 95 t24646 t24643))))
(.left false 312500000000000000000000000
(.right false 660625000000000000000000000
(.stop 127 t24584 t24641)
(.stop 127 t24584 t24643))
(.right false 660625000000000000000000000
(.stop 159 t24585 t24641)
(.stop 127 t24585 t24643))))
(.left true 176250000000000000000000000
(.right false 660625000000000000000000000
(.left true 102812500000000000000000000
(.stop 95 t24589 t24641)
(.stop 127 t24588 t24641))
(.left true 102812500000000000000000000
(.stop 95 t24589 t24643)
(.stop 127 t24588 t24643)))
(.right false 660625000000000000000000000
(.left false 437500000000000000000000000
(.stop 159 t24580 t24641)
(.stop 159 t24581 t24641))
(.left false 437500000000000000000000000
(.stop 159 t24580 t24643)
(.stop 159 t24581 t24643))))))))
(.right false 377500000000000000000000000
(.left false 750000000000000000000000000
(.right false 188750000000000000000000000
(.left false 625000000000000000000000000
(.right false 94375000000000000000000000
(.left true 176250000000000000000000000
(.stop 63 t24592 t24627)
(.stop 95 t24591 t24627))
(.left true 176250000000000000000000000
(.stop 63 t24592 t24628)
(.stop 95 t24591 t24628)))
(.right false 94375000000000000000000000
(.left true 176250000000000000000000000
(.stop 63 t24595 t24627)
(.stop 95 t24594 t24627))
(.left true 176250000000000000000000000
(.stop 95 t24595 t24628)
(.right false 141562500000000000000000000
(.stop 95 t24594 t24647)
(.stop 95 t24594 t24648)))))
(.right false 283125000000000000000000000
(.left false 625000000000000000000000000
(.left true 176250000000000000000000000
(.stop 95 t24592 t24625)
(.right false 235937500000000000000000000
(.stop 95 t24591 t24629)
(.stop 127 t24591 t24630)))
(.left true 176250000000000000000000000
(.stop 95 t24595 t24625)
(.right false 235937500000000000000000000
(.stop 95 t24594 t24629)
(.stop 127 t24594 t24630))))
(.left true 176250000000000000000000000
(.left false 625000000000000000000000000
(.left true 102812500000000000000000000
(.stop 95 t24614 t24626)
(.stop 95 t24612 t24626))
(.left true 102812500000000000000000000
(.stop 95 t24615 t24626)
(.stop 95 t24613 t24626)))
(.left false 625000000000000000000000000
(.right false 330312500000000000000000000
(.stop 127 t24591 t24649)
(.left false 562500000000000000000000000
(.stop 127 t24650 t24651)
(.stop 127 t24652 t24651)))
(.right false 330312500000000000000000000
(.stop 159 t24594 t24649)
(.left true 220312500000000000000000000
(.stop 127 t24605 t24651)
(.stop 159 t24604 t24651)))))))
(.right false 188750000000000000000000000
(.left false 875000000000000000000000000
(.right false 94375000000000000000000000
(.left true 176250000000000000000000000
(.stop 63 t24599 t24627)
(.stop 95 t24598 t24627))
(.left true 176250000000000000000000000
(.stop 95 t24599 t24628)
(.right false 141562500000000000000000000
(.stop 95 t24598 t24647)
(.stop 95 t24598 t24648))))
(.right false 94375000000000000000000000
(.left true 176250000000000000000000000
(.stop 63 t24601 t24627)
(.stop 95 t24600 t24627))
(.left true 176250000000000000000000000
(.stop 95 t24601 t24628)
(.right false 141562500000000000000000000
(.stop 95 t24600 t24647)
(.stop 95 t24600 t24648)))))
(.right false 283125000000000000000000000
(.left true 176250000000000000000000000
(.left false 875000000000000000000000000
(.stop 127 t24599 t24625)
(.left true 102812500000000000000000000
(.stop 63 t24653 t24625)
(.stop 95 t24623 t24625)))
(.left false 875000000000000000000000000
(.right false 235937500000000000000000000
(.stop 127 t24598 t24629)
(.stop 127 t24598 t24630))
(.right false 235937500000000000000000000
(.stop 127 t24600 t24629)
(.stop 127 t24600 t24630))))
(.left true 176250000000000000000000000
(.left false 875000000000000000000000000
(.left true 102812500000000000000000000
(.stop 95 t24654 t24626)
(.stop 95 t24622 t24626))
(.left true 102812500000000000000000000
(.stop 95 t24653 t24626)
(.stop 95 t24623 t24626)))
(.left false 875000000000000000000000000
(.right false 330312500000000000000000000
(.left true 220312500000000000000000000
(.stop 127 t24617 t24649)
(.stop 127 t24616 t24649))
(.left true 220312500000000000000000000
(.stop 127 t24617 t24651)
(.stop 159 t24616 t24651)))
(.right false 330312500000000000000000000
(.left true 220312500000000000000000000
(.stop 127 t24619 t24649)
(.stop 127 t24618 t24649))
(.left true 220312500000000000000000000
(.stop 127 t24619 t24651)
(.stop 159 t24618 t24651))))))))
(.left false 750000000000000000000000000
(.right false 566250000000000000000000000
(.left true 176250000000000000000000000
(.right false 471875000000000000000000000
(.left false 625000000000000000000000000
(.left true 102812500000000000000000000
(.stop 95 t24614 t24631)
(.stop 127 t24612 t24631))
(.left true 102812500000000000000000000
(.stop 95 t24615 t24631)
(.stop 95 t24613 t24631)))
(.left false 625000000000000000000000000
(.left true 102812500000000000000000000
(.stop 95 t24614 t24632)
(.stop 127 t24612 t24632))
(.left true 102812500000000000000000000
(.stop 95 t24615 t24632)
(.stop 127 t24613 t24632))))
(.right false 471875000000000000000000000
(.left false 625000000000000000000000000
(.left true 220312500000000000000000000
(.stop 359 t24656 t24631)
(.right false 424687500000000000000000000
(.stop 159 t24655 t24637)
(.stop 159 t24655 t24638)))
(.left true 220312500000000000000000000
(.right false 424687500000000000000000000
(.stop 127 t24605 t24637)
(.stop 127 t24605 t24638))
(.right false 424687500000000000000000000
(.stop 159 t24604 t24637)
(.stop 159 t24604 t24638))))
(.left false 625000000000000000000000000
(.left true 220312500000000000000000000
(.stop 191 t24656 t24632)
(.left false 562500000000000000000000000
(.stop 159 t24657 t24632)
(.stop 159 t24658 t24632)))
(.left true 220312500000000000000000000
(.stop 159 t24605 t24632)
(.right false 519062500000000000000000000
(.stop 159 t24604 t24659)
(.stop 159 t24604 t24660))))))
(.left true 176250000000000000000000000
(.left true 102812500000000000000000000
(.right false 660625000000000000000000000
(.left false 625000000000000000000000000
(.stop 95 t24614 t24641)
(.stop 95 t24615 t24641))
(.left false 625000000000000000000000000
(.stop 95 t24614 t24643)
(.stop 95 t24615 t24643)))
(.left false 625000000000000000000000000
(.right false 660625000000000000000000000
(.stop 127 t24612 t24641)
(.stop 127 t24612 t24643))
(.right false 660625000000000000000000000
(.stop 127 t24613 t24641)
(.stop 127 t24613 t24643))))
(.left false 625000000000000000000000000
(.right false 660625000000000000000000000
(.left true 220312500000000000000000000
(.stop 159 t24656 t24641)
(.stop 191 t24655 t24641))
(.left true 220312500000000000000000000
(.stop 159 t24656 t24643)
(.stop 159 t24655 t24643)))
(.right false 660625000000000000000000000
(.left true 220312500000000000000000000
(.stop 159 t24605 t24641)
(.stop 159 t24604 t24641))
(.left true 220312500000000000000000000
(.stop 159 t24605 t24643)
(.stop 159 t24604 t24643))))))
(.right false 566250000000000000000000000
(.left true 176250000000000000000000000
(.right false 471875000000000000000000000
(.left false 875000000000000000000000000
(.left true 102812500000000000000000000
(.stop 95 t24654 t24631)
(.stop 95 t24622 t24631))
(.left true 102812500000000000000000000
(.stop 95 t24653 t24631)
(.stop 95 t24623 t24631)))
(.left true 102812500000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t24654 t24632)
(.stop 95 t24653 t24632))
(.left false 875000000000000000000000000
(.stop 127 t24622 t24632)
(.stop 127 t24623 t24632))))
(.right false 471875000000000000000000000
(.left false 875000000000000000000000000
(.left true 220312500000000000000000000
(.stop 319 t24617 t24631)
(.right false 424687500000000000000000000
(.stop 159 t24616 t24637)
(.stop 159 t24616 t24638)))
(.left true 220312500000000000000000000
(.stop 191 t24619 t24631)
(.right false 424687500000000000000000000
(.stop 159 t24618 t24637)
(.stop 159 t24618 t24638))))
(.left false 875000000000000000000000000
(.left true 220312500000000000000000000
(.stop 159 t24617 t24632)
(.stop 255 t24616 t24632))
(.left true 220312500000000000000000000
(.stop 159 t24619 t24632)
(.stop 191 t24618 t24632)))))
(.left true 176250000000000000000000000
(.left true 102812500000000000000000000
(.right false 660625000000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t24654 t24641)
(.stop 95 t24653 t24641))
(.left false 875000000000000000000000000
(.stop 95 t24654 t24643)
(.stop 127 t24653 t24643)))
(.left false 875000000000000000000000000
(.right false 660625000000000000000000000
(.stop 127 t24622 t24641)
(.stop 127 t24622 t24643))
(.right false 660625000000000000000000000
(.stop 127 t24623 t24641)
(.stop 127 t24623 t24643))))
(.left false 875000000000000000000000000
(.right false 660625000000000000000000000
(.left true 220312500000000000000000000
(.stop 159 t24617 t24641)
(.stop 159 t24616 t24641))
(.left true 220312500000000000000000000
(.stop 127 t24617 t24643)
(.stop 127 t24616 t24643)))
(.right false 660625000000000000000000000
(.left true 220312500000000000000000000
(.stop 159 t24619 t24641)
(.stop 159 t24618 t24641))
(.left true 220312500000000000000000000
(.stop 127 t24619 t24643)
(.stop 127 t24618 t24643)))))))))

theorem tree10_ok : Route.test 92 359 62339938942785 tree10 x1 y0 = true := by
  decide +kernel

def tree01 : Route gx gy :=
(.left false 500000000000000000000000000
(.left true 1426250000000000000000000000
(.left false 250000000000000000000000000
(.right false 377500000000000000000000000
(.left true 532812500000000000000000000
(.right false 188750000000000000000000000
(.left false 125000000000000000000000000
(.stop 95 t24661 t24551)
(.left true 309453125000000000000000000
(.stop 63 t24662 t24551)
(.stop 63 t24663 t24551)))
(.left false 125000000000000000000000000
(.left true 309453125000000000000000000
(.right false 283125000000000000000000000
(.stop 63 t24664 t24555)
(.stop 63 t24664 t24556))
(.left true 402519531250000000000000000
(.stop 63 t24665 t24553)
(.stop 63 t24666 t24553)))
(.left true 309453125000000000000000000
(.right false 283125000000000000000000000
(.stop 63 t24662 t24555)
(.left false 187500000000000000000000000
(.stop 63 t24667 t24556)
(.stop 95 t24668 t24556)))
(.left true 402519531250000000000000000
(.right false 283125000000000000000000000
(.stop 63 t24669 t24555)
(.stop 95 t24669 t24556))
(.right false 283125000000000000000000000
(.stop 63 t24670 t24555)
(.stop 63 t24670 t24556))))))
(.left true 905078125000000000000000000
(.left false 125000000000000000000000000
(.right false 188750000000000000000000000
(.stop 47 t24671 t24551)
(.stop 47 t24671 t24553))
(.right false 188750000000000000000000000
(.stop 47 t24672 t24551)
(.left true 700332031250000000000000000
(.stop 47 t24673 t24553)
(.stop 47 t24674 t24553))))
(.left false 125000000000000000000000000
(.stop 31 t24675 t24676)
(.stop 47 t24677 t24676))))
(.left true 532812500000000000000000000
(.right false 566250000000000000000000000
(.left false 125000000000000000000000000
(.left true 309453125000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t24664 t24567)
(.right true 176250000000000000000000000
(.stop 63 t24664 t24579)
(.stop 95 t24664 t24570)))
(.left true 402519531250000000000000000
(.right false 471875000000000000000000000
(.stop 63 t24665 t24567)
(.stop 95 t24665 t24568))
(.right false 471875000000000000000000000
(.stop 63 t24666 t24567)
(.stop 63 t24666 t24568))))
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.right false 471875000000000000000000000
(.stop 63 t24662 t24578)
(.stop 95 t24662 t24579))
(.right false 471875000000000000000000000
(.stop 127 t24662 t24569)
(.left false 187500000000000000000000000
(.stop 95 t24667 t24570)
(.stop 95 t24668 t24570))))
(.left true 402519531250000000000000000
(.right false 471875000000000000000000000
(.left false 187500000000000000000000000
(.stop 63 t24678 t24567)
(.stop 95 t24679 t24567))
(.left false 187500000000000000000000000
(.stop 95 t24678 t24568)
(.right true 176250000000000000000000000
(.stop 63 t24679 t24579)
(.stop 95 t24679 t24570))))
(.right false 471875000000000000000000000
(.left false 187500000000000000000000000
(.stop 63 t24680 t24567)
(.stop 63 t24681 t24567))
(.left false 187500000000000000000000000
(.stop 63 t24680 t24568)
(.stop 95 t24681 t24568))))))
(.left false 125000000000000000000000000
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.stop 95 t24664 t24573)
(.right false 660625000000000000000000000
(.stop 95 t24664 t24576)
(.stop 95 t24664 t24577)))
(.left true 402519531250000000000000000
(.right true 176250000000000000000000000
(.stop 63 t24665 t24573)
(.right false 660625000000000000000000000
(.stop 95 t24665 t24576)
(.stop 95 t24665 t24577)))
(.right false 660625000000000000000000000
(.stop 95 t24666 t24682)
(.right true 176250000000000000000000000
(.stop 63 t24666 t24683)
(.stop 95 t24666 t24577)))))
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t24667 t24573)
(.stop 95 t24668 t24573))
(.left false 187500000000000000000000000
(.right false 660625000000000000000000000
(.stop 95 t24667 t24576)
(.stop 95 t24667 t24577))
(.right false 660625000000000000000000000
(.stop 95 t24668 t24576)
(.stop 127 t24668 t24577))))
(.left true 402519531250000000000000000
(.right true 176250000000000000000000000
(.left false 187500000000000000000000000
(.stop 63 t24678 t24573)
(.stop 95 t24679 t24573))
(.left false 187500000000000000000000000
(.right false 660625000000000000000000000
(.stop 95 t24678 t24576)
(.stop 95 t24678 t24577))
(.right false 660625000000000000000000000
(.stop 95 t24679 t24576)
(.stop 95 t24679 t24577))))
(.left false 187500000000000000000000000
(.right false 660625000000000000000000000
(.stop 95 t24680 t24682)
(.right true 176250000000000000000000000
(.stop 63 t24680 t24683)
(.stop 95 t24680 t24577)))
(.right true 176250000000000000000000000
(.stop 63 t24681 t24573)
(.right false 660625000000000000000000000
(.stop 95 t24681 t24576)
(.stop 95 t24681 t24577))))))))
(.left true 905078125000000000000000000
(.right false 566250000000000000000000000
(.left false 125000000000000000000000000
(.left true 700332031250000000000000000
(.stop 47 t24684 t24685)
(.stop 47 t24686 t24685))
(.left true 700332031250000000000000000
(.left false 187500000000000000000000000
(.stop 47 t24687 t24685)
(.stop 63 t24688 t24685))
(.stop 47 t24674 t24685)))
(.left false 125000000000000000000000000
(.left true 700332031250000000000000000
(.stop 95 t24684 t24689)
(.stop 47 t24686 t24689))
(.left true 700332031250000000000000000
(.left false 187500000000000000000000000
(.stop 63 t24687 t24689)
(.right false 660625000000000000000000000
(.stop 63 t24688 t24682)
(.stop 63 t24688 t24690)))
(.stop 47 t24674 t24689))))
(.left false 125000000000000000000000000
(.right false 566250000000000000000000000
(.stop 47 t24675 t24685)
(.stop 47 t24675 t24689))
(.right false 566250000000000000000000000
(.stop 47 t24677 t24685)
(.stop 47 t24677 t24689))))))
(.left true 532812500000000000000000000
(.right false 377500000000000000000000000
(.left false 375000000000000000000000000
(.right false 188750000000000000000000000
(.left true 309453125000000000000000000
(.stop 95 t24691 t24551)
(.left true 402519531250000000000000000
(.stop 95 t24692 t24551)
(.stop 63 t24693 t24551)))
(.left true 309453125000000000000000000
(.right false 283125000000000000000000000
(.left false 312500000000000000000000000
(.stop 63 t24694 t24555)
(.stop 95 t24695 t24555))
(.right true 176250000000000000000000000
(.stop 95 t24691 t24564)
(.left false 312500000000000000000000000
(.stop 95 t24694 t24563)
(.stop 95 t24695 t24563))))
(.right false 283125000000000000000000000
(.left true 402519531250000000000000000
(.left false 312500000000000000000000000
(.stop 63 t24696 t24555)
(.stop 95 t24697 t24555))
(.stop 127 t24693 t24555))
(.left true 402519531250000000000000000
(.left false 312500000000000000000000000
(.stop 95 t24696 t24556)
(.stop 127 t24697 t24556))
(.left false 312500000000000000000000000
(.stop 63 t24698 t24556)
(.stop 95 t24699 t24556))))))
(.right false 188750000000000000000000000
(.left true 309453125000000000000000000
(.right false 94375000000000000000000000
(.stop 95 t24700 t24559)
(.stop 95 t24700 t24560))
(.left true 402519531250000000000000000
(.right false 94375000000000000000000000
(.stop 63 t24701 t24559)
(.left false 437500000000000000000000000
(.stop 63 t24702 t24560)
(.stop 95 t24703 t24560)))
(.left false 437500000000000000000000000
(.stop 63 t24704 t24551)
(.stop 127 t24705 t24551))))
(.left true 309453125000000000000000000
(.right false 283125000000000000000000000
(.right true 176250000000000000000000000
(.stop 95 t24700 t24597)
(.left false 437500000000000000000000000
(.stop 95 t24706 t24596)
(.stop 95 t24707 t24596)))
(.right true 176250000000000000000000000
(.stop 191 t24700 t24564)
(.left false 437500000000000000000000000
(.stop 95 t24706 t24563)
(.stop 127 t24707 t24563))))
(.right false 283125000000000000000000000
(.left true 402519531250000000000000000
(.left false 437500000000000000000000000
(.stop 95 t24702 t24555)
(.right true 176250000000000000000000000
(.stop 95 t24703 t24597)
(.stop 95 t24703 t24596)))
(.left false 437500000000000000000000000
(.stop 95 t24704 t24555)
(.right true 176250000000000000000000000
(.stop 95 t24705 t24597)
(.stop 95 t24705 t24596))))
(.left true 402519531250000000000000000
(.right true 176250000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t24702 t24564)
(.stop 95 t24703 t24564))
(.left false 437500000000000000000000000
(.stop 95 t24702 t24563)
(.stop 127 t24703 t24563)))
(.left false 437500000000000000000000000
(.right true 176250000000000000000000000
(.stop 63 t24704 t24564)
(.stop 95 t24704 t24563))
(.right true 176250000000000000000000000
(.stop 95 t24705 t24564)
(.stop 127 t24705 t24563))))))))
(.left false 375000000000000000000000000
(.right false 566250000000000000000000000
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.right false 471875000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t24694 t24578)
(.stop 95 t24695 t24578))
(.left false 312500000000000000000000000
(.stop 95 t24694 t24579)
(.stop 95 t24695 t24579)))
(.right false 471875000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t24694 t24569)
(.stop 127 t24695 t24569))
(.left false 312500000000000000000000000
(.stop 127 t24694 t24570)
(.stop 127 t24695 t24570))))
(.left true 402519531250000000000000000
(.right true 176250000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t24696 t24571)
(.right false 471875000000000000000000000
(.stop 95 t24697 t24578)
(.stop 95 t24697 t24579)))
(.left false 312500000000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t24696 t24569)
(.stop 95 t24696 t24570))
(.right false 471875000000000000000000000
(.stop 95 t24697 t24569)
(.stop 159 t24697 t24570))))
(.left false 312500000000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t24698 t24567)
(.right true 176250000000000000000000000
(.stop 63 t24698 t24579)
(.stop 95 t24698 t24570)))
(.right false 471875000000000000000000000
(.right true 176250000000000000000000000
(.stop 63 t24699 t24578)
(.stop 95 t24699 t24569))
(.right true 176250000000000000000000000
(.stop 95 t24699 t24579)
(.left true 463012695312500000000000000
(.stop 95 t24708 t24570)
(.stop 95 t24709 t24570)))))))
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t24691 t24587)
(.left false 312500000000000000000000000
(.stop 95 t24694 t24586)
(.stop 95 t24695 t24586)))
(.left false 312500000000000000000000000
(.right false 660625000000000000000000000
(.stop 127 t24694 t24576)
(.stop 159 t24694 t24577))
(.right false 660625000000000000000000000
(.right true 220312500000000000000000000
(.stop 127 t24695 t24607)
(.stop 127 t24695 t24606))
(.right true 220312500000000000000000000
(.stop 127 t24695 t24609)
(.stop 159 t24695 t24608)))))
(.left false 312500000000000000000000000
(.left true 402519531250000000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.stop 63 t24696 t24587)
(.stop 95 t24696 t24586))
(.right false 660625000000000000000000000
(.stop 127 t24696 t24576)
(.left true 351333007812500000000000000
(.stop 127 t24710 t24577)
(.stop 127 t24711 t24577))))
(.right true 176250000000000000000000000
(.stop 95 t24698 t24573)
(.right false 660625000000000000000000000
(.stop 159 t24698 t24576)
(.left true 463012695312500000000000000
(.stop 95 t24712 t24577)
(.stop 95 t24713 t24577)))))
(.right true 176250000000000000000000000
(.left true 402519531250000000000000000
(.right true 102812500000000000000000000
(.stop 63 t24697 t24587)
(.stop 95 t24697 t24586))
(.right false 660625000000000000000000000
(.stop 95 t24699 t24718)
(.stop 95 t24699 t24683)))
(.left true 402519531250000000000000000
(.right false 660625000000000000000000000
(.left true 351333007812500000000000000
(.stop 127 t24714 t24576)
(.stop 127 t24715 t24576))
(.left true 351333007812500000000000000
(.stop 127 t24714 t24577)
(.left false 343750000000000000000000000
(.stop 127 t24716 t24577)
(.stop 127 t24717 t24577))))
(.right false 660625000000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t24708 t24576)
(.stop 95 t24709 t24576))
(.left true 463012695312500000000000000
(.stop 127 t24708 t24577)
(.stop 95 t24709 t24577))))))))
(.right false 566250000000000000000000000
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t24700 t24583)
(.right false 471875000000000000000000000
(.stop 95 t24700 t24719)
(.stop 127 t24700 t24720)))
(.right false 471875000000000000000000000
(.left false 437500000000000000000000000
(.stop 127 t24706 t24569)
(.stop 127 t24707 t24569))
(.left false 437500000000000000000000000
(.stop 159 t24706 t24570)
(.right true 220312500000000000000000000
(.stop 127 t24707 t24603)
(.stop 127 t24707 t24602)))))
(.right true 176250000000000000000000000
(.left true 402519531250000000000000000
(.right true 102812500000000000000000000
(.left false 437500000000000000000000000
(.stop 63 t24702 t24583)
(.stop 95 t24703 t24583))
(.right false 471875000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t24702 t24719)
(.stop 95 t24703 t24719))
(.left false 437500000000000000000000000
(.stop 95 t24702 t24720)
(.stop 95 t24703 t24720))))
(.left false 437500000000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t24704 t24578)
(.stop 95 t24704 t24579))
(.right false 471875000000000000000000000
(.stop 95 t24705 t24578)
(.right true 102812500000000000000000000
(.stop 63 t24705 t24729)
(.stop 95 t24705 t24720)))))
(.left true 402519531250000000000000000
(.right false 471875000000000000000000000
(.left false 437500000000000000000000000
(.stop 159 t24702 t24569)
(.left true 351333007812500000000000000
(.stop 127 t24721 t24569)
(.stop 127 t24722 t24569)))
(.left false 437500000000000000000000000
(.left true 351333007812500000000000000
(.stop 127 t24723 t24570)
(.stop 127 t24724 t24570))
(.left true 351333007812500000000000000
(.stop 127 t24721 t24570)
(.stop 159 t24722 t24570))))
(.right false 471875000000000000000000000
(.left false 437500000000000000000000000
(.stop 127 t24704 t24569)
(.left true 463012695312500000000000000
(.stop 127 t24725 t24569)
(.stop 95 t24726 t24569)))
(.left false 437500000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t24727 t24570)
(.stop 95 t24728 t24570))
(.left true 463012695312500000000000000
(.stop 159 t24725 t24570)
(.stop 127 t24726 t24570)))))))
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t24700 t24587)
(.right false 660625000000000000000000000
(.stop 127 t24700 t24730)
(.stop 127 t24700 t24731)))
(.left false 437500000000000000000000000
(.right false 660625000000000000000000000
(.right true 220312500000000000000000000
(.stop 127 t24706 t24607)
(.stop 159 t24706 t24606))
(.right true 220312500000000000000000000
(.stop 127 t24706 t24609)
(.stop 159 t24706 t24608)))
(.right false 660625000000000000000000000
(.right true 220312500000000000000000000
(.stop 127 t24707 t24607)
(.stop 159 t24707 t24606))
(.right true 220312500000000000000000000
(.stop 127 t24707 t24609)
(.stop 159 t24707 t24608)))))
(.right true 176250000000000000000000000
(.left true 402519531250000000000000000
(.right true 102812500000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t24702 t24587)
(.stop 95 t24703 t24587))
(.left false 437500000000000000000000000
(.right false 660625000000000000000000000
(.stop 95 t24702 t24730)
(.stop 95 t24702 t24731))
(.right false 660625000000000000000000000
(.stop 95 t24703 t24730)
(.stop 95 t24703 t24731))))
(.left false 437500000000000000000000000
(.right true 102812500000000000000000000
(.stop 63 t24704 t24587)
(.right false 660625000000000000000000000
(.stop 95 t24704 t24730)
(.stop 95 t24704 t24731)))
(.right true 102812500000000000000000000
(.stop 95 t24705 t24587)
(.right false 660625000000000000000000000
(.stop 95 t24705 t24730)
(.stop 95 t24705 t24731)))))
(.left true 402519531250000000000000000
(.left false 437500000000000000000000000
(.right false 660625000000000000000000000
(.left true 351333007812500000000000000
(.stop 127 t24723 t24576)
(.right true 220312500000000000000000000
(.stop 127 t24724 t24607)
(.stop 127 t24724 t24606)))
(.left true 351333007812500000000000000
(.stop 191 t24723 t24577)
(.right true 220312500000000000000000000
(.stop 127 t24724 t24609)
(.stop 159 t24724 t24608))))
(.right false 660625000000000000000000000
(.right true 220312500000000000000000000
(.stop 255 t24703 t24607)
(.left true 351333007812500000000000000
(.stop 127 t24721 t24606)
(.stop 159 t24722 t24606)))
(.right true 220312500000000000000000000
(.left true 351333007812500000000000000
(.stop 127 t24721 t24609)
(.stop 127 t24722 t24609))
(.left true 351333007812500000000000000
(.stop 127 t24721 t24608)
(.stop 191 t24722 t24608)))))
(.left false 437500000000000000000000000
(.right false 660625000000000000000000000
(.left true 463012695312500000000000000
(.stop 159 t24727 t24576)
(.stop 127 t24728 t24576))
(.left true 463012695312500000000000000
(.left false 406250000000000000000000000
(.stop 127 t24732 t24577)
(.stop 159 t24733 t24577))
(.left false 406250000000000000000000000
(.stop 95 t24734 t24577)
(.stop 127 t24735 t24577))))
(.right false 660625000000000000000000000
(.left true 463012695312500000000000000
(.right true 220312500000000000000000000
(.stop 127 t24725 t24607)
(.stop 159 t24725 t24606))
(.left false 468750000000000000000000000
(.stop 127 t24736 t24576)
(.stop 127 t24737 t24576)))
(.left true 463012695312500000000000000
(.right true 220312500000000000000000000
(.stop 127 t24725 t24609)
(.stop 255 t24725 t24608))
(.right true 220312500000000000000000000
(.stop 127 t24726 t24609)
(.stop 191 t24726 t24608)))))))))))
(.right false 377500000000000000000000000
(.left true 905078125000000000000000000
(.left false 375000000000000000000000000
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.stop 47 t24738 t24551)
(.stop 47 t24739 t24551))
(.left true 700332031250000000000000000
(.left false 312500000000000000000000000
(.stop 47 t24740 t24553)
(.stop 63 t24741 t24553))
(.stop 47 t24739 t24553)))
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.left false 437500000000000000000000000
(.stop 63 t24742 t24551)
(.stop 63 t24743 t24551))
(.stop 47 t24744 t24551))
(.left true 700332031250000000000000000
(.right false 283125000000000000000000000
(.left false 437500000000000000000000000
(.stop 63 t24742 t24555)
(.stop 63 t24743 t24555))
(.left false 437500000000000000000000000
(.stop 63 t24742 t24556)
(.stop 95 t24743 t24556)))
(.stop 63 t24744 t24553))))
(.left false 375000000000000000000000000
(.stop 47 t24745 t24676)
(.left true 1147050781250000000000000000
(.stop 47 t24746 t24676)
(.stop 31 t24747 t24676))))
(.left true 905078125000000000000000000
(.left false 375000000000000000000000000
(.right false 566250000000000000000000000
(.left true 700332031250000000000000000
(.left false 312500000000000000000000000
(.right false 471875000000000000000000000
(.stop 63 t24740 t24567)
(.stop 63 t24740 t24568))
(.right false 471875000000000000000000000
(.stop 63 t24741 t24567)
(.stop 95 t24741 t24568)))
(.stop 47 t24739 t24685))
(.left true 700332031250000000000000000
(.left false 312500000000000000000000000
(.right false 660625000000000000000000000
(.stop 95 t24740 t24682)
(.right true 176250000000000000000000000
(.stop 63 t24740 t24683)
(.stop 63 t24740 t24577)))
(.right true 176250000000000000000000000
(.stop 95 t24741 t24573)
(.right false 660625000000000000000000000
(.stop 95 t24741 t24576)
(.stop 95 t24741 t24577))))
(.left false 312500000000000000000000000
(.stop 47 t24748 t24689)
(.stop 63 t24749 t24689))))
(.right false 566250000000000000000000000
(.left true 700332031250000000000000000
(.left false 437500000000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t24742 t24567)
(.right true 176250000000000000000000000
(.stop 63 t24742 t24579)
(.stop 95 t24742 t24570)))
(.right true 176250000000000000000000000
(.right false 471875000000000000000000000
(.stop 63 t24743 t24578)
(.stop 95 t24743 t24579))
(.right false 471875000000000000000000000
(.stop 95 t24743 t24569)
(.left true 611918945312500000000000000
(.stop 95 t24750 t24570)
(.stop 63 t24751 t24570)))))
(.left false 437500000000000000000000000
(.stop 47 t24752 t24685)
(.stop 63 t24753 t24685)))
(.left true 700332031250000000000000000
(.left false 437500000000000000000000000
(.right true 176250000000000000000000000
(.right false 660625000000000000000000000
(.stop 63 t24742 t24718)
(.stop 95 t24742 t24683))
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t24754 t24576)
(.stop 63 t24755 t24576))
(.left true 611918945312500000000000000
(.stop 95 t24754 t24577)
(.stop 63 t24755 t24577))))
(.right true 176250000000000000000000000
(.right false 660625000000000000000000000
(.stop 95 t24743 t24718)
(.left true 611918945312500000000000000
(.stop 95 t24750 t24683)
(.stop 63 t24751 t24683)))
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t24750 t24576)
(.stop 63 t24751 t24576))
(.left true 611918945312500000000000000
(.stop 127 t24750 t24577)
(.stop 95 t24751 t24577)))))
(.left false 437500000000000000000000000
(.stop 63 t24752 t24689)
(.right true 176250000000000000000000000
(.stop 63 t24753 t24573)
(.stop 63 t24753 t24572))))))
(.left false 375000000000000000000000000
(.right false 566250000000000000000000000
(.stop 47 t24745 t24685)
(.stop 47 t24745 t24689))
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.stop 47 t24746 t24685)
(.stop 31 t24747 t24685))
(.left true 1147050781250000000000000000
(.stop 47 t24746 t24689)
(.stop 31 t24747 t24689))))))))
(.left true 2915312500000000000000000000
(.left false 250000000000000000000000000
(.left true 2096328125000000000000000000
(.right false 377500000000000000000000000
(.stop 31 t24756 t24676)
(.stop 31 t24756 t24757))
(.stop 23 t24758 t24759))
(.left true 2096328125000000000000000000
(.right false 377500000000000000000000000
(.stop 47 t24760 t24676)
(.left false 375000000000000000000000000
(.stop 23 t24761 t24757)
(.stop 31 t24762 t24757)))
(.right false 377500000000000000000000000
(.stop 23 t24763 t24676)
(.stop 23 t24763 t24757))))
(.left false 250000000000000000000000000
(.left true 3883203125000000000000000000
(.stop 23 t24764 t24759)
(.stop 15 t24765 t24759))
(.left true 3883203125000000000000000000
(.stop 23 t24766 t24759)
(.stop 15 t24767 t24759)))))
(.left true 1426250000000000000000000000
(.left false 750000000000000000000000000
(.left true 532812500000000000000000000
(.right false 377500000000000000000000000
(.right false 188750000000000000000000000
(.left false 625000000000000000000000000
(.left true 309453125000000000000000000
(.right false 94375000000000000000000000
(.stop 95 t24768 t24559)
(.left false 562500000000000000000000000
(.stop 95 t24769 t24560)
(.stop 95 t24770 t24560)))
(.left true 402519531250000000000000000
(.right false 94375000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t24771 t24559)
(.stop 95 t24772 t24559))
(.left false 562500000000000000000000000
(.stop 95 t24771 t24560)
(.right false 141562500000000000000000000
(.stop 95 t24772 t24773)
(.stop 95 t24772 t24774))))
(.right false 94375000000000000000000000
(.left false 562500000000000000000000000
(.stop 63 t24775 t24559)
(.stop 95 t24776 t24559))
(.left false 562500000000000000000000000
(.stop 95 t24775 t24560)
(.left true 463012695312500000000000000
(.stop 95 t24777 t24560)
(.stop 95 t24778 t24560))))))
(.left true 309453125000000000000000000
(.right false 94375000000000000000000000
(.stop 95 t24779 t24559)
(.right true 176250000000000000000000000
(.stop 95 t24779 t24781)
(.stop 127 t24779 t24780)))
(.right false 94375000000000000000000000
(.left true 402519531250000000000000000
(.left false 687500000000000000000000000
(.stop 95 t24782 t24559)
(.stop 95 t24783 t24559))
(.left false 687500000000000000000000000
(.stop 95 t24784 t24559)
(.left true 463012695312500000000000000
(.stop 95 t24785 t24559)
(.stop 95 t24786 t24559))))
(.left true 402519531250000000000000000
(.left false 687500000000000000000000000
(.right true 176250000000000000000000000
(.stop 95 t24782 t24781)
(.right false 141562500000000000000000000
(.stop 95 t24782 t24787)
(.stop 95 t24782 t24788)))
(.right true 176250000000000000000000000
(.right false 141562500000000000000000000
(.stop 95 t24783 t24789)
(.stop 95 t24783 t24790))
(.right false 141562500000000000000000000
(.stop 95 t24783 t24787)
(.stop 95 t24783 t24788))))
(.left false 687500000000000000000000000
(.left true 463012695312500000000000000
(.right false 141562500000000000000000000
(.stop 95 t24791 t24773)
(.stop 95 t24791 t24774))
(.right false 141562500000000000000000000
(.stop 95 t24792 t24773)
(.stop 95 t24792 t24774)))
(.left true 463012695312500000000000000
(.right false 141562500000000000000000000
(.stop 95 t24785 t24773)
(.right true 176250000000000000000000000
(.stop 95 t24785 t24790)
(.stop 95 t24785 t24788)))
(.right false 141562500000000000000000000
(.stop 95 t24786 t24773)
(.right true 176250000000000000000000000
(.stop 95 t24786 t24790)
(.stop 95 t24786 t24788)))))))))
(.left false 625000000000000000000000000
(.right false 283125000000000000000000000
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.stop 127 t24768 t24597)
(.right false 235937500000000000000000000
(.stop 95 t24768 t24793)
(.stop 127 t24768 t24794)))
(.left true 402519531250000000000000000
(.right true 176250000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t24771 t24597)
(.stop 127 t24772 t24597))
(.left false 562500000000000000000000000
(.stop 127 t24771 t24596)
(.right false 235937500000000000000000000
(.stop 95 t24772 t24793)
(.stop 127 t24772 t24794))))
(.left false 562500000000000000000000000
(.right true 176250000000000000000000000
(.stop 95 t24775 t24597)
(.stop 127 t24775 t24596))
(.right true 176250000000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t24777 t24597)
(.stop 95 t24778 t24597))
(.left true 463012695312500000000000000
(.stop 127 t24777 t24596)
(.stop 95 t24778 t24596))))))
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t24768 t24796)
(.stop 95 t24768 t24795))
(.left false 562500000000000000000000000
(.stop 127 t24769 t24563)
(.stop 127 t24770 t24563)))
(.left true 402519531250000000000000000
(.right true 176250000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t24771 t24564)
(.right true 102812500000000000000000000
(.stop 95 t24772 t24796)
(.stop 95 t24772 t24795)))
(.left false 562500000000000000000000000
(.right false 330312500000000000000000000
(.stop 127 t24771 t24797)
(.stop 127 t24771 t24798))
(.right false 330312500000000000000000000
(.stop 127 t24772 t24797)
(.stop 127 t24772 t24798))))
(.right true 176250000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t24775 t24564)
(.right true 102812500000000000000000000
(.stop 95 t24776 t24796)
(.stop 95 t24776 t24795)))
(.left false 562500000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t24799 t24563)
(.stop 95 t24800 t24563))
(.left true 463012695312500000000000000
(.stop 127 t24777 t24563)
(.stop 127 t24778 t24563)))))))
(.right false 283125000000000000000000000
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t24779 t24802)
(.stop 95 t24779 t24801))
(.right false 235937500000000000000000000
(.stop 95 t24779 t24793)
(.stop 127 t24779 t24794)))
(.left true 402519531250000000000000000
(.right true 176250000000000000000000000
(.left false 687500000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t24782 t24802)
(.stop 127 t24782 t24801))
(.right true 102812500000000000000000000
(.stop 95 t24783 t24802)
(.stop 127 t24783 t24801)))
(.left false 687500000000000000000000000
(.right false 235937500000000000000000000
(.stop 127 t24782 t24793)
(.stop 127 t24782 t24794))
(.right false 235937500000000000000000000
(.stop 127 t24783 t24793)
(.stop 127 t24783 t24794))))
(.right true 176250000000000000000000000
(.left false 687500000000000000000000000
(.left true 463012695312500000000000000
(.right true 102812500000000000000000000
(.stop 95 t24791 t24802)
(.stop 95 t24791 t24801))
(.stop 127 t24792 t24597))
(.left true 463012695312500000000000000
(.right true 102812500000000000000000000
(.stop 95 t24785 t24802)
(.stop 127 t24785 t24801))
(.right true 102812500000000000000000000
(.stop 95 t24786 t24802)
(.stop 127 t24786 t24801))))
(.left false 687500000000000000000000000
(.right false 235937500000000000000000000
(.stop 127 t24784 t24793)
(.stop 127 t24784 t24794))
(.right false 235937500000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t24785 t24793)
(.stop 127 t24786 t24793))
(.left true 463012695312500000000000000
(.stop 127 t24785 t24794)
(.stop 127 t24786 t24794)))))))
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t24779 t24796)
(.stop 127 t24779 t24795))
(.right false 330312500000000000000000000
(.stop 127 t24779 t24797)
(.stop 159 t24779 t24798)))
(.right true 176250000000000000000000000
(.left true 402519531250000000000000000
(.right true 102812500000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t24782 t24796)
(.stop 95 t24783 t24796))
(.left false 687500000000000000000000000
(.stop 127 t24782 t24795)
(.stop 127 t24783 t24795)))
(.left false 687500000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t24784 t24796)
(.stop 159 t24784 t24795))
(.right true 102812500000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t24785 t24796)
(.stop 95 t24786 t24796))
(.left true 463012695312500000000000000
(.stop 127 t24785 t24795)
(.stop 127 t24786 t24795)))))
(.left true 402519531250000000000000000
(.left false 687500000000000000000000000
(.right false 330312500000000000000000000
(.stop 127 t24782 t24797)
(.stop 159 t24782 t24798))
(.right false 330312500000000000000000000
(.stop 127 t24783 t24797)
(.stop 159 t24783 t24798)))
(.left false 687500000000000000000000000
(.left true 463012695312500000000000000
(.right false 330312500000000000000000000
(.stop 127 t24791 t24797)
(.stop 127 t24791 t24798))
(.right false 330312500000000000000000000
(.stop 127 t24792 t24797)
(.stop 127 t24792 t24798)))
(.left true 463012695312500000000000000
(.right false 330312500000000000000000000
(.stop 127 t24785 t24797)
(.stop 127 t24785 t24798))
(.right false 330312500000000000000000000
(.stop 127 t24786 t24797)
(.stop 127 t24786 t24798))))))))))
(.right false 566250000000000000000000000
(.left false 625000000000000000000000000
(.right true 176250000000000000000000000
(.left true 309453125000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t24768 t24583)
(.right false 471875000000000000000000000
(.stop 127 t24768 t24719)
(.stop 127 t24768 t24720)))
(.left true 402519531250000000000000000
(.right true 102812500000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t24771 t24583)
(.stop 127 t24772 t24583))
(.right false 471875000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t24771 t24719)
(.stop 127 t24772 t24719))
(.left false 562500000000000000000000000
(.stop 95 t24771 t24720)
(.stop 127 t24772 t24720))))
(.right true 102812500000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t24775 t24583)
(.right false 471875000000000000000000000
(.stop 95 t24776 t24812)
(.stop 95 t24776 t24729)))
(.right false 471875000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t24775 t24719)
(.stop 127 t24776 t24719))
(.left false 562500000000000000000000000
(.stop 95 t24775 t24720)
(.stop 127 t24776 t24720))))))
(.left true 309453125000000000000000000
(.right false 471875000000000000000000000
(.left false 562500000000000000000000000
(.stop 159 t24769 t24569)
(.stop 159 t24770 t24569))
(.right true 220312500000000000000000000
(.stop 255 t24768 t24603)
(.left false 562500000000000000000000000
(.stop 127 t24769 t24602)
(.stop 127 t24770 t24602))))
(.right false 471875000000000000000000000
(.left true 402519531250000000000000000
(.left false 562500000000000000000000000
(.left true 351333007812500000000000000
(.stop 127 t24803 t24569)
(.stop 127 t24804 t24569))
(.right true 220312500000000000000000000
(.stop 159 t24772 t24807)
(.right false 424687500000000000000000000
(.stop 127 t24772 t24805)
(.stop 159 t24772 t24806))))
(.left false 562500000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t24799 t24569)
(.stop 127 t24800 t24569))
(.left true 463012695312500000000000000
(.right false 424687500000000000000000000
(.stop 127 t24777 t24808)
(.stop 127 t24777 t24809))
(.stop 159 t24778 t24569))))
(.left true 402519531250000000000000000
(.left false 562500000000000000000000000
(.right true 220312500000000000000000000
(.stop 159 t24771 t24603)
(.left true 351333007812500000000000000
(.stop 127 t24803 t24602)
(.stop 159 t24804 t24602)))
(.right true 220312500000000000000000000
(.stop 191 t24772 t24603)
(.left true 351333007812500000000000000
(.stop 127 t24810 t24602)
(.stop 159 t24811 t24602))))
(.left false 562500000000000000000000000
(.left true 463012695312500000000000000
(.right true 220312500000000000000000000
(.stop 127 t24799 t24603)
(.stop 159 t24799 t24602))
(.stop 159 t24800 t24570))
(.left true 463012695312500000000000000
(.right true 220312500000000000000000000
(.stop 127 t24777 t24603)
(.stop 159 t24777 t24602))
(.right true 220312500000000000000000000
(.stop 127 t24778 t24603)
(.stop 159 t24778 t24602))))))))
(.right true 176250000000000000000000000
(.left true 309453125000000000000000000
(.right true 102812500000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t24779 t24812)
(.stop 95 t24779 t24729))
(.right false 471875000000000000000000000
(.stop 127 t24779 t24719)
(.stop 127 t24779 t24720)))
(.right true 102812500000000000000000000
(.left true 402519531250000000000000000
(.left false 687500000000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t24782 t24812)
(.stop 95 t24782 t24729))
(.right false 471875000000000000000000000
(.stop 95 t24783 t24812)
(.stop 95 t24783 t24729)))
(.left false 687500000000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t24784 t24812)
(.stop 95 t24784 t24729))
(.right false 471875000000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t24785 t24812)
(.stop 95 t24786 t24812))
(.left true 463012695312500000000000000
(.stop 95 t24785 t24729)
(.stop 95 t24786 t24729)))))
(.left true 402519531250000000000000000
(.right false 471875000000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t24782 t24719)
(.stop 127 t24783 t24719))
(.left false 687500000000000000000000000
(.stop 127 t24782 t24720)
(.stop 127 t24783 t24720)))
(.right false 471875000000000000000000000
(.left false 687500000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t24791 t24719)
(.stop 95 t24792 t24719))
(.left true 463012695312500000000000000
(.stop 127 t24785 t24719)
(.stop 127 t24786 t24719)))
(.left false 687500000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t24791 t24720)
(.stop 95 t24792 t24720))
(.left true 463012695312500000000000000
(.stop 127 t24785 t24720)
(.stop 127 t24786 t24720)))))))
(.left true 309453125000000000000000000
(.right false 471875000000000000000000000
(.right true 220312500000000000000000000
(.stop 159 t24779 t24807)
(.stop 191 t24779 t24813))
(.right true 220312500000000000000000000
(.stop 159 t24779 t24603)
(.stop 191 t24779 t24602)))
(.right false 471875000000000000000000000
(.left true 402519531250000000000000000
(.left false 687500000000000000000000000
(.right true 220312500000000000000000000
(.stop 191 t24782 t24807)
(.right false 424687500000000000000000000
(.stop 127 t24782 t24805)
(.stop 159 t24782 t24806)))
(.right true 220312500000000000000000000
(.stop 191 t24783 t24807)
(.stop 255 t24783 t24813)))
(.left false 687500000000000000000000000
(.left true 463012695312500000000000000
(.right true 220312500000000000000000000
(.stop 127 t24791 t24807)
(.stop 159 t24791 t24813))
(.right false 424687500000000000000000000
(.stop 127 t24792 t24808)
(.stop 127 t24792 t24809)))
(.left true 463012695312500000000000000
(.right true 220312500000000000000000000
(.stop 159 t24785 t24807)
(.stop 191 t24785 t24813))
(.right true 220312500000000000000000000
(.stop 159 t24786 t24807)
(.stop 159 t24786 t24813)))))
(.left true 402519531250000000000000000
(.right true 220312500000000000000000000
(.left false 687500000000000000000000000
(.stop 159 t24782 t24603)
(.stop 191 t24783 t24603))
(.left false 687500000000000000000000000
(.left true 351333007812500000000000000
(.stop 127 t24814 t24602)
(.stop 159 t24815 t24602))
(.stop 191 t24783 t24602)))
(.left false 687500000000000000000000000
(.left true 463012695312500000000000000
(.right true 220312500000000000000000000
(.stop 159 t24791 t24603)
(.stop 159 t24791 t24602))
(.right true 220312500000000000000000000
(.stop 127 t24792 t24603)
(.stop 159 t24792 t24602)))
(.left true 463012695312500000000000000
(.right true 220312500000000000000000000
(.stop 159 t24785 t24603)
(.stop 159 t24785 t24602))
(.right true 220312500000000000000000000
(.stop 159 t24786 t24603)
(.stop 159 t24786 t24602)))))))))
(.left false 625000000000000000000000000
(.right true 176250000000000000000000000
(.left true 309453125000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t24768 t24587)
(.right false 660625000000000000000000000
(.stop 127 t24768 t24730)
(.stop 127 t24768 t24731)))
(.left true 402519531250000000000000000
(.right true 102812500000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t24771 t24587)
(.stop 127 t24772 t24587))
(.right false 660625000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t24771 t24730)
(.stop 127 t24772 t24730))
(.left false 562500000000000000000000000
(.stop 127 t24771 t24731)
(.stop 127 t24772 t24731))))
(.right true 102812500000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t24775 t24587)
(.stop 127 t24776 t24587))
(.left false 562500000000000000000000000
(.right false 660625000000000000000000000
(.stop 95 t24775 t24730)
(.stop 127 t24775 t24731))
(.right false 660625000000000000000000000
(.stop 127 t24776 t24730)
(.stop 159 t24776 t24731))))))
(.left true 309453125000000000000000000
(.right false 660625000000000000000000000
(.right true 220312500000000000000000000
(.stop 255 t24768 t24607)
(.left false 562500000000000000000000000
(.stop 159 t24769 t24606)
(.stop 127 t24770 t24606)))
(.right true 220312500000000000000000000
(.stop 191 t24768 t24609)
(.left false 562500000000000000000000000
(.stop 159 t24769 t24608)
(.stop 127 t24770 t24608))))
(.left true 402519531250000000000000000
(.right false 660625000000000000000000000
(.left false 562500000000000000000000000
(.right true 220312500000000000000000000
(.stop 319 t24771 t24607)
(.left true 351333007812500000000000000
(.stop 127 t24803 t24606)
(.stop 159 t24804 t24606)))
(.right true 220312500000000000000000000
(.stop 255 t24772 t24607)
(.left true 351333007812500000000000000
(.stop 127 t24810 t24606)
(.stop 159 t24811 t24606))))
(.left false 562500000000000000000000000
(.right true 220312500000000000000000000
(.left true 351333007812500000000000000
(.stop 127 t24803 t24609)
(.stop 127 t24804 t24609))
(.left true 351333007812500000000000000
(.stop 127 t24803 t24608)
(.stop 191 t24804 t24608)))
(.right true 220312500000000000000000000
(.stop 255 t24772 t24609)
(.left true 351333007812500000000000000
(.stop 127 t24810 t24608)
(.stop 159 t24811 t24608)))))
(.left false 562500000000000000000000000
(.right false 660625000000000000000000000
(.left true 463012695312500000000000000
(.right true 220312500000000000000000000
(.stop 127 t24799 t24607)
(.stop 191 t24799 t24606))
(.right true 220312500000000000000000000
(.stop 127 t24800 t24607)
(.stop 159 t24800 t24606)))
(.left true 463012695312500000000000000
(.right true 220312500000000000000000000
(.stop 159 t24799 t24609)
(.left false 531250000000000000000000000
(.stop 159 t24816 t24608)
(.stop 159 t24817 t24608)))
(.right true 220312500000000000000000000
(.stop 127 t24800 t24609)
(.stop 255 t24800 t24608))))
(.right false 660625000000000000000000000
(.left true 463012695312500000000000000
(.right true 220312500000000000000000000
(.stop 159 t24777 t24607)
(.stop 191 t24777 t24606))
(.right true 220312500000000000000000000
(.stop 127 t24778 t24607)
(.stop 159 t24778 t24606)))
(.left true 463012695312500000000000000
(.right true 220312500000000000000000000
(.stop 159 t24777 t24609)
(.stop 255 t24777 t24608))
(.right true 220312500000000000000000000
(.stop 159 t24778 t24609)
(.stop 191 t24778 t24608))))))))
(.right true 176250000000000000000000000
(.left true 309453125000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t24779 t24587)
(.right false 660625000000000000000000000
(.stop 127 t24779 t24730)
(.stop 127 t24779 t24731)))
(.right true 102812500000000000000000000
(.left true 402519531250000000000000000
(.left false 687500000000000000000000000
(.stop 159 t24782 t24587)
(.right false 660625000000000000000000000
(.stop 95 t24783 t24818)
(.stop 127 t24783 t24819)))
(.left false 687500000000000000000000000
(.right false 660625000000000000000000000
(.stop 95 t24784 t24818)
(.stop 95 t24784 t24819))
(.right false 660625000000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t24785 t24818)
(.stop 95 t24786 t24818))
(.left true 463012695312500000000000000
(.stop 95 t24785 t24819)
(.stop 95 t24786 t24819)))))
(.left true 402519531250000000000000000
(.right false 660625000000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t24782 t24730)
(.stop 127 t24783 t24730))
(.left false 687500000000000000000000000
(.stop 127 t24782 t24731)
(.stop 127 t24783 t24731)))
(.left false 687500000000000000000000000
(.right false 660625000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t24791 t24730)
(.stop 95 t24792 t24730))
(.left true 463012695312500000000000000
(.stop 127 t24791 t24731)
(.stop 95 t24792 t24731)))
(.right false 660625000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t24785 t24730)
(.stop 127 t24786 t24730))
(.left true 463012695312500000000000000
(.stop 127 t24785 t24731)
(.stop 127 t24786 t24731)))))))
(.left true 309453125000000000000000000
(.right true 220312500000000000000000000
(.right false 660625000000000000000000000
(.stop 159 t24779 t24607)
(.stop 159 t24779 t24609))
(.right false 660625000000000000000000000
(.stop 159 t24779 t24606)
(.stop 159 t24779 t24608)))
(.left true 402519531250000000000000000
(.right false 660625000000000000000000000
(.right true 220312500000000000000000000
(.left false 687500000000000000000000000
(.stop 191 t24782 t24607)
(.stop 159 t24783 t24607))
(.left false 687500000000000000000000000
(.stop 255 t24782 t24606)
(.stop 191 t24783 t24606)))
(.right true 220312500000000000000000000
(.left false 687500000000000000000000000
(.stop 191 t24782 t24609)
(.stop 159 t24783 t24609))
(.left false 687500000000000000000000000
(.stop 255 t24782 t24608)
(.stop 191 t24783 t24608))))
(.right false 660625000000000000000000000
(.left false 687500000000000000000000000
(.left true 463012695312500000000000000
(.right true 220312500000000000000000000
(.stop 159 t24791 t24607)
(.stop 191 t24791 t24606))
(.right true 220312500000000000000000000
(.stop 127 t24792 t24607)
(.stop 159 t24792 t24606)))
(.right true 220312500000000000000000000
(.left true 463012695312500000000000000
(.stop 159 t24785 t24607)
(.stop 159 t24786 t24607))
(.left true 463012695312500000000000000
(.stop 159 t24785 t24606)
(.stop 191 t24786 t24606))))
(.left false 687500000000000000000000000
(.right true 220312500000000000000000000
(.left true 463012695312500000000000000
(.stop 159 t24791 t24609)
(.stop 159 t24792 t24609))
(.left true 463012695312500000000000000
(.stop 191 t24791 t24608)
(.stop 191 t24792 t24608)))
(.right true 220312500000000000000000000
(.left true 463012695312500000000000000
(.stop 159 t24785 t24609)
(.stop 159 t24786 t24609))
(.left true 463012695312500000000000000
(.stop 159 t24785 t24608)
(.stop 191 t24786 t24608)))))))))))
(.right false 377500000000000000000000000
(.left true 905078125000000000000000000
(.left false 625000000000000000000000000
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.left false 562500000000000000000000000
(.stop 95 t24820 t24551)
(.right false 94375000000000000000000000
(.stop 63 t24821 t24559)
(.stop 95 t24821 t24560)))
(.stop 95 t24822 t24551))
(.left true 700332031250000000000000000
(.right false 283125000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t24820 t24555)
(.left true 611918945312500000000000000
(.stop 95 t24823 t24555)
(.stop 63 t24824 t24555)))
(.left false 562500000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t24825 t24556)
(.stop 63 t24826 t24556))
(.right true 176250000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t24823 t24564)
(.stop 63 t24824 t24564))
(.left true 611918945312500000000000000
(.stop 95 t24823 t24563)
(.stop 63 t24824 t24563)))))
(.left false 562500000000000000000000000
(.stop 63 t24827 t24553)
(.right false 283125000000000000000000000
(.stop 63 t24828 t24555)
(.stop 63 t24828 t24556)))))
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.left false 687500000000000000000000000
(.right false 94375000000000000000000000
(.stop 95 t24829 t24559)
(.left true 611918945312500000000000000
(.stop 95 t24830 t24560)
(.stop 63 t24831 t24560)))
(.right false 94375000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t24832 t24559)
(.stop 95 t24833 t24559))
(.left true 611918945312500000000000000
(.right false 141562500000000000000000000
(.stop 95 t24832 t24773)
(.stop 127 t24832 t24774))
(.stop 95 t24833 t24560))))
(.left false 687500000000000000000000000
(.stop 63 t24834 t24551)
(.left true 798051757812500000000000000
(.stop 63 t24835 t24551)
(.stop 47 t24836 t24551))))
(.left true 700332031250000000000000000
(.right false 283125000000000000000000000
(.left false 687500000000000000000000000
(.left true 611918945312500000000000000
(.right true 176250000000000000000000000
(.stop 95 t24830 t24597)
(.stop 95 t24830 t24596))
(.stop 95 t24831 t24555))
(.left true 611918945312500000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t24832 t24802)
(.stop 95 t24832 t24801))
(.right false 235937500000000000000000000
(.stop 95 t24832 t24793)
(.stop 95 t24832 t24794)))
(.right true 176250000000000000000000000
(.stop 95 t24833 t24597)
(.stop 95 t24833 t24596))))
(.left false 687500000000000000000000000
(.right true 176250000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t24830 t24564)
(.stop 95 t24831 t24564))
(.left true 611918945312500000000000000
(.stop 127 t24830 t24563)
(.stop 95 t24831 t24563)))
(.right true 176250000000000000000000000
(.left true 611918945312500000000000000
(.right true 102812500000000000000000000
(.stop 95 t24832 t24796)
(.stop 127 t24832 t24795))
(.stop 95 t24833 t24564))
(.left true 611918945312500000000000000
(.right false 330312500000000000000000000
(.stop 127 t24832 t24797)
(.stop 127 t24832 t24798))
(.stop 95 t24833 t24563)))))
(.right false 283125000000000000000000000
(.left false 687500000000000000000000000
(.stop 63 t24834 t24555)
(.stop 95 t24837 t24555))
(.left false 687500000000000000000000000
(.stop 95 t24834 t24556)
(.left true 798051757812500000000000000
(.stop 95 t24835 t24556)
(.stop 47 t24836 t24556)))))))
(.left false 625000000000000000000000000
(.left true 1147050781250000000000000000
(.stop 47 t24838 t24676)
(.stop 31 t24839 t24676))
(.left true 1147050781250000000000000000
(.right false 188750000000000000000000000
(.stop 47 t24840 t24551)
(.stop 63 t24840 t24553))
(.stop 47 t24841 t24676))))
(.left true 905078125000000000000000000
(.left false 625000000000000000000000000
(.right false 566250000000000000000000000
(.left true 700332031250000000000000000
(.right true 176250000000000000000000000
(.left false 562500000000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t24820 t24578)
(.left true 611918945312500000000000000
(.stop 95 t24825 t24579)
(.stop 63 t24826 t24579)))
(.right false 471875000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t24823 t24578)
(.stop 63 t24824 t24578))
(.left true 611918945312500000000000000
(.stop 127 t24823 t24579)
(.stop 95 t24824 t24579))))
(.right false 471875000000000000000000000
(.left false 562500000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t24825 t24569)
(.stop 63 t24826 t24569))
(.left true 611918945312500000000000000
(.stop 95 t24823 t24569)
(.stop 95 t24824 t24569)))
(.left false 562500000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t24825 t24570)
(.stop 95 t24826 t24570))
(.left true 611918945312500000000000000
(.stop 127 t24823 t24570)
(.stop 95 t24824 t24570)))))
(.left false 562500000000000000000000000
(.right false 471875000000000000000000000
(.stop 63 t24827 t24567)
(.stop 63 t24827 t24568))
(.right true 176250000000000000000000000
(.stop 95 t24828 t24571)
(.stop 95 t24828 t24842))))
(.left true 700332031250000000000000000
(.right true 176250000000000000000000000
(.left false 562500000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t24820 t24587)
(.right false 660625000000000000000000000
(.stop 95 t24820 t24730)
(.stop 127 t24820 t24731)))
(.right true 102812500000000000000000000
(.stop 127 t24821 t24587)
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t24823 t24730)
(.stop 63 t24824 t24730))
(.left true 611918945312500000000000000
(.stop 95 t24823 t24731)
(.stop 95 t24824 t24731)))))
(.left false 562500000000000000000000000
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t24825 t24576)
(.stop 95 t24826 t24576))
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 95 t24825 t24609)
(.stop 127 t24825 t24608))
(.stop 95 t24826 t24577)))
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 127 t24823 t24607)
(.stop 127 t24823 t24606))
(.stop 95 t24824 t24576))
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 127 t24823 t24609)
(.stop 159 t24823 t24608))
(.stop 95 t24824 t24577)))))
(.left false 562500000000000000000000000
(.right true 176250000000000000000000000
(.stop 63 t24827 t24573)
(.stop 95 t24827 t24572))
(.right true 176250000000000000000000000
(.stop 95 t24828 t24573)
(.left true 798051757812500000000000000
(.stop 95 t24843 t24572)
(.stop 47 t24844 t24572))))))
(.right false 566250000000000000000000000
(.left true 700332031250000000000000000
(.right true 176250000000000000000000000
(.left false 687500000000000000000000000
(.right false 471875000000000000000000000
(.left true 611918945312500000000000000
(.right true 102812500000000000000000000
(.stop 95 t24830 t24812)
(.stop 95 t24830 t24719))
(.stop 95 t24831 t24578))
(.right true 102812500000000000000000000
(.stop 127 t24829 t24729)
(.left true 611918945312500000000000000
(.stop 95 t24830 t24720)
(.stop 95 t24831 t24720))))
(.right true 102812500000000000000000000
(.left true 611918945312500000000000000
(.right false 471875000000000000000000000
(.stop 95 t24832 t24812)
(.stop 95 t24832 t24729))
(.stop 95 t24833 t24583))
(.right false 471875000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t24832 t24719)
(.stop 95 t24833 t24719))
(.left true 611918945312500000000000000
(.stop 127 t24832 t24720)
(.stop 95 t24833 t24720)))))
(.right false 471875000000000000000000000
(.left false 687500000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t24830 t24569)
(.stop 95 t24831 t24569))
(.left true 611918945312500000000000000
(.right false 424687500000000000000000000
(.stop 127 t24832 t24808)
(.stop 127 t24832 t24809))
(.stop 127 t24833 t24569)))
(.left false 687500000000000000000000000
(.left true 611918945312500000000000000
(.stop 191 t24830 t24570)
(.stop 95 t24831 t24570))
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 127 t24832 t24603)
(.stop 159 t24832 t24602))
(.stop 127 t24833 t24570)))))
(.right true 176250000000000000000000000
(.left false 687500000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t24845 t24571)
(.stop 47 t24846 t24571))
(.left true 798051757812500000000000000
(.stop 127 t24835 t24571)
(.stop 63 t24836 t24571)))
(.left false 687500000000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t24834 t24569)
(.stop 95 t24834 t24570))
(.right false 471875000000000000000000000
(.stop 95 t24837 t24569)
(.stop 95 t24837 t24570)))))
(.left true 700332031250000000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.left false 687500000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t24830 t24587)
(.stop 95 t24831 t24587))
(.left true 611918945312500000000000000
(.right false 660625000000000000000000000
(.stop 95 t24832 t24818)
(.stop 95 t24832 t24819))
(.stop 95 t24833 t24587)))
(.left false 687500000000000000000000000
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t24830 t24730)
(.stop 95 t24831 t24730))
(.left true 611918945312500000000000000
(.stop 95 t24830 t24731)
(.stop 95 t24831 t24731)))
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t24832 t24730)
(.stop 95 t24833 t24730))
(.left true 611918945312500000000000000
(.stop 127 t24832 t24731)
(.stop 95 t24833 t24731)))))
(.left false 687500000000000000000000000
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 127 t24830 t24607)
(.stop 159 t24830 t24606))
(.stop 95 t24831 t24576))
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 127 t24830 t24609)
(.stop 159 t24830 t24608))
(.stop 127 t24831 t24577)))
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 127 t24832 t24607)
(.stop 159 t24832 t24606))
(.stop 127 t24833 t24576))
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 127 t24832 t24609)
(.stop 159 t24832 t24608))
(.stop 127 t24833 t24577)))))
(.right true 176250000000000000000000000
(.left false 687500000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t24845 t24573)
(.stop 63 t24846 t24573))
(.left true 798051757812500000000000000
(.stop 127 t24835 t24573)
(.stop 63 t24836 t24573)))
(.left false 687500000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t24845 t24572)
(.stop 63 t24846 t24572))
(.left true 798051757812500000000000000
(.stop 127 t24835 t24572)
(.stop 63 t24836 t24572)))))))
(.left false 625000000000000000000000000
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.stop 47 t24838 t24685)
(.stop 31 t24839 t24685))
(.left true 1147050781250000000000000000
(.stop 47 t24838 t24689)
(.stop 31 t24839 t24689)))
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.stop 95 t24840 t24685)
(.stop 31 t24841 t24685))
(.left true 1147050781250000000000000000
(.left false 687500000000000000000000000
(.stop 47 t24847 t24689)
(.stop 63 t24848 t24689))
(.stop 47 t24841 t24689)))))))
(.right false 377500000000000000000000000
(.left true 532812500000000000000000000
(.right false 188750000000000000000000000
(.left false 875000000000000000000000000
(.left true 309453125000000000000000000
(.right false 94375000000000000000000000
(.stop 95 t24849 t24559)
(.right true 176250000000000000000000000
(.stop 95 t24849 t24781)
(.stop 127 t24849 t24780)))
(.right false 94375000000000000000000000
(.left true 402519531250000000000000000
(.left false 812500000000000000000000000
(.right false 47187500000000000000000000
(.stop 95 t24850 t24851)
(.stop 95 t24850 t24852))
(.right false 47187500000000000000000000
(.stop 95 t24853 t24851)
(.stop 95 t24853 t24852)))
(.left false 812500000000000000000000000
(.left true 463012695312500000000000000
(.right false 47187500000000000000000000
(.stop 95 t24854 t24851)
(.stop 95 t24854 t24852))
(.right false 47187500000000000000000000
(.stop 95 t24855 t24851)
(.stop 127 t24855 t24852)))
(.left true 463012695312500000000000000
(.right false 47187500000000000000000000
(.stop 95 t24856 t24851)
(.left false 843750000000000000000000000
(.stop 95 t24857 t24852)
(.stop 95 t24858 t24852)))
(.right false 47187500000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t24859 t24851)
(.stop 95 t24860 t24851))
(.left false 843750000000000000000000000
(.stop 95 t24859 t24852)
(.left true 496749267578125000000000000
(.stop 95 t24861 t24852)
(.stop 95 t24862 t24852)))))))
(.left true 402519531250000000000000000
(.left false 812500000000000000000000000
(.right true 176250000000000000000000000
(.right false 141562500000000000000000000
(.stop 95 t24850 t24789)
(.stop 127 t24850 t24790))
(.right false 141562500000000000000000000
(.stop 95 t24850 t24787)
(.stop 127 t24850 t24788)))
(.right true 176250000000000000000000000
(.right false 141562500000000000000000000
(.stop 95 t24853 t24789)
(.stop 127 t24853 t24790))
(.right false 141562500000000000000000000
(.stop 95 t24853 t24787)
(.stop 127 t24853 t24788))))
(.left false 812500000000000000000000000
(.left true 463012695312500000000000000
(.right true 176250000000000000000000000
(.right false 141562500000000000000000000
(.stop 95 t24854 t24789)
(.stop 127 t24854 t24790))
(.right false 141562500000000000000000000
(.stop 95 t24854 t24787)
(.stop 127 t24854 t24788)))
(.right false 141562500000000000000000000
(.left false 781250000000000000000000000
(.stop 95 t24863 t24773)
(.stop 127 t24864 t24773))
(.right true 176250000000000000000000000
(.left false 781250000000000000000000000
(.stop 95 t24863 t24790)
(.stop 95 t24864 t24790))
(.stop 127 t24855 t24788))))
(.right true 176250000000000000000000000
(.left true 463012695312500000000000000
(.right false 141562500000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t24857 t24789)
(.stop 95 t24858 t24789))
(.right true 102812500000000000000000000
(.stop 95 t24856 t24866)
(.stop 127 t24856 t24865)))
(.right false 141562500000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t24859 t24789)
(.left true 496749267578125000000000000
(.stop 95 t24861 t24789)
(.stop 95 t24862 t24789)))
(.left false 843750000000000000000000000
(.stop 127 t24859 t24790)
(.right true 102812500000000000000000000
(.stop 95 t24860 t24866)
(.stop 127 t24860 t24865)))))
(.right false 141562500000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t24856 t24787)
(.left false 843750000000000000000000000
(.stop 95 t24859 t24787)
(.stop 127 t24860 t24787)))
(.left true 463012695312500000000000000
(.stop 159 t24856 t24788)
(.left false 843750000000000000000000000
(.stop 127 t24859 t24788)
(.stop 127 t24860 t24788)))))))))
(.left true 309453125000000000000000000
(.right false 94375000000000000000000000
(.stop 95 t24867 t24559)
(.right true 176250000000000000000000000
(.stop 95 t24867 t24781)
(.stop 127 t24867 t24780)))
(.right false 94375000000000000000000000
(.left true 402519531250000000000000000
(.left false 937500000000000000000000000
(.right false 47187500000000000000000000
(.stop 95 t24868 t24851)
(.stop 95 t24868 t24852))
(.right false 47187500000000000000000000
(.stop 95 t24869 t24851)
(.stop 95 t24869 t24852)))
(.left false 937500000000000000000000000
(.left true 463012695312500000000000000
(.right false 47187500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t24870 t24851)
(.stop 95 t24871 t24851))
(.left false 906250000000000000000000000
(.stop 127 t24870 t24852)
(.stop 127 t24871 t24852)))
(.right false 47187500000000000000000000
(.left false 906250000000000000000000000
(.left true 496749267578125000000000000
(.stop 95 t24872 t24851)
(.stop 95 t24873 t24851))
(.left true 496749267578125000000000000
(.stop 95 t24874 t24851)
(.stop 159 t24875 t24851)))
(.left false 906250000000000000000000000
(.left true 496749267578125000000000000
(.stop 127 t24872 t24852)
(.right true 176250000000000000000000000
(.stop 95 t24873 t24877)
(.stop 95 t24873 t24876)))
(.left true 496749267578125000000000000
(.right true 176250000000000000000000000
(.stop 95 t24874 t24877)
(.stop 95 t24874 t24876))
(.right true 176250000000000000000000000
(.right false 70781250000000000000000000
(.stop 95 t24875 t24878)
(.stop 127 t24875 t24879))
(.stop 127 t24875 t24876))))))
(.left true 463012695312500000000000000
(.right false 47187500000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t24880 t24851)
(.stop 95 t24881 t24851))
(.left false 968750000000000000000000000
(.stop 127 t24880 t24852)
(.stop 127 t24881 t24852)))
(.right false 47187500000000000000000000
(.left false 968750000000000000000000000
(.left true 496749267578125000000000000
(.stop 95 t24882 t24851)
(.right false 23593750000000000000000000
(.stop 127 t24883 t24884)
(.stop 127 t24883 t24885)))
(.left true 496749267578125000000000000
(.stop 95 t24886 t24851)
(.right false 23593750000000000000000000
(.stop 127 t24887 t24884)
(.left false 984375000000000000000000000
(.stop 127 t24888 t24885)
(.stop 127 t24889 t24885)))))
(.left false 968750000000000000000000000
(.left true 496749267578125000000000000
(.right true 176250000000000000000000000
(.stop 127 t24882 t24877)
(.stop 95 t24882 t24876))
(.right true 176250000000000000000000000
(.right false 70781250000000000000000000
(.stop 127 t24883 t24878)
(.stop 127 t24883 t24879))
(.right false 70781250000000000000000000
(.stop 127 t24883 t24890)
(.stop 127 t24883 t24891))))
(.left true 496749267578125000000000000
(.right true 176250000000000000000000000
(.stop 127 t24886 t24877)
(.stop 127 t24886 t24876))
(.right true 176250000000000000000000000
(.right false 70781250000000000000000000
(.stop 159 t24887 t24878)
(.left false 984375000000000000000000000
(.stop 127 t24888 t24879)
(.stop 127 t24889 t24879)))
(.right false 70781250000000000000000000
(.stop 127 t24887 t24890)
(.stop 127 t24887 t24891)))))))))
(.left true 402519531250000000000000000
(.left false 937500000000000000000000000
(.right true 176250000000000000000000000
(.right false 141562500000000000000000000
(.stop 95 t24868 t24789)
(.stop 127 t24868 t24790))
(.right false 141562500000000000000000000
(.stop 95 t24868 t24787)
(.stop 127 t24868 t24788)))
(.right true 176250000000000000000000000
(.right false 141562500000000000000000000
(.stop 95 t24869 t24789)
(.stop 127 t24869 t24790))
(.right false 141562500000000000000000000
(.stop 95 t24869 t24787)
(.stop 127 t24869 t24788))))
(.left false 937500000000000000000000000
(.right true 176250000000000000000000000
(.left true 463012695312500000000000000
(.right false 141562500000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t24870 t24789)
(.stop 127 t24871 t24789))
(.right true 102812500000000000000000000
(.stop 127 t24892 t24866)
(.stop 127 t24892 t24865)))
(.right false 141562500000000000000000000
(.left false 906250000000000000000000000
(.left true 496749267578125000000000000
(.stop 127 t24872 t24789)
(.stop 127 t24873 t24789))
(.left true 496749267578125000000000000
(.stop 127 t24874 t24789)
(.right true 102812500000000000000000000
(.stop 127 t24875 t24895)
(.stop 127 t24875 t24894))))
(.left false 906250000000000000000000000
(.right true 102812500000000000000000000
(.stop 159 t24893 t24866)
(.stop 127 t24893 t24865))
(.right true 102812500000000000000000000
(.left true 496749267578125000000000000
(.stop 95 t24874 t24866)
(.stop 127 t24875 t24866))
(.left true 496749267578125000000000000
(.stop 95 t24874 t24865)
(.stop 127 t24875 t24865))))))
(.right false 141562500000000000000000000
(.left true 463012695312500000000000000
(.left false 906250000000000000000000000
(.stop 95 t24870 t24787)
(.stop 127 t24871 t24787))
(.left false 906250000000000000000000000
(.left true 496749267578125000000000000
(.stop 127 t24872 t24787)
(.stop 127 t24873 t24787))
(.left true 496749267578125000000000000
(.stop 127 t24874 t24787)
(.stop 127 t24875 t24787))))
(.left true 463012695312500000000000000
(.stop 191 t24892 t24788)
(.left false 906250000000000000000000000
(.stop 159 t24893 t24788)
(.left true 496749267578125000000000000
(.stop 127 t24874 t24788)
(.stop 127 t24875 t24788))))))
(.right true 176250000000000000000000000
(.left true 463012695312500000000000000
(.right false 141562500000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t24880 t24789)
(.stop 127 t24881 t24789))
(.right true 102812500000000000000000000
(.stop 127 t24896 t24866)
(.stop 127 t24896 t24865)))
(.right false 141562500000000000000000000
(.left false 968750000000000000000000000
(.left true 496749267578125000000000000
(.stop 191 t24882 t24789)
(.right true 102812500000000000000000000
(.left false 953125000000000000000000000
(.stop 127 t24897 t24895)
(.stop 127 t24898 t24895))
(.stop 127 t24883 t24894)))
(.left true 496749267578125000000000000
(.right true 102812500000000000000000000
(.stop 95 t24886 t24895)
(.stop 95 t24886 t24894))
(.right true 102812500000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t24888 t24895)
(.stop 127 t24889 t24895))
(.stop 127 t24887 t24894))))
(.left false 968750000000000000000000000
(.right true 102812500000000000000000000
(.left true 496749267578125000000000000
(.stop 127 t24882 t24866)
(.right true 55078125000000000000000000
(.stop 127 t24883 t24900)
(.stop 127 t24883 t24899)))
(.left true 496749267578125000000000000
(.stop 95 t24882 t24865)
(.stop 127 t24883 t24865)))
(.right true 102812500000000000000000000
(.left true 496749267578125000000000000
(.stop 127 t24886 t24866)
(.right true 55078125000000000000000000
(.stop 127 t24887 t24900)
(.stop 127 t24887 t24899)))
(.left true 496749267578125000000000000
(.stop 127 t24886 t24865)
(.stop 127 t24887 t24865))))))
(.right false 141562500000000000000000000
(.left true 463012695312500000000000000
(.left false 968750000000000000000000000
(.stop 127 t24880 t24787)
(.stop 95 t24881 t24787))
(.left false 968750000000000000000000000
(.left true 496749267578125000000000000
(.stop 127 t24882 t24787)
(.stop 127 t24883 t24787))
(.left true 496749267578125000000000000
(.stop 127 t24886 t24787)
(.stop 159 t24887 t24787))))
(.left true 463012695312500000000000000
(.stop 159 t24896 t24788)
(.left false 968750000000000000000000000
(.left true 496749267578125000000000000
(.stop 127 t24882 t24788)
(.stop 127 t24883 t24788))
(.left true 496749267578125000000000000
(.stop 127 t24886 t24788)
(.stop 127 t24887 t24788)))))))))))
(.left false 875000000000000000000000000
(.right false 283125000000000000000000000
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t24849 t24802)
(.stop 127 t24849 t24801))
(.right false 235937500000000000000000000
(.stop 95 t24849 t24793)
(.stop 127 t24849 t24794)))
(.left true 402519531250000000000000000
(.right true 176250000000000000000000000
(.left false 812500000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t24850 t24802)
(.right false 235937500000000000000000000
(.stop 95 t24850 t24901)
(.stop 95 t24850 t24902)))
(.right true 102812500000000000000000000
(.stop 95 t24853 t24802)
(.right false 235937500000000000000000000
(.stop 95 t24853 t24901)
(.stop 127 t24853 t24902))))
(.right false 235937500000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t24850 t24793)
(.stop 127 t24853 t24793))
(.left false 812500000000000000000000000
(.stop 127 t24850 t24794)
(.stop 127 t24853 t24794))))
(.right true 176250000000000000000000000
(.left false 812500000000000000000000000
(.right true 102812500000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t24854 t24802)
(.stop 127 t24855 t24802))
(.left true 463012695312500000000000000
(.right false 235937500000000000000000000
(.stop 95 t24854 t24901)
(.stop 127 t24854 t24902))
(.right false 235937500000000000000000000
(.stop 127 t24855 t24901)
(.stop 127 t24855 t24902))))
(.right true 102812500000000000000000000
(.left true 463012695312500000000000000
(.left false 843750000000000000000000000
(.stop 95 t24857 t24802)
(.stop 127 t24858 t24802))
(.left false 843750000000000000000000000
(.stop 127 t24859 t24802)
(.right false 235937500000000000000000000
(.stop 127 t24860 t24904)
(.stop 127 t24860 t24905))))
(.left true 463012695312500000000000000
(.right false 235937500000000000000000000
(.stop 127 t24856 t24901)
(.stop 127 t24856 t24902))
(.right false 235937500000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t24859 t24901)
(.stop 127 t24860 t24901))
(.left false 843750000000000000000000000
(.stop 127 t24859 t24902)
(.stop 127 t24860 t24902))))))
(.left false 812500000000000000000000000
(.right false 235937500000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t24854 t24793)
(.stop 127 t24855 t24793))
(.left true 463012695312500000000000000
(.stop 127 t24854 t24794)
(.stop 127 t24855 t24794)))
(.right false 235937500000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t24856 t24793)
(.left false 843750000000000000000000000
(.stop 127 t24859 t24793)
(.stop 127 t24860 t24793)))
(.left true 463012695312500000000000000
(.stop 127 t24856 t24794)
(.stop 255 t24903 t24794)))))))
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t24849 t24796)
(.stop 127 t24849 t24795))
(.right false 330312500000000000000000000
(.stop 127 t24849 t24797)
(.stop 127 t24849 t24798)))
(.right true 176250000000000000000000000
(.left true 402519531250000000000000000
(.right true 102812500000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t24850 t24796)
(.stop 127 t24853 t24796))
(.left false 812500000000000000000000000
(.stop 127 t24850 t24795)
(.stop 159 t24853 t24795)))
(.left false 812500000000000000000000000
(.right true 102812500000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t24854 t24796)
(.stop 127 t24855 t24796))
(.left true 463012695312500000000000000
(.stop 159 t24854 t24795)
(.right false 330312500000000000000000000
(.stop 127 t24855 t24906)
(.stop 127 t24855 t24907))))
(.right true 102812500000000000000000000
(.left true 463012695312500000000000000
(.right true 55078125000000000000000000
(.stop 95 t24856 t24909)
(.stop 127 t24856 t24908))
(.left false 843750000000000000000000000
(.stop 127 t24859 t24796)
(.right true 55078125000000000000000000
(.stop 127 t24860 t24909)
(.stop 127 t24860 t24908))))
(.left true 463012695312500000000000000
(.right false 330312500000000000000000000
(.stop 127 t24856 t24906)
(.stop 127 t24856 t24907))
(.right false 330312500000000000000000000
(.stop 159 t24903 t24906)
(.stop 159 t24903 t24907))))))
(.left true 402519531250000000000000000
(.left false 812500000000000000000000000
(.right false 330312500000000000000000000
(.stop 159 t24850 t24797)
(.stop 159 t24850 t24798))
(.right false 330312500000000000000000000
(.stop 127 t24853 t24797)
(.stop 159 t24853 t24798)))
(.left false 812500000000000000000000000
(.left true 463012695312500000000000000
(.right false 330312500000000000000000000
(.stop 127 t24854 t24797)
(.stop 159 t24854 t24798))
(.right false 330312500000000000000000000
(.stop 159 t24855 t24797)
(.stop 159 t24855 t24798)))
(.right false 330312500000000000000000000
(.left true 463012695312500000000000000
(.stop 159 t24856 t24797)
(.stop 159 t24903 t24797))
(.left true 463012695312500000000000000
(.stop 159 t24856 t24798)
(.stop 191 t24903 t24798))))))))
(.right false 283125000000000000000000000
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t24867 t24802)
(.stop 127 t24867 t24801))
(.right false 235937500000000000000000000
(.stop 95 t24867 t24793)
(.stop 127 t24867 t24794)))
(.right true 176250000000000000000000000
(.left true 402519531250000000000000000
(.left false 937500000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t24868 t24802)
(.right false 235937500000000000000000000
(.stop 95 t24868 t24901)
(.stop 127 t24868 t24902)))
(.right true 102812500000000000000000000
(.stop 127 t24869 t24802)
(.right false 235937500000000000000000000
(.stop 95 t24869 t24901)
(.stop 95 t24869 t24902))))
(.left false 937500000000000000000000000
(.right true 102812500000000000000000000
(.left true 463012695312500000000000000
(.left false 906250000000000000000000000
(.stop 127 t24870 t24802)
(.right true 55078125000000000000000000
(.stop 95 t24871 t24914)
(.stop 95 t24871 t24913)))
(.left false 906250000000000000000000000
(.right false 235937500000000000000000000
(.left true 496749267578125000000000000
(.stop 95 t24872 t24904)
(.stop 127 t24873 t24904))
(.left true 496749267578125000000000000
(.stop 127 t24872 t24905)
(.stop 127 t24873 t24905)))
(.right false 235937500000000000000000000
(.left true 496749267578125000000000000
(.stop 127 t24874 t24904)
(.right true 55078125000000000000000000
(.stop 95 t24875 t24916)
(.stop 95 t24875 t24915)))
(.left true 496749267578125000000000000
(.stop 127 t24874 t24905)
(.right true 55078125000000000000000000
(.stop 127 t24875 t24918)
(.stop 95 t24875 t24917))))))
(.left true 463012695312500000000000000
(.right false 235937500000000000000000000
(.stop 127 t24892 t24901)
(.stop 127 t24892 t24902))
(.right false 235937500000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t24893 t24901)
(.stop 159 t24910 t24901))
(.left false 906250000000000000000000000
(.stop 127 t24893 t24902)
(.stop 127 t24910 t24902)))))
(.right true 102812500000000000000000000
(.left true 463012695312500000000000000
(.left false 968750000000000000000000000
(.right true 55078125000000000000000000
(.stop 95 t24880 t24914)
(.stop 127 t24880 t24913))
(.right true 55078125000000000000000000
(.stop 95 t24881 t24914)
(.stop 127 t24881 t24913)))
(.left false 968750000000000000000000000
(.right true 55078125000000000000000000
(.left true 496749267578125000000000000
(.stop 127 t24882 t24914)
(.right false 235937500000000000000000000
(.stop 127 t24883 t24916)
(.stop 127 t24883 t24918)))
(.right false 235937500000000000000000000
(.stop 159 t24911 t24915)
(.stop 127 t24911 t24917)))
(.right true 55078125000000000000000000
(.left true 496749267578125000000000000
(.stop 127 t24886 t24914)
(.right false 235937500000000000000000000
(.stop 159 t24887 t24916)
(.left false 984375000000000000000000000
(.stop 127 t24888 t24918)
(.stop 127 t24889 t24918))))
(.right false 235937500000000000000000000
(.left true 496749267578125000000000000
(.stop 95 t24886 t24915)
(.stop 127 t24887 t24915))
(.stop 127 t24912 t24917)))))
(.left true 463012695312500000000000000
(.right false 235937500000000000000000000
(.stop 127 t24896 t24901)
(.stop 127 t24896 t24902))
(.right false 235937500000000000000000000
(.left false 968750000000000000000000000
(.stop 159 t24911 t24901)
(.left true 496749267578125000000000000
(.stop 127 t24886 t24901)
(.stop 127 t24887 t24901)))
(.left false 968750000000000000000000000
(.stop 127 t24911 t24902)
(.stop 127 t24912 t24902)))))))
(.left true 402519531250000000000000000
(.right false 235937500000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t24868 t24793)
(.stop 127 t24869 t24793))
(.left false 937500000000000000000000000
(.stop 127 t24868 t24794)
(.stop 127 t24869 t24794)))
(.left false 937500000000000000000000000
(.right false 235937500000000000000000000
(.left true 463012695312500000000000000
(.stop 159 t24892 t24793)
(.left false 906250000000000000000000000
(.stop 127 t24893 t24793)
(.stop 127 t24910 t24793)))
(.left true 463012695312500000000000000
(.stop 159 t24892 t24794)
(.left false 906250000000000000000000000
(.stop 127 t24893 t24794)
(.stop 127 t24910 t24794))))
(.right false 235937500000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t24896 t24793)
(.left false 968750000000000000000000000
(.stop 159 t24911 t24793)
(.stop 127 t24912 t24793)))
(.left true 463012695312500000000000000
(.stop 127 t24896 t24794)
(.left false 968750000000000000000000000
(.stop 127 t24911 t24794)
(.stop 127 t24912 t24794))))))))
(.right true 176250000000000000000000000
(.left true 309453125000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t24867 t24796)
(.stop 127 t24867 t24795))
(.left true 402519531250000000000000000
(.right true 102812500000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t24868 t24796)
(.stop 127 t24869 t24796))
(.left false 937500000000000000000000000
(.stop 159 t24868 t24795)
(.stop 127 t24869 t24795)))
(.left false 937500000000000000000000000
(.right true 102812500000000000000000000
(.left true 463012695312500000000000000
(.right true 55078125000000000000000000
(.stop 127 t24892 t24909)
(.stop 127 t24892 t24908))
(.left false 906250000000000000000000000
(.right true 55078125000000000000000000
(.left true 496749267578125000000000000
(.stop 95 t24872 t24909)
(.stop 127 t24873 t24909))
(.stop 127 t24893 t24908))
(.right true 55078125000000000000000000
(.left true 496749267578125000000000000
(.stop 127 t24874 t24909)
(.stop 159 t24875 t24909))
(.left true 496749267578125000000000000
(.stop 127 t24874 t24908)
(.stop 127 t24875 t24908)))))
(.left true 463012695312500000000000000
(.right false 330312500000000000000000000
(.stop 127 t24892 t24906)
(.stop 127 t24892 t24907))
(.right false 330312500000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t24893 t24906)
(.stop 127 t24910 t24906))
(.stop 159 t24919 t24907))))
(.right true 102812500000000000000000000
(.left true 463012695312500000000000000
(.right true 55078125000000000000000000
(.stop 127 t24896 t24909)
(.stop 127 t24896 t24908))
(.left false 968750000000000000000000000
(.right true 55078125000000000000000000
(.left true 496749267578125000000000000
(.stop 127 t24882 t24909)
(.right false 330312500000000000000000000
(.stop 127 t24883 t24921)
(.stop 127 t24883 t24922)))
(.left true 496749267578125000000000000
(.stop 127 t24882 t24908)
(.stop 127 t24883 t24908)))
(.right true 55078125000000000000000000
(.left true 496749267578125000000000000
(.stop 127 t24886 t24909)
(.right false 330312500000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t24888 t24921)
(.stop 127 t24889 t24921))
(.left false 984375000000000000000000000
(.stop 127 t24888 t24922)
(.stop 127 t24889 t24922))))
(.right false 330312500000000000000000000
(.stop 127 t24912 t24923)
(.stop 127 t24912 t24924)))))
(.left true 463012695312500000000000000
(.right false 330312500000000000000000000
(.stop 127 t24896 t24906)
(.stop 127 t24896 t24907))
(.right false 330312500000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t24911 t24906)
(.stop 127 t24912 t24906))
(.left false 968750000000000000000000000
(.stop 127 t24911 t24907)
(.stop 127 t24912 t24907))))))))
(.left true 309453125000000000000000000
(.right false 330312500000000000000000000
(.stop 127 t24867 t24797)
(.stop 127 t24867 t24798))
(.left true 402519531250000000000000000
(.left false 937500000000000000000000000
(.right false 330312500000000000000000000
(.stop 127 t24868 t24797)
(.stop 159 t24868 t24798))
(.right false 330312500000000000000000000
(.stop 127 t24869 t24797)
(.stop 127 t24869 t24798)))
(.left false 937500000000000000000000000
(.right false 330312500000000000000000000
(.left true 463012695312500000000000000
(.stop 159 t24892 t24797)
(.stop 359 t24919 t24797))
(.left true 463012695312500000000000000
(.stop 159 t24892 t24798)
(.stop 319 t24919 t24798)))
(.right false 330312500000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t24896 t24797)
(.stop 255 t24920 t24797))
(.left true 463012695312500000000000000
(.stop 127 t24896 t24798)
(.stop 191 t24920 t24798))))))))))
(.left true 905078125000000000000000000
(.left false 875000000000000000000000000
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.left false 812500000000000000000000000
(.right false 94375000000000000000000000
(.left true 611918945312500000000000000
(.right false 47187500000000000000000000
(.stop 95 t24925 t24851)
(.left false 781250000000000000000000000
(.stop 95 t24926 t24852)
(.stop 95 t24927 t24852)))
(.stop 95 t24928 t24559))
(.left true 611918945312500000000000000
(.right false 141562500000000000000000000
(.left false 781250000000000000000000000
(.stop 95 t24926 t24773)
(.stop 95 t24927 t24773))
(.right true 176250000000000000000000000
(.left false 781250000000000000000000000
(.stop 95 t24926 t24790)
(.stop 95 t24927 t24790))
(.stop 127 t24925 t24788)))
(.right false 141562500000000000000000000
(.stop 95 t24928 t24773)
(.stop 95 t24928 t24774))))
(.right false 94375000000000000000000000
(.left true 611918945312500000000000000
(.right false 47187500000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t24929 t24851)
(.stop 127 t24930 t24851))
(.left false 843750000000000000000000000
(.stop 95 t24929 t24852)
(.left true 571202392578125000000000000
(.stop 95 t24931 t24852)
(.stop 95 t24932 t24852))))
(.left false 843750000000000000000000000
(.stop 95 t24933 t24559)
(.stop 95 t24934 t24559)))
(.left true 611918945312500000000000000
(.right false 141562500000000000000000000
(.left false 843750000000000000000000000
(.right true 176250000000000000000000000
(.stop 95 t24929 t24789)
(.stop 95 t24929 t24787))
(.right true 176250000000000000000000000
(.left true 571202392578125000000000000
(.stop 95 t24931 t24789)
(.stop 95 t24932 t24789))
(.stop 159 t24930 t24787)))
(.right true 176250000000000000000000000
(.left false 843750000000000000000000000
(.stop 127 t24929 t24790)
(.right true 102812500000000000000000000
(.stop 95 t24930 t24866)
(.stop 127 t24930 t24865)))
(.left false 843750000000000000000000000
(.stop 127 t24929 t24788)
(.stop 127 t24930 t24788))))
(.right false 141562500000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t24933 t24773)
(.stop 95 t24934 t24773))
(.right true 176250000000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t24933 t24790)
(.stop 95 t24934 t24790))
(.stop 127 t24935 t24788))))))
(.left false 812500000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t24936 t24551)
(.stop 63 t24937 t24551))
(.right false 94375000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t24938 t24559)
(.stop 63 t24939 t24559))
(.left true 798051757812500000000000000
(.stop 95 t24938 t24560)
(.stop 63 t24939 t24560)))))
(.left true 700332031250000000000000000
(.right false 283125000000000000000000000
(.left false 812500000000000000000000000
(.right true 176250000000000000000000000
(.left true 611918945312500000000000000
(.right true 102812500000000000000000000
(.left false 781250000000000000000000000
(.stop 95 t24926 t24802)
(.stop 95 t24927 t24802))
(.right false 235937500000000000000000000
(.stop 127 t24925 t24901)
(.stop 127 t24925 t24902)))
(.right true 102812500000000000000000000
(.stop 95 t24928 t24802)
(.stop 95 t24928 t24801)))
(.left true 611918945312500000000000000
(.right false 235937500000000000000000000
(.stop 127 t24925 t24793)
(.stop 127 t24925 t24794))
(.stop 159 t24928 t24596)))
(.right true 176250000000000000000000000
(.left true 611918945312500000000000000
(.right true 102812500000000000000000000
(.left false 843750000000000000000000000
(.stop 127 t24929 t24802)
(.left true 571202392578125000000000000
(.stop 127 t24931 t24802)
(.stop 95 t24932 t24802)))
(.right false 235937500000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t24929 t24901)
(.stop 127 t24930 t24901))
(.left false 843750000000000000000000000
(.stop 95 t24929 t24902)
(.stop 127 t24930 t24902))))
(.right true 102812500000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t24933 t24802)
(.stop 95 t24934 t24802))
(.left false 843750000000000000000000000
(.stop 95 t24933 t24801)
(.stop 127 t24934 t24801))))
(.left true 611918945312500000000000000
(.right false 235937500000000000000000000
(.left false 843750000000000000000000000
(.stop 127 t24929 t24793)
(.stop 127 t24930 t24793))
(.left false 843750000000000000000000000
(.stop 127 t24929 t24794)
(.stop 127 t24930 t24794)))
(.right false 235937500000000000000000000
(.stop 127 t24935 t24793)
(.stop 127 t24935 t24794)))))
(.right true 176250000000000000000000000
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.right true 102812500000000000000000000
(.stop 127 t24925 t24796)
(.right false 330312500000000000000000000
(.stop 127 t24925 t24906)
(.stop 127 t24925 t24907)))
(.right true 102812500000000000000000000
(.stop 95 t24928 t24796)
(.stop 95 t24928 t24795)))
(.left true 611918945312500000000000000
(.right true 102812500000000000000000000
(.left false 843750000000000000000000000
(.stop 127 t24929 t24796)
(.right true 55078125000000000000000000
(.stop 127 t24930 t24909)
(.stop 127 t24930 t24908)))
(.right false 330312500000000000000000000
(.left false 843750000000000000000000000
(.stop 127 t24929 t24906)
(.stop 127 t24930 t24906))
(.stop 159 t24940 t24907)))
(.right true 102812500000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t24933 t24796)
(.stop 127 t24934 t24796))
(.left false 843750000000000000000000000
(.stop 95 t24933 t24795)
(.stop 127 t24934 t24795)))))
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.right false 330312500000000000000000000
(.stop 127 t24925 t24797)
(.stop 159 t24925 t24798))
(.stop 159 t24928 t24563))
(.left true 611918945312500000000000000
(.right false 330312500000000000000000000
(.stop 159 t24940 t24797)
(.stop 159 t24940 t24798))
(.right false 330312500000000000000000000
(.stop 127 t24935 t24797)
(.stop 127 t24935 t24798))))))
(.right false 283125000000000000000000000
(.left false 812500000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t24936 t24555)
(.stop 63 t24937 t24555))
(.left true 798051757812500000000000000
(.right true 176250000000000000000000000
(.stop 95 t24938 t24597)
(.stop 95 t24938 t24596))
(.stop 63 t24939 t24555)))
(.left false 812500000000000000000000000
(.left true 798051757812500000000000000
(.stop 191 t24936 t24556)
(.stop 63 t24937 t24556))
(.right true 176250000000000000000000000
(.left true 798051757812500000000000000
(.stop 127 t24938 t24564)
(.stop 63 t24939 t24564))
(.left true 798051757812500000000000000
(.stop 95 t24938 t24563)
(.stop 63 t24939 t24563)))))))
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.left false 937500000000000000000000000
(.right false 94375000000000000000000000
(.left true 611918945312500000000000000
(.right false 47187500000000000000000000
(.left false 906250000000000000000000000
(.left true 571202392578125000000000000
(.stop 95 t24941 t24851)
(.stop 95 t24942 t24851))
(.left true 571202392578125000000000000
(.right false 23593750000000000000000000
(.stop 95 t24943 t24884)
(.stop 95 t24943 t24885))
(.stop 127 t24944 t24851)))
(.left false 906250000000000000000000000
(.left true 571202392578125000000000000
(.right true 176250000000000000000000000
(.stop 95 t24941 t24877)
(.stop 95 t24941 t24876))
(.stop 95 t24942 t24852))
(.left true 571202392578125000000000000
(.right true 176250000000000000000000000
(.left false 921875000000000000000000000
(.stop 95 t24945 t24877)
(.stop 127 t24946 t24877))
(.stop 127 t24943 t24876))
(.right true 176250000000000000000000000
(.stop 127 t24944 t24877)
(.stop 127 t24944 t24876)))))
(.left false 906250000000000000000000000
(.right false 47187500000000000000000000
(.stop 95 t24947 t24851)
(.stop 95 t24947 t24852))
(.right false 47187500000000000000000000
(.left true 654962158203125000000000000
(.stop 95 t24948 t24851)
(.stop 95 t24949 t24851))
(.left true 654962158203125000000000000
(.stop 95 t24948 t24852)
(.stop 95 t24949 t24852)))))
(.left true 611918945312500000000000000
(.right true 176250000000000000000000000
(.right false 141562500000000000000000000
(.left false 906250000000000000000000000
(.left true 571202392578125000000000000
(.stop 127 t24941 t24789)
(.stop 95 t24942 t24789))
(.left true 571202392578125000000000000
(.right true 102812500000000000000000000
(.stop 127 t24943 t24895)
(.stop 127 t24943 t24894))
(.right true 102812500000000000000000000
(.stop 127 t24944 t24895)
(.stop 127 t24944 t24894))))
(.left false 906250000000000000000000000
(.right true 102812500000000000000000000
(.left true 571202392578125000000000000
(.stop 95 t24941 t24866)
(.stop 95 t24942 t24866))
(.left true 571202392578125000000000000
(.stop 95 t24941 t24865)
(.stop 95 t24942 t24865)))
(.right true 102812500000000000000000000
(.left true 571202392578125000000000000
(.stop 127 t24943 t24866)
(.stop 127 t24944 t24866))
(.left true 571202392578125000000000000
(.stop 127 t24943 t24865)
(.stop 127 t24944 t24865)))))
(.right false 141562500000000000000000000
(.left false 906250000000000000000000000
(.left true 571202392578125000000000000
(.stop 127 t24941 t24787)
(.stop 95 t24942 t24787))
(.left true 571202392578125000000000000
(.stop 127 t24943 t24787)
(.stop 127 t24944 t24787)))
(.left false 906250000000000000000000000
(.left true 571202392578125000000000000
(.stop 127 t24941 t24788)
(.stop 95 t24942 t24788))
(.left true 571202392578125000000000000
(.stop 127 t24943 t24788)
(.stop 127 t24944 t24788)))))
(.right false 141562500000000000000000000
(.left false 906250000000000000000000000
(.left true 654962158203125000000000000
(.stop 95 t24950 t24773)
(.stop 95 t24951 t24773))
(.left true 654962158203125000000000000
(.right true 176250000000000000000000000
(.stop 95 t24948 t24789)
(.stop 95 t24948 t24787))
(.stop 95 t24949 t24773)))
(.right true 176250000000000000000000000
(.left false 906250000000000000000000000
(.left true 654962158203125000000000000
(.stop 95 t24950 t24790)
(.stop 95 t24951 t24790))
(.left true 654962158203125000000000000
(.stop 127 t24948 t24790)
(.stop 95 t24949 t24790)))
(.left false 906250000000000000000000000
(.stop 95 t24947 t24788)
(.stop 127 t24952 t24788))))))
(.right false 94375000000000000000000000
(.left true 611918945312500000000000000
(.right false 47187500000000000000000000
(.left false 968750000000000000000000000
(.left true 571202392578125000000000000
(.right false 23593750000000000000000000
(.stop 127 t24953 t24884)
(.stop 127 t24953 t24885))
(.right false 23593750000000000000000000
(.stop 127 t24954 t24884)
(.left false 953125000000000000000000000
(.stop 95 t24955 t24885)
(.stop 95 t24956 t24885))))
(.left true 571202392578125000000000000
(.right false 23593750000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t24957 t24884)
(.stop 127 t24958 t24884))
(.left false 984375000000000000000000000
(.stop 127 t24957 t24885)
(.stop 159 t24958 t24885)))
(.right false 23593750000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t24959 t24884)
(.stop 127 t24960 t24884))
(.left false 984375000000000000000000000
(.stop 127 t24959 t24885)
(.left true 591269836425781250000000000
(.stop 127 t24961 t24885)
(.stop 95 t24962 t24885))))))
(.left false 968750000000000000000000000
(.left true 571202392578125000000000000
(.right true 176250000000000000000000000
(.left false 953125000000000000000000000
(.stop 127 t24963 t24877)
(.right false 70781250000000000000000000
(.stop 127 t24964 t24878)
(.stop 127 t24964 t24879)))
(.right false 70781250000000000000000000
(.stop 127 t24953 t24890)
(.stop 127 t24953 t24891)))
(.right true 176250000000000000000000000
(.left false 953125000000000000000000000
(.stop 127 t24955 t24877)
(.right false 70781250000000000000000000
(.stop 95 t24956 t24878)
(.stop 127 t24956 t24879)))
(.right false 70781250000000000000000000
(.stop 127 t24954 t24890)
(.stop 127 t24954 t24891))))
(.left true 571202392578125000000000000
(.right true 176250000000000000000000000
(.left false 984375000000000000000000000
(.right false 70781250000000000000000000
(.stop 127 t24957 t24878)
(.right true 102812500000000000000000000
(.stop 127 t24957 t24967)
(.stop 95 t24957 t24966)))
(.right false 70781250000000000000000000
(.left true 551716613769531250000000000
(.stop 127 t24968 t24878)
(.stop 127 t24969 t24878))
(.right true 102812500000000000000000000
(.stop 127 t24958 t24967)
(.stop 127 t24958 t24966))))
(.right false 70781250000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t24957 t24890)
(.stop 127 t24958 t24890))
(.stop 127 t24965 t24891)))
(.right true 176250000000000000000000000
(.left false 984375000000000000000000000
(.right false 70781250000000000000000000
(.stop 127 t24959 t24878)
(.left true 591269836425781250000000000
(.stop 127 t24971 t24879)
(.stop 95 t24972 t24879)))
(.right false 70781250000000000000000000
(.left true 591269836425781250000000000
(.stop 127 t24961 t24878)
(.stop 95 t24962 t24878))
(.left true 591269836425781250000000000
(.stop 127 t24961 t24879)
(.stop 127 t24962 t24879))))
(.right false 70781250000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t24959 t24890)
(.stop 127 t24960 t24890))
(.stop 127 t24970 t24891))))))
(.left false 968750000000000000000000000
(.right false 47187500000000000000000000
(.left true 654962158203125000000000000
(.stop 95 t24973 t24851)
(.stop 95 t24974 t24851))
(.left true 654962158203125000000000000
(.right true 176250000000000000000000000
(.stop 127 t24973 t24877)
(.stop 95 t24973 t24876))
(.stop 95 t24974 t24852)))
(.right false 47187500000000000000000000
(.left true 654962158203125000000000000
(.left false 984375000000000000000000000
(.stop 95 t24975 t24851)
(.stop 127 t24976 t24851))
(.stop 95 t24977 t24851))
(.left true 654962158203125000000000000
(.right true 176250000000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t24975 t24877)
(.stop 127 t24976 t24877))
(.stop 127 t24978 t24876))
(.stop 95 t24977 t24852)))))
(.left true 611918945312500000000000000
(.right true 176250000000000000000000000
(.right false 141562500000000000000000000
(.left false 968750000000000000000000000
(.left true 571202392578125000000000000
(.right true 102812500000000000000000000
(.left false 953125000000000000000000000
(.stop 127 t24963 t24895)
(.stop 127 t24964 t24895))
(.stop 127 t24953 t24894))
(.right true 102812500000000000000000000
(.left false 953125000000000000000000000
(.stop 127 t24955 t24895)
(.stop 127 t24956 t24895))
(.stop 127 t24954 t24894)))
(.left true 571202392578125000000000000
(.right true 102812500000000000000000000
(.left false 984375000000000000000000000
(.left true 551716613769531250000000000
(.stop 127 t24981 t24895)
(.stop 127 t24982 t24895))
(.left true 551716613769531250000000000
(.stop 127 t24968 t24895)
(.stop 127 t24969 t24895)))
(.left false 984375000000000000000000000
(.stop 127 t24957 t24894)
(.stop 127 t24958 t24894)))
(.right true 102812500000000000000000000
(.left false 984375000000000000000000000
(.left true 591269836425781250000000000
(.stop 127 t24971 t24895)
(.stop 127 t24972 t24895))
(.left true 591269836425781250000000000
(.stop 127 t24961 t24895)
(.stop 127 t24962 t24895)))
(.left false 984375000000000000000000000
(.stop 127 t24959 t24894)
(.stop 127 t24960 t24894)))))
(.left false 968750000000000000000000000
(.right true 102812500000000000000000000
(.left true 571202392578125000000000000
(.right true 55078125000000000000000000
(.stop 127 t24953 t24900)
(.stop 127 t24953 t24899))
(.left false 953125000000000000000000000
(.stop 127 t24955 t24866)
(.right true 55078125000000000000000000
(.stop 127 t24956 t24900)
(.stop 95 t24956 t24899))))
(.left true 571202392578125000000000000
(.stop 127 t24953 t24865)
(.stop 127 t24954 t24865)))
(.right true 102812500000000000000000000
(.left true 571202392578125000000000000
(.right true 55078125000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t24957 t24900)
(.stop 127 t24958 t24900))
(.stop 127 t24965 t24899))
(.left false 984375000000000000000000000
(.right true 55078125000000000000000000
(.stop 127 t24959 t24900)
(.stop 95 t24959 t24899))
(.right true 55078125000000000000000000
(.stop 127 t24960 t24900)
(.stop 127 t24960 t24899))))
(.left true 571202392578125000000000000
(.stop 127 t24965 t24865)
(.stop 127 t24970 t24865)))))
(.right false 141562500000000000000000000
(.left false 968750000000000000000000000
(.left true 571202392578125000000000000
(.stop 127 t24953 t24787)
(.stop 127 t24954 t24787))
(.left true 571202392578125000000000000
(.right false 117968750000000000000000000
(.stop 127 t24965 t24979)
(.stop 95 t24965 t24980))
(.right false 117968750000000000000000000
(.stop 127 t24970 t24979)
(.stop 95 t24970 t24980))))
(.left false 968750000000000000000000000
(.left true 571202392578125000000000000
(.stop 127 t24953 t24788)
(.stop 127 t24954 t24788))
(.left true 571202392578125000000000000
(.stop 127 t24965 t24788)
(.stop 127 t24970 t24788)))))
(.right false 141562500000000000000000000
(.left false 968750000000000000000000000
(.left true 654962158203125000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t24973 t24895)
(.stop 95 t24973 t24894))
(.stop 95 t24973 t24787))
(.stop 95 t24974 t24773))
(.left true 654962158203125000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t24975 t24895)
(.stop 127 t24976 t24895))
(.stop 127 t24978 t24894))
(.stop 127 t24978 t24787))
(.right true 176250000000000000000000000
(.stop 95 t24977 t24789)
(.stop 95 t24977 t24787))))
(.right true 176250000000000000000000000
(.left false 968750000000000000000000000
(.left true 654962158203125000000000000
(.right true 102812500000000000000000000
(.stop 127 t24973 t24866)
(.stop 95 t24973 t24865))
(.stop 95 t24974 t24790))
(.left true 654962158203125000000000000
(.right true 102812500000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t24975 t24866)
(.stop 127 t24976 t24866))
(.stop 95 t24978 t24865))
(.stop 127 t24977 t24790)))
(.left false 968750000000000000000000000
(.stop 127 t24983 t24788)
(.stop 127 t24984 t24788)))))))
(.left false 937500000000000000000000000
(.right false 94375000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t24985 t24559)
(.stop 63 t24986 t24559))
(.left true 798051757812500000000000000
(.left false 906250000000000000000000000
(.stop 95 t24987 t24560)
(.stop 127 t24988 t24560))
(.stop 63 t24986 t24560)))
(.right false 94375000000000000000000000
(.left true 798051757812500000000000000
(.left false 968750000000000000000000000
(.stop 95 t24989 t24559)
(.stop 95 t24990 t24559))
(.stop 63 t24991 t24559))
(.left true 798051757812500000000000000
(.left false 968750000000000000000000000
(.right false 141562500000000000000000000
(.stop 95 t24989 t24773)
(.stop 95 t24989 t24774))
(.right false 141562500000000000000000000
(.stop 95 t24990 t24773)
(.right true 176250000000000000000000000
(.stop 95 t24990 t24790)
(.stop 95 t24990 t24788))))
(.stop 95 t24991 t24560)))))
(.left true 700332031250000000000000000
(.right false 283125000000000000000000000
(.left false 937500000000000000000000000
(.right true 176250000000000000000000000
(.left true 611918945312500000000000000
(.right true 102812500000000000000000000
(.left false 906250000000000000000000000
(.left true 571202392578125000000000000
(.right false 235937500000000000000000000
(.stop 127 t24941 t24904)
(.stop 127 t24941 t24905))
(.right false 235937500000000000000000000
(.stop 95 t24942 t24904)
(.stop 127 t24942 t24905)))
(.left true 571202392578125000000000000
(.right false 235937500000000000000000000
(.right true 55078125000000000000000000
(.stop 95 t24943 t24916)
(.stop 95 t24943 t24915))
(.right true 55078125000000000000000000
(.stop 127 t24943 t24918)
(.stop 95 t24943 t24917)))
(.right false 235937500000000000000000000
(.stop 159 t24944 t24904)
(.right true 55078125000000000000000000
(.stop 95 t24944 t24918)
(.stop 95 t24944 t24917)))))
(.right false 235937500000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t24992 t24901)
(.left true 571202392578125000000000000
(.stop 127 t24943 t24901)
(.stop 127 t24944 t24901)))
(.left false 906250000000000000000000000
(.stop 127 t24992 t24902)
(.stop 127 t24993 t24902))))
(.right true 102812500000000000000000000
(.left false 906250000000000000000000000
(.left true 654962158203125000000000000
(.stop 95 t24950 t24802)
(.stop 95 t24951 t24802))
(.left true 654962158203125000000000000
(.right false 235937500000000000000000000
(.stop 95 t24948 t24904)
(.stop 95 t24948 t24905))
(.stop 95 t24949 t24802)))
(.left false 906250000000000000000000000
(.right false 235937500000000000000000000
(.stop 95 t24947 t24901)
(.stop 95 t24947 t24902))
(.right false 235937500000000000000000000
(.stop 127 t24952 t24901)
(.stop 127 t24952 t24902)))))
(.left true 611918945312500000000000000
(.right false 235937500000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t24992 t24793)
(.stop 127 t24993 t24793))
(.left false 906250000000000000000000000
(.stop 127 t24992 t24794)
(.stop 127 t24993 t24794)))
(.right false 235937500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t24947 t24793)
(.stop 127 t24952 t24793))
(.stop 159 t24994 t24794))))
(.right true 176250000000000000000000000
(.left true 611918945312500000000000000
(.right true 102812500000000000000000000
(.left false 968750000000000000000000000
(.left true 571202392578125000000000000
(.right false 235937500000000000000000000
(.right true 55078125000000000000000000
(.stop 127 t24953 t24916)
(.stop 127 t24953 t24915))
(.right true 55078125000000000000000000
(.left false 953125000000000000000000000
(.stop 127 t24963 t24918)
(.stop 127 t24964 t24918))
(.stop 95 t24953 t24917)))
(.right false 235937500000000000000000000
(.right true 55078125000000000000000000
(.left false 953125000000000000000000000
(.stop 95 t24955 t24916)
(.stop 127 t24956 t24916))
(.stop 127 t24954 t24915))
(.right true 55078125000000000000000000
(.left false 953125000000000000000000000
(.stop 95 t24955 t24918)
(.stop 127 t24956 t24918))
(.stop 95 t24954 t24917))))
(.left true 571202392578125000000000000
(.right false 235937500000000000000000000
(.right true 55078125000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t24957 t24916)
(.left true 551716613769531250000000000
(.stop 127 t24968 t24916)
(.stop 127 t24969 t24916)))
(.stop 127 t24965 t24915))
(.right true 55078125000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t24957 t24918)
(.left true 551716613769531250000000000
(.stop 127 t24968 t24918)
(.stop 127 t24969 t24918)))
(.stop 127 t24965 t24917)))
(.right false 235937500000000000000000000
(.right true 55078125000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t24959 t24916)
(.left true 591269836425781250000000000
(.stop 127 t24961 t24916)
(.stop 127 t24962 t24916)))
(.stop 127 t24970 t24915))
(.right true 55078125000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t24959 t24918)
(.left true 591269836425781250000000000
(.stop 127 t24961 t24918)
(.stop 127 t24962 t24918)))
(.stop 127 t24970 t24917)))))
(.right false 235937500000000000000000000
(.left false 968750000000000000000000000
(.left true 571202392578125000000000000
(.stop 127 t24953 t24901)
(.stop 127 t24954 t24901))
(.left true 571202392578125000000000000
(.stop 127 t24965 t24901)
(.stop 127 t24970 t24901)))
(.left false 968750000000000000000000000
(.stop 127 t24995 t24902)
(.stop 127 t24996 t24902))))
(.right true 102812500000000000000000000
(.left false 968750000000000000000000000
(.left true 654962158203125000000000000
(.right false 235937500000000000000000000
(.stop 127 t24973 t24904)
(.right true 55078125000000000000000000
(.stop 95 t24973 t24918)
(.stop 95 t24973 t24917)))
(.stop 95 t24974 t24802))
(.left true 654962158203125000000000000
(.right false 235937500000000000000000000
(.right true 55078125000000000000000000
(.stop 127 t24978 t24916)
(.stop 95 t24978 t24915))
(.right true 55078125000000000000000000
(.stop 127 t24978 t24918)
(.stop 95 t24978 t24917)))
(.right false 235937500000000000000000000
(.stop 95 t24977 t24904)
(.stop 95 t24977 t24905))))
(.left false 968750000000000000000000000
(.right false 235937500000000000000000000
(.stop 127 t24983 t24901)
(.stop 127 t24983 t24902))
(.right false 235937500000000000000000000
(.stop 159 t24984 t24901)
(.stop 127 t24984 t24902)))))
(.left true 611918945312500000000000000
(.right false 235937500000000000000000000
(.left false 968750000000000000000000000
(.stop 159 t24995 t24793)
(.stop 127 t24996 t24793))
(.left false 968750000000000000000000000
(.stop 127 t24995 t24794)
(.stop 127 t24996 t24794)))
(.right false 235937500000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t24983 t24793)
(.stop 127 t24984 t24793))
(.stop 255 t24997 t24794)))))
(.right true 176250000000000000000000000
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.right true 102812500000000000000000000
(.left false 906250000000000000000000000
(.right true 55078125000000000000000000
(.left true 571202392578125000000000000
(.stop 95 t24941 t24909)
(.stop 95 t24942 t24909))
(.stop 159 t24992 t24908))
(.right true 55078125000000000000000000
(.left true 571202392578125000000000000
(.right false 330312500000000000000000000
(.stop 127 t24943 t24921)
(.stop 127 t24943 t24922))
(.stop 127 t24944 t24909))
(.left true 571202392578125000000000000
(.stop 127 t24943 t24908)
(.stop 127 t24944 t24908))))
(.right false 330312500000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t24992 t24906)
(.stop 127 t24993 t24906))
(.left false 906250000000000000000000000
(.stop 127 t24992 t24907)
(.stop 127 t24993 t24907))))
(.right true 102812500000000000000000000
(.left false 906250000000000000000000000
(.left true 654962158203125000000000000
(.stop 127 t24950 t24796)
(.stop 95 t24951 t24796))
(.left true 654962158203125000000000000
(.right true 55078125000000000000000000
(.stop 95 t24948 t24909)
(.stop 95 t24948 t24908))
(.stop 95 t24949 t24796)))
(.left false 906250000000000000000000000
(.stop 127 t24947 t24795)
(.right false 330312500000000000000000000
(.stop 127 t24952 t24906)
(.stop 127 t24952 t24907)))))
(.right true 102812500000000000000000000
(.left true 611918945312500000000000000
(.left false 968750000000000000000000000
(.right true 55078125000000000000000000
(.left true 571202392578125000000000000
(.right false 330312500000000000000000000
(.left false 953125000000000000000000000
(.stop 127 t24963 t24921)
(.stop 127 t24964 t24921))
(.left false 953125000000000000000000000
(.stop 127 t24963 t24922)
(.stop 127 t24964 t24922)))
(.left false 953125000000000000000000000
(.stop 127 t24955 t24909)
(.right false 330312500000000000000000000
(.stop 127 t24956 t24921)
(.stop 127 t24956 t24922))))
(.left true 571202392578125000000000000
(.stop 127 t24953 t24908)
(.stop 127 t24954 t24908)))
(.right true 55078125000000000000000000
(.left true 571202392578125000000000000
(.right false 330312500000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t24957 t24921)
(.left true 551716613769531250000000000
(.stop 127 t24968 t24921)
(.stop 127 t24969 t24921)))
(.left false 984375000000000000000000000
(.right true 28457031250000000000000000
(.stop 127 t24957 t25001)
(.stop 95 t24957 t25000))
(.right true 28457031250000000000000000
(.stop 127 t24958 t25001)
(.stop 95 t24958 t25000))))
(.left false 984375000000000000000000000
(.right false 330312500000000000000000000
(.stop 127 t24959 t24921)
(.left true 591269836425781250000000000
(.stop 127 t24971 t24922)
(.stop 127 t24972 t24922)))
(.right false 330312500000000000000000000
(.left true 591269836425781250000000000
(.stop 127 t24961 t24921)
(.stop 127 t24962 t24921))
(.left true 591269836425781250000000000
(.stop 127 t24961 t24922)
(.stop 127 t24962 t24922)))))
(.left true 571202392578125000000000000
(.stop 127 t24965 t24908)
(.stop 127 t24970 t24908))))
(.left false 968750000000000000000000000
(.left true 654962158203125000000000000
(.right true 55078125000000000000000000
(.stop 127 t24973 t24909)
(.stop 95 t24973 t24908))
(.stop 127 t24974 t24796))
(.left true 654962158203125000000000000
(.right true 55078125000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t24975 t24909)
(.right false 330312500000000000000000000
(.stop 127 t24976 t24921)
(.stop 127 t24976 t24922)))
(.stop 127 t24978 t24908))
(.right true 55078125000000000000000000
(.stop 95 t24977 t24909)
(.stop 95 t24977 t24908)))))
(.left true 611918945312500000000000000
(.left false 968750000000000000000000000
(.right false 330312500000000000000000000
(.stop 127 t24995 t24906)
(.stop 127 t24995 t24907))
(.right false 330312500000000000000000000
(.stop 127 t24996 t24906)
(.stop 127 t24996 t24907)))
(.left false 968750000000000000000000000
(.right false 330312500000000000000000000
(.stop 127 t24983 t24906)
(.stop 127 t24983 t24907))
(.right false 330312500000000000000000000
(.stop 127 t24984 t24906)
(.stop 127 t24984 t24907))))))
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.right false 330312500000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t24992 t24797)
(.stop 127 t24993 t24797))
(.stop 255 t24998 t24798))
(.right false 330312500000000000000000000
(.stop 127 t24994 t24797)
(.stop 127 t24994 t24798)))
(.left true 611918945312500000000000000
(.right false 330312500000000000000000000
(.stop 319 t24999 t24797)
(.stop 159 t24999 t24798))
(.right false 330312500000000000000000000
(.stop 159 t24997 t24797)
(.stop 159 t24997 t24798))))))
(.right false 283125000000000000000000000
(.left false 937500000000000000000000000
(.left true 798051757812500000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t24985 t24802)
(.stop 95 t24985 t24801))
(.stop 127 t24985 t24596))
(.stop 95 t24986 t24555))
(.left true 798051757812500000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t24989 t24802)
(.stop 95 t24990 t24802))
(.left false 968750000000000000000000000
(.stop 95 t24989 t24801)
(.stop 95 t24990 t24801)))
(.right false 235937500000000000000000000
(.stop 95 t25002 t24793)
(.stop 95 t25002 t24794)))
(.right true 176250000000000000000000000
(.stop 95 t24991 t24597)
(.stop 95 t24991 t24596))))
(.left false 937500000000000000000000000
(.right true 176250000000000000000000000
(.left true 798051757812500000000000000
(.right true 102812500000000000000000000
(.stop 95 t24985 t24796)
(.stop 95 t24985 t24795))
(.stop 95 t24986 t24564))
(.left true 798051757812500000000000000
(.stop 127 t24985 t24563)
(.stop 63 t24986 t24563)))
(.right true 176250000000000000000000000
(.left true 798051757812500000000000000
(.right true 102812500000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t24989 t24796)
(.stop 127 t24990 t24796))
(.stop 127 t25002 t24795))
(.stop 95 t24991 t24564))
(.left true 798051757812500000000000000
(.stop 127 t25002 t24563)
(.stop 95 t24991 t24563))))))))
(.left false 875000000000000000000000000
(.left true 1147050781250000000000000000
(.right false 188750000000000000000000000
(.left false 812500000000000000000000000
(.stop 47 t25003 t24551)
(.stop 63 t25004 t24551))
(.left false 812500000000000000000000000
(.stop 47 t25003 t24553)
(.stop 95 t25004 t24553)))
(.stop 47 t25005 t24676))
(.left true 1147050781250000000000000000
(.right false 188750000000000000000000000
(.left false 937500000000000000000000000
(.stop 63 t25006 t24551)
(.stop 95 t25007 t24551))
(.left false 937500000000000000000000000
(.right false 283125000000000000000000000
(.stop 63 t25006 t24555)
(.stop 63 t25006 t24556))
(.right false 283125000000000000000000000
(.stop 95 t25007 t24555)
(.left true 1021411132812500000000000000
(.stop 63 t25008 t24556)
(.stop 47 t25009 t24556)))))
(.right false 188750000000000000000000000
(.stop 47 t25010 t24551)
(.stop 63 t25010 t24553))))))
(.left true 532812500000000000000000000
(.right false 566250000000000000000000000
(.left false 875000000000000000000000000
(.right true 176250000000000000000000000
(.left true 309453125000000000000000000
(.right true 102812500000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t24849 t24812)
(.stop 95 t24849 t24729))
(.right false 471875000000000000000000000
(.stop 127 t24849 t24719)
(.stop 127 t24849 t24720)))
(.right true 102812500000000000000000000
(.left true 402519531250000000000000000
(.right false 471875000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t24850 t24812)
(.stop 127 t24853 t24812))
(.left false 812500000000000000000000000
(.stop 127 t24850 t24729)
(.stop 159 t24853 t24729)))
(.left false 812500000000000000000000000
(.right false 471875000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t24854 t24812)
(.right true 55078125000000000000000000
(.stop 95 t24855 t25016)
(.stop 95 t24855 t25015)))
(.left true 463012695312500000000000000
(.stop 127 t24854 t24729)
(.right true 55078125000000000000000000
(.stop 95 t24855 t25018)
(.stop 95 t24855 t25017))))
(.right false 471875000000000000000000000
(.left true 463012695312500000000000000
(.right true 55078125000000000000000000
(.stop 95 t24856 t25016)
(.stop 127 t24856 t25015))
(.right true 55078125000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t24859 t25016)
(.stop 127 t24860 t25016))
(.stop 159 t24903 t25015)))
(.left true 463012695312500000000000000
(.right true 55078125000000000000000000
(.stop 95 t24856 t25018)
(.stop 95 t24856 t25017))
(.right true 55078125000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t24859 t25018)
(.stop 127 t24860 t25018))
(.stop 127 t24903 t25017))))))
(.left true 402519531250000000000000000
(.right false 471875000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t24850 t24719)
(.stop 127 t24853 t24719))
(.left false 812500000000000000000000000
(.stop 127 t24850 t24720)
(.stop 127 t24853 t24720)))
(.right false 471875000000000000000000000
(.left false 812500000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t24854 t24719)
(.stop 191 t24855 t24719))
(.left true 463012695312500000000000000
(.stop 159 t24856 t24719)
(.right true 143203125000000000000000000
(.stop 127 t24903 t25012)
(.stop 127 t24903 t25011))))
(.left false 812500000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t24854 t24720)
(.stop 159 t24855 t24720))
(.left true 463012695312500000000000000
(.stop 127 t24856 t24720)
(.right true 143203125000000000000000000
(.stop 127 t24903 t25014)
(.stop 127 t24903 t25013))))))))
(.left true 309453125000000000000000000
(.right false 471875000000000000000000000
(.right true 220312500000000000000000000
(.stop 127 t24849 t24807)
(.stop 159 t24849 t24813))
(.right true 220312500000000000000000000
(.stop 127 t24849 t24603)
(.stop 159 t24849 t24602)))
(.right false 471875000000000000000000000
(.left true 402519531250000000000000000
(.right true 220312500000000000000000000
(.left false 812500000000000000000000000
(.stop 191 t24850 t24807)
(.stop 159 t24853 t24807))
(.left false 812500000000000000000000000
(.stop 191 t24850 t24813)
(.stop 159 t24853 t24813)))
(.left false 812500000000000000000000000
(.left true 463012695312500000000000000
(.right true 220312500000000000000000000
(.stop 159 t24854 t24807)
(.stop 191 t24854 t24813))
(.right true 220312500000000000000000000
(.stop 191 t24855 t24807)
(.stop 191 t24855 t24813)))
(.right true 220312500000000000000000000
(.left true 463012695312500000000000000
(.stop 159 t24856 t24807)
(.stop 255 t24903 t24807))
(.left true 463012695312500000000000000
(.stop 159 t24856 t24813)
(.stop 191 t24903 t24813)))))
(.left true 402519531250000000000000000
(.right true 220312500000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t24850 t24603)
(.stop 159 t24853 t24603))
(.left false 812500000000000000000000000
(.stop 159 t24850 t24602)
(.stop 159 t24853 t24602)))
(.left false 812500000000000000000000000
(.right true 220312500000000000000000000
(.left true 463012695312500000000000000
(.stop 159 t24854 t24603)
(.stop 159 t24855 t24603))
(.left true 463012695312500000000000000
(.stop 159 t24854 t24602)
(.stop 159 t24855 t24602)))
(.right true 220312500000000000000000000
(.left true 463012695312500000000000000
(.stop 159 t24856 t24603)
(.stop 159 t24903 t24603))
(.left true 463012695312500000000000000
(.stop 159 t24856 t24602)
(.stop 159 t24903 t24602))))))))
(.right true 176250000000000000000000000
(.left true 309453125000000000000000000
(.right true 102812500000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t24867 t24812)
(.stop 95 t24867 t24729))
(.right false 471875000000000000000000000
(.stop 127 t24867 t24719)
(.stop 127 t24867 t24720)))
(.right true 102812500000000000000000000
(.left true 402519531250000000000000000
(.left false 937500000000000000000000000
(.right false 471875000000000000000000000
(.stop 127 t24868 t24812)
(.right true 55078125000000000000000000
(.stop 95 t24868 t25018)
(.stop 95 t24868 t25017)))
(.right false 471875000000000000000000000
(.right true 55078125000000000000000000
(.stop 95 t24869 t25016)
(.stop 95 t24869 t25015))
(.right true 55078125000000000000000000
(.stop 95 t24869 t25018)
(.stop 95 t24869 t25017))))
(.left false 937500000000000000000000000
(.right false 471875000000000000000000000
(.left true 463012695312500000000000000
(.right true 55078125000000000000000000
(.stop 127 t24892 t25016)
(.stop 127 t24892 t25015))
(.right true 55078125000000000000000000
(.left false 906250000000000000000000000
(.left true 496749267578125000000000000
(.stop 95 t24872 t25016)
(.stop 127 t24873 t25016))
(.left true 496749267578125000000000000
(.stop 127 t24874 t25016)
(.right true 28457031250000000000000000
(.stop 95 t24875 t25022)
(.stop 95 t24875 t25021))))
(.left false 906250000000000000000000000
(.stop 127 t24893 t25015)
(.stop 127 t24910 t25015))))
(.left true 463012695312500000000000000
(.right true 55078125000000000000000000
(.stop 127 t24892 t25018)
(.stop 95 t24892 t25017))
(.right true 55078125000000000000000000
(.left false 906250000000000000000000000
(.left true 496749267578125000000000000
(.stop 95 t24872 t25018)
(.stop 127 t24873 t25018))
(.left true 496749267578125000000000000
(.stop 127 t24874 t25018)
(.right true 28457031250000000000000000
(.stop 127 t24875 t25024)
(.stop 95 t24875 t25023))))
(.stop 191 t24919 t25017))))
(.right false 471875000000000000000000000
(.left true 463012695312500000000000000
(.right true 55078125000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t24880 t25016)
(.stop 95 t24881 t25016))
(.stop 127 t24896 t25015))
(.right true 55078125000000000000000000
(.left false 968750000000000000000000000
(.left true 496749267578125000000000000
(.stop 127 t24882 t25016)
(.right true 28457031250000000000000000
(.stop 127 t24883 t25022)
(.stop 95 t24883 t25021)))
(.left true 496749267578125000000000000
(.stop 127 t24886 t25016)
(.right true 28457031250000000000000000
(.left false 984375000000000000000000000
(.stop 127 t24888 t25022)
(.stop 127 t24889 t25022))
(.stop 95 t24887 t25021))))
(.left false 968750000000000000000000000
(.stop 127 t24911 t25015)
(.stop 127 t24912 t25015))))
(.left true 463012695312500000000000000
(.right true 55078125000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t24880 t25018)
(.stop 95 t24881 t25018))
(.stop 127 t24896 t25017))
(.right true 55078125000000000000000000
(.left false 968750000000000000000000000
(.left true 496749267578125000000000000
(.stop 127 t24882 t25018)
(.right true 28457031250000000000000000
(.stop 127 t24883 t25024)
(.stop 95 t24883 t25023)))
(.left true 496749267578125000000000000
(.stop 127 t24886 t25018)
(.right true 28457031250000000000000000
(.left false 984375000000000000000000000
(.stop 127 t24888 t25024)
(.stop 127 t24889 t25024))
(.stop 95 t24887 t25023))))
(.left false 968750000000000000000000000
(.stop 127 t24911 t25017)
(.stop 127 t24912 t25017)))))))
(.right false 471875000000000000000000000
(.left true 402519531250000000000000000
(.left false 937500000000000000000000000
(.stop 127 t24868 t24719)
(.stop 127 t24869 t24719))
(.left false 937500000000000000000000000
(.left true 463012695312500000000000000
(.stop 159 t24892 t24719)
(.right true 143203125000000000000000000
(.stop 127 t24919 t25012)
(.stop 127 t24919 t25011)))
(.left true 463012695312500000000000000
(.stop 159 t24896 t24719)
(.right true 143203125000000000000000000
(.stop 127 t24920 t25012)
(.stop 127 t24920 t25011)))))
(.left true 402519531250000000000000000
(.left false 937500000000000000000000000
(.stop 127 t24868 t24720)
(.stop 127 t24869 t24720))
(.left false 937500000000000000000000000
(.left true 463012695312500000000000000
(.stop 159 t24892 t24720)
(.right true 143203125000000000000000000
(.stop 127 t24919 t25014)
(.stop 127 t24919 t25013)))
(.left true 463012695312500000000000000
(.stop 127 t24896 t24720)
(.right true 143203125000000000000000000
(.stop 127 t24920 t25014)
(.stop 127 t24920 t25013))))))))
(.right false 471875000000000000000000000
(.left true 309453125000000000000000000
(.right true 220312500000000000000000000
(.stop 127 t24867 t24807)
(.stop 159 t24867 t24813))
(.left true 402519531250000000000000000
(.right true 220312500000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t24868 t24807)
(.stop 127 t24869 t24807))
(.left false 937500000000000000000000000
(.stop 159 t24868 t24813)
(.stop 127 t24869 t24813)))
(.left false 937500000000000000000000000
(.right true 220312500000000000000000000
(.left true 463012695312500000000000000
(.stop 159 t24892 t24807)
(.stop 255 t24919 t24807))
(.left true 463012695312500000000000000
(.stop 159 t24892 t24813)
(.stop 159 t24919 t24813)))
(.right true 220312500000000000000000000
(.left true 463012695312500000000000000
(.stop 159 t24896 t24807)
(.stop 191 t24920 t24807))
(.left true 463012695312500000000000000
(.stop 127 t24896 t24813)
(.stop 159 t24920 t24813))))))
(.left true 309453125000000000000000000
(.right true 220312500000000000000000000
(.stop 127 t24867 t24603)
(.stop 127 t24867 t24602))
(.left true 402519531250000000000000000
(.right true 220312500000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t24868 t24603)
(.stop 127 t24869 t24603))
(.stop 191 t25019 t24602))
(.right true 220312500000000000000000000
(.left false 937500000000000000000000000
(.left true 463012695312500000000000000
(.stop 159 t24892 t24603)
(.stop 159 t24919 t24603))
(.left true 463012695312500000000000000
(.stop 127 t24896 t24603)
(.stop 159 t24920 t24603)))
(.left false 937500000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t24892 t24602)
(.stop 159 t24919 t24602))
(.stop 191 t25020 t24602))))))))
(.right true 176250000000000000000000000
(.left false 875000000000000000000000000
(.left true 309453125000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t24849 t24587)
(.right false 660625000000000000000000000
(.stop 127 t24849 t24730)
(.stop 127 t24849 t24731)))
(.right true 102812500000000000000000000
(.left true 402519531250000000000000000
(.left false 812500000000000000000000000
(.right false 660625000000000000000000000
(.stop 127 t24850 t24818)
(.stop 127 t24850 t24819))
(.right true 55078125000000000000000000
(.stop 127 t24853 t25027)
(.stop 127 t24853 t25026)))
(.left false 812500000000000000000000000
(.right false 660625000000000000000000000
(.left true 463012695312500000000000000
(.right true 55078125000000000000000000
(.stop 95 t24854 t25029)
(.stop 95 t24854 t25028))
(.right true 55078125000000000000000000
(.stop 95 t24855 t25029)
(.stop 95 t24855 t25028)))
(.left true 463012695312500000000000000
(.right true 55078125000000000000000000
(.stop 95 t24854 t25031)
(.stop 95 t24854 t25030))
(.right true 55078125000000000000000000
(.stop 95 t24855 t25031)
(.stop 95 t24855 t25030))))
(.right false 660625000000000000000000000
(.left true 463012695312500000000000000
(.right true 55078125000000000000000000
(.stop 127 t24856 t25029)
(.stop 95 t24856 t25028))
(.right true 55078125000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t24859 t25029)
(.stop 127 t24860 t25029))
(.stop 127 t24903 t25028)))
(.left true 463012695312500000000000000
(.right true 55078125000000000000000000
(.stop 127 t24856 t25031)
(.stop 95 t24856 t25030))
(.right true 55078125000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t24859 t25031)
(.stop 127 t24860 t25031))
(.stop 127 t24903 t25030))))))
(.left true 402519531250000000000000000
(.right false 660625000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t24850 t24730)
(.stop 127 t24853 t24730))
(.left false 812500000000000000000000000
(.stop 127 t24850 t24731)
(.stop 127 t24853 t24731)))
(.left false 812500000000000000000000000
(.right false 660625000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t24854 t24730)
(.stop 127 t24855 t24730))
(.left true 463012695312500000000000000
(.stop 127 t24854 t24731)
(.stop 127 t24855 t24731)))
(.right false 660625000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t24856 t24730)
(.stop 159 t24903 t24730))
(.left true 463012695312500000000000000
(.stop 127 t24856 t24731)
(.stop 159 t24903 t24731)))))))
(.left true 309453125000000000000000000
(.right true 102812500000000000000000000
(.right true 55078125000000000000000000
(.stop 95 t24867 t25027)
(.stop 95 t24867 t25026))
(.stop 159 t24867 t24586))
(.right true 102812500000000000000000000
(.left true 402519531250000000000000000
(.left false 937500000000000000000000000
(.right true 55078125000000000000000000
(.stop 127 t24868 t25027)
(.stop 127 t24868 t25026))
(.right true 55078125000000000000000000
(.stop 127 t24869 t25027)
(.stop 127 t24869 t25026)))
(.left false 937500000000000000000000000
(.right false 660625000000000000000000000
(.left true 463012695312500000000000000
(.right true 55078125000000000000000000
(.stop 127 t24892 t25029)
(.stop 95 t24892 t25028))
(.right true 55078125000000000000000000
(.left false 906250000000000000000000000
(.left true 496749267578125000000000000
(.stop 95 t24872 t25029)
(.stop 127 t24873 t25029))
(.left true 496749267578125000000000000
(.stop 127 t24874 t25029)
(.right true 28457031250000000000000000
(.stop 127 t24875 t25033)
(.stop 95 t24875 t25032))))
(.stop 127 t24919 t25028)))
(.left true 463012695312500000000000000
(.right true 55078125000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t24870 t25031)
(.stop 95 t24871 t25031))
(.stop 95 t24892 t25030))
(.right true 55078125000000000000000000
(.left false 906250000000000000000000000
(.left true 496749267578125000000000000
(.stop 127 t24872 t25031)
(.stop 127 t24873 t25031))
(.left true 496749267578125000000000000
(.stop 127 t24874 t25031)
(.right true 28457031250000000000000000
(.stop 127 t24875 t25035)
(.stop 95 t24875 t25034))))
(.stop 127 t24919 t25030))))
(.right false 660625000000000000000000000
(.left true 463012695312500000000000000
(.right true 55078125000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t24880 t25029)
(.stop 127 t24881 t25029))
(.stop 95 t24896 t25028))
(.right true 55078125000000000000000000
(.left false 968750000000000000000000000
(.left true 496749267578125000000000000
(.stop 127 t24882 t25029)
(.right true 28457031250000000000000000
(.stop 127 t24883 t25033)
(.stop 95 t24883 t25032)))
(.left true 496749267578125000000000000
(.stop 127 t24886 t25029)
(.right true 28457031250000000000000000
(.left false 984375000000000000000000000
(.stop 127 t24888 t25033)
(.stop 127 t24889 t25033))
(.stop 95 t24887 t25032))))
(.stop 127 t24920 t25028)))
(.left true 463012695312500000000000000
(.right true 55078125000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t24880 t25031)
(.stop 127 t24881 t25031))
(.stop 95 t24896 t25030))
(.right true 55078125000000000000000000
(.left false 968750000000000000000000000
(.left true 496749267578125000000000000
(.stop 127 t24882 t25031)
(.right true 28457031250000000000000000
(.stop 127 t24883 t25035)
(.stop 95 t24883 t25034)))
(.left true 496749267578125000000000000
(.stop 127 t24886 t25031)
(.right true 28457031250000000000000000
(.left false 984375000000000000000000000
(.stop 127 t24888 t25035)
(.stop 127 t24889 t25035))
(.stop 95 t24887 t25034))))
(.stop 127 t24920 t25030))))))
(.left true 402519531250000000000000000
(.right false 660625000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t24868 t24730)
(.stop 127 t24869 t24730))
(.left false 937500000000000000000000000
(.stop 127 t24868 t24731)
(.stop 127 t24869 t24731)))
(.left false 937500000000000000000000000
(.right false 660625000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t24892 t24730)
(.stop 159 t24919 t24730))
(.left true 463012695312500000000000000
(.stop 127 t24892 t24731)
(.stop 159 t24919 t24731)))
(.right false 660625000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t24896 t24730)
(.stop 159 t24920 t24730))
(.left true 463012695312500000000000000
(.stop 127 t24896 t24731)
(.stop 159 t24920 t24731))))))))
(.left false 875000000000000000000000000
(.left true 309453125000000000000000000
(.right true 220312500000000000000000000
(.right false 660625000000000000000000000
(.stop 127 t24849 t24607)
(.stop 127 t24849 t24609))
(.right false 660625000000000000000000000
(.stop 159 t24849 t24606)
(.stop 127 t24849 t24608)))
(.left true 402519531250000000000000000
(.right true 220312500000000000000000000
(.right false 660625000000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t24850 t24607)
(.stop 159 t24853 t24607))
(.left false 812500000000000000000000000
(.stop 159 t24850 t24609)
(.stop 159 t24853 t24609)))
(.right false 660625000000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t24850 t24606)
(.stop 159 t24853 t24606))
(.left false 812500000000000000000000000
(.stop 159 t24850 t24608)
(.stop 127 t24853 t24608))))
(.right false 660625000000000000000000000
(.right true 220312500000000000000000000
(.left false 812500000000000000000000000
(.left true 463012695312500000000000000
(.stop 159 t24854 t24607)
(.stop 159 t24855 t24607))
(.left true 463012695312500000000000000
(.stop 159 t24856 t24607)
(.stop 159 t24903 t24607)))
(.left false 812500000000000000000000000
(.left true 463012695312500000000000000
(.stop 159 t24854 t24606)
(.stop 159 t24855 t24606))
(.left true 463012695312500000000000000
(.stop 127 t24856 t24606)
(.stop 159 t24903 t24606))))
(.right true 220312500000000000000000000
(.left false 812500000000000000000000000
(.left true 463012695312500000000000000
(.stop 159 t24854 t24609)
(.stop 159 t24855 t24609))
(.left true 463012695312500000000000000
(.stop 159 t24856 t24609)
(.stop 159 t24903 t24609)))
(.left false 812500000000000000000000000
(.left true 463012695312500000000000000
(.stop 159 t24854 t24608)
(.stop 159 t24855 t24608))
(.left true 463012695312500000000000000
(.stop 127 t24856 t24608)
(.stop 159 t24903 t24608)))))))
(.left true 309453125000000000000000000
(.right true 220312500000000000000000000
(.stop 319 t24867 t24611)
(.right false 660625000000000000000000000
(.stop 127 t24867 t24606)
(.stop 127 t24867 t24608)))
(.left true 402519531250000000000000000
(.right true 220312500000000000000000000
(.right false 660625000000000000000000000
(.stop 191 t25019 t24607)
(.stop 191 t25019 t24609))
(.right false 660625000000000000000000000
(.stop 159 t25019 t24606)
(.stop 159 t25019 t24608)))
(.right true 220312500000000000000000000
(.right false 660625000000000000000000000
(.left false 937500000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t24892 t24607)
(.stop 159 t24919 t24607))
(.stop 255 t25020 t24607))
(.left false 937500000000000000000000000
(.stop 255 t25025 t24609)
(.stop 191 t25020 t24609)))
(.right false 660625000000000000000000000
(.left false 937500000000000000000000000
(.stop 255 t25025 t24606)
(.stop 159 t25020 t24606))
(.left false 937500000000000000000000000
(.stop 191 t25025 t24608)
(.stop 159 t25020 t24608)))))))))
(.left true 905078125000000000000000000
(.right false 566250000000000000000000000
(.left false 875000000000000000000000000
(.left true 700332031250000000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.right false 471875000000000000000000000
(.left false 781250000000000000000000000
(.stop 95 t24926 t24812)
(.stop 95 t24927 t24812))
(.right true 55078125000000000000000000
(.stop 95 t24925 t25018)
(.stop 95 t24925 t25017)))
(.right false 471875000000000000000000000
(.stop 95 t24928 t24812)
(.stop 95 t24928 t24729)))
(.left true 611918945312500000000000000
(.right false 471875000000000000000000000
(.left false 843750000000000000000000000
(.right true 55078125000000000000000000
(.stop 95 t24929 t25016)
(.stop 95 t24929 t25015))
(.right true 55078125000000000000000000
(.stop 127 t24930 t25016)
(.stop 127 t24930 t25015)))
(.right true 55078125000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t24929 t25018)
(.stop 127 t24930 t25018))
(.stop 127 t24940 t25017)))
(.right false 471875000000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t24933 t24812)
(.stop 127 t24934 t24812))
(.left false 843750000000000000000000000
(.stop 95 t24933 t24729)
(.stop 127 t24934 t24729)))))
(.left false 812500000000000000000000000
(.right false 471875000000000000000000000
(.left true 611918945312500000000000000
(.stop 191 t24925 t24719)
(.stop 95 t24928 t24719))
(.left true 611918945312500000000000000
(.stop 159 t24925 t24720)
(.stop 95 t24928 t24720)))
(.right false 471875000000000000000000000
(.left true 611918945312500000000000000
(.left false 843750000000000000000000000
(.stop 127 t24929 t24719)
(.stop 159 t24930 t24719))
(.stop 159 t24935 t24719))
(.left true 611918945312500000000000000
(.right true 143203125000000000000000000
(.stop 127 t24940 t25014)
(.stop 127 t24940 t25013))
(.stop 127 t24935 t24720)))))
(.right false 471875000000000000000000000
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 159 t24925 t24807)
(.stop 159 t24925 t24813))
(.stop 159 t24928 t24569))
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 255 t24940 t24807)
(.stop 159 t24940 t24813))
(.right true 220312500000000000000000000
(.stop 127 t24935 t24807)
(.stop 127 t24935 t24813))))
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 159 t24925 t24603)
(.stop 159 t24925 t24602))
(.stop 159 t24928 t24570))
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 159 t24940 t24603)
(.stop 159 t24940 t24602))
(.right true 220312500000000000000000000
(.stop 127 t24935 t24603)
(.stop 127 t24935 t24602))))))
(.right true 176250000000000000000000000
(.left false 812500000000000000000000000
(.left true 798051757812500000000000000
(.right false 471875000000000000000000000
(.stop 95 t24936 t24578)
(.stop 95 t24936 t24579))
(.stop 95 t24937 t24571))
(.left true 798051757812500000000000000
(.right false 471875000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t24938 t24812)
(.stop 95 t24938 t24719))
(.right true 102812500000000000000000000
(.stop 95 t24938 t24729)
(.stop 95 t24938 t24720)))
(.stop 127 t24939 t24571)))
(.right false 471875000000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t25036 t24569)
(.left true 798051757812500000000000000
(.stop 95 t24938 t24569)
(.stop 63 t24939 t24569)))
(.left false 812500000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t24936 t24570)
(.stop 63 t24937 t24570))
(.left true 798051757812500000000000000
(.stop 95 t24938 t24570)
(.stop 63 t24939 t24570))))))
(.left true 700332031250000000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.right false 471875000000000000000000000
(.left false 906250000000000000000000000
(.right true 55078125000000000000000000
(.left true 571202392578125000000000000
(.stop 127 t24941 t25016)
(.stop 95 t24942 t25016))
(.stop 127 t24992 t25015))
(.right true 55078125000000000000000000
(.left true 571202392578125000000000000
(.right true 28457031250000000000000000
(.stop 95 t24943 t25022)
(.stop 95 t24943 t25021))
(.left false 921875000000000000000000000
(.stop 95 t25037 t25016)
(.stop 127 t25038 t25016)))
(.stop 127 t24993 t25015)))
(.right true 55078125000000000000000000
(.left false 906250000000000000000000000
(.left true 571202392578125000000000000
(.stop 127 t24941 t25018)
(.stop 95 t24942 t25018))
(.left true 571202392578125000000000000
(.right true 28457031250000000000000000
(.stop 95 t24943 t25024)
(.stop 95 t24943 t25023))
(.right true 28457031250000000000000000
(.stop 95 t24944 t25024)
(.stop 95 t24944 t25023))))
(.left false 906250000000000000000000000
(.stop 127 t24992 t25017)
(.stop 127 t24993 t25017))))
(.right false 471875000000000000000000000
(.left false 906250000000000000000000000
(.left true 654962158203125000000000000
(.stop 127 t24950 t24812)
(.stop 95 t24951 t24812))
(.right true 55078125000000000000000000
(.left true 654962158203125000000000000
(.stop 95 t24948 t25016)
(.stop 95 t24949 t25016))
(.stop 127 t24952 t25015)))
(.left false 906250000000000000000000000
(.right true 55078125000000000000000000
(.stop 95 t24947 t25018)
(.stop 95 t24947 t25017))
(.right true 55078125000000000000000000
(.left true 654962158203125000000000000
(.stop 95 t24948 t25018)
(.stop 95 t24949 t25018))
(.stop 95 t24952 t25017)))))
(.left true 611918945312500000000000000
(.right false 471875000000000000000000000
(.left false 968750000000000000000000000
(.right true 55078125000000000000000000
(.left true 571202392578125000000000000
(.right true 28457031250000000000000000
(.left false 953125000000000000000000000
(.stop 95 t24963 t25022)
(.stop 127 t24964 t25022))
(.stop 95 t24953 t25021))
(.left false 953125000000000000000000000
(.stop 159 t24955 t25016)
(.right true 28457031250000000000000000
(.stop 127 t24956 t25022)
(.stop 95 t24956 t25021))))
(.stop 127 t24995 t25015))
(.right true 55078125000000000000000000
(.left true 571202392578125000000000000
(.right true 28457031250000000000000000
(.left false 984375000000000000000000000
(.stop 127 t24957 t25022)
(.left true 551716613769531250000000000
(.stop 127 t24968 t25022)
(.stop 127 t24969 t25022)))
(.stop 127 t24965 t25021))
(.left false 984375000000000000000000000
(.right true 28457031250000000000000000
(.stop 127 t24959 t25022)
(.stop 95 t24959 t25021))
(.right true 28457031250000000000000000
(.left true 591269836425781250000000000
(.stop 127 t24961 t25022)
(.stop 127 t24962 t25022))
(.stop 95 t24960 t25021))))
(.stop 127 t24996 t25015)))
(.right true 55078125000000000000000000
(.left false 968750000000000000000000000
(.left true 571202392578125000000000000
(.right true 28457031250000000000000000
(.left false 953125000000000000000000000
(.stop 95 t24963 t25024)
(.stop 127 t24964 t25024))
(.stop 95 t24953 t25023))
(.right true 28457031250000000000000000
(.left false 953125000000000000000000000
(.stop 95 t24955 t25024)
(.stop 127 t24956 t25024))
(.stop 95 t24954 t25023)))
(.left true 571202392578125000000000000
(.right true 28457031250000000000000000
(.left false 984375000000000000000000000
(.stop 127 t24957 t25024)
(.left true 551716613769531250000000000
(.stop 127 t24968 t25024)
(.stop 127 t24969 t25024)))
(.stop 95 t24965 t25023))
(.right true 28457031250000000000000000
(.left false 984375000000000000000000000
(.stop 127 t24959 t25024)
(.left true 591269836425781250000000000
(.stop 127 t24961 t25024)
(.stop 127 t24962 t25024)))
(.stop 95 t24970 t25023))))
(.left false 968750000000000000000000000
(.stop 127 t24995 t25017)
(.stop 127 t24996 t25017))))
(.right false 471875000000000000000000000
(.left false 968750000000000000000000000
(.right true 55078125000000000000000000
(.left true 654962158203125000000000000
(.stop 127 t24973 t25016)
(.stop 95 t24974 t25016))
(.stop 127 t24983 t25015))
(.right true 55078125000000000000000000
(.left true 654962158203125000000000000
(.left false 984375000000000000000000000
(.stop 127 t24975 t25016)
(.right true 28457031250000000000000000
(.stop 127 t24976 t25022)
(.stop 95 t24976 t25021)))
(.stop 95 t24977 t25016))
(.stop 127 t24984 t25015)))
(.left false 968750000000000000000000000
(.right true 55078125000000000000000000
(.left true 654962158203125000000000000
(.stop 127 t24973 t25018)
(.stop 95 t24974 t25018))
(.stop 95 t24983 t25017))
(.right true 55078125000000000000000000
(.left true 654962158203125000000000000
(.left false 984375000000000000000000000
(.stop 127 t24975 t25018)
(.right true 28457031250000000000000000
(.stop 127 t24976 t25024)
(.stop 95 t24976 t25023)))
(.stop 95 t24977 t25018))
(.stop 127 t24984 t25017))))))
(.left false 937500000000000000000000000
(.right false 471875000000000000000000000
(.left true 611918945312500000000000000
(.left false 906250000000000000000000000
(.stop 159 t24992 t24719)
(.stop 191 t24993 t24719))
(.left false 906250000000000000000000000
(.stop 127 t24947 t24719)
(.stop 127 t24952 t24719)))
(.left true 611918945312500000000000000
(.right true 143203125000000000000000000
(.stop 127 t24998 t25014)
(.stop 127 t24998 t25013))
(.stop 159 t24994 t24720)))
(.right false 471875000000000000000000000
(.left true 611918945312500000000000000
(.left false 968750000000000000000000000
(.stop 191 t24995 t24719)
(.stop 159 t24996 t24719))
(.left false 968750000000000000000000000
(.stop 127 t24983 t24719)
(.stop 127 t24984 t24719)))
(.left true 611918945312500000000000000
(.right true 143203125000000000000000000
(.stop 127 t24999 t25014)
(.stop 127 t24999 t25013))
(.left false 968750000000000000000000000
(.stop 127 t24983 t24720)
(.stop 127 t24984 t24720))))))
(.right false 471875000000000000000000000
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 255 t24998 t24807)
(.stop 159 t24998 t24813))
(.right true 220312500000000000000000000
(.stop 159 t24994 t24807)
(.stop 127 t24994 t24813)))
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 159 t24999 t24807)
(.stop 127 t24999 t24813))
(.right true 220312500000000000000000000
(.stop 159 t24997 t24807)
(.stop 127 t24997 t24813))))
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 159 t24998 t24603)
(.stop 127 t24998 t24602))
(.right true 220312500000000000000000000
(.stop 127 t24994 t24603)
(.stop 127 t24994 t24602)))
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 159 t24999 t24603)
(.stop 127 t24999 t24602))
(.right true 220312500000000000000000000
(.stop 127 t24997 t24603)
(.stop 127 t24997 t24602))))))
(.right true 176250000000000000000000000
(.left false 937500000000000000000000000
(.right true 102812500000000000000000000
(.left true 798051757812500000000000000
(.right false 471875000000000000000000000
(.stop 127 t24985 t24812)
(.stop 127 t24985 t24729))
(.stop 95 t24986 t24583))
(.right false 471875000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t24985 t24719)
(.stop 63 t24986 t24719))
(.left true 798051757812500000000000000
(.stop 95 t24985 t24720)
(.stop 63 t24986 t24720))))
(.right true 102812500000000000000000000
(.left true 798051757812500000000000000
(.right false 471875000000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t24989 t24812)
(.stop 127 t24990 t24812))
(.left false 968750000000000000000000000
(.stop 95 t24989 t24729)
(.stop 127 t24990 t24729)))
(.stop 95 t24991 t24583))
(.right false 471875000000000000000000000
(.left true 798051757812500000000000000
(.stop 127 t25002 t24719)
(.stop 95 t24991 t24719))
(.left true 798051757812500000000000000
(.stop 95 t25002 t24720)
(.stop 95 t24991 t24720)))))
(.right false 471875000000000000000000000
(.left false 937500000000000000000000000
(.left true 798051757812500000000000000
(.stop 127 t24985 t24569)
(.stop 95 t24986 t24569))
(.left true 798051757812500000000000000
(.stop 127 t25002 t24569)
(.stop 95 t24991 t24569)))
(.left false 937500000000000000000000000
(.left true 798051757812500000000000000
(.stop 127 t24985 t24570)
(.stop 95 t24986 t24570))
(.left true 798051757812500000000000000
(.stop 127 t25002 t24570)
(.stop 95 t24991 t24570)))))))
(.left false 875000000000000000000000000
(.left true 700332031250000000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.right false 660625000000000000000000000
(.right true 55078125000000000000000000
(.stop 95 t24925 t25029)
(.stop 95 t24925 t25028))
(.right true 55078125000000000000000000
(.stop 95 t24925 t25031)
(.stop 95 t24925 t25030)))
(.right false 660625000000000000000000000
(.stop 95 t24928 t24818)
(.stop 95 t24928 t24819)))
(.left true 611918945312500000000000000
(.right false 660625000000000000000000000
(.right true 55078125000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t24929 t25029)
(.stop 127 t24930 t25029))
(.stop 127 t24940 t25028))
(.right true 55078125000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t24929 t25031)
(.stop 127 t24930 t25031))
(.stop 127 t24940 t25030)))
(.right false 660625000000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t24933 t24818)
(.right true 55078125000000000000000000
(.stop 95 t24934 t25029)
(.stop 95 t24934 t25028)))
(.right true 55078125000000000000000000
(.stop 127 t24935 t25031)
(.stop 95 t24935 t25030)))))
(.left false 812500000000000000000000000
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t24925 t24730)
(.stop 95 t24928 t24730))
(.left true 611918945312500000000000000
(.stop 127 t24925 t24731)
(.stop 95 t24928 t24731)))
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 159 t24940 t24730)
(.stop 127 t24935 t24730))
(.left true 611918945312500000000000000
(.stop 127 t24940 t24731)
(.stop 127 t24935 t24731)))))
(.left false 812500000000000000000000000
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 159 t24925 t24607)
(.stop 159 t24925 t24606))
(.stop 159 t24928 t24576))
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 159 t24925 t24609)
(.stop 159 t24925 t24608))
(.right true 220312500000000000000000000
(.stop 127 t24928 t24609)
(.stop 127 t24928 t24608))))
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 159 t24940 t24607)
(.stop 127 t24940 t24606))
(.right true 220312500000000000000000000
(.stop 127 t24935 t24607)
(.stop 127 t24935 t24606)))
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 159 t24940 t24609)
(.stop 127 t24940 t24608))
(.right true 220312500000000000000000000
(.stop 127 t24935 t24609)
(.stop 127 t24935 t24608))))))
(.right true 176250000000000000000000000
(.left false 812500000000000000000000000
(.left true 798051757812500000000000000
(.right true 102812500000000000000000000
(.stop 95 t24936 t24587)
(.stop 95 t24936 t24586))
(.stop 95 t24937 t24573))
(.right true 102812500000000000000000000
(.left true 798051757812500000000000000
(.stop 159 t24938 t24587)
(.stop 63 t24939 t24587))
(.left true 798051757812500000000000000
(.stop 127 t24938 t24586)
(.stop 95 t24939 t24586))))
(.left false 812500000000000000000000000
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.stop 95 t24936 t24576)
(.stop 95 t24936 t24577))
(.stop 95 t24937 t24572))
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.stop 95 t24938 t24576)
(.stop 95 t24938 t24577))
(.stop 95 t24939 t24572)))))
(.right true 176250000000000000000000000
(.left true 700332031250000000000000000
(.right true 102812500000000000000000000
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.right false 660625000000000000000000000
(.right true 55078125000000000000000000
(.left false 906250000000000000000000000
(.left true 571202392578125000000000000
(.stop 127 t24941 t25029)
(.stop 95 t24942 t25029))
(.left true 571202392578125000000000000
(.right true 28457031250000000000000000
(.stop 127 t24943 t25033)
(.stop 95 t24943 t25032))
(.right true 28457031250000000000000000
(.stop 95 t24944 t25033)
(.stop 95 t24944 t25032))))
(.stop 127 t24998 t25028))
(.right true 55078125000000000000000000
(.left false 906250000000000000000000000
(.left true 571202392578125000000000000
(.stop 127 t24941 t25031)
(.stop 127 t24942 t25031))
(.left true 571202392578125000000000000
(.right true 28457031250000000000000000
(.stop 127 t24943 t25035)
(.stop 95 t24943 t25034))
(.right true 28457031250000000000000000
(.stop 95 t24944 t25035)
(.stop 95 t24944 t25034))))
(.stop 127 t24998 t25030)))
(.right false 660625000000000000000000000
(.left false 906250000000000000000000000
(.right true 55078125000000000000000000
(.stop 127 t24947 t25029)
(.stop 95 t24947 t25028))
(.right true 55078125000000000000000000
(.left true 654962158203125000000000000
(.stop 95 t24948 t25029)
(.stop 95 t24949 t25029))
(.stop 95 t24952 t25028)))
(.right true 55078125000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t24947 t25031)
(.left true 654962158203125000000000000
(.stop 95 t24948 t25031)
(.stop 95 t24949 t25031)))
(.stop 127 t24994 t25030))))
(.left true 611918945312500000000000000
(.right false 660625000000000000000000000
(.right true 55078125000000000000000000
(.left false 968750000000000000000000000
(.left true 571202392578125000000000000
(.right true 28457031250000000000000000
(.left false 953125000000000000000000000
(.stop 95 t24963 t25033)
(.stop 127 t24964 t25033))
(.stop 95 t24953 t25032))
(.right true 28457031250000000000000000
(.left false 953125000000000000000000000
(.stop 95 t24955 t25033)
(.stop 127 t24956 t25033))
(.stop 95 t24954 t25032)))
(.left true 571202392578125000000000000
(.right true 28457031250000000000000000
(.left false 984375000000000000000000000
(.stop 127 t24957 t25033)
(.left true 551716613769531250000000000
(.stop 127 t24968 t25033)
(.stop 127 t24969 t25033)))
(.stop 95 t24965 t25032))
(.right true 28457031250000000000000000
(.left false 984375000000000000000000000
(.stop 127 t24959 t25033)
(.left true 591269836425781250000000000
(.stop 127 t24961 t25033)
(.stop 127 t24962 t25033)))
(.stop 95 t24970 t25032))))
(.stop 159 t24999 t25028))
(.right true 55078125000000000000000000
(.left false 968750000000000000000000000
(.left true 571202392578125000000000000
(.right true 28457031250000000000000000
(.left false 953125000000000000000000000
(.stop 127 t24963 t25035)
(.stop 127 t24964 t25035))
(.stop 95 t24953 t25034))
(.right true 28457031250000000000000000
(.left false 953125000000000000000000000
(.stop 95 t24955 t25035)
(.stop 127 t24956 t25035))
(.stop 95 t24954 t25034)))
(.left true 571202392578125000000000000
(.right true 28457031250000000000000000
(.left false 984375000000000000000000000
(.stop 127 t24957 t25035)
(.left true 551716613769531250000000000
(.stop 127 t24968 t25035)
(.stop 127 t24969 t25035)))
(.stop 95 t24965 t25034))
(.right true 28457031250000000000000000
(.left false 984375000000000000000000000
(.stop 127 t24959 t25035)
(.left true 591269836425781250000000000
(.stop 127 t24961 t25035)
(.stop 127 t24962 t25035)))
(.stop 95 t24970 t25034))))
(.stop 127 t24999 t25030)))
(.right false 660625000000000000000000000
(.left false 968750000000000000000000000
(.right true 55078125000000000000000000
(.left true 654962158203125000000000000
(.right true 28457031250000000000000000
(.stop 95 t24973 t25033)
(.stop 95 t24973 t25032))
(.stop 95 t24974 t25029))
(.stop 95 t24983 t25028))
(.right true 55078125000000000000000000
(.left true 654962158203125000000000000
(.right true 28457031250000000000000000
(.stop 127 t24978 t25033)
(.stop 95 t24978 t25032))
(.stop 95 t24977 t25029))
(.stop 95 t24984 t25028)))
(.right true 55078125000000000000000000
(.left false 968750000000000000000000000
(.left true 654962158203125000000000000
(.right true 28457031250000000000000000
(.stop 95 t24973 t25035)
(.stop 95 t24973 t25034))
(.stop 95 t24974 t25031))
(.left true 654962158203125000000000000
(.right true 28457031250000000000000000
(.stop 159 t24978 t25035)
(.stop 95 t24978 t25034))
(.stop 95 t24977 t25031)))
(.stop 127 t24997 t25030)))))
(.left false 937500000000000000000000000
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 159 t24998 t24730)
(.stop 127 t24994 t24730))
(.left true 611918945312500000000000000
(.stop 159 t24998 t24731)
(.stop 127 t24994 t24731)))
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 159 t24999 t24730)
(.stop 159 t24997 t24730))
(.left true 611918945312500000000000000
(.stop 127 t24999 t24731)
(.stop 127 t24997 t24731)))))
(.left false 937500000000000000000000000
(.right true 102812500000000000000000000
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.stop 159 t24985 t24818)
(.left false 906250000000000000000000000
(.stop 95 t24987 t24819)
(.stop 95 t24988 t24819)))
(.stop 95 t24986 t24587))
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.stop 95 t24985 t24730)
(.stop 95 t24985 t24731))
(.stop 95 t24986 t24586)))
(.right true 102812500000000000000000000
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t24989 t24818)
(.right true 55078125000000000000000000
(.stop 95 t24990 t25029)
(.stop 95 t24990 t25028)))
(.left false 968750000000000000000000000
(.stop 127 t24989 t24819)
(.right true 55078125000000000000000000
(.stop 95 t24990 t25031)
(.stop 95 t24990 t25030))))
(.stop 95 t24991 t24587))
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.stop 95 t25002 t24730)
(.stop 95 t25002 t24731))
(.stop 95 t24991 t24586)))))
(.left true 700332031250000000000000000
(.left false 937500000000000000000000000
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 127 t24998 t24607)
(.stop 127 t24998 t24606))
(.right true 220312500000000000000000000
(.stop 127 t24994 t24607)
(.stop 127 t24994 t24606)))
(.right true 220312500000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t24998 t24609)
(.stop 127 t24994 t24609))
(.stop 159 t25039 t24608)))
(.right false 660625000000000000000000000
(.right true 220312500000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t24999 t24607)
(.stop 127 t24997 t24607))
(.stop 159 t25040 t24606))
(.right true 220312500000000000000000000
(.stop 191 t25040 t24609)
(.stop 159 t25040 t24608))))
(.left false 937500000000000000000000000
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.stop 127 t24985 t24576)
(.stop 127 t24985 t24577))
(.stop 95 t24986 t24572))
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.stop 127 t25002 t24576)
(.stop 127 t25002 t24577))
(.stop 127 t24991 t24572)))))))
(.left false 875000000000000000000000000
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.left false 812500000000000000000000000
(.stop 63 t25003 t24685)
(.right true 176250000000000000000000000
(.stop 63 t25004 t24571)
(.stop 63 t25004 t24842)))
(.stop 47 t25005 t24685))
(.left true 1147050781250000000000000000
(.left false 812500000000000000000000000
(.stop 95 t25003 t24689)
(.right true 176250000000000000000000000
(.stop 95 t25004 t24573)
(.stop 63 t25004 t24572)))
(.stop 47 t25005 t24689)))
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.left false 937500000000000000000000000
(.right true 176250000000000000000000000
(.stop 95 t25006 t24571)
(.stop 95 t25006 t24842))
(.right true 176250000000000000000000000
(.left true 1021411132812500000000000000
(.stop 95 t25008 t24571)
(.stop 47 t25009 t24571))
(.stop 95 t25007 t24842)))
(.left false 937500000000000000000000000
(.stop 47 t25041 t24685)
(.stop 47 t25042 t24685)))
(.left true 1147050781250000000000000000
(.left false 937500000000000000000000000
(.right true 176250000000000000000000000
(.stop 127 t25006 t24573)
(.stop 95 t25006 t24572))
(.right true 176250000000000000000000000
(.left true 1021411132812500000000000000
(.stop 95 t25008 t24573)
(.stop 63 t25009 t24573))
(.stop 95 t25007 t24572)))
(.left false 937500000000000000000000000
(.stop 47 t25041 t24689)
(.stop 47 t25042 t24689)))))))))
(.left false 750000000000000000000000000
(.left true 2915312500000000000000000000
(.left true 2096328125000000000000000000
(.left false 625000000000000000000000000
(.right false 377500000000000000000000000
(.stop 31 t25043 t24676)
(.stop 31 t25043 t24757))
(.right false 377500000000000000000000000
(.stop 31 t25044 t24676)
(.stop 47 t25044 t24757)))
(.left false 625000000000000000000000000
(.stop 23 t25045 t24759)
(.stop 23 t25046 t24759)))
(.left true 3883203125000000000000000000
(.left false 625000000000000000000000000
(.stop 15 t25047 t24759)
(.stop 15 t25048 t24759))
(.left false 625000000000000000000000000
(.stop 15 t25049 t24759)
(.stop 15 t25050 t24759))))
(.left true 2915312500000000000000000000
(.left false 875000000000000000000000000
(.left true 2096328125000000000000000000
(.right false 377500000000000000000000000
(.stop 47 t25051 t24676)
(.left true 1742675781250000000000000000
(.stop 31 t25052 t24757)
(.stop 23 t25053 t24757)))
(.right false 377500000000000000000000000
(.stop 23 t25054 t24676)
(.stop 23 t25054 t24757)))
(.left true 2096328125000000000000000000
(.right false 377500000000000000000000000
(.left true 1742675781250000000000000000
(.stop 31 t25055 t24676)
(.stop 23 t25056 t24676))
(.left true 1742675781250000000000000000
(.right false 566250000000000000000000000
(.stop 31 t25055 t24685)
(.stop 31 t25055 t24689))
(.stop 31 t25056 t24757)))
(.right false 377500000000000000000000000
(.stop 31 t25057 t24676)
(.stop 31 t25057 t24757))))
(.left false 875000000000000000000000000
(.left true 3883203125000000000000000000
(.stop 23 t25058 t24759)
(.stop 15 t25059 t24759))
(.left true 3883203125000000000000000000
(.left true 3380644531250000000000000000
(.stop 15 t25060 t24759)
(.stop 15 t25061 t24759))
(.left true 4422988281250000000000000000
(.stop 15 t25062 t24759)
(.stop 11 t25063 t24759))))))))

theorem tree01_ok : Route.test 92 359 62339938942785 tree01 x0 y1 = true := by
  decide +kernel

def tree00 : Route gx gy :=
(.left false 500000000000000000000000000
(.left true 1426250000000000000000000000
(.left false 250000000000000000000000000
(.right false 377500000000000000000000000
(.left true 532812500000000000000000000
(.right false 188750000000000000000000000
(.left false 125000000000000000000000000
(.left true 309453125000000000000000000
(.stop 63 t24664 t24624)
(.stop 63 t25064 t24624))
(.left true 309453125000000000000000000
(.stop 63 t24662 t24624)
(.stop 95 t24663 t24624)))
(.left false 125000000000000000000000000
(.left true 309453125000000000000000000
(.right false 283125000000000000000000000
(.stop 63 t24664 t24625)
(.stop 63 t24664 t24626))
(.right false 283125000000000000000000000
(.stop 63 t25064 t24625)
(.stop 63 t25064 t24626)))
(.left true 309453125000000000000000000
(.right false 283125000000000000000000000
(.stop 63 t24662 t24625)
(.stop 159 t24662 t24626))
(.right false 283125000000000000000000000
(.left true 402519531250000000000000000
(.stop 63 t24669 t24625)
(.stop 63 t24670 t24625))
(.left true 402519531250000000000000000
(.stop 95 t24669 t24626)
(.stop 63 t24670 t24626))))))
(.left true 905078125000000000000000000
(.left false 125000000000000000000000000
(.right false 188750000000000000000000000
(.stop 47 t24671 t24624)
(.stop 47 t24671 t25065))
(.right false 188750000000000000000000000
(.stop 47 t24672 t24624)
(.left true 700332031250000000000000000
(.stop 47 t24673 t25065)
(.stop 47 t24674 t25065))))
(.left false 125000000000000000000000000
(.stop 47 t24675 t25066)
(.stop 47 t24677 t25066))))
(.left true 532812500000000000000000000
(.right false 566250000000000000000000000
(.left false 125000000000000000000000000
(.left true 309453125000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t24664 t24631)
(.left false 62500000000000000000000000
(.stop 95 t25067 t24632)
(.stop 95 t25068 t24632)))
(.right false 471875000000000000000000000
(.left true 402519531250000000000000000
(.stop 63 t24665 t24631)
(.stop 63 t24666 t24631))
(.left true 402519531250000000000000000
(.stop 95 t24665 t24632)
(.stop 63 t24666 t24632))))
(.left true 309453125000000000000000000
(.right false 471875000000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t24667 t24631)
(.stop 95 t24668 t24631))
(.left false 187500000000000000000000000
(.stop 95 t24667 t24632)
(.stop 127 t24668 t24632)))
(.left true 402519531250000000000000000
(.right false 471875000000000000000000000
(.left false 187500000000000000000000000
(.stop 63 t24678 t24631)
(.stop 95 t24679 t24631))
(.left false 187500000000000000000000000
(.stop 95 t24678 t24632)
(.stop 95 t24679 t24632)))
(.right false 471875000000000000000000000
(.stop 95 t24670 t24631)
(.left false 187500000000000000000000000
(.stop 63 t24680 t24632)
(.stop 63 t24681 t24632))))))
(.left false 125000000000000000000000000
(.left true 309453125000000000000000000
(.right false 660625000000000000000000000
(.left false 62500000000000000000000000
(.stop 95 t25067 t24641)
(.stop 95 t25068 t24641))
(.left false 62500000000000000000000000
(.stop 95 t25067 t24643)
(.stop 95 t25068 t24643)))
(.left true 402519531250000000000000000
(.right false 660625000000000000000000000
(.stop 95 t24665 t24641)
(.left false 62500000000000000000000000
(.stop 95 t25069 t24643)
(.stop 95 t25070 t24643)))
(.right false 660625000000000000000000000
(.stop 63 t24666 t24641)
(.stop 95 t24666 t24643))))
(.left true 309453125000000000000000000
(.left false 187500000000000000000000000
(.right false 660625000000000000000000000
(.stop 127 t24667 t24641)
(.stop 127 t24667 t24643))
(.right false 660625000000000000000000000
(.stop 159 t24668 t24641)
(.left false 218750000000000000000000000
(.stop 127 t25071 t24643)
(.stop 127 t25072 t24643))))
(.left true 402519531250000000000000000
(.left false 187500000000000000000000000
(.right false 660625000000000000000000000
(.stop 95 t24678 t24641)
(.stop 95 t24678 t24643))
(.right false 660625000000000000000000000
(.stop 127 t24679 t24641)
(.left true 351333007812500000000000000
(.stop 95 t25073 t24643)
(.stop 95 t25074 t24643))))
(.left false 187500000000000000000000000
(.right false 660625000000000000000000000
(.stop 63 t24680 t24641)
(.stop 95 t24680 t24643))
(.right false 660625000000000000000000000
(.stop 95 t24681 t24641)
(.stop 95 t24681 t24643)))))))
(.left true 905078125000000000000000000
(.right false 566250000000000000000000000
(.left false 125000000000000000000000000
(.left true 700332031250000000000000000
(.stop 47 t24684 t25075)
(.stop 47 t24686 t25075))
(.left true 700332031250000000000000000
(.stop 95 t24673 t25075)
(.stop 47 t24674 t25075)))
(.left false 125000000000000000000000000
(.left true 700332031250000000000000000
(.stop 63 t24684 t25076)
(.stop 47 t24686 t25076))
(.left true 700332031250000000000000000
(.left false 187500000000000000000000000
(.stop 63 t24687 t25076)
(.stop 95 t24688 t25076))
(.stop 47 t24674 t25076))))
(.right false 566250000000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t24675 t25075)
(.stop 47 t24677 t25075))
(.left false 125000000000000000000000000
(.stop 47 t24675 t25076)
(.stop 47 t24677 t25076))))))
(.right false 377500000000000000000000000
(.left true 532812500000000000000000000
(.left false 375000000000000000000000000
(.right false 188750000000000000000000000
(.left true 309453125000000000000000000
(.right false 94375000000000000000000000
(.stop 63 t24691 t24627)
(.stop 95 t24691 t24628))
(.left true 402519531250000000000000000
(.stop 95 t24692 t24624)
(.stop 63 t24693 t24624)))
(.left true 309453125000000000000000000
(.right false 283125000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t24694 t24625)
(.stop 95 t24695 t24625))
(.left false 312500000000000000000000000
(.stop 95 t24694 t24626)
(.stop 127 t24695 t24626)))
(.right false 283125000000000000000000000
(.left true 402519531250000000000000000
(.stop 95 t24692 t24625)
(.stop 95 t24693 t24625))
(.left true 402519531250000000000000000
(.left false 312500000000000000000000000
(.stop 95 t24696 t24626)
(.stop 95 t24697 t24626))
(.left false 312500000000000000000000000
(.stop 63 t24698 t24626)
(.stop 95 t24699 t24626))))))
(.right false 188750000000000000000000000
(.left true 309453125000000000000000000
(.right false 94375000000000000000000000
(.stop 95 t24700 t24627)
(.stop 95 t24700 t24628))
(.left true 402519531250000000000000000
(.right false 94375000000000000000000000
(.stop 95 t24701 t24627)
(.stop 95 t24701 t24628))
(.right false 94375000000000000000000000
(.stop 95 t25077 t24627)
(.left false 437500000000000000000000000
(.stop 63 t24704 t24628)
(.stop 63 t24705 t24628)))))
(.right false 283125000000000000000000000
(.left true 309453125000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t24706 t24625)
(.stop 127 t24707 t24625))
(.left true 402519531250000000000000000
(.left false 437500000000000000000000000
(.stop 95 t24702 t24625)
(.stop 95 t24703 t24625))
(.left false 437500000000000000000000000
(.stop 95 t24704 t24625)
(.stop 95 t24705 t24625))))
(.left true 309453125000000000000000000
(.left false 437500000000000000000000000
(.stop 127 t24706 t24626)
(.stop 159 t24707 t24626))
(.left true 402519531250000000000000000
(.left false 437500000000000000000000000
(.stop 95 t24702 t24626)
(.stop 159 t24703 t24626))
(.left false 437500000000000000000000000
(.stop 95 t24704 t24626)
(.left true 463012695312500000000000000
(.stop 95 t24725 t24626)
(.stop 95 t24726 t24626))))))))
(.left true 905078125000000000000000000
(.left false 375000000000000000000000000
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.stop 47 t24738 t24624)
(.stop 47 t24739 t24624))
(.left true 700332031250000000000000000
(.left false 312500000000000000000000000
(.stop 47 t24740 t25065)
(.stop 63 t24741 t25065))
(.stop 47 t24739 t25065)))
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.left false 437500000000000000000000000
(.stop 63 t24742 t24624)
(.stop 63 t24743 t24624))
(.stop 47 t24744 t24624))
(.left true 700332031250000000000000000
(.right false 283125000000000000000000000
(.left false 437500000000000000000000000
(.stop 63 t24742 t24625)
(.stop 63 t24743 t24625))
(.left false 437500000000000000000000000
(.stop 63 t24742 t24626)
(.stop 95 t24743 t24626)))
(.stop 63 t24744 t25065))))
(.left false 375000000000000000000000000
(.stop 47 t24745 t25066)
(.left true 1147050781250000000000000000
(.stop 47 t24746 t25066)
(.stop 31 t24747 t25066)))))
(.left true 532812500000000000000000000
(.right false 566250000000000000000000000
(.left false 375000000000000000000000000
(.left true 309453125000000000000000000
(.right false 471875000000000000000000000
(.left false 312500000000000000000000000
(.stop 127 t24694 t24631)
(.stop 127 t24695 t24631))
(.left false 312500000000000000000000000
(.stop 159 t24694 t24632)
(.stop 191 t24695 t24632)))
(.left true 402519531250000000000000000
(.right false 471875000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t24696 t24631)
(.stop 127 t24697 t24631))
(.left false 312500000000000000000000000
(.stop 127 t24696 t24632)
(.stop 159 t24697 t24632)))
(.right false 471875000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t24698 t24631)
(.stop 95 t24699 t24631))
(.left false 312500000000000000000000000
(.stop 95 t24698 t24632)
(.left true 463012695312500000000000000
(.stop 95 t24708 t24632)
(.stop 95 t24709 t24632))))))
(.left true 309453125000000000000000000
(.right false 471875000000000000000000000
(.left false 437500000000000000000000000
(.stop 159 t24706 t24631)
(.stop 191 t24707 t24631))
(.left false 437500000000000000000000000
(.left true 253613281250000000000000000
(.stop 127 t25078 t24632)
(.stop 159 t25079 t24632))
(.stop 255 t24707 t24632)))
(.right false 471875000000000000000000000
(.left true 402519531250000000000000000
(.left false 437500000000000000000000000
(.stop 159 t24702 t24631)
(.right false 424687500000000000000000000
(.stop 127 t24703 t24637)
(.stop 127 t24703 t24638)))
(.left false 437500000000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t24727 t24631)
(.stop 95 t24728 t24631))
(.left true 463012695312500000000000000
(.stop 127 t24725 t24631)
(.stop 95 t24726 t24631))))
(.left true 402519531250000000000000000
(.left false 437500000000000000000000000
(.left true 351333007812500000000000000
(.stop 127 t24723 t24632)
(.stop 127 t24724 t24632))
(.left true 351333007812500000000000000
(.stop 127 t24721 t24632)
(.stop 159 t24722 t24632)))
(.left false 437500000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t24727 t24632)
(.stop 95 t24728 t24632))
(.left true 463012695312500000000000000
(.stop 159 t24725 t24632)
(.stop 127 t24726 t24632)))))))
(.left false 375000000000000000000000000
(.left true 309453125000000000000000000
(.left false 312500000000000000000000000
(.right false 660625000000000000000000000
(.left true 253613281250000000000000000
(.stop 127 t25080 t24641)
(.stop 127 t25081 t24641))
(.left true 253613281250000000000000000
(.stop 127 t25080 t24643)
(.stop 191 t25081 t24643)))
(.right false 660625000000000000000000000
(.left true 253613281250000000000000000
(.stop 127 t25082 t24641)
(.stop 159 t25083 t24641))
(.left true 253613281250000000000000000
(.stop 127 t25082 t24643)
(.stop 255 t25083 t24643))))
(.left false 312500000000000000000000000
(.left true 402519531250000000000000000
(.right false 660625000000000000000000000
(.stop 159 t24696 t24641)
(.left true 351333007812500000000000000
(.stop 127 t24710 t24643)
(.stop 127 t24711 t24643)))
(.right false 660625000000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t24712 t24641)
(.stop 95 t24713 t24641))
(.left true 463012695312500000000000000
(.stop 95 t24712 t24643)
(.stop 95 t24713 t24643))))
(.left true 402519531250000000000000000
(.right false 660625000000000000000000000
(.left true 351333007812500000000000000
(.stop 127 t24714 t24641)
(.stop 127 t24715 t24641))
(.left true 351333007812500000000000000
(.stop 127 t24714 t24643)
(.stop 159 t24715 t24643)))
(.right false 660625000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t24708 t24641)
(.stop 95 t24709 t24641))
(.left true 463012695312500000000000000
(.stop 127 t24708 t24643)
(.stop 127 t24709 t24643))))))
(.left true 309453125000000000000000000
(.right false 660625000000000000000000000
(.left false 437500000000000000000000000
(.left true 253613281250000000000000000
(.stop 159 t25078 t24641)
(.stop 191 t25079 t24641))
(.left true 253613281250000000000000000
(.stop 159 t25084 t24641)
(.stop 191 t25085 t24641)))
(.left false 437500000000000000000000000
(.left true 253613281250000000000000000
(.stop 127 t25078 t24643)
(.stop 191 t25079 t24643))
(.stop 319 t24707 t24643)))
(.left true 402519531250000000000000000
(.left false 437500000000000000000000000
(.right false 660625000000000000000000000
(.left true 351333007812500000000000000
(.stop 127 t24723 t24641)
(.stop 159 t24724 t24641))
(.left true 351333007812500000000000000
(.stop 159 t24723 t24643)
(.stop 255 t24724 t24643)))
(.right false 660625000000000000000000000
(.left true 351333007812500000000000000
(.stop 159 t24721 t24641)
(.stop 191 t24722 t24641))
(.left true 351333007812500000000000000
(.stop 159 t24721 t24643)
(.stop 255 t24722 t24643))))
(.left false 437500000000000000000000000
(.right false 660625000000000000000000000
(.left true 463012695312500000000000000
(.stop 159 t24727 t24641)
(.stop 127 t24728 t24641))
(.left true 463012695312500000000000000
(.left false 406250000000000000000000000
(.stop 127 t24732 t24643)
(.stop 159 t24733 t24643))
(.stop 255 t24728 t24643)))
(.right false 660625000000000000000000000
(.left true 463012695312500000000000000
(.stop 255 t24725 t24641)
(.stop 191 t24726 t24641))
(.left true 463012695312500000000000000
(.left false 468750000000000000000000000
(.stop 159 t25086 t24643)
(.stop 191 t25087 t24643))
(.left false 468750000000000000000000000
(.stop 127 t24736 t24643)
(.stop 159 t24737 t24643)))))))))
(.left true 905078125000000000000000000
(.left false 375000000000000000000000000
(.right false 566250000000000000000000000
(.left true 700332031250000000000000000
(.left false 312500000000000000000000000
(.stop 95 t24740 t25075)
(.right false 471875000000000000000000000
(.stop 63 t24741 t24631)
(.stop 63 t24741 t24632)))
(.stop 47 t24739 t25075))
(.left true 700332031250000000000000000
(.left false 312500000000000000000000000
(.right false 660625000000000000000000000
(.stop 63 t24740 t24641)
(.stop 63 t24740 t24643))
(.right false 660625000000000000000000000
(.stop 95 t24741 t24641)
(.stop 127 t24741 t24643)))
(.stop 63 t24739 t25076)))
(.right false 566250000000000000000000000
(.left true 700332031250000000000000000
(.right false 471875000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t24742 t24631)
(.stop 95 t24743 t24631))
(.left false 437500000000000000000000000
(.stop 95 t24742 t24632)
(.left true 611918945312500000000000000
(.stop 95 t24750 t24632)
(.stop 63 t24751 t24632))))
(.left false 437500000000000000000000000
(.stop 47 t24752 t25075)
(.stop 63 t24753 t25075)))
(.left true 700332031250000000000000000
(.left false 437500000000000000000000000
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t24754 t24641)
(.stop 63 t24755 t24641))
(.left true 611918945312500000000000000
(.stop 95 t24754 t24643)
(.stop 63 t24755 t24643)))
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t24750 t24641)
(.stop 63 t24751 t24641))
(.left true 611918945312500000000000000
(.stop 127 t24750 t24643)
(.stop 95 t24751 t24643))))
(.left false 437500000000000000000000000
(.stop 63 t24752 t25076)
(.stop 63 t24753 t25076)))))
(.left false 375000000000000000000000000
(.right false 566250000000000000000000000
(.stop 47 t24745 t25075)
(.stop 47 t24745 t25076))
(.right false 566250000000000000000000000
(.stop 95 t25088 t25075)
(.left true 1147050781250000000000000000
(.stop 47 t24746 t25076)
(.stop 31 t24747 t25076))))))))
(.left true 2915312500000000000000000000
(.left false 250000000000000000000000000
(.left true 2096328125000000000000000000
(.right false 377500000000000000000000000
(.stop 31 t24756 t25066)
(.stop 31 t24756 t25089))
(.stop 31 t24758 t25090))
(.left true 2096328125000000000000000000
(.right false 377500000000000000000000000
(.stop 47 t24760 t25066)
(.left false 375000000000000000000000000
(.stop 23 t24761 t25089)
(.stop 31 t24762 t25089)))
(.right false 377500000000000000000000000
(.stop 23 t24763 t25066)
(.stop 23 t24763 t25089))))
(.left false 250000000000000000000000000
(.left true 3883203125000000000000000000
(.stop 23 t24764 t25090)
(.stop 15 t24765 t25090))
(.left true 3883203125000000000000000000
(.stop 23 t24766 t25090)
(.stop 15 t24767 t25090)))))
(.left true 1426250000000000000000000000
(.left false 750000000000000000000000000
(.right false 377500000000000000000000000
(.left true 532812500000000000000000000
(.right false 188750000000000000000000000
(.left false 625000000000000000000000000
(.left true 309453125000000000000000000
(.right false 94375000000000000000000000
(.stop 95 t24768 t24627)
(.right false 141562500000000000000000000
(.stop 95 t24768 t24647)
(.stop 95 t24768 t24648)))
(.right false 94375000000000000000000000
(.left true 402519531250000000000000000
(.left false 562500000000000000000000000
(.stop 95 t24771 t24627)
(.stop 95 t24772 t24627))
(.left false 562500000000000000000000000
(.stop 63 t24775 t24627)
(.stop 95 t24776 t24627)))
(.left true 402519531250000000000000000
(.left false 562500000000000000000000000
(.stop 95 t24771 t24628)
(.stop 127 t24772 t24628))
(.left false 562500000000000000000000000
(.stop 95 t24775 t24628)
(.left true 463012695312500000000000000
(.stop 95 t24777 t24628)
(.stop 95 t24778 t24628))))))
(.left true 309453125000000000000000000
(.right false 94375000000000000000000000
(.stop 95 t24779 t24627)
(.right false 141562500000000000000000000
(.stop 95 t24779 t24647)
(.stop 127 t24779 t24648)))
(.right false 94375000000000000000000000
(.left true 402519531250000000000000000
(.left false 687500000000000000000000000
(.stop 95 t24782 t24627)
(.right false 47187500000000000000000000
(.stop 95 t24783 t25091)
(.stop 95 t24783 t25092)))
(.left false 687500000000000000000000000
(.stop 95 t24784 t24627)
(.left true 463012695312500000000000000
(.right false 47187500000000000000000000
(.stop 95 t24785 t25091)
(.stop 95 t24785 t25092))
(.right false 47187500000000000000000000
(.stop 95 t24786 t25091)
(.stop 95 t24786 t25092)))))
(.left true 402519531250000000000000000
(.left false 687500000000000000000000000
(.right false 141562500000000000000000000
(.stop 95 t24782 t24647)
(.stop 95 t24782 t24648))
(.right false 141562500000000000000000000
(.stop 95 t24783 t24647)
(.stop 127 t24783 t24648)))
(.left false 687500000000000000000000000
(.right false 141562500000000000000000000
(.stop 95 t24784 t24647)
(.stop 127 t24784 t24648))
(.right false 141562500000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t24785 t24647)
(.stop 95 t24786 t24647))
(.left true 463012695312500000000000000
(.stop 127 t24785 t24648)
(.stop 127 t24786 t24648))))))))
(.left false 625000000000000000000000000
(.right false 283125000000000000000000000
(.left true 309453125000000000000000000
(.right false 235937500000000000000000000
(.stop 127 t24768 t24629)
(.stop 191 t24768 t24630))
(.left true 402519531250000000000000000
(.left false 562500000000000000000000000
(.right false 235937500000000000000000000
(.stop 95 t24771 t24629)
(.stop 95 t24771 t24630))
(.right false 235937500000000000000000000
(.stop 95 t24772 t24629)
(.stop 127 t24772 t24630)))
(.left false 562500000000000000000000000
(.right false 235937500000000000000000000
(.stop 95 t24775 t24629)
(.stop 95 t24775 t24630))
(.right false 235937500000000000000000000
(.stop 95 t24776 t24629)
(.stop 127 t24776 t24630)))))
(.left true 309453125000000000000000000
(.right false 330312500000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t24769 t24649)
(.stop 127 t24770 t24649))
(.left false 562500000000000000000000000
(.stop 127 t24769 t24651)
(.stop 127 t24770 t24651)))
(.left true 402519531250000000000000000
(.left false 562500000000000000000000000
(.right false 330312500000000000000000000
(.stop 127 t24771 t24649)
(.stop 127 t24771 t24651))
(.right false 330312500000000000000000000
(.stop 127 t24772 t24649)
(.stop 127 t24772 t24651)))
(.left false 562500000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t24799 t24626)
(.stop 95 t24800 t24626))
(.left true 463012695312500000000000000
(.stop 191 t24777 t24626)
(.stop 127 t24778 t24626))))))
(.right false 283125000000000000000000000
(.left true 309453125000000000000000000
(.right false 235937500000000000000000000
(.stop 159 t24779 t24629)
(.left false 687500000000000000000000000
(.stop 127 t25093 t24630)
(.stop 127 t25094 t24630)))
(.left true 402519531250000000000000000
(.right false 235937500000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t24782 t24629)
(.stop 127 t24783 t24629))
(.left false 687500000000000000000000000
(.stop 127 t24782 t24630)
(.stop 127 t24783 t24630)))
(.left false 687500000000000000000000000
(.right false 235937500000000000000000000
(.stop 127 t24784 t24629)
(.stop 191 t24784 t24630))
(.right false 235937500000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t24785 t24629)
(.stop 127 t24786 t24629))
(.left true 463012695312500000000000000
(.stop 127 t24785 t24630)
(.stop 127 t24786 t24630))))))
(.left true 309453125000000000000000000
(.right false 330312500000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t25093 t24649)
(.stop 127 t25094 t24649))
(.left false 687500000000000000000000000
(.stop 127 t25093 t24651)
(.stop 159 t25094 t24651)))
(.left true 402519531250000000000000000
(.right false 330312500000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t24782 t24649)
(.stop 159 t24783 t24649))
(.left false 687500000000000000000000000
(.stop 159 t24782 t24651)
(.stop 159 t24783 t24651)))
(.left false 687500000000000000000000000
(.right false 330312500000000000000000000
(.stop 191 t24784 t24649)
(.left true 463012695312500000000000000
(.stop 127 t24791 t24651)
(.stop 127 t24792 t24651)))
(.right false 330312500000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t24785 t24649)
(.stop 127 t24786 t24649))
(.left true 463012695312500000000000000
(.stop 127 t24785 t24651)
(.stop 127 t24786 t24651)))))))))
(.left true 905078125000000000000000000
(.left false 625000000000000000000000000
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.left false 562500000000000000000000000
(.right false 94375000000000000000000000
(.stop 63 t24820 t24627)
(.stop 63 t24820 t24628))
(.right false 94375000000000000000000000
(.stop 63 t24821 t24627)
(.stop 95 t24821 t24628)))
(.stop 95 t24822 t24624))
(.left true 700332031250000000000000000
(.right false 283125000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t24820 t24625)
(.left true 611918945312500000000000000
(.stop 95 t24823 t24625)
(.stop 63 t24824 t24625)))
(.left false 562500000000000000000000000
(.stop 127 t24820 t24626)
(.left true 611918945312500000000000000
(.stop 95 t24823 t24626)
(.stop 63 t24824 t24626))))
(.right false 283125000000000000000000000
(.stop 63 t24822 t24625)
(.stop 95 t24822 t24626))))
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.right false 94375000000000000000000000
(.left false 687500000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t24830 t24627)
(.stop 63 t24831 t24627))
(.left true 611918945312500000000000000
(.stop 95 t24832 t24627)
(.stop 95 t24833 t24627)))
(.left false 687500000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t24830 t24628)
(.stop 63 t24831 t24628))
(.left true 611918945312500000000000000
(.right false 141562500000000000000000000
(.stop 95 t24832 t24647)
(.stop 95 t24832 t24648))
(.stop 95 t24833 t24628))))
(.left false 687500000000000000000000000
(.stop 63 t24834 t24624)
(.right false 94375000000000000000000000
(.stop 63 t24837 t24627)
(.stop 63 t24837 t24628))))
(.left true 700332031250000000000000000
(.right false 283125000000000000000000000
(.left false 687500000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t24830 t24625)
(.stop 95 t24831 t24625))
(.left true 611918945312500000000000000
(.right false 235937500000000000000000000
(.stop 95 t24832 t24629)
(.stop 127 t24832 t24630))
(.stop 95 t24833 t24625)))
(.left false 687500000000000000000000000
(.left true 611918945312500000000000000
(.stop 159 t24830 t24626)
(.stop 95 t24831 t24626))
(.left true 611918945312500000000000000
(.right false 330312500000000000000000000
(.stop 127 t24832 t24649)
(.stop 127 t24832 t24651))
(.stop 95 t24833 t24626))))
(.right false 283125000000000000000000000
(.left false 687500000000000000000000000
(.stop 63 t24834 t24625)
(.stop 95 t24837 t24625))
(.left false 687500000000000000000000000
(.stop 63 t24834 t24626)
(.stop 95 t24837 t24626))))))
(.left false 625000000000000000000000000
(.left true 1147050781250000000000000000
(.stop 63 t24838 t25066)
(.stop 31 t24839 t25066))
(.left true 1147050781250000000000000000
(.right false 188750000000000000000000000
(.stop 47 t24840 t24624)
(.stop 63 t24840 t25065))
(.stop 47 t24841 t25066)))))
(.left true 532812500000000000000000000
(.right false 566250000000000000000000000
(.left false 625000000000000000000000000
(.left true 309453125000000000000000000
(.right false 471875000000000000000000000
(.left false 562500000000000000000000000
(.right false 424687500000000000000000000
(.stop 127 t24769 t24637)
(.stop 159 t24769 t24638))
(.right false 424687500000000000000000000
(.stop 127 t24770 t24637)
(.stop 159 t24770 t24638)))
(.left false 562500000000000000000000000
(.stop 255 t24769 t24632)
(.stop 255 t24770 t24632)))
(.right false 471875000000000000000000000
(.left true 402519531250000000000000000
(.left false 562500000000000000000000000
(.right false 424687500000000000000000000
(.stop 127 t24771 t24637)
(.stop 159 t24771 t24638))
(.right false 424687500000000000000000000
(.stop 159 t24772 t24637)
(.stop 159 t24772 t24638)))
(.left false 562500000000000000000000000
(.left true 463012695312500000000000000
(.stop 159 t24799 t24631)
(.stop 127 t24800 t24631))
(.left true 463012695312500000000000000
(.stop 191 t24777 t24631)
(.stop 159 t24778 t24631))))
(.left true 402519531250000000000000000
(.left false 562500000000000000000000000
(.left true 351333007812500000000000000
(.stop 127 t24803 t24632)
(.stop 159 t24804 t24632))
(.left true 351333007812500000000000000
(.stop 159 t24810 t24632)
(.stop 159 t24811 t24632)))
(.left false 562500000000000000000000000
(.left true 463012695312500000000000000
(.stop 191 t24799 t24632)
(.stop 159 t24800 t24632))
(.left true 463012695312500000000000000
(.stop 255 t24777 t24632)
(.stop 191 t24778 t24632))))))
(.left true 309453125000000000000000000
(.right false 471875000000000000000000000
(.right false 424687500000000000000000000
(.left false 687500000000000000000000000
(.stop 159 t25093 t24637)
(.stop 159 t25094 t24637))
(.left false 687500000000000000000000000
(.stop 159 t25093 t24638)
(.stop 159 t25094 t24638)))
(.left false 687500000000000000000000000
(.stop 191 t25093 t24632)
(.stop 191 t25094 t24632)))
(.right false 471875000000000000000000000
(.left true 402519531250000000000000000
(.left false 687500000000000000000000000
(.right false 424687500000000000000000000
(.stop 159 t24782 t24637)
(.stop 159 t24782 t24638))
(.right false 424687500000000000000000000
(.stop 159 t24783 t24637)
(.stop 159 t24783 t24638)))
(.left false 687500000000000000000000000
(.left true 463012695312500000000000000
(.right false 424687500000000000000000000
(.stop 127 t24791 t24637)
(.stop 127 t24791 t24638))
(.stop 191 t24792 t24631))
(.left true 463012695312500000000000000
(.right false 424687500000000000000000000
(.stop 127 t24785 t24637)
(.stop 127 t24785 t24638))
(.right false 424687500000000000000000000
(.stop 127 t24786 t24637)
(.stop 127 t24786 t24638)))))
(.left true 402519531250000000000000000
(.left false 687500000000000000000000000
(.left true 351333007812500000000000000
(.stop 159 t24814 t24632)
(.stop 159 t24815 t24632))
(.stop 255 t24783 t24632))
(.left false 687500000000000000000000000
(.left true 463012695312500000000000000
(.stop 255 t24791 t24632)
(.stop 191 t24792 t24632))
(.left true 463012695312500000000000000
(.stop 191 t24785 t24632)
(.stop 255 t24786 t24632)))))))
(.left false 625000000000000000000000000
(.left true 309453125000000000000000000
(.right false 660625000000000000000000000
(.left false 562500000000000000000000000
(.stop 255 t24769 t24641)
(.stop 191 t24770 t24641))
(.left false 562500000000000000000000000
(.stop 191 t24769 t24643)
(.stop 159 t24770 t24643)))
(.left true 402519531250000000000000000
(.right false 660625000000000000000000000
(.left false 562500000000000000000000000
(.left true 351333007812500000000000000
(.stop 159 t24803 t24641)
(.stop 191 t24804 t24641))
(.left true 351333007812500000000000000
(.stop 159 t24810 t24641)
(.stop 191 t24811 t24641)))
(.left false 562500000000000000000000000
(.left true 351333007812500000000000000
(.stop 159 t24803 t24643)
(.stop 255 t24804 t24643))
(.left true 351333007812500000000000000
(.stop 127 t24810 t24643)
(.stop 191 t24811 t24643))))
(.right false 660625000000000000000000000
(.left false 562500000000000000000000000
(.left true 463012695312500000000000000
(.right false 613437500000000000000000000
(.stop 159 t24799 t25095)
(.stop 159 t24799 t25096))
(.stop 255 t24800 t24641))
(.left true 463012695312500000000000000
(.stop 319 t24777 t24641)
(.stop 255 t24778 t24641)))
(.left false 562500000000000000000000000
(.left true 463012695312500000000000000
(.right false 707812500000000000000000000
(.stop 191 t24799 t25097)
(.stop 255 t24799 t25098))
(.left false 531250000000000000000000000
(.stop 159 t25099 t24643)
(.stop 159 t25100 t24643)))
(.left true 463012695312500000000000000
(.right false 707812500000000000000000000
(.stop 191 t24777 t25097)
(.stop 191 t24777 t25098))
(.stop 255 t24778 t24643))))))
(.left true 309453125000000000000000000
(.right false 660625000000000000000000000
(.left false 687500000000000000000000000
(.stop 159 t25093 t24641)
(.stop 159 t25094 t24641))
(.stop 191 t24779 t24643))
(.left true 402519531250000000000000000
(.right false 660625000000000000000000000
(.left false 687500000000000000000000000
(.left true 351333007812500000000000000
(.stop 127 t24814 t24641)
(.stop 159 t24815 t24641))
(.stop 191 t24783 t24641))
(.left false 687500000000000000000000000
(.stop 255 t24782 t24643)
(.stop 159 t24783 t24643)))
(.right false 660625000000000000000000000
(.left false 687500000000000000000000000
(.left true 463012695312500000000000000
(.stop 255 t24791 t24641)
(.stop 255 t24792 t24641))
(.left true 463012695312500000000000000
(.stop 191 t24785 t24641)
(.stop 255 t24786 t24641)))
(.left false 687500000000000000000000000
(.left true 463012695312500000000000000
(.stop 255 t24791 t24643)
(.stop 255 t24792 t24643))
(.left true 463012695312500000000000000
(.stop 159 t24785 t24643)
(.stop 191 t24786 t24643))))))))
(.left true 905078125000000000000000000
(.right false 566250000000000000000000000
(.left false 625000000000000000000000000
(.left true 700332031250000000000000000
(.right false 471875000000000000000000000
(.left false 562500000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t24825 t24631)
(.stop 63 t24826 t24631))
(.left true 611918945312500000000000000
(.stop 127 t24823 t24631)
(.stop 95 t24824 t24631)))
(.left false 562500000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t24825 t24632)
(.stop 95 t24826 t24632))
(.left true 611918945312500000000000000
(.stop 127 t24823 t24632)
(.stop 95 t24824 t24632))))
(.left false 562500000000000000000000000
(.stop 95 t24827 t25075)
(.right false 471875000000000000000000000
(.stop 63 t24828 t24631)
(.stop 63 t24828 t24632))))
(.left true 700332031250000000000000000
(.right false 471875000000000000000000000
(.left false 687500000000000000000000000
(.left true 611918945312500000000000000
(.stop 159 t24830 t24631)
(.stop 95 t24831 t24631))
(.left true 611918945312500000000000000
(.stop 191 t24832 t24631)
(.stop 127 t24833 t24631)))
(.left false 687500000000000000000000000
(.left true 611918945312500000000000000
(.stop 159 t24830 t24632)
(.stop 95 t24831 t24632))
(.left true 611918945312500000000000000
(.stop 159 t24832 t24632)
(.stop 127 t24833 t24632))))
(.right false 471875000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t24834 t24631)
(.stop 95 t24837 t24631))
(.left false 687500000000000000000000000
(.stop 95 t24834 t24632)
(.stop 95 t24837 t24632)))))
(.left false 625000000000000000000000000
(.left true 700332031250000000000000000
(.left false 562500000000000000000000000
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t24825 t24641)
(.stop 95 t24826 t24641))
(.left true 611918945312500000000000000
(.stop 159 t24825 t24643)
(.stop 95 t24826 t24643)))
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 159 t24823 t24641)
(.stop 95 t24824 t24641))
(.left true 611918945312500000000000000
(.stop 191 t24823 t24643)
(.stop 95 t24824 t24643))))
(.left false 562500000000000000000000000
(.stop 95 t24827 t25076)
(.right false 660625000000000000000000000
(.stop 63 t24828 t24641)
(.stop 95 t24828 t24643))))
(.left true 700332031250000000000000000
(.right false 660625000000000000000000000
(.left false 687500000000000000000000000
(.left true 611918945312500000000000000
(.stop 191 t24830 t24641)
(.stop 95 t24831 t24641))
(.left true 611918945312500000000000000
(.stop 159 t24832 t24641)
(.stop 127 t24833 t24641)))
(.left false 687500000000000000000000000
(.left true 611918945312500000000000000
(.stop 191 t24830 t24643)
(.stop 127 t24831 t24643))
(.left true 611918945312500000000000000
(.stop 159 t24832 t24643)
(.stop 127 t24833 t24643))))
(.left false 687500000000000000000000000
(.right false 660625000000000000000000000
(.stop 95 t24834 t24641)
(.stop 95 t24834 t24643))
(.right false 660625000000000000000000000
(.stop 95 t24837 t24641)
(.stop 95 t24837 t24643))))))
(.left false 625000000000000000000000000
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.stop 47 t24838 t25075)
(.stop 31 t24839 t25075))
(.left true 1147050781250000000000000000
(.stop 47 t24838 t25076)
(.stop 31 t24839 t25076)))
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.stop 63 t24840 t25075)
(.stop 31 t24841 t25075))
(.left true 1147050781250000000000000000
(.stop 63 t24840 t25076)
(.stop 31 t24841 t25076)))))))
(.right false 377500000000000000000000000
(.left true 532812500000000000000000000
(.right false 188750000000000000000000000
(.left false 875000000000000000000000000
(.left true 309453125000000000000000000
(.right false 94375000000000000000000000
(.stop 127 t24849 t24627)
(.right false 141562500000000000000000000
(.stop 95 t24849 t24647)
(.stop 127 t24849 t24648)))
(.right false 94375000000000000000000000
(.left true 402519531250000000000000000
(.left false 812500000000000000000000000
(.right false 47187500000000000000000000
(.stop 95 t24850 t25091)
(.stop 95 t24850 t25092))
(.right false 47187500000000000000000000
(.stop 95 t24853 t25091)
(.stop 95 t24853 t25092)))
(.left false 812500000000000000000000000
(.left true 463012695312500000000000000
(.right false 47187500000000000000000000
(.stop 95 t24854 t25091)
(.stop 127 t24854 t25092))
(.right false 47187500000000000000000000
(.stop 95 t24855 t25091)
(.left false 781250000000000000000000000
(.stop 95 t24863 t25092)
(.stop 95 t24864 t25092))))
(.left true 463012695312500000000000000
(.right false 47187500000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t24857 t25091)
(.stop 95 t24858 t25091))
(.left false 843750000000000000000000000
(.stop 95 t24857 t25092)
(.stop 127 t24858 t25092)))
(.right false 47187500000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t24859 t25091)
(.left true 496749267578125000000000000
(.stop 95 t24861 t25091)
(.stop 95 t24862 t25091)))
(.left false 843750000000000000000000000
(.stop 127 t24859 t25092)
(.left true 496749267578125000000000000
(.stop 127 t24861 t25092)
(.stop 127 t24862 t25092)))))))
(.left true 402519531250000000000000000
(.left false 812500000000000000000000000
(.right false 141562500000000000000000000
(.stop 127 t24850 t24647)
(.stop 127 t24850 t24648))
(.right false 141562500000000000000000000
(.stop 127 t24853 t24647)
(.stop 127 t24853 t24648)))
(.left false 812500000000000000000000000
(.right false 141562500000000000000000000
(.left true 463012695312500000000000000
(.left false 781250000000000000000000000
(.stop 95 t25101 t24647)
(.stop 95 t25102 t24647))
(.left false 781250000000000000000000000
(.stop 95 t24863 t24647)
(.stop 95 t24864 t24647)))
(.left true 463012695312500000000000000
(.left false 781250000000000000000000000
(.stop 95 t25101 t24648)
(.stop 127 t25102 t24648))
(.left false 781250000000000000000000000
(.stop 95 t24863 t24648)
(.stop 127 t24864 t24648))))
(.right false 141562500000000000000000000
(.left true 463012695312500000000000000
(.left false 843750000000000000000000000
(.stop 127 t24857 t24647)
(.stop 127 t24858 t24647))
(.left false 843750000000000000000000000
(.stop 159 t24859 t24647)
(.left true 496749267578125000000000000
(.stop 127 t24861 t24647)
(.stop 127 t24862 t24647))))
(.left true 463012695312500000000000000
(.left false 843750000000000000000000000
(.stop 127 t24857 t24648)
(.stop 127 t24858 t24648))
(.left false 843750000000000000000000000
(.stop 159 t24859 t24648)
(.left true 496749267578125000000000000
(.stop 127 t24861 t24648)
(.stop 127 t24862 t24648)))))))))
(.right false 94375000000000000000000000
(.left true 309453125000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t25103 t24627)
(.stop 95 t25104 t24627))
(.left true 402519531250000000000000000
(.left false 937500000000000000000000000
(.right false 47187500000000000000000000
(.stop 95 t24868 t25091)
(.stop 127 t24868 t25092))
(.right false 47187500000000000000000000
(.stop 95 t24869 t25091)
(.stop 95 t24869 t25092)))
(.left false 937500000000000000000000000
(.left true 463012695312500000000000000
(.right false 47187500000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t24870 t25091)
(.stop 127 t24871 t25091))
(.left false 906250000000000000000000000
(.stop 127 t24870 t25092)
(.stop 127 t24871 t25092)))
(.right false 47187500000000000000000000
(.left false 906250000000000000000000000
(.left true 496749267578125000000000000
(.stop 127 t24872 t25091)
(.right true 247500000000000000000000000
(.stop 95 t24873 t25105)
(.stop 95 t24873 t25106)))
(.left true 496749267578125000000000000
(.right true 247500000000000000000000000
(.stop 95 t24874 t25105)
(.stop 95 t24874 t25106))
(.right true 247500000000000000000000000
(.stop 127 t24875 t25105)
(.stop 95 t24875 t25106))))
(.left false 906250000000000000000000000
(.left true 496749267578125000000000000
(.right true 247500000000000000000000000
(.stop 95 t24872 t25107)
(.stop 95 t24872 t25108))
(.right true 247500000000000000000000000
(.stop 95 t24873 t25107)
(.stop 95 t24873 t25108)))
(.left true 496749267578125000000000000
(.right true 247500000000000000000000000
(.stop 95 t24874 t25107)
(.stop 95 t24874 t25108))
(.right true 247500000000000000000000000
(.stop 127 t24875 t25107)
(.stop 95 t24875 t25108))))))
(.left true 463012695312500000000000000
(.right false 47187500000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t24880 t25091)
(.stop 127 t24881 t25091))
(.left false 968750000000000000000000000
(.stop 127 t24880 t25092)
(.stop 127 t24881 t25092)))
(.right false 47187500000000000000000000
(.left false 968750000000000000000000000
(.left true 496749267578125000000000000
(.right true 247500000000000000000000000
(.stop 95 t24882 t25105)
(.stop 95 t24882 t25106))
(.right true 247500000000000000000000000
(.right false 23593750000000000000000000
(.stop 127 t24883 t25109)
(.stop 127 t24883 t25110))
(.stop 95 t24883 t25106)))
(.left true 496749267578125000000000000
(.right true 247500000000000000000000000
(.stop 95 t24886 t25105)
(.stop 95 t24886 t25106))
(.right true 247500000000000000000000000
(.right false 23593750000000000000000000
(.stop 127 t24887 t25109)
(.stop 127 t24887 t25110))
(.stop 95 t24887 t25106))))
(.left false 968750000000000000000000000
(.left true 496749267578125000000000000
(.right true 247500000000000000000000000
(.stop 127 t24882 t25107)
(.stop 95 t24882 t25108))
(.right true 247500000000000000000000000
(.right false 70781250000000000000000000
(.stop 127 t24883 t25111)
(.stop 127 t24883 t25112))
(.stop 95 t24883 t25108)))
(.left true 496749267578125000000000000
(.right true 247500000000000000000000000
(.stop 127 t24886 t25107)
(.stop 95 t24886 t25108))
(.right true 247500000000000000000000000
(.right false 70781250000000000000000000
(.stop 127 t24887 t25111)
(.stop 127 t24887 t25112))
(.stop 95 t24887 t25108)))))))))
(.left true 309453125000000000000000000
(.right false 141562500000000000000000000
(.stop 127 t24867 t24647)
(.left false 937500000000000000000000000
(.stop 95 t25103 t24648)
(.stop 95 t25104 t24648)))
(.left true 402519531250000000000000000
(.left false 937500000000000000000000000
(.right false 141562500000000000000000000
(.stop 127 t24868 t24647)
(.stop 159 t24868 t24648))
(.right false 141562500000000000000000000
(.stop 127 t24869 t24647)
(.stop 127 t24869 t24648)))
(.left false 937500000000000000000000000
(.right false 141562500000000000000000000
(.left true 463012695312500000000000000
(.left false 906250000000000000000000000
(.right true 247500000000000000000000000
(.stop 95 t24870 t25113)
(.stop 95 t24870 t25114))
(.right false 117968750000000000000000000
(.stop 127 t24871 t25115)
(.stop 127 t24871 t25116)))
(.left false 906250000000000000000000000
(.left true 496749267578125000000000000
(.right true 247500000000000000000000000
(.stop 127 t24872 t25113)
(.stop 95 t24872 t25114))
(.right true 247500000000000000000000000
(.stop 127 t24873 t25113)
(.stop 95 t24873 t25114)))
(.left true 496749267578125000000000000
(.right true 247500000000000000000000000
(.stop 127 t24874 t25113)
(.stop 95 t24874 t25114))
(.right true 247500000000000000000000000
(.stop 127 t24875 t25113)
(.stop 95 t24875 t25114)))))
(.left true 463012695312500000000000000
(.left false 906250000000000000000000000
(.stop 159 t24870 t24648)
(.stop 159 t24871 t24648))
(.left false 906250000000000000000000000
(.left true 496749267578125000000000000
(.stop 127 t24872 t24648)
(.stop 159 t24873 t24648))
(.left true 496749267578125000000000000
(.stop 159 t24874 t24648)
(.stop 191 t24875 t24648)))))
(.right false 141562500000000000000000000
(.left true 463012695312500000000000000
(.left false 968750000000000000000000000
(.right false 117968750000000000000000000
(.stop 127 t24880 t25115)
(.stop 127 t24880 t25116))
(.stop 159 t24881 t24647))
(.left false 968750000000000000000000000
(.left true 496749267578125000000000000
(.right true 247500000000000000000000000
(.stop 127 t24882 t25113)
(.stop 95 t24882 t25114))
(.right true 247500000000000000000000000
(.stop 127 t24883 t25113)
(.stop 95 t24883 t25114)))
(.left true 496749267578125000000000000
(.right true 247500000000000000000000000
(.stop 127 t24886 t25113)
(.stop 95 t24886 t25114))
(.right true 247500000000000000000000000
(.stop 127 t24887 t25113)
(.stop 95 t24887 t25114)))))
(.left true 463012695312500000000000000
(.left false 968750000000000000000000000
(.stop 127 t24880 t24648)
(.stop 127 t24881 t24648))
(.left false 968750000000000000000000000
(.left true 496749267578125000000000000
(.stop 159 t24882 t24648)
(.right false 165156250000000000000000000
(.stop 127 t24883 t25117)
(.stop 127 t24883 t25118)))
(.left true 496749267578125000000000000
(.stop 127 t24886 t24648)
(.stop 191 t24887 t24648))))))))))
(.left false 875000000000000000000000000
(.right false 283125000000000000000000000
(.left true 309453125000000000000000000
(.right false 235937500000000000000000000
(.stop 191 t24849 t24629)
(.left false 812500000000000000000000000
(.stop 127 t25119 t24630)
(.stop 127 t25120 t24630)))
(.left true 402519531250000000000000000
(.right false 235937500000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t24850 t24629)
(.stop 159 t24853 t24629))
(.left false 812500000000000000000000000
(.stop 159 t24850 t24630)
(.stop 159 t24853 t24630)))
(.left false 812500000000000000000000000
(.right false 235937500000000000000000000
(.left true 463012695312500000000000000
(.stop 159 t24854 t24629)
(.left false 781250000000000000000000000
(.stop 127 t24863 t24629)
(.stop 127 t24864 t24629)))
(.left true 463012695312500000000000000
(.stop 127 t24854 t24630)
(.stop 159 t24855 t24630)))
(.right false 235937500000000000000000000
(.left true 463012695312500000000000000
(.left false 843750000000000000000000000
(.stop 127 t24857 t24629)
(.stop 127 t24858 t24629))
(.left false 843750000000000000000000000
(.stop 127 t24859 t24629)
(.stop 159 t24860 t24629)))
(.left true 463012695312500000000000000
(.stop 159 t24856 t24630)
(.stop 159 t24903 t24630))))))
(.left true 309453125000000000000000000
(.right false 330312500000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t25119 t24649)
(.stop 127 t25120 t24649))
(.left false 812500000000000000000000000
(.stop 159 t25119 t24651)
(.stop 159 t25120 t24651)))
(.left true 402519531250000000000000000
(.right false 330312500000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t24850 t24649)
(.stop 127 t24853 t24649))
(.left false 812500000000000000000000000
(.stop 159 t24850 t24651)
(.stop 127 t24853 t24651)))
(.left false 812500000000000000000000000
(.right false 330312500000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t24854 t24649)
(.stop 127 t24855 t24649))
(.left true 463012695312500000000000000
(.stop 127 t24854 t24651)
(.stop 127 t24855 t24651)))
(.right false 330312500000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t24856 t24649)
(.stop 159 t24903 t24649))
(.left true 463012695312500000000000000
(.stop 127 t24856 t24651)
(.stop 127 t24903 t24651)))))))
(.right false 283125000000000000000000000
(.left true 309453125000000000000000000
(.right false 235937500000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t25103 t24629)
(.stop 127 t25104 t24629))
(.left false 937500000000000000000000000
(.stop 127 t25103 t24630)
(.stop 127 t25104 t24630)))
(.left true 402519531250000000000000000
(.right false 235937500000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t24868 t24629)
(.stop 127 t24869 t24629))
(.left false 937500000000000000000000000
(.stop 127 t24868 t24630)
(.stop 127 t24869 t24630)))
(.left false 937500000000000000000000000
(.right false 235937500000000000000000000
(.left true 463012695312500000000000000
(.left false 906250000000000000000000000
(.stop 127 t24870 t24629)
(.stop 127 t24871 t24629))
(.left false 906250000000000000000000000
(.stop 159 t24893 t24629)
(.stop 159 t24910 t24629)))
(.left true 463012695312500000000000000
(.stop 159 t24892 t24630)
(.stop 191 t24919 t24630)))
(.right false 235937500000000000000000000
(.left true 463012695312500000000000000
(.stop 159 t24896 t24629)
(.left false 968750000000000000000000000
(.stop 159 t24911 t24629)
(.stop 127 t24912 t24629)))
(.left true 463012695312500000000000000
(.stop 127 t24896 t24630)
(.stop 159 t24920 t24630))))))
(.left true 309453125000000000000000000
(.right false 330312500000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t25103 t24649)
(.stop 127 t25104 t24649))
(.stop 255 t24867 t24651))
(.left true 402519531250000000000000000
(.right false 330312500000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t24868 t24649)
(.stop 127 t24869 t24649))
(.left false 937500000000000000000000000
(.stop 127 t24868 t24651)
(.stop 127 t24869 t24651)))
(.left false 937500000000000000000000000
(.right false 330312500000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t24892 t24649)
(.stop 159 t24919 t24649))
(.stop 255 t25025 t24651))
(.right false 330312500000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t24896 t24649)
(.stop 127 t24920 t24649))
(.stop 159 t25020 t24651))))))))
(.left true 905078125000000000000000000
(.left false 875000000000000000000000000
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.right false 94375000000000000000000000
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.right false 47187500000000000000000000
(.stop 127 t24925 t25091)
(.left false 781250000000000000000000000
(.stop 95 t24926 t25092)
(.stop 95 t24927 t25092)))
(.stop 95 t24928 t24627))
(.left true 611918945312500000000000000
(.right false 47187500000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t24929 t25091)
(.left true 571202392578125000000000000
(.stop 95 t24931 t25091)
(.stop 95 t24932 t25091)))
(.left false 843750000000000000000000000
(.stop 127 t24929 t25092)
(.left true 571202392578125000000000000
(.stop 127 t24931 t25092)
(.stop 95 t24932 t25092))))
(.right false 47187500000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t24933 t25091)
(.stop 95 t24934 t25091))
(.left false 843750000000000000000000000
(.stop 95 t24933 t25092)
(.stop 95 t24934 t25092)))))
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.right false 141562500000000000000000000
(.left false 781250000000000000000000000
(.stop 95 t24926 t24647)
(.stop 95 t24927 t24647))
(.left false 781250000000000000000000000
(.stop 95 t24926 t24648)
(.stop 127 t24927 t24648)))
(.right false 141562500000000000000000000
(.stop 95 t24928 t24647)
(.stop 95 t24928 t24648)))
(.left true 611918945312500000000000000
(.right false 141562500000000000000000000
(.left false 843750000000000000000000000
(.left true 571202392578125000000000000
(.stop 95 t25121 t24647)
(.stop 95 t25122 t24647))
(.left true 571202392578125000000000000
(.stop 127 t24931 t24647)
(.stop 95 t24932 t24647)))
(.left false 843750000000000000000000000
(.stop 159 t24929 t24648)
(.left true 571202392578125000000000000
(.stop 127 t24931 t24648)
(.stop 95 t24932 t24648))))
(.right false 141562500000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t24933 t24647)
(.stop 95 t24934 t24647))
(.stop 159 t24935 t24648)))))
(.left false 812500000000000000000000000
(.right false 94375000000000000000000000
(.stop 95 t25036 t24627)
(.stop 95 t25036 t24628))
(.right false 94375000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t24938 t24627)
(.stop 63 t24939 t24627))
(.left true 798051757812500000000000000
(.stop 95 t24938 t24628)
(.stop 63 t24939 t24628)))))
(.left true 700332031250000000000000000
(.right false 283125000000000000000000000
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.right false 235937500000000000000000000
(.left false 781250000000000000000000000
(.stop 95 t24926 t24629)
(.stop 127 t24927 t24629))
(.stop 159 t24925 t24630))
(.right false 235937500000000000000000000
(.stop 95 t24928 t24629)
(.stop 95 t24928 t24630)))
(.left true 611918945312500000000000000
(.right false 235937500000000000000000000
(.left false 843750000000000000000000000
(.stop 127 t24929 t24629)
(.stop 159 t24930 t24629))
(.stop 159 t24940 t24630))
(.right false 235937500000000000000000000
(.stop 127 t24935 t24629)
(.stop 127 t24935 t24630))))
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.right false 330312500000000000000000000
(.stop 127 t24925 t24649)
(.stop 127 t24925 t24651))
(.stop 159 t24928 t24626))
(.left true 611918945312500000000000000
(.right false 330312500000000000000000000
(.stop 127 t24940 t24649)
(.stop 127 t24940 t24651))
(.right false 330312500000000000000000000
(.stop 95 t24935 t24649)
(.stop 95 t24935 t24651)))))
(.right false 283125000000000000000000000
(.left false 812500000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t24936 t24625)
(.stop 63 t24937 t24625))
(.left true 798051757812500000000000000
(.stop 95 t24938 t24625)
(.stop 63 t24939 t24625)))
(.left false 812500000000000000000000000
(.stop 127 t25036 t24626)
(.left true 798051757812500000000000000
(.stop 95 t24938 t24626)
(.stop 63 t24939 t24626))))))
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.right false 94375000000000000000000000
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.right false 47187500000000000000000000
(.left false 906250000000000000000000000
(.left true 571202392578125000000000000
(.right true 247500000000000000000000000
(.stop 95 t24941 t25105)
(.stop 95 t24941 t25106))
(.stop 127 t24942 t25091))
(.left true 571202392578125000000000000
(.right true 247500000000000000000000000
(.stop 127 t24943 t25105)
(.stop 95 t24943 t25106))
(.right true 247500000000000000000000000
(.stop 127 t24944 t25105)
(.stop 95 t24944 t25106))))
(.left false 906250000000000000000000000
(.left true 571202392578125000000000000
(.right true 247500000000000000000000000
(.stop 95 t24941 t25107)
(.stop 95 t24941 t25108))
(.stop 127 t24942 t25092))
(.left true 571202392578125000000000000
(.right true 247500000000000000000000000
(.right false 70781250000000000000000000
(.stop 95 t24943 t25111)
(.stop 95 t24943 t25112))
(.stop 95 t24943 t25108))
(.right true 247500000000000000000000000
(.stop 127 t24944 t25107)
(.stop 95 t24944 t25108)))))
(.right false 47187500000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t24947 t25091)
(.left true 654962158203125000000000000
(.stop 95 t24948 t25091)
(.stop 95 t24949 t25091)))
(.left false 906250000000000000000000000
(.stop 127 t24947 t25092)
(.left true 654962158203125000000000000
(.stop 95 t24948 t25092)
(.stop 95 t24949 t25092)))))
(.left true 611918945312500000000000000
(.right false 47187500000000000000000000
(.left false 968750000000000000000000000
(.left true 571202392578125000000000000
(.right true 247500000000000000000000000
(.right false 23593750000000000000000000
(.stop 127 t24953 t25109)
(.stop 127 t24953 t25110))
(.stop 95 t24953 t25106))
(.right true 247500000000000000000000000
(.right false 23593750000000000000000000
(.stop 127 t24954 t25109)
(.stop 127 t24954 t25110))
(.stop 95 t24954 t25106)))
(.left true 571202392578125000000000000
(.right true 247500000000000000000000000
(.right false 23593750000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t24957 t25109)
(.stop 127 t24958 t25109))
(.left false 984375000000000000000000000
(.stop 127 t24957 t25110)
(.stop 127 t24958 t25110)))
(.stop 95 t24965 t25106))
(.right true 247500000000000000000000000
(.right false 23593750000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t24959 t25109)
(.stop 127 t24960 t25109))
(.left false 984375000000000000000000000
(.stop 127 t24959 t25110)
(.stop 127 t24960 t25110)))
(.stop 95 t24970 t25106))))
(.left false 968750000000000000000000000
(.left true 571202392578125000000000000
(.right true 247500000000000000000000000
(.right false 70781250000000000000000000
(.stop 127 t24953 t25111)
(.stop 127 t24953 t25112))
(.stop 95 t24953 t25108))
(.right true 247500000000000000000000000
(.right false 70781250000000000000000000
(.stop 127 t24954 t25111)
(.stop 127 t24954 t25112))
(.stop 95 t24954 t25108)))
(.left true 571202392578125000000000000
(.right true 247500000000000000000000000
(.right false 70781250000000000000000000
(.stop 159 t24965 t25111)
(.stop 127 t24965 t25112))
(.stop 95 t24965 t25108))
(.right true 247500000000000000000000000
(.right false 70781250000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t24959 t25111)
(.stop 127 t24960 t25111))
(.stop 127 t24970 t25112))
(.stop 95 t24970 t25108)))))
(.right false 47187500000000000000000000
(.left false 968750000000000000000000000
(.left true 654962158203125000000000000
(.right true 247500000000000000000000000
(.stop 95 t24973 t25105)
(.stop 95 t24973 t25106))
(.stop 95 t24974 t25091))
(.left true 654962158203125000000000000
(.right true 247500000000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t24975 t25105)
(.stop 127 t24976 t25105))
(.stop 95 t24978 t25106))
(.stop 95 t24977 t25091)))
(.left false 968750000000000000000000000
(.left true 654962158203125000000000000
(.right true 247500000000000000000000000
(.stop 95 t24973 t25107)
(.stop 95 t24973 t25108))
(.stop 95 t24974 t25092))
(.left true 654962158203125000000000000
(.right true 247500000000000000000000000
(.stop 127 t24978 t25107)
(.stop 95 t24978 t25108))
(.stop 95 t24977 t25092))))))
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.right false 141562500000000000000000000
(.left false 906250000000000000000000000
(.left true 571202392578125000000000000
(.right true 247500000000000000000000000
(.stop 127 t24941 t25113)
(.stop 95 t24941 t25114))
(.stop 127 t24942 t24647))
(.left true 571202392578125000000000000
(.right true 247500000000000000000000000
(.stop 127 t24943 t25113)
(.stop 95 t24943 t25114))
(.right true 247500000000000000000000000
(.stop 127 t24944 t25113)
(.stop 95 t24944 t25114))))
(.left false 906250000000000000000000000
(.left true 571202392578125000000000000
(.stop 127 t24941 t24648)
(.stop 127 t24942 t24648))
(.left true 571202392578125000000000000
(.stop 159 t24943 t24648)
(.stop 127 t24944 t24648))))
(.right false 141562500000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t24947 t24647)
(.left true 654962158203125000000000000
(.stop 95 t24948 t24647)
(.stop 95 t24949 t24647)))
(.left false 906250000000000000000000000
(.stop 95 t24947 t24648)
(.stop 127 t24952 t24648))))
(.left true 611918945312500000000000000
(.right false 141562500000000000000000000
(.left false 968750000000000000000000000
(.left true 571202392578125000000000000
(.right true 247500000000000000000000000
(.stop 127 t24953 t25113)
(.stop 95 t24953 t25114))
(.right true 247500000000000000000000000
(.stop 127 t24954 t25113)
(.stop 95 t24954 t25114)))
(.left true 571202392578125000000000000
(.right true 247500000000000000000000000
(.stop 127 t24965 t25113)
(.stop 95 t24965 t25114))
(.right true 247500000000000000000000000
(.stop 127 t24970 t25113)
(.stop 95 t24970 t25114))))
(.left false 968750000000000000000000000
(.left true 571202392578125000000000000
(.right false 165156250000000000000000000
(.stop 127 t24953 t25117)
(.stop 127 t24953 t25118))
(.stop 127 t24954 t24648))
(.left true 571202392578125000000000000
(.stop 159 t24965 t24648)
(.stop 127 t24970 t24648))))
(.right false 141562500000000000000000000
(.left false 968750000000000000000000000
(.left true 654962158203125000000000000
(.stop 127 t24973 t24647)
(.stop 95 t24974 t24647))
(.left true 654962158203125000000000000
(.stop 127 t24978 t24647)
(.stop 95 t24977 t24647)))
(.left false 968750000000000000000000000
(.stop 127 t24983 t24648)
(.stop 159 t24984 t24648))))))
(.left false 937500000000000000000000000
(.right false 94375000000000000000000000
(.left true 798051757812500000000000000
(.left false 906250000000000000000000000
(.stop 95 t24987 t24627)
(.stop 95 t24988 t24627))
(.stop 63 t24986 t24627))
(.left true 798051757812500000000000000
(.right false 141562500000000000000000000
(.stop 95 t24985 t24647)
(.stop 95 t24985 t24648))
(.stop 63 t24986 t24628)))
(.right false 94375000000000000000000000
(.left true 798051757812500000000000000
(.left false 968750000000000000000000000
(.stop 95 t24989 t24627)
(.right false 47187500000000000000000000
(.stop 95 t24990 t25091)
(.stop 95 t24990 t25092)))
(.stop 95 t24991 t24627))
(.left true 798051757812500000000000000
(.right false 141562500000000000000000000
(.stop 95 t25002 t24647)
(.stop 95 t25002 t24648))
(.stop 95 t24991 t24628)))))
(.right false 283125000000000000000000000
(.left true 700332031250000000000000000
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.right false 235937500000000000000000000
(.left false 906250000000000000000000000
(.stop 159 t24992 t24629)
(.stop 159 t24993 t24629))
(.stop 319 t24998 t24630))
(.right false 235937500000000000000000000
(.stop 255 t24994 t24629)
(.stop 127 t24994 t24630)))
(.right false 235937500000000000000000000
(.left true 611918945312500000000000000
(.left false 968750000000000000000000000
(.stop 159 t24995 t24629)
(.stop 127 t24996 t24629))
(.left false 968750000000000000000000000
(.stop 127 t24983 t24629)
(.stop 127 t24984 t24629)))
(.left true 611918945312500000000000000
(.stop 159 t24999 t24630)
(.stop 127 t24997 t24630))))
(.left false 937500000000000000000000000
(.left true 798051757812500000000000000
(.stop 127 t24985 t24625)
(.stop 63 t24986 t24625))
(.left true 798051757812500000000000000
(.right false 235937500000000000000000000
(.stop 95 t25002 t24629)
(.stop 95 t25002 t24630))
(.stop 95 t24991 t24625))))
(.left true 700332031250000000000000000
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.right false 330312500000000000000000000
(.stop 127 t24998 t24649)
(.stop 127 t24998 t24651))
(.right false 330312500000000000000000000
(.stop 127 t24994 t24649)
(.stop 127 t24994 t24651)))
(.left true 611918945312500000000000000
(.right false 330312500000000000000000000
(.stop 127 t24999 t24649)
(.stop 127 t24999 t24651))
(.right false 330312500000000000000000000
(.stop 127 t24997 t24649)
(.stop 127 t24997 t24651))))
(.left false 937500000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t24985 t24626)
(.stop 63 t24986 t24626))
(.left true 798051757812500000000000000
(.stop 127 t25002 t24626)
(.stop 95 t24991 t24626)))))))
(.left false 875000000000000000000000000
(.left true 1147050781250000000000000000
(.right false 188750000000000000000000000
(.left false 812500000000000000000000000
(.stop 47 t25003 t24624)
(.stop 63 t25004 t24624))
(.left false 812500000000000000000000000
(.stop 47 t25003 t25065)
(.stop 63 t25004 t25065)))
(.stop 47 t25005 t25066))
(.left true 1147050781250000000000000000
(.right false 188750000000000000000000000
(.left false 937500000000000000000000000
(.stop 63 t25006 t24624)
(.stop 95 t25007 t24624))
(.left false 937500000000000000000000000
(.stop 95 t25006 t25065)
(.right false 283125000000000000000000000
(.stop 63 t25007 t24625)
(.stop 63 t25007 t24626))))
(.right false 188750000000000000000000000
(.stop 47 t25010 t24624)
(.stop 47 t25010 t25065))))))
(.left true 532812500000000000000000000
(.right false 566250000000000000000000000
(.left false 875000000000000000000000000
(.right false 471875000000000000000000000
(.left true 309453125000000000000000000
(.right false 424687500000000000000000000
(.stop 255 t24849 t24637)
(.stop 191 t24849 t24638))
(.left true 402519531250000000000000000
(.left false 812500000000000000000000000
(.right false 424687500000000000000000000
(.stop 127 t24850 t24637)
(.stop 127 t24850 t24638))
(.right false 424687500000000000000000000
(.stop 127 t24853 t24637)
(.stop 127 t24853 t24638)))
(.left false 812500000000000000000000000
(.left true 463012695312500000000000000
(.stop 255 t24854 t24631)
(.right false 424687500000000000000000000
(.stop 127 t24855 t24637)
(.stop 127 t24855 t24638)))
(.left true 463012695312500000000000000
(.stop 191 t24856 t24631)
(.stop 319 t24903 t24631)))))
(.left true 309453125000000000000000000
(.right false 519062500000000000000000000
(.stop 191 t24849 t24659)
(.stop 159 t24849 t24660))
(.left true 402519531250000000000000000
(.left false 812500000000000000000000000
(.stop 159 t24850 t24632)
(.stop 159 t24853 t24632))
(.left false 812500000000000000000000000
(.left true 463012695312500000000000000
(.stop 159 t24854 t24632)
(.stop 191 t24855 t24632))
(.left true 463012695312500000000000000
(.stop 159 t24856 t24632)
(.stop 159 t24903 t24632))))))
(.right false 471875000000000000000000000
(.left true 309453125000000000000000000
(.right false 424687500000000000000000000
(.stop 191 t24867 t24637)
(.stop 159 t24867 t24638))
(.left true 402519531250000000000000000
(.left false 937500000000000000000000000
(.stop 255 t24868 t24631)
(.stop 191 t24869 t24631))
(.left false 937500000000000000000000000
(.right false 424687500000000000000000000
(.stop 159 t25025 t24637)
(.stop 159 t25025 t24638))
(.right false 424687500000000000000000000
(.stop 159 t25020 t24637)
(.stop 127 t25020 t24638)))))
(.left true 309453125000000000000000000
(.stop 319 t24867 t24632)
(.left true 402519531250000000000000000
(.left false 937500000000000000000000000
(.stop 159 t24868 t24632)
(.stop 127 t24869 t24632))
(.left false 937500000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t24892 t24632)
(.stop 159 t24919 t24632))
(.stop 159 t25020 t24632))))))
(.left false 875000000000000000000000000
(.left true 309453125000000000000000000
(.right false 660625000000000000000000000
(.stop 191 t24849 t24641)
(.stop 159 t24849 t24643))
(.left true 402519531250000000000000000
(.right false 660625000000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t24850 t24641)
(.stop 127 t24853 t24641))
(.stop 255 t25123 t24643))
(.right false 660625000000000000000000000
(.left false 812500000000000000000000000
(.left true 463012695312500000000000000
(.stop 159 t24854 t24641)
(.stop 159 t24855 t24641))
(.left true 463012695312500000000000000
(.stop 127 t24856 t24641)
(.stop 159 t24903 t24641)))
(.left false 812500000000000000000000000
(.left true 463012695312500000000000000
(.stop 159 t24854 t24643)
(.stop 159 t24855 t24643))
(.left true 463012695312500000000000000
(.stop 127 t24856 t24643)
(.stop 127 t24903 t24643))))))
(.left true 309453125000000000000000000
(.right false 660625000000000000000000000
(.stop 159 t24867 t24641)
(.stop 127 t24867 t24643))
(.left true 402519531250000000000000000
(.right false 660625000000000000000000000
(.stop 159 t25019 t24641)
(.stop 159 t25019 t24643))
(.right false 660625000000000000000000000
(.left false 937500000000000000000000000
(.stop 191 t25025 t24641)
(.stop 159 t25020 t24641))
(.left false 937500000000000000000000000
(.stop 159 t25025 t24643)
(.stop 127 t25020 t24643)))))))
(.left true 905078125000000000000000000
(.right false 566250000000000000000000000
(.left false 875000000000000000000000000
(.left true 700332031250000000000000000
(.right false 471875000000000000000000000
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.stop 255 t24925 t24631)
(.stop 127 t24928 t24631))
(.left true 611918945312500000000000000
(.stop 191 t24940 t24631)
(.stop 127 t24935 t24631)))
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.stop 159 t24925 t24632)
(.stop 127 t24928 t24632))
(.left true 611918945312500000000000000
(.stop 159 t24940 t24632)
(.stop 127 t24935 t24632))))
(.right false 471875000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t25036 t24631)
(.stop 159 t25124 t24631))
(.left false 812500000000000000000000000
(.stop 127 t25036 t24632)
(.stop 127 t25124 t24632))))
(.left true 700332031250000000000000000
(.right false 471875000000000000000000000
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.stop 159 t24998 t24631)
(.stop 127 t24994 t24631))
(.left true 611918945312500000000000000
(.stop 159 t24999 t24631)
(.stop 127 t24997 t24631)))
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t24998 t24632)
(.stop 127 t24994 t24632))
(.stop 159 t25040 t24632)))
(.right false 471875000000000000000000000
(.left false 937500000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t24985 t24631)
(.stop 63 t24986 t24631))
(.left true 798051757812500000000000000
(.stop 95 t25002 t24631)
(.stop 95 t24991 t24631)))
(.left false 937500000000000000000000000
(.stop 159 t25125 t24632)
(.stop 159 t25126 t24632)))))
(.left false 875000000000000000000000000
(.left true 700332031250000000000000000
(.right false 660625000000000000000000000
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.stop 159 t24925 t24641)
(.stop 127 t24928 t24641))
(.left true 611918945312500000000000000
(.stop 127 t24940 t24641)
(.stop 127 t24935 t24641)))
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.stop 159 t24925 t24643)
(.stop 127 t24928 t24643))
(.left true 611918945312500000000000000
(.stop 127 t24940 t24643)
(.stop 127 t24935 t24643))))
(.left false 812500000000000000000000000
(.right false 660625000000000000000000000
(.stop 127 t25036 t24641)
(.stop 127 t25036 t24643))
(.right false 660625000000000000000000000
(.stop 127 t25124 t24641)
(.stop 127 t25124 t24643))))
(.left true 700332031250000000000000000
(.right false 660625000000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t25039 t24641)
(.stop 159 t25040 t24641))
(.left false 937500000000000000000000000
(.stop 159 t25039 t24643)
(.stop 159 t25040 t24643)))
(.left false 937500000000000000000000000
(.right false 660625000000000000000000000
(.stop 127 t25125 t24641)
(.stop 127 t25125 t24643))
(.right false 660625000000000000000000000
(.stop 127 t25126 t24641)
(.stop 127 t25126 t24643))))))
(.left false 875000000000000000000000000
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.left false 812500000000000000000000000
(.stop 63 t25003 t25075)
(.stop 63 t25004 t25075))
(.stop 47 t25005 t25075))
(.left true 1147050781250000000000000000
(.stop 127 t25127 t25076)
(.stop 47 t25005 t25076)))
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.left false 937500000000000000000000000
(.stop 95 t25006 t25075)
(.stop 95 t25007 t25075))
(.stop 47 t25010 t25075))
(.left true 1147050781250000000000000000
(.left false 937500000000000000000000000
(.stop 63 t25006 t25076)
(.stop 95 t25007 t25076))
(.stop 47 t25010 t25076))))))))
(.left false 750000000000000000000000000
(.left true 2915312500000000000000000000
(.left true 2096328125000000000000000000
(.right false 377500000000000000000000000
(.left false 625000000000000000000000000
(.stop 31 t25043 t25066)
(.stop 31 t25044 t25066))
(.left false 625000000000000000000000000
(.stop 31 t25043 t25089)
(.stop 47 t25044 t25089)))
(.left false 625000000000000000000000000
(.stop 23 t25045 t25090)
(.stop 47 t25046 t25090)))
(.left true 3883203125000000000000000000
(.left false 625000000000000000000000000
(.stop 15 t25047 t25090)
(.stop 23 t25048 t25090))
(.left false 625000000000000000000000000
(.stop 15 t25049 t25090)
(.stop 15 t25050 t25090))))
(.left true 2915312500000000000000000000
(.left false 875000000000000000000000000
(.left true 2096328125000000000000000000
(.right false 377500000000000000000000000
(.left true 1742675781250000000000000000
(.stop 31 t25052 t25066)
(.stop 23 t25053 t25066))
(.left true 1742675781250000000000000000
(.stop 31 t25052 t25089)
(.stop 23 t25053 t25089)))
(.right false 377500000000000000000000000
(.stop 23 t25054 t25066)
(.stop 23 t25054 t25089)))
(.left true 2096328125000000000000000000
(.right false 377500000000000000000000000
(.left true 1742675781250000000000000000
(.stop 31 t25055 t25066)
(.stop 23 t25056 t25066))
(.left true 1742675781250000000000000000
(.stop 47 t25055 t25089)
(.stop 23 t25056 t25089)))
(.right false 377500000000000000000000000
(.stop 31 t25057 t25066)
(.stop 31 t25057 t25089))))
(.left false 875000000000000000000000000
(.left true 3883203125000000000000000000
(.stop 23 t25058 t25090)
(.stop 23 t25059 t25090))
(.left true 3883203125000000000000000000
(.left true 3380644531250000000000000000
(.stop 15 t25060 t25090)
(.stop 15 t25061 t25090))
(.left true 4422988281250000000000000000
(.stop 15 t25062 t25090)
(.stop 15 t25063 t25090))))))))

theorem tree00_ok : Route.test 92 359 62339938942785 tree00 x0 y0 = true := by
  decide +kernel

theorem proved (h : row ∈ pairs) : Packed.Proved (valid_wide row.band) (valid_narrow row.band)
    (pairForm row h) 92 359 row.intermediate := by
  intro i j hi hj
  cases i <;> cases j
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y0_ok tree00_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y1_ok tree01_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y0_ok tree10_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y1_ok tree11_ok

end Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R048
