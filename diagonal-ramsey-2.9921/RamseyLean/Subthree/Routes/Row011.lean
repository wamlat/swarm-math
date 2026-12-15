import Subthree.CheckedTree
import Subthree.Sides.Part063
import Subthree.Sides.Part064
import Subthree.Sides.Part065
import Subthree.Sides.Part066
import Subthree.Sides.Part067

/-! All 1488 leaves for one intermediate bound. -/
noncomputable section
namespace Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R011
open Curve Tables Kernel

set_option maxHeartbeats 1500000000
set_option maxRecDepth 100000

def row : PairRow := ⟨.b0,15,6,-15,87117824,61303724755211⟩
theorem member : row ∈ pairs := by decide +kernel
def gx : Grid := ⟨300,92,0,150⟩
def gy : Grid := ⟨120,92,0,0⟩

lemma gx_ok (h : row ∈ pairs) : gx.Matches (pairForm row h) 92 false := by
  norm_num [Grid.Matches,Grid.param,Grid.offset,gx,pairForm,row,PairRow.s,PairRow.t,PairRow.z]

def x0 : Box := ⟨0,0,0,5000000000000000000000000000,0,1000000000000000000000000000,false⟩
lemma x0_ok : x0.Matches ((valid_wide row.band).initial false) := by
  constructor <;> norm_num [x0,Cells.Valid.initial,wide,row,Band.L,val,D]

lemma gy_ok (h : row ∈ pairs) : gy.Matches (pairForm row h) 92 true := by
  norm_num [Grid.Matches,Grid.param,Grid.offset,gy,pairForm,row,PairRow.s,PairRow.t,PairRow.z]

def y0 : Box := ⟨0,0,0,55000000000000000000000000,0,332000000000000000000000000,false⟩
lemma y0_ok : y0.Matches ((valid_narrow row.band).initial false) := by
  constructor <;> norm_num [y0,Cells.Valid.initial,narrow,row,Band.L,Band.U,Band.cap,val,D]

def t03600 : Card gx false := ⟨Group063.side03600,Group063.side03600_sound⟩
def t03601 : Card gy true := ⟨Group063.side03601,Group063.side03601_sound⟩
def t03602 : Card gx false := ⟨Group063.side03602,Group063.side03602_sound⟩
def t03603 : Card gx false := ⟨Group063.side03603,Group063.side03603_sound⟩
def t03604 : Card gy true := ⟨Group063.side03604,Group063.side03604_sound⟩
def t03605 : Card gy true := ⟨Group063.side03605,Group063.side03605_sound⟩
def t03606 : Card gx false := ⟨Group063.side03606,Group063.side03606_sound⟩
def t03607 : Card gy true := ⟨Group063.side03607,Group063.side03607_sound⟩
def t03608 : Card gy true := ⟨Group063.side03608,Group063.side03608_sound⟩
def t03609 : Card gy true := ⟨Group063.side03609,Group063.side03609_sound⟩
def t03610 : Card gx false := ⟨Group063.side03610,Group063.side03610_sound⟩
def t03611 : Card gx false := ⟨Group063.side03611,Group063.side03611_sound⟩
def t03612 : Card gx false := ⟨Group063.side03612,Group063.side03612_sound⟩
def t03613 : Card gx false := ⟨Group063.side03613,Group063.side03613_sound⟩
def t03614 : Card gx false := ⟨Group063.side03614,Group063.side03614_sound⟩
def t03615 : Card gx false := ⟨Group063.side03615,Group063.side03615_sound⟩
def t03616 : Card gx false := ⟨Group063.side03616,Group063.side03616_sound⟩
def t03617 : Card gy true := ⟨Group063.side03617,Group063.side03617_sound⟩
def t03618 : Card gy true := ⟨Group063.side03618,Group063.side03618_sound⟩
def t03619 : Card gx false := ⟨Group063.side03619,Group063.side03619_sound⟩
def t03620 : Card gx false := ⟨Group063.side03620,Group063.side03620_sound⟩
def t03621 : Card gy true := ⟨Group063.side03621,Group063.side03621_sound⟩
def t03622 : Card gy true := ⟨Group063.side03622,Group063.side03622_sound⟩
def t03623 : Card gy true := ⟨Group063.side03623,Group063.side03623_sound⟩
def t03624 : Card gx false := ⟨Group063.side03624,Group063.side03624_sound⟩
def t03625 : Card gy true := ⟨Group063.side03625,Group063.side03625_sound⟩
def t03626 : Card gx false := ⟨Group063.side03626,Group063.side03626_sound⟩
def t03627 : Card gy true := ⟨Group063.side03627,Group063.side03627_sound⟩
def t03628 : Card gy true := ⟨Group063.side03628,Group063.side03628_sound⟩
def t03629 : Card gy true := ⟨Group063.side03629,Group063.side03629_sound⟩
def t03630 : Card gy true := ⟨Group063.side03630,Group063.side03630_sound⟩
def t03631 : Card gy true := ⟨Group064.side03631,Group064.side03631_sound⟩
def t03632 : Card gy true := ⟨Group064.side03632,Group064.side03632_sound⟩
def t03633 : Card gx false := ⟨Group064.side03633,Group064.side03633_sound⟩
def t03634 : Card gy true := ⟨Group064.side03634,Group064.side03634_sound⟩
def t03635 : Card gy true := ⟨Group064.side03635,Group064.side03635_sound⟩
def t03636 : Card gx false := ⟨Group064.side03636,Group064.side03636_sound⟩
def t03637 : Card gy true := ⟨Group064.side03637,Group064.side03637_sound⟩
def t03638 : Card gx false := ⟨Group064.side03638,Group064.side03638_sound⟩
def t03639 : Card gy true := ⟨Group064.side03639,Group064.side03639_sound⟩
def t03640 : Card gx false := ⟨Group064.side03640,Group064.side03640_sound⟩
def t03641 : Card gx false := ⟨Group064.side03641,Group064.side03641_sound⟩
def t03642 : Card gx false := ⟨Group064.side03642,Group064.side03642_sound⟩
def t03643 : Card gy true := ⟨Group064.side03643,Group064.side03643_sound⟩
def t03644 : Card gy true := ⟨Group064.side03644,Group064.side03644_sound⟩
def t03645 : Card gx false := ⟨Group064.side03645,Group064.side03645_sound⟩
def t03646 : Card gx false := ⟨Group064.side03646,Group064.side03646_sound⟩
def t03647 : Card gx false := ⟨Group064.side03647,Group064.side03647_sound⟩
def t03648 : Card gx false := ⟨Group064.side03648,Group064.side03648_sound⟩
def t03649 : Card gx false := ⟨Group064.side03649,Group064.side03649_sound⟩
def t03650 : Card gx false := ⟨Group064.side03650,Group064.side03650_sound⟩
def t03651 : Card gx false := ⟨Group064.side03651,Group064.side03651_sound⟩
def t03652 : Card gx false := ⟨Group064.side03652,Group064.side03652_sound⟩
def t03653 : Card gx false := ⟨Group064.side03653,Group064.side03653_sound⟩
def t03654 : Card gx false := ⟨Group064.side03654,Group064.side03654_sound⟩
def t03655 : Card gx false := ⟨Group064.side03655,Group064.side03655_sound⟩
def t03656 : Card gx false := ⟨Group064.side03656,Group064.side03656_sound⟩
def t03657 : Card gx false := ⟨Group064.side03657,Group064.side03657_sound⟩
def t03658 : Card gx false := ⟨Group064.side03658,Group064.side03658_sound⟩
def t03659 : Card gx false := ⟨Group064.side03659,Group064.side03659_sound⟩
def t03660 : Card gx false := ⟨Group064.side03660,Group064.side03660_sound⟩
def t03661 : Card gx false := ⟨Group064.side03661,Group064.side03661_sound⟩
def t03662 : Card gx false := ⟨Group064.side03662,Group064.side03662_sound⟩
def t03663 : Card gx false := ⟨Group064.side03663,Group064.side03663_sound⟩
def t03664 : Card gx false := ⟨Group064.side03664,Group064.side03664_sound⟩
def t03665 : Card gx false := ⟨Group064.side03665,Group064.side03665_sound⟩
def t03666 : Card gx false := ⟨Group064.side03666,Group064.side03666_sound⟩
def t03667 : Card gx false := ⟨Group064.side03667,Group064.side03667_sound⟩
def t03668 : Card gx false := ⟨Group064.side03668,Group064.side03668_sound⟩
def t03669 : Card gy true := ⟨Group064.side03669,Group064.side03669_sound⟩
def t03670 : Card gy true := ⟨Group064.side03670,Group064.side03670_sound⟩
def t03671 : Card gy true := ⟨Group064.side03671,Group064.side03671_sound⟩
def t03672 : Card gy true := ⟨Group064.side03672,Group064.side03672_sound⟩
def t03673 : Card gx false := ⟨Group064.side03673,Group064.side03673_sound⟩
def t03674 : Card gx false := ⟨Group064.side03674,Group064.side03674_sound⟩
def t03675 : Card gx false := ⟨Group064.side03675,Group064.side03675_sound⟩
def t03676 : Card gx false := ⟨Group064.side03676,Group064.side03676_sound⟩
def t03677 : Card gx false := ⟨Group064.side03677,Group064.side03677_sound⟩
def t03678 : Card gx false := ⟨Group064.side03678,Group064.side03678_sound⟩
def t03679 : Card gx false := ⟨Group064.side03679,Group064.side03679_sound⟩
def t03680 : Card gx false := ⟨Group064.side03680,Group064.side03680_sound⟩
def t03681 : Card gx false := ⟨Group064.side03681,Group064.side03681_sound⟩
def t03682 : Card gx false := ⟨Group064.side03682,Group064.side03682_sound⟩
def t03683 : Card gx false := ⟨Group064.side03683,Group064.side03683_sound⟩
def t03684 : Card gx false := ⟨Group064.side03684,Group064.side03684_sound⟩
def t03685 : Card gx false := ⟨Group064.side03685,Group064.side03685_sound⟩
def t03686 : Card gx false := ⟨Group064.side03686,Group064.side03686_sound⟩
def t03687 : Card gx false := ⟨Group064.side03687,Group064.side03687_sound⟩
def t03688 : Card gx false := ⟨Group064.side03688,Group064.side03688_sound⟩
def t03689 : Card gx false := ⟨Group064.side03689,Group064.side03689_sound⟩
def t03690 : Card gx false := ⟨Group064.side03690,Group064.side03690_sound⟩
def t03691 : Card gx false := ⟨Group064.side03691,Group064.side03691_sound⟩
def t03692 : Card gx false := ⟨Group064.side03692,Group064.side03692_sound⟩
def t03693 : Card gx false := ⟨Group064.side03693,Group064.side03693_sound⟩
def t03694 : Card gx false := ⟨Group064.side03694,Group064.side03694_sound⟩
def t03695 : Card gx false := ⟨Group064.side03695,Group064.side03695_sound⟩
def t03696 : Card gx false := ⟨Group064.side03696,Group064.side03696_sound⟩
def t03697 : Card gx false := ⟨Group064.side03697,Group064.side03697_sound⟩
def t03698 : Card gx false := ⟨Group064.side03698,Group064.side03698_sound⟩
def t03699 : Card gx false := ⟨Group064.side03699,Group064.side03699_sound⟩
def t03700 : Card gx false := ⟨Group064.side03700,Group064.side03700_sound⟩
def t03701 : Card gx false := ⟨Group064.side03701,Group064.side03701_sound⟩
def t03702 : Card gx false := ⟨Group064.side03702,Group064.side03702_sound⟩
def t03703 : Card gx false := ⟨Group064.side03703,Group064.side03703_sound⟩
def t03704 : Card gx false := ⟨Group064.side03704,Group064.side03704_sound⟩
def t03705 : Card gx false := ⟨Group064.side03705,Group064.side03705_sound⟩
def t03706 : Card gy true := ⟨Group064.side03706,Group064.side03706_sound⟩
def t03707 : Card gx false := ⟨Group064.side03707,Group064.side03707_sound⟩
def t03708 : Card gx false := ⟨Group064.side03708,Group064.side03708_sound⟩
def t03709 : Card gx false := ⟨Group064.side03709,Group064.side03709_sound⟩
def t03710 : Card gx false := ⟨Group064.side03710,Group064.side03710_sound⟩
def t03711 : Card gx false := ⟨Group064.side03711,Group064.side03711_sound⟩
def t03712 : Card gx false := ⟨Group064.side03712,Group064.side03712_sound⟩
def t03713 : Card gx false := ⟨Group064.side03713,Group064.side03713_sound⟩
def t03714 : Card gx false := ⟨Group064.side03714,Group064.side03714_sound⟩
def t03715 : Card gx false := ⟨Group064.side03715,Group064.side03715_sound⟩
def t03716 : Card gx false := ⟨Group064.side03716,Group064.side03716_sound⟩
def t03717 : Card gx false := ⟨Group064.side03717,Group064.side03717_sound⟩
def t03718 : Card gx false := ⟨Group064.side03718,Group064.side03718_sound⟩
def t03719 : Card gx false := ⟨Group064.side03719,Group064.side03719_sound⟩
def t03720 : Card gx false := ⟨Group064.side03720,Group064.side03720_sound⟩
def t03721 : Card gx false := ⟨Group064.side03721,Group064.side03721_sound⟩
def t03722 : Card gx false := ⟨Group064.side03722,Group064.side03722_sound⟩
def t03723 : Card gx false := ⟨Group064.side03723,Group064.side03723_sound⟩
def t03724 : Card gx false := ⟨Group064.side03724,Group064.side03724_sound⟩
def t03725 : Card gx false := ⟨Group064.side03725,Group064.side03725_sound⟩
def t03726 : Card gx false := ⟨Group064.side03726,Group064.side03726_sound⟩
def t03727 : Card gx false := ⟨Group064.side03727,Group064.side03727_sound⟩
def t03728 : Card gx false := ⟨Group064.side03728,Group064.side03728_sound⟩
def t03729 : Card gx false := ⟨Group064.side03729,Group064.side03729_sound⟩
def t03730 : Card gx false := ⟨Group064.side03730,Group064.side03730_sound⟩
def t03731 : Card gx false := ⟨Group064.side03731,Group064.side03731_sound⟩
def t03732 : Card gx false := ⟨Group064.side03732,Group064.side03732_sound⟩
def t03733 : Card gx false := ⟨Group064.side03733,Group064.side03733_sound⟩
def t03734 : Card gx false := ⟨Group064.side03734,Group064.side03734_sound⟩
def t03735 : Card gx false := ⟨Group064.side03735,Group064.side03735_sound⟩
def t03736 : Card gx false := ⟨Group064.side03736,Group064.side03736_sound⟩
def t03737 : Card gx false := ⟨Group064.side03737,Group064.side03737_sound⟩
def t03738 : Card gx false := ⟨Group064.side03738,Group064.side03738_sound⟩
def t03739 : Card gx false := ⟨Group064.side03739,Group064.side03739_sound⟩
def t03740 : Card gx false := ⟨Group064.side03740,Group064.side03740_sound⟩
def t03741 : Card gx false := ⟨Group064.side03741,Group064.side03741_sound⟩
def t03742 : Card gx false := ⟨Group064.side03742,Group064.side03742_sound⟩
def t03743 : Card gx false := ⟨Group064.side03743,Group064.side03743_sound⟩
def t03744 : Card gx false := ⟨Group064.side03744,Group064.side03744_sound⟩
def t03745 : Card gx false := ⟨Group064.side03745,Group064.side03745_sound⟩
def t03746 : Card gx false := ⟨Group064.side03746,Group064.side03746_sound⟩
def t03747 : Card gx false := ⟨Group064.side03747,Group064.side03747_sound⟩
def t03748 : Card gx false := ⟨Group064.side03748,Group064.side03748_sound⟩
def t03749 : Card gx false := ⟨Group064.side03749,Group064.side03749_sound⟩
def t03750 : Card gx false := ⟨Group064.side03750,Group064.side03750_sound⟩
def t03751 : Card gx false := ⟨Group064.side03751,Group064.side03751_sound⟩
def t03752 : Card gx false := ⟨Group064.side03752,Group064.side03752_sound⟩
def t03753 : Card gx false := ⟨Group064.side03753,Group064.side03753_sound⟩
def t03754 : Card gx false := ⟨Group064.side03754,Group064.side03754_sound⟩
def t03755 : Card gx false := ⟨Group064.side03755,Group064.side03755_sound⟩
def t03756 : Card gx false := ⟨Group064.side03756,Group064.side03756_sound⟩
def t03757 : Card gx false := ⟨Group064.side03757,Group064.side03757_sound⟩
def t03758 : Card gx false := ⟨Group064.side03758,Group064.side03758_sound⟩
def t03759 : Card gx false := ⟨Group065.side03759,Group065.side03759_sound⟩
def t03760 : Card gx false := ⟨Group065.side03760,Group065.side03760_sound⟩
def t03761 : Card gx false := ⟨Group065.side03761,Group065.side03761_sound⟩
def t03762 : Card gx false := ⟨Group065.side03762,Group065.side03762_sound⟩
def t03763 : Card gx false := ⟨Group065.side03763,Group065.side03763_sound⟩
def t03764 : Card gx false := ⟨Group065.side03764,Group065.side03764_sound⟩
def t03765 : Card gx false := ⟨Group065.side03765,Group065.side03765_sound⟩
def t03766 : Card gx false := ⟨Group065.side03766,Group065.side03766_sound⟩
def t03767 : Card gx false := ⟨Group065.side03767,Group065.side03767_sound⟩
def t03768 : Card gx false := ⟨Group065.side03768,Group065.side03768_sound⟩
def t03769 : Card gx false := ⟨Group065.side03769,Group065.side03769_sound⟩
def t03770 : Card gx false := ⟨Group065.side03770,Group065.side03770_sound⟩
def t03771 : Card gx false := ⟨Group065.side03771,Group065.side03771_sound⟩
def t03772 : Card gx false := ⟨Group065.side03772,Group065.side03772_sound⟩
def t03773 : Card gx false := ⟨Group065.side03773,Group065.side03773_sound⟩
def t03774 : Card gx false := ⟨Group065.side03774,Group065.side03774_sound⟩
def t03775 : Card gx false := ⟨Group065.side03775,Group065.side03775_sound⟩
def t03776 : Card gx false := ⟨Group065.side03776,Group065.side03776_sound⟩
def t03777 : Card gx false := ⟨Group065.side03777,Group065.side03777_sound⟩
def t03778 : Card gx false := ⟨Group065.side03778,Group065.side03778_sound⟩
def t03779 : Card gx false := ⟨Group065.side03779,Group065.side03779_sound⟩
def t03780 : Card gx false := ⟨Group065.side03780,Group065.side03780_sound⟩
def t03781 : Card gx false := ⟨Group065.side03781,Group065.side03781_sound⟩
def t03782 : Card gx false := ⟨Group065.side03782,Group065.side03782_sound⟩
def t03783 : Card gx false := ⟨Group065.side03783,Group065.side03783_sound⟩
def t03784 : Card gx false := ⟨Group065.side03784,Group065.side03784_sound⟩
def t03785 : Card gx false := ⟨Group065.side03785,Group065.side03785_sound⟩
def t03786 : Card gx false := ⟨Group065.side03786,Group065.side03786_sound⟩
def t03787 : Card gx false := ⟨Group065.side03787,Group065.side03787_sound⟩
def t03788 : Card gx false := ⟨Group065.side03788,Group065.side03788_sound⟩
def t03789 : Card gx false := ⟨Group065.side03789,Group065.side03789_sound⟩
def t03790 : Card gx false := ⟨Group065.side03790,Group065.side03790_sound⟩
def t03791 : Card gx false := ⟨Group065.side03791,Group065.side03791_sound⟩
def t03792 : Card gx false := ⟨Group065.side03792,Group065.side03792_sound⟩
def t03793 : Card gx false := ⟨Group065.side03793,Group065.side03793_sound⟩
def t03794 : Card gx false := ⟨Group065.side03794,Group065.side03794_sound⟩
def t03795 : Card gx false := ⟨Group065.side03795,Group065.side03795_sound⟩
def t03796 : Card gx false := ⟨Group065.side03796,Group065.side03796_sound⟩
def t03797 : Card gx false := ⟨Group065.side03797,Group065.side03797_sound⟩
def t03798 : Card gx false := ⟨Group065.side03798,Group065.side03798_sound⟩
def t03799 : Card gx false := ⟨Group065.side03799,Group065.side03799_sound⟩
def t03800 : Card gx false := ⟨Group065.side03800,Group065.side03800_sound⟩
def t03801 : Card gx false := ⟨Group065.side03801,Group065.side03801_sound⟩
def t03802 : Card gx false := ⟨Group065.side03802,Group065.side03802_sound⟩
def t03803 : Card gx false := ⟨Group065.side03803,Group065.side03803_sound⟩
def t03804 : Card gx false := ⟨Group065.side03804,Group065.side03804_sound⟩
def t03805 : Card gx false := ⟨Group065.side03805,Group065.side03805_sound⟩
def t03806 : Card gx false := ⟨Group065.side03806,Group065.side03806_sound⟩
def t03807 : Card gx false := ⟨Group065.side03807,Group065.side03807_sound⟩
def t03808 : Card gx false := ⟨Group065.side03808,Group065.side03808_sound⟩
def t03809 : Card gx false := ⟨Group065.side03809,Group065.side03809_sound⟩
def t03810 : Card gx false := ⟨Group065.side03810,Group065.side03810_sound⟩
def t03811 : Card gx false := ⟨Group065.side03811,Group065.side03811_sound⟩
def t03812 : Card gx false := ⟨Group065.side03812,Group065.side03812_sound⟩
def t03813 : Card gx false := ⟨Group065.side03813,Group065.side03813_sound⟩
def t03814 : Card gx false := ⟨Group065.side03814,Group065.side03814_sound⟩
def t03815 : Card gx false := ⟨Group065.side03815,Group065.side03815_sound⟩
def t03816 : Card gx false := ⟨Group065.side03816,Group065.side03816_sound⟩
def t03817 : Card gx false := ⟨Group065.side03817,Group065.side03817_sound⟩
def t03818 : Card gx false := ⟨Group065.side03818,Group065.side03818_sound⟩
def t03819 : Card gx false := ⟨Group065.side03819,Group065.side03819_sound⟩
def t03820 : Card gx false := ⟨Group065.side03820,Group065.side03820_sound⟩
def t03821 : Card gx false := ⟨Group065.side03821,Group065.side03821_sound⟩
def t03822 : Card gx false := ⟨Group065.side03822,Group065.side03822_sound⟩
def t03823 : Card gx false := ⟨Group065.side03823,Group065.side03823_sound⟩
def t03824 : Card gx false := ⟨Group065.side03824,Group065.side03824_sound⟩
def t03825 : Card gx false := ⟨Group065.side03825,Group065.side03825_sound⟩
def t03826 : Card gx false := ⟨Group065.side03826,Group065.side03826_sound⟩
def t03827 : Card gx false := ⟨Group065.side03827,Group065.side03827_sound⟩
def t03828 : Card gx false := ⟨Group065.side03828,Group065.side03828_sound⟩
def t03829 : Card gx false := ⟨Group065.side03829,Group065.side03829_sound⟩
def t03830 : Card gx false := ⟨Group065.side03830,Group065.side03830_sound⟩
def t03831 : Card gx false := ⟨Group065.side03831,Group065.side03831_sound⟩
def t03832 : Card gx false := ⟨Group065.side03832,Group065.side03832_sound⟩
def t03833 : Card gx false := ⟨Group065.side03833,Group065.side03833_sound⟩
def t03834 : Card gx false := ⟨Group065.side03834,Group065.side03834_sound⟩
def t03835 : Card gx false := ⟨Group065.side03835,Group065.side03835_sound⟩
def t03836 : Card gx false := ⟨Group065.side03836,Group065.side03836_sound⟩
def t03837 : Card gx false := ⟨Group065.side03837,Group065.side03837_sound⟩
def t03838 : Card gx false := ⟨Group065.side03838,Group065.side03838_sound⟩
def t03839 : Card gx false := ⟨Group065.side03839,Group065.side03839_sound⟩
def t03840 : Card gx false := ⟨Group065.side03840,Group065.side03840_sound⟩
def t03841 : Card gx false := ⟨Group065.side03841,Group065.side03841_sound⟩
def t03842 : Card gx false := ⟨Group065.side03842,Group065.side03842_sound⟩
def t03843 : Card gx false := ⟨Group065.side03843,Group065.side03843_sound⟩
def t03844 : Card gx false := ⟨Group065.side03844,Group065.side03844_sound⟩
def t03845 : Card gx false := ⟨Group065.side03845,Group065.side03845_sound⟩
def t03846 : Card gx false := ⟨Group065.side03846,Group065.side03846_sound⟩
def t03847 : Card gx false := ⟨Group065.side03847,Group065.side03847_sound⟩
def t03848 : Card gx false := ⟨Group065.side03848,Group065.side03848_sound⟩
def t03849 : Card gx false := ⟨Group065.side03849,Group065.side03849_sound⟩
def t03850 : Card gx false := ⟨Group065.side03850,Group065.side03850_sound⟩
def t03851 : Card gx false := ⟨Group065.side03851,Group065.side03851_sound⟩
def t03852 : Card gx false := ⟨Group065.side03852,Group065.side03852_sound⟩
def t03853 : Card gx false := ⟨Group065.side03853,Group065.side03853_sound⟩
def t03854 : Card gx false := ⟨Group065.side03854,Group065.side03854_sound⟩
def t03855 : Card gx false := ⟨Group065.side03855,Group065.side03855_sound⟩
def t03856 : Card gx false := ⟨Group065.side03856,Group065.side03856_sound⟩
def t03857 : Card gx false := ⟨Group065.side03857,Group065.side03857_sound⟩
def t03858 : Card gx false := ⟨Group065.side03858,Group065.side03858_sound⟩
def t03859 : Card gx false := ⟨Group065.side03859,Group065.side03859_sound⟩
def t03860 : Card gx false := ⟨Group065.side03860,Group065.side03860_sound⟩
def t03861 : Card gx false := ⟨Group065.side03861,Group065.side03861_sound⟩
def t03862 : Card gx false := ⟨Group065.side03862,Group065.side03862_sound⟩
def t03863 : Card gx false := ⟨Group065.side03863,Group065.side03863_sound⟩
def t03864 : Card gx false := ⟨Group065.side03864,Group065.side03864_sound⟩
def t03865 : Card gx false := ⟨Group065.side03865,Group065.side03865_sound⟩
def t03866 : Card gx false := ⟨Group065.side03866,Group065.side03866_sound⟩
def t03867 : Card gx false := ⟨Group065.side03867,Group065.side03867_sound⟩
def t03868 : Card gx false := ⟨Group065.side03868,Group065.side03868_sound⟩
def t03869 : Card gx false := ⟨Group065.side03869,Group065.side03869_sound⟩
def t03870 : Card gx false := ⟨Group065.side03870,Group065.side03870_sound⟩
def t03871 : Card gx false := ⟨Group065.side03871,Group065.side03871_sound⟩
def t03872 : Card gx false := ⟨Group065.side03872,Group065.side03872_sound⟩
def t03873 : Card gx false := ⟨Group065.side03873,Group065.side03873_sound⟩
def t03874 : Card gx false := ⟨Group065.side03874,Group065.side03874_sound⟩
def t03875 : Card gx false := ⟨Group066.side03875,Group066.side03875_sound⟩
def t03876 : Card gx false := ⟨Group066.side03876,Group066.side03876_sound⟩
def t03877 : Card gx false := ⟨Group066.side03877,Group066.side03877_sound⟩
def t03878 : Card gx false := ⟨Group066.side03878,Group066.side03878_sound⟩
def t03879 : Card gx false := ⟨Group066.side03879,Group066.side03879_sound⟩
def t03880 : Card gx false := ⟨Group066.side03880,Group066.side03880_sound⟩
def t03881 : Card gx false := ⟨Group066.side03881,Group066.side03881_sound⟩
def t03882 : Card gx false := ⟨Group066.side03882,Group066.side03882_sound⟩
def t03883 : Card gx false := ⟨Group066.side03883,Group066.side03883_sound⟩
def t03884 : Card gx false := ⟨Group066.side03884,Group066.side03884_sound⟩
def t03885 : Card gx false := ⟨Group066.side03885,Group066.side03885_sound⟩
def t03886 : Card gx false := ⟨Group066.side03886,Group066.side03886_sound⟩
def t03887 : Card gx false := ⟨Group066.side03887,Group066.side03887_sound⟩
def t03888 : Card gx false := ⟨Group066.side03888,Group066.side03888_sound⟩
def t03889 : Card gx false := ⟨Group066.side03889,Group066.side03889_sound⟩
def t03890 : Card gx false := ⟨Group066.side03890,Group066.side03890_sound⟩
def t03891 : Card gx false := ⟨Group066.side03891,Group066.side03891_sound⟩
def t03892 : Card gx false := ⟨Group066.side03892,Group066.side03892_sound⟩
def t03893 : Card gx false := ⟨Group066.side03893,Group066.side03893_sound⟩
def t03894 : Card gx false := ⟨Group066.side03894,Group066.side03894_sound⟩
def t03895 : Card gx false := ⟨Group066.side03895,Group066.side03895_sound⟩
def t03896 : Card gx false := ⟨Group066.side03896,Group066.side03896_sound⟩
def t03897 : Card gx false := ⟨Group066.side03897,Group066.side03897_sound⟩
def t03898 : Card gx false := ⟨Group066.side03898,Group066.side03898_sound⟩
def t03899 : Card gx false := ⟨Group066.side03899,Group066.side03899_sound⟩
def t03900 : Card gx false := ⟨Group066.side03900,Group066.side03900_sound⟩
def t03901 : Card gx false := ⟨Group066.side03901,Group066.side03901_sound⟩
def t03902 : Card gx false := ⟨Group066.side03902,Group066.side03902_sound⟩
def t03903 : Card gx false := ⟨Group066.side03903,Group066.side03903_sound⟩
def t03904 : Card gx false := ⟨Group066.side03904,Group066.side03904_sound⟩
def t03905 : Card gx false := ⟨Group066.side03905,Group066.side03905_sound⟩
def t03906 : Card gx false := ⟨Group066.side03906,Group066.side03906_sound⟩
def t03907 : Card gx false := ⟨Group066.side03907,Group066.side03907_sound⟩
def t03908 : Card gx false := ⟨Group066.side03908,Group066.side03908_sound⟩
def t03909 : Card gx false := ⟨Group066.side03909,Group066.side03909_sound⟩
def t03910 : Card gx false := ⟨Group066.side03910,Group066.side03910_sound⟩
def t03911 : Card gx false := ⟨Group066.side03911,Group066.side03911_sound⟩
def t03912 : Card gx false := ⟨Group066.side03912,Group066.side03912_sound⟩
def t03913 : Card gx false := ⟨Group066.side03913,Group066.side03913_sound⟩
def t03914 : Card gx false := ⟨Group066.side03914,Group066.side03914_sound⟩
def t03915 : Card gx false := ⟨Group066.side03915,Group066.side03915_sound⟩
def t03916 : Card gx false := ⟨Group066.side03916,Group066.side03916_sound⟩
def t03917 : Card gx false := ⟨Group066.side03917,Group066.side03917_sound⟩
def t03918 : Card gx false := ⟨Group066.side03918,Group066.side03918_sound⟩
def t03919 : Card gx false := ⟨Group066.side03919,Group066.side03919_sound⟩
def t03920 : Card gx false := ⟨Group066.side03920,Group066.side03920_sound⟩
def t03921 : Card gx false := ⟨Group066.side03921,Group066.side03921_sound⟩
def t03922 : Card gx false := ⟨Group066.side03922,Group066.side03922_sound⟩
def t03923 : Card gx false := ⟨Group066.side03923,Group066.side03923_sound⟩
def t03924 : Card gx false := ⟨Group066.side03924,Group066.side03924_sound⟩
def t03925 : Card gx false := ⟨Group066.side03925,Group066.side03925_sound⟩
def t03926 : Card gx false := ⟨Group066.side03926,Group066.side03926_sound⟩
def t03927 : Card gx false := ⟨Group066.side03927,Group066.side03927_sound⟩
def t03928 : Card gx false := ⟨Group066.side03928,Group066.side03928_sound⟩
def t03929 : Card gx false := ⟨Group066.side03929,Group066.side03929_sound⟩
def t03930 : Card gx false := ⟨Group066.side03930,Group066.side03930_sound⟩
def t03931 : Card gx false := ⟨Group066.side03931,Group066.side03931_sound⟩
def t03932 : Card gx false := ⟨Group066.side03932,Group066.side03932_sound⟩
def t03933 : Card gx false := ⟨Group066.side03933,Group066.side03933_sound⟩
def t03934 : Card gx false := ⟨Group066.side03934,Group066.side03934_sound⟩
def t03935 : Card gx false := ⟨Group066.side03935,Group066.side03935_sound⟩
def t03936 : Card gx false := ⟨Group066.side03936,Group066.side03936_sound⟩
def t03937 : Card gx false := ⟨Group066.side03937,Group066.side03937_sound⟩
def t03938 : Card gx false := ⟨Group066.side03938,Group066.side03938_sound⟩
def t03939 : Card gx false := ⟨Group066.side03939,Group066.side03939_sound⟩
def t03940 : Card gx false := ⟨Group066.side03940,Group066.side03940_sound⟩
def t03941 : Card gx false := ⟨Group066.side03941,Group066.side03941_sound⟩
def t03942 : Card gx false := ⟨Group066.side03942,Group066.side03942_sound⟩
def t03943 : Card gx false := ⟨Group066.side03943,Group066.side03943_sound⟩
def t03944 : Card gx false := ⟨Group066.side03944,Group066.side03944_sound⟩
def t03945 : Card gx false := ⟨Group066.side03945,Group066.side03945_sound⟩
def t03946 : Card gx false := ⟨Group066.side03946,Group066.side03946_sound⟩
def t03947 : Card gx false := ⟨Group066.side03947,Group066.side03947_sound⟩
def t03948 : Card gx false := ⟨Group066.side03948,Group066.side03948_sound⟩
def t03949 : Card gx false := ⟨Group066.side03949,Group066.side03949_sound⟩
def t03950 : Card gx false := ⟨Group066.side03950,Group066.side03950_sound⟩
def t03951 : Card gx false := ⟨Group066.side03951,Group066.side03951_sound⟩
def t03952 : Card gx false := ⟨Group066.side03952,Group066.side03952_sound⟩
def t03953 : Card gx false := ⟨Group066.side03953,Group066.side03953_sound⟩
def t03954 : Card gx false := ⟨Group066.side03954,Group066.side03954_sound⟩
def t03955 : Card gx false := ⟨Group066.side03955,Group066.side03955_sound⟩
def t03956 : Card gx false := ⟨Group066.side03956,Group066.side03956_sound⟩
def t03957 : Card gx false := ⟨Group066.side03957,Group066.side03957_sound⟩
def t03958 : Card gx false := ⟨Group066.side03958,Group066.side03958_sound⟩
def t03959 : Card gx false := ⟨Group066.side03959,Group066.side03959_sound⟩
def t03960 : Card gx false := ⟨Group066.side03960,Group066.side03960_sound⟩
def t03961 : Card gx false := ⟨Group066.side03961,Group066.side03961_sound⟩
def t03962 : Card gx false := ⟨Group066.side03962,Group066.side03962_sound⟩
def t03963 : Card gx false := ⟨Group067.side03963,Group067.side03963_sound⟩
def t03964 : Card gx false := ⟨Group067.side03964,Group067.side03964_sound⟩
def t03965 : Card gx false := ⟨Group067.side03965,Group067.side03965_sound⟩
def t03966 : Card gx false := ⟨Group067.side03966,Group067.side03966_sound⟩
def t03967 : Card gx false := ⟨Group067.side03967,Group067.side03967_sound⟩
def t03968 : Card gx false := ⟨Group067.side03968,Group067.side03968_sound⟩
def t03969 : Card gx false := ⟨Group067.side03969,Group067.side03969_sound⟩
def t03970 : Card gx false := ⟨Group067.side03970,Group067.side03970_sound⟩
def t03971 : Card gx false := ⟨Group067.side03971,Group067.side03971_sound⟩
def t03972 : Card gx false := ⟨Group067.side03972,Group067.side03972_sound⟩
def t03973 : Card gx false := ⟨Group067.side03973,Group067.side03973_sound⟩
def t03974 : Card gx false := ⟨Group067.side03974,Group067.side03974_sound⟩
def t03975 : Card gx false := ⟨Group067.side03975,Group067.side03975_sound⟩
def t03976 : Card gx false := ⟨Group067.side03976,Group067.side03976_sound⟩
def t03977 : Card gx false := ⟨Group067.side03977,Group067.side03977_sound⟩
def t03978 : Card gx false := ⟨Group067.side03978,Group067.side03978_sound⟩
def t03979 : Card gx false := ⟨Group067.side03979,Group067.side03979_sound⟩
def t03980 : Card gx false := ⟨Group067.side03980,Group067.side03980_sound⟩
def t03981 : Card gx false := ⟨Group067.side03981,Group067.side03981_sound⟩
def t03982 : Card gx false := ⟨Group067.side03982,Group067.side03982_sound⟩
def t03983 : Card gx false := ⟨Group067.side03983,Group067.side03983_sound⟩
def t03984 : Card gx false := ⟨Group067.side03984,Group067.side03984_sound⟩
def t03985 : Card gx false := ⟨Group067.side03985,Group067.side03985_sound⟩
def t03986 : Card gx false := ⟨Group067.side03986,Group067.side03986_sound⟩
def t03987 : Card gx false := ⟨Group067.side03987,Group067.side03987_sound⟩
def t03988 : Card gx false := ⟨Group067.side03988,Group067.side03988_sound⟩
def t03989 : Card gx false := ⟨Group067.side03989,Group067.side03989_sound⟩
def t03990 : Card gx false := ⟨Group067.side03990,Group067.side03990_sound⟩
def t03991 : Card gx false := ⟨Group067.side03991,Group067.side03991_sound⟩
def t03992 : Card gx false := ⟨Group067.side03992,Group067.side03992_sound⟩
def t03993 : Card gx false := ⟨Group067.side03993,Group067.side03993_sound⟩
def t03994 : Card gx false := ⟨Group067.side03994,Group067.side03994_sound⟩
def t03995 : Card gx false := ⟨Group067.side03995,Group067.side03995_sound⟩
def t03996 : Card gx false := ⟨Group067.side03996,Group067.side03996_sound⟩
def t03997 : Card gx false := ⟨Group067.side03997,Group067.side03997_sound⟩
def t03998 : Card gx false := ⟨Group067.side03998,Group067.side03998_sound⟩
def t03999 : Card gx false := ⟨Group067.side03999,Group067.side03999_sound⟩
def t04000 : Card gx false := ⟨Group067.side04000,Group067.side04000_sound⟩
def t04001 : Card gx false := ⟨Group067.side04001,Group067.side04001_sound⟩
def t04002 : Card gx false := ⟨Group067.side04002,Group067.side04002_sound⟩
def t04003 : Card gx false := ⟨Group067.side04003,Group067.side04003_sound⟩
def t04004 : Card gx false := ⟨Group067.side04004,Group067.side04004_sound⟩
def t04005 : Card gx false := ⟨Group067.side04005,Group067.side04005_sound⟩
def t04006 : Card gx false := ⟨Group067.side04006,Group067.side04006_sound⟩
def t04007 : Card gx false := ⟨Group067.side04007,Group067.side04007_sound⟩
def t04008 : Card gx false := ⟨Group067.side04008,Group067.side04008_sound⟩
def t04009 : Card gx false := ⟨Group067.side04009,Group067.side04009_sound⟩
def t04010 : Card gx false := ⟨Group067.side04010,Group067.side04010_sound⟩
def t04011 : Card gx false := ⟨Group067.side04011,Group067.side04011_sound⟩
def t04012 : Card gx false := ⟨Group067.side04012,Group067.side04012_sound⟩
def t04013 : Card gx false := ⟨Group067.side04013,Group067.side04013_sound⟩
def t04014 : Card gx false := ⟨Group067.side04014,Group067.side04014_sound⟩
def t04015 : Card gx false := ⟨Group067.side04015,Group067.side04015_sound⟩
def t04016 : Card gx false := ⟨Group067.side04016,Group067.side04016_sound⟩
def t04017 : Card gx false := ⟨Group067.side04017,Group067.side04017_sound⟩
def t04018 : Card gx false := ⟨Group067.side04018,Group067.side04018_sound⟩
def t04019 : Card gx false := ⟨Group067.side04019,Group067.side04019_sound⟩
def t04020 : Card gx false := ⟨Group067.side04020,Group067.side04020_sound⟩
def t04021 : Card gx false := ⟨Group067.side04021,Group067.side04021_sound⟩
def t04022 : Card gx false := ⟨Group067.side04022,Group067.side04022_sound⟩
def t04023 : Card gx false := ⟨Group067.side04023,Group067.side04023_sound⟩
def t04024 : Card gx false := ⟨Group067.side04024,Group067.side04024_sound⟩
def t04025 : Card gx false := ⟨Group067.side04025,Group067.side04025_sound⟩
def t04026 : Card gx false := ⟨Group067.side04026,Group067.side04026_sound⟩
def t04027 : Card gx false := ⟨Group067.side04027,Group067.side04027_sound⟩
def t04028 : Card gx false := ⟨Group067.side04028,Group067.side04028_sound⟩
def t04029 : Card gx false := ⟨Group067.side04029,Group067.side04029_sound⟩
def t04030 : Card gx false := ⟨Group067.side04030,Group067.side04030_sound⟩
def t04031 : Card gx false := ⟨Group067.side04031,Group067.side04031_sound⟩
def t04032 : Card gx false := ⟨Group067.side04032,Group067.side04032_sound⟩
def t04033 : Card gx false := ⟨Group067.side04033,Group067.side04033_sound⟩
def t04034 : Card gx false := ⟨Group067.side04034,Group067.side04034_sound⟩
def t04035 : Card gx false := ⟨Group067.side04035,Group067.side04035_sound⟩
def t04036 : Card gx false := ⟨Group067.side04036,Group067.side04036_sound⟩
def t04037 : Card gx false := ⟨Group067.side04037,Group067.side04037_sound⟩
def t04038 : Card gx false := ⟨Group067.side04038,Group067.side04038_sound⟩
def t04039 : Card gx false := ⟨Group067.side04039,Group067.side04039_sound⟩
def t04040 : Card gx false := ⟨Group067.side04040,Group067.side04040_sound⟩
def t04041 : Card gx false := ⟨Group067.side04041,Group067.side04041_sound⟩
def t04042 : Card gx false := ⟨Group067.side04042,Group067.side04042_sound⟩

def tree00 : Route gx gy :=
(.left false 500000000000000000000000000
(.left true 625000000000000000000000000
(.left false 250000000000000000000000000
(.left true 78125000000000000000000000
(.right false 166000000000000000000000000
(.left false 125000000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 9765625000000000000000000
(.stop 95 t03600 t03601)
(.left false 62500000000000000000000000
(.stop 95 t03602 t03601)
(.stop 95 t03603 t03601)))
(.left true 9765625000000000000000000
(.right true 23203125000000000000000000
(.stop 95 t03600 t03604)
(.stop 95 t03600 t03605))
(.right true 23203125000000000000000000
(.left false 62500000000000000000000000
(.stop 95 t03602 t03604)
(.stop 95 t03603 t03604))
(.stop 95 t03606 t03605))))
(.right true 6875000000000000000000000
(.left true 9765625000000000000000000
(.stop 95 t03600 t03607)
(.left false 62500000000000000000000000
(.stop 95 t03602 t03607)
(.stop 95 t03603 t03607)))
(.left true 9765625000000000000000000
(.right true 23203125000000000000000000
(.stop 95 t03600 t03608)
(.stop 95 t03600 t03609))
(.right true 23203125000000000000000000
(.left false 62500000000000000000000000
(.stop 95 t03602 t03608)
(.left true 32958984375000000000000000
(.stop 95 t03610 t03608)
(.stop 95 t03611 t03608)))
(.left false 62500000000000000000000000
(.stop 95 t03602 t03609)
(.left true 32958984375000000000000000
(.stop 95 t03610 t03609)
(.stop 95 t03611 t03609)))))))
(.right false 83000000000000000000000000
(.left true 9765625000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t03612 t03601)
(.right true 23203125000000000000000000
(.stop 95 t03612 t03604)
(.stop 95 t03612 t03605)))
(.left false 187500000000000000000000000
(.right true 6875000000000000000000000
(.left true 32958984375000000000000000
(.stop 95 t03613 t03601)
(.stop 95 t03614 t03601))
(.right true 23203125000000000000000000
(.stop 95 t03615 t03604)
(.stop 95 t03615 t03605)))
(.right true 6875000000000000000000000
(.stop 95 t03616 t03601)
(.right true 23203125000000000000000000
(.stop 95 t03616 t03604)
(.stop 95 t03616 t03605)))))
(.right true 6875000000000000000000000
(.left true 9765625000000000000000000
(.stop 95 t03612 t03607)
(.left false 187500000000000000000000000
(.stop 95 t03615 t03607)
(.stop 95 t03616 t03607)))
(.left true 9765625000000000000000000
(.right true 23203125000000000000000000
(.stop 95 t03612 t03608)
(.stop 95 t03612 t03609))
(.left false 187500000000000000000000000
(.right true 23203125000000000000000000
(.left true 32958984375000000000000000
(.stop 95 t03613 t03608)
(.stop 95 t03614 t03608))
(.right false 124500000000000000000000000
(.stop 95 t03615 t03617)
(.stop 95 t03615 t03618)))
(.right true 23203125000000000000000000
(.left true 32958984375000000000000000
(.stop 95 t03619 t03608)
(.stop 95 t03620 t03608))
(.right false 124500000000000000000000000
(.stop 95 t03616 t03617)
(.stop 95 t03616 t03618))))))))
(.left false 125000000000000000000000000
(.right false 249000000000000000000000000
(.left true 9765625000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t03600 t03621)
(.right true 23203125000000000000000000
(.stop 95 t03600 t03622)
(.stop 95 t03600 t03623)))
(.left false 62500000000000000000000000
(.left true 32958984375000000000000000
(.right true 6875000000000000000000000
(.stop 95 t03624 t03621)
(.stop 127 t03624 t03625))
(.stop 127 t03626 t03627))
(.left true 32958984375000000000000000
(.right true 6875000000000000000000000
(.stop 95 t03610 t03621)
(.right true 23203125000000000000000000
(.stop 95 t03610 t03622)
(.stop 95 t03610 t03623)))
(.stop 127 t03611 t03627))))
(.left true 9765625000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t03600 t03628)
(.right true 23203125000000000000000000
(.stop 95 t03600 t03629)
(.stop 95 t03600 t03630)))
(.left false 62500000000000000000000000
(.left true 32958984375000000000000000
(.stop 127 t03624 t03631)
(.stop 95 t03626 t03631))
(.left true 32958984375000000000000000
(.right true 6875000000000000000000000
(.stop 95 t03610 t03628)
(.right true 23203125000000000000000000
(.stop 95 t03610 t03629)
(.stop 95 t03610 t03630)))
(.stop 127 t03611 t03631)))))
(.right false 249000000000000000000000000
(.left true 9765625000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t03612 t03621)
(.right true 23203125000000000000000000
(.stop 95 t03612 t03622)
(.stop 95 t03612 t03623)))
(.left false 187500000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t03615 t03621)
(.left true 32958984375000000000000000
(.right true 23203125000000000000000000
(.stop 95 t03613 t03622)
(.stop 95 t03613 t03623))
(.right true 23203125000000000000000000
(.stop 95 t03614 t03622)
(.stop 95 t03614 t03623))))
(.right true 6875000000000000000000000
(.stop 95 t03616 t03621)
(.right true 23203125000000000000000000
(.stop 95 t03616 t03622)
(.left true 32958984375000000000000000
(.stop 95 t03619 t03623)
(.stop 95 t03620 t03623))))))
(.left true 9765625000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t03612 t03628)
(.right true 23203125000000000000000000
(.stop 95 t03612 t03629)
(.stop 95 t03612 t03630)))
(.left false 187500000000000000000000000
(.left true 32958984375000000000000000
(.right true 6875000000000000000000000
(.stop 95 t03613 t03628)
(.right true 23203125000000000000000000
(.stop 95 t03613 t03629)
(.stop 95 t03613 t03630)))
(.stop 127 t03614 t03631))
(.left true 32958984375000000000000000
(.right true 6875000000000000000000000
(.stop 95 t03619 t03628)
(.stop 127 t03619 t03632))
(.right true 6875000000000000000000000
(.stop 95 t03620 t03628)
(.stop 95 t03620 t03632))))))))
(.left true 263671875000000000000000000
(.left false 125000000000000000000000000
(.right false 166000000000000000000000000
(.left true 152587890625000000000000000
(.right false 83000000000000000000000000
(.stop 95 t03633 t03634)
(.stop 95 t03633 t03635))
(.stop 95 t03636 t03637))
(.left true 152587890625000000000000000
(.right false 249000000000000000000000000
(.stop 95 t03633 t03627)
(.stop 95 t03633 t03631))
(.left false 62500000000000000000000000
(.stop 95 t03638 t03639)
(.stop 95 t03640 t03639))))
(.right false 166000000000000000000000000
(.left true 152587890625000000000000000
(.left false 187500000000000000000000000
(.right false 83000000000000000000000000
(.stop 95 t03641 t03634)
(.stop 95 t03641 t03635))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t03642 t03601)
(.stop 95 t03642 t03643))
(.right true 6875000000000000000000000
(.stop 95 t03642 t03607)
(.stop 95 t03642 t03644))))
(.left false 187500000000000000000000000
(.stop 95 t03645 t03637)
(.right false 83000000000000000000000000
(.stop 95 t03646 t03634)
(.stop 95 t03646 t03635))))
(.left true 152587890625000000000000000
(.left false 187500000000000000000000000
(.right false 249000000000000000000000000
(.stop 95 t03641 t03627)
(.stop 95 t03641 t03631))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t03642 t03621)
(.stop 95 t03642 t03625))
(.stop 95 t03642 t03631)))
(.left false 187500000000000000000000000
(.right false 249000000000000000000000000
(.stop 95 t03645 t03627)
(.stop 95 t03645 t03631))
(.right false 249000000000000000000000000
(.stop 95 t03646 t03627)
(.stop 95 t03646 t03631))))))
(.left false 125000000000000000000000000
(.left true 418701171875000000000000000
(.right false 166000000000000000000000000
(.stop 95 t03647 t03637)
(.left false 62500000000000000000000000
(.stop 95 t03648 t03639)
(.stop 127 t03649 t03639)))
(.right false 166000000000000000000000000
(.left true 514984130859375000000000000
(.stop 63 t03650 t03637)
(.left false 62500000000000000000000000
(.stop 63 t03651 t03637)
(.stop 63 t03652 t03637)))
(.left true 514984130859375000000000000
(.stop 95 t03650 t03639)
(.left false 62500000000000000000000000
(.stop 63 t03651 t03639)
(.stop 63 t03652 t03639)))))
(.left true 418701171875000000000000000
(.right false 166000000000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t03653 t03637)
(.stop 127 t03654 t03637))
(.left false 187500000000000000000000000
(.left true 335235595703125000000000000
(.stop 95 t03655 t03639)
(.stop 95 t03656 t03639))
(.left true 335235595703125000000000000
(.stop 95 t03657 t03639)
(.stop 95 t03658 t03639))))
(.left false 187500000000000000000000000
(.right false 166000000000000000000000000
(.left true 514984130859375000000000000
(.stop 63 t03659 t03637)
(.stop 95 t03660 t03637))
(.left true 514984130859375000000000000
(.stop 95 t03659 t03639)
(.stop 95 t03660 t03639)))
(.right false 166000000000000000000000000
(.left true 514984130859375000000000000
(.stop 63 t03661 t03637)
(.stop 95 t03662 t03637))
(.left true 514984130859375000000000000
(.stop 95 t03661 t03639)
(.stop 95 t03662 t03639))))))))
(.left true 78125000000000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.left false 375000000000000000000000000
(.right true 6875000000000000000000000
(.left true 9765625000000000000000000
(.stop 95 t03663 t03601)
(.left true 32958984375000000000000000
(.stop 95 t03664 t03601)
(.stop 95 t03665 t03601)))
(.right true 23203125000000000000000000
(.left true 9765625000000000000000000
(.stop 95 t03663 t03604)
(.stop 95 t03666 t03604))
(.stop 95 t03667 t03605)))
(.right true 6875000000000000000000000
(.stop 95 t03668 t03601)
(.right true 23203125000000000000000000
(.stop 95 t03668 t03604)
(.stop 95 t03668 t03605))))
(.left false 375000000000000000000000000
(.right true 6875000000000000000000000
(.left true 9765625000000000000000000
(.stop 95 t03663 t03607)
(.stop 95 t03666 t03607))
(.right true 23203125000000000000000000
(.left true 9765625000000000000000000
(.stop 95 t03663 t03608)
(.right false 124500000000000000000000000
(.stop 95 t03666 t03669)
(.stop 95 t03666 t03670)))
(.right false 124500000000000000000000000
(.stop 95 t03667 t03617)
(.stop 95 t03667 t03618))))
(.right true 6875000000000000000000000
(.stop 95 t03668 t03607)
(.right true 23203125000000000000000000
(.right false 124500000000000000000000000
(.stop 95 t03668 t03669)
(.stop 95 t03668 t03670))
(.right false 124500000000000000000000000
(.stop 95 t03668 t03617)
(.stop 95 t03668 t03618))))))
(.left false 375000000000000000000000000
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t03667 t03621)
(.right true 23203125000000000000000000
(.left true 9765625000000000000000000
(.stop 95 t03663 t03622)
(.stop 95 t03666 t03622))
(.left true 9765625000000000000000000
(.stop 95 t03663 t03623)
(.left true 32958984375000000000000000
(.stop 95 t03664 t03623)
(.stop 95 t03665 t03623)))))
(.left true 9765625000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t03663 t03628)
(.stop 127 t03663 t03632))
(.left true 32958984375000000000000000
(.right true 6875000000000000000000000
(.stop 95 t03664 t03628)
(.right true 23203125000000000000000000
(.stop 95 t03664 t03629)
(.stop 95 t03664 t03630)))
(.right true 6875000000000000000000000
(.stop 95 t03665 t03628)
(.right true 23203125000000000000000000
(.stop 95 t03665 t03629)
(.stop 95 t03665 t03630))))))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t03668 t03621)
(.right true 23203125000000000000000000
(.stop 95 t03668 t03622)
(.right false 207500000000000000000000000
(.stop 95 t03668 t03671)
(.stop 95 t03668 t03672))))
(.right true 6875000000000000000000000
(.stop 95 t03668 t03628)
(.right true 23203125000000000000000000
(.stop 95 t03668 t03629)
(.left true 9765625000000000000000000
(.stop 95 t03673 t03630)
(.stop 127 t03674 t03630)))))))
(.left true 263671875000000000000000000
(.left false 375000000000000000000000000
(.right false 166000000000000000000000000
(.left true 152587890625000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t03675 t03601)
(.right true 23203125000000000000000000
(.stop 95 t03675 t03604)
(.stop 95 t03675 t03605)))
(.right true 6875000000000000000000000
(.stop 95 t03675 t03607)
(.right true 23203125000000000000000000
(.stop 95 t03675 t03608)
(.stop 95 t03675 t03609))))
(.left false 312500000000000000000000000
(.right false 83000000000000000000000000
(.stop 95 t03676 t03634)
(.right true 6875000000000000000000000
(.stop 95 t03676 t03607)
(.stop 95 t03676 t03644)))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t03677 t03601)
(.stop 95 t03677 t03643))
(.right true 6875000000000000000000000
(.stop 95 t03677 t03607)
(.right true 23203125000000000000000000
(.stop 95 t03677 t03608)
(.stop 95 t03677 t03609))))))
(.left true 152587890625000000000000000
(.right false 249000000000000000000000000
(.left false 312500000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t03678 t03621)
(.stop 95 t03678 t03625))
(.right true 6875000000000000000000000
(.stop 95 t03679 t03621)
(.stop 95 t03679 t03625)))
(.left false 312500000000000000000000000
(.stop 127 t03678 t03631)
(.stop 127 t03679 t03631)))
(.left false 312500000000000000000000000
(.right false 249000000000000000000000000
(.stop 127 t03676 t03627)
(.stop 127 t03676 t03631))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t03677 t03621)
(.stop 127 t03677 t03625))
(.stop 127 t03677 t03631)))))
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.left true 152587890625000000000000000
(.right true 6875000000000000000000000
(.stop 95 t03680 t03601)
(.right true 23203125000000000000000000
(.stop 95 t03680 t03604)
(.stop 95 t03680 t03605)))
(.right true 6875000000000000000000000
(.stop 95 t03681 t03601)
(.right true 23203125000000000000000000
(.stop 95 t03681 t03604)
(.stop 95 t03681 t03605))))
(.left true 152587890625000000000000000
(.right true 6875000000000000000000000
(.stop 95 t03680 t03607)
(.right true 23203125000000000000000000
(.stop 95 t03680 t03608)
(.stop 95 t03680 t03609)))
(.right true 6875000000000000000000000
(.stop 95 t03681 t03607)
(.right true 23203125000000000000000000
(.stop 95 t03681 t03608)
(.stop 95 t03681 t03609)))))
(.right false 249000000000000000000000000
(.left true 152587890625000000000000000
(.right true 6875000000000000000000000
(.stop 95 t03680 t03621)
(.right true 23203125000000000000000000
(.stop 95 t03680 t03622)
(.stop 95 t03680 t03623)))
(.right true 6875000000000000000000000
(.stop 95 t03681 t03621)
(.left true 203094482421875000000000000
(.stop 95 t03682 t03625)
(.stop 95 t03683 t03625))))
(.left true 152587890625000000000000000
(.right true 6875000000000000000000000
(.stop 95 t03680 t03628)
(.right true 23203125000000000000000000
(.stop 95 t03680 t03629)
(.stop 95 t03680 t03630)))
(.left true 203094482421875000000000000
(.stop 95 t03682 t03631)
(.stop 127 t03683 t03631))))))
(.left false 375000000000000000000000000
(.left true 418701171875000000000000000
(.right false 166000000000000000000000000
(.left false 312500000000000000000000000
(.left true 335235595703125000000000000
(.stop 95 t03684 t03637)
(.stop 95 t03685 t03637))
(.right false 83000000000000000000000000
(.left true 335235595703125000000000000
(.stop 95 t03686 t03634)
(.stop 95 t03687 t03634))
(.left true 335235595703125000000000000
(.stop 95 t03686 t03635)
(.stop 95 t03687 t03635))))
(.left false 312500000000000000000000000
(.left true 335235595703125000000000000
(.stop 95 t03684 t03639)
(.stop 95 t03685 t03639))
(.right false 249000000000000000000000000
(.left true 335235595703125000000000000
(.stop 95 t03686 t03627)
(.stop 95 t03687 t03627))
(.left true 335235595703125000000000000
(.stop 95 t03686 t03631)
(.stop 95 t03687 t03631)))))
(.left false 312500000000000000000000000
(.right false 166000000000000000000000000
(.left true 514984130859375000000000000
(.stop 95 t03688 t03637)
(.stop 95 t03689 t03637))
(.left true 514984130859375000000000000
(.stop 95 t03688 t03639)
(.stop 159 t03689 t03639)))
(.right false 166000000000000000000000000
(.left true 514984130859375000000000000
(.stop 95 t03690 t03637)
(.right false 83000000000000000000000000
(.stop 95 t03691 t03634)
(.stop 127 t03691 t03635)))
(.left true 514984130859375000000000000
(.right false 249000000000000000000000000
(.stop 95 t03690 t03627)
(.stop 95 t03690 t03631))
(.right false 249000000000000000000000000
(.stop 95 t03691 t03627)
(.stop 95 t03691 t03631))))))
(.left true 418701171875000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.left false 437500000000000000000000000
(.left true 335235595703125000000000000
(.stop 95 t03692 t03634)
(.stop 95 t03693 t03634))
(.right true 6875000000000000000000000
(.stop 95 t03694 t03601)
(.left true 335235595703125000000000000
(.stop 95 t03695 t03643)
(.stop 95 t03696 t03643))))
(.left false 437500000000000000000000000
(.left true 335235595703125000000000000
(.stop 95 t03692 t03635)
(.stop 95 t03693 t03635))
(.right true 6875000000000000000000000
(.stop 95 t03694 t03607)
(.left true 335235595703125000000000000
(.stop 95 t03695 t03644)
(.stop 95 t03696 t03644)))))
(.right false 249000000000000000000000000
(.left false 437500000000000000000000000
(.left true 335235595703125000000000000
(.stop 95 t03692 t03627)
(.stop 95 t03693 t03627))
(.left true 335235595703125000000000000
(.stop 95 t03695 t03627)
(.stop 95 t03696 t03627)))
(.left false 437500000000000000000000000
(.left true 335235595703125000000000000
(.stop 95 t03692 t03631)
(.stop 95 t03693 t03631))
(.left true 335235595703125000000000000
(.stop 95 t03695 t03631)
(.stop 95 t03696 t03631)))))
(.right false 166000000000000000000000000
(.left false 437500000000000000000000000
(.left true 514984130859375000000000000
(.stop 95 t03697 t03637)
(.right false 83000000000000000000000000
(.stop 127 t03698 t03634)
(.right true 6875000000000000000000000
(.stop 95 t03698 t03607)
(.stop 127 t03698 t03644))))
(.left true 514984130859375000000000000
(.right false 83000000000000000000000000
(.stop 95 t03699 t03634)
(.stop 95 t03699 t03635))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t03700 t03601)
(.stop 127 t03700 t03643))
(.right true 6875000000000000000000000
(.stop 127 t03700 t03607)
(.stop 127 t03700 t03644)))))
(.left false 437500000000000000000000000
(.left true 514984130859375000000000000
(.right false 249000000000000000000000000
(.stop 95 t03697 t03627)
(.stop 95 t03697 t03631))
(.right false 249000000000000000000000000
(.stop 127 t03698 t03627)
(.stop 127 t03698 t03631)))
(.left true 514984130859375000000000000
(.right false 249000000000000000000000000
(.stop 127 t03699 t03627)
(.stop 127 t03699 t03631))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t03700 t03621)
(.stop 127 t03700 t03625))
(.stop 127 t03700 t03631))))))))))
(.left true 2109375000000000000000000000
(.left false 250000000000000000000000000
(.left true 1220703125000000000000000000
(.left false 125000000000000000000000000
(.left true 889892578125000000000000000
(.left true 749664306640625000000000000
(.left false 62500000000000000000000000
(.right false 166000000000000000000000000
(.stop 63 t03701 t03637)
(.stop 63 t03701 t03639))
(.right false 166000000000000000000000000
(.stop 95 t03702 t03637)
(.stop 95 t03702 t03639)))
(.left false 62500000000000000000000000
(.right false 166000000000000000000000000
(.stop 63 t03703 t03637)
(.stop 63 t03703 t03639))
(.right false 166000000000000000000000000
(.stop 63 t03704 t03637)
(.stop 63 t03704 t03639))))
(.left true 1046600341796875000000000000
(.left false 62500000000000000000000000
(.stop 63 t03705 t03706)
(.right false 166000000000000000000000000
(.stop 63 t03707 t03637)
(.stop 63 t03707 t03639)))
(.stop 63 t03708 t03706)))
(.left true 889892578125000000000000000
(.left true 749664306640625000000000000
(.left false 187500000000000000000000000
(.right false 166000000000000000000000000
(.left true 685443878173828125000000000
(.stop 63 t03709 t03637)
(.stop 63 t03710 t03637))
(.left true 685443878173828125000000000
(.stop 63 t03709 t03639)
(.stop 95 t03710 t03639)))
(.right false 166000000000000000000000000
(.left true 685443878173828125000000000
(.stop 95 t03711 t03637)
(.left false 218750000000000000000000000
(.stop 63 t03712 t03637)
(.stop 95 t03713 t03637)))
(.left true 685443878173828125000000000
(.stop 95 t03711 t03639)
(.left false 218750000000000000000000000
(.stop 95 t03712 t03639)
(.stop 95 t03713 t03639)))))
(.left false 187500000000000000000000000
(.right false 166000000000000000000000000
(.left true 817775726318359375000000000
(.stop 63 t03714 t03637)
(.stop 63 t03715 t03637))
(.left true 817775726318359375000000000
(.stop 95 t03714 t03639)
(.stop 63 t03715 t03639)))
(.right false 166000000000000000000000000
(.left true 817775726318359375000000000
(.left false 218750000000000000000000000
(.stop 63 t03716 t03637)
(.stop 95 t03717 t03637))
(.left false 218750000000000000000000000
(.stop 63 t03718 t03637)
(.stop 95 t03719 t03637)))
(.left true 817775726318359375000000000
(.left false 218750000000000000000000000
(.stop 95 t03716 t03639)
(.right false 249000000000000000000000000
(.stop 95 t03717 t03627)
(.stop 95 t03717 t03631)))
(.left false 218750000000000000000000000
(.stop 63 t03718 t03639)
(.stop 95 t03719 t03639))))))
(.left true 1046600341796875000000000000
(.left false 187500000000000000000000000
(.right false 166000000000000000000000000
(.left true 966129302978515625000000000
(.stop 63 t03720 t03637)
(.stop 47 t03721 t03637))
(.left true 966129302978515625000000000
(.stop 63 t03720 t03639)
(.stop 47 t03721 t03639)))
(.right false 166000000000000000000000000
(.left true 966129302978515625000000000
(.left false 218750000000000000000000000
(.stop 63 t03722 t03637)
(.stop 63 t03723 t03637))
(.stop 63 t03724 t03637))
(.left true 966129302978515625000000000
(.left false 218750000000000000000000000
(.stop 63 t03722 t03639)
(.stop 63 t03723 t03639))
(.stop 63 t03724 t03639))))
(.left false 187500000000000000000000000
(.stop 47 t03725 t03706)
(.stop 63 t03726 t03706)))))
(.left true 1624755859375000000000000000
(.left false 125000000000000000000000000
(.left true 1413116455078125000000000000
(.stop 47 t03727 t03706)
(.stop 47 t03728 t03706))
(.left true 1413116455078125000000000000
(.stop 47 t03729 t03706)
(.stop 47 t03730 t03706)))
(.left false 125000000000000000000000000
(.stop 31 t03731 t03706)
(.stop 31 t03732 t03706))))
(.left true 1220703125000000000000000000
(.left false 375000000000000000000000000
(.left true 889892578125000000000000000
(.left false 312500000000000000000000000
(.left true 749664306640625000000000000
(.right false 166000000000000000000000000
(.left true 685443878173828125000000000
(.stop 95 t03733 t03637)
(.left false 281250000000000000000000000
(.stop 95 t03734 t03637)
(.right false 83000000000000000000000000
(.stop 95 t03735 t03634)
(.stop 95 t03735 t03635))))
(.left true 685443878173828125000000000
(.right false 249000000000000000000000000
(.stop 95 t03733 t03627)
(.stop 95 t03733 t03631))
(.left false 281250000000000000000000000
(.right false 249000000000000000000000000
(.stop 95 t03734 t03627)
(.stop 95 t03734 t03631))
(.right false 249000000000000000000000000
(.stop 95 t03735 t03627)
(.stop 95 t03735 t03631)))))
(.right false 166000000000000000000000000
(.left true 817775726318359375000000000
(.left false 281250000000000000000000000
(.right false 83000000000000000000000000
(.stop 95 t03736 t03634)
(.stop 95 t03736 t03635))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t03737 t03601)
(.stop 63 t03737 t03643))
(.right true 6875000000000000000000000
(.stop 95 t03737 t03607)
(.stop 95 t03737 t03644))))
(.left false 281250000000000000000000000
(.right false 83000000000000000000000000
(.stop 95 t03738 t03634)
(.stop 95 t03738 t03635))
(.right false 83000000000000000000000000
(.left true 853326320648193359375000000
(.stop 95 t03739 t03634)
(.stop 95 t03740 t03634))
(.right true 6875000000000000000000000
(.stop 95 t03741 t03607)
(.stop 63 t03741 t03644)))))
(.left true 817775726318359375000000000
(.left false 281250000000000000000000000
(.right false 249000000000000000000000000
(.stop 95 t03736 t03627)
(.stop 95 t03736 t03631))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t03737 t03621)
(.stop 95 t03737 t03625))
(.right true 6875000000000000000000000
(.stop 95 t03737 t03628)
(.stop 95 t03737 t03632))))
(.left false 281250000000000000000000000
(.right false 249000000000000000000000000
(.stop 95 t03738 t03627)
(.stop 95 t03738 t03631))
(.right false 249000000000000000000000000
(.left true 853326320648193359375000000
(.stop 127 t03739 t03627)
(.stop 95 t03740 t03627))
(.left true 853326320648193359375000000
(.stop 95 t03739 t03631)
(.stop 95 t03740 t03631)))))))
(.left true 749664306640625000000000000
(.right false 166000000000000000000000000
(.left true 685443878173828125000000000
(.left false 343750000000000000000000000
(.stop 95 t03742 t03637)
(.stop 95 t03743 t03637))
(.left false 343750000000000000000000000
(.right false 83000000000000000000000000
(.stop 127 t03744 t03634)
(.stop 127 t03744 t03635))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t03745 t03601)
(.stop 95 t03745 t03643))
(.right true 6875000000000000000000000
(.stop 95 t03745 t03607)
(.stop 95 t03745 t03644)))))
(.left true 685443878173828125000000000
(.right false 249000000000000000000000000
(.stop 95 t03746 t03627)
(.stop 95 t03746 t03631))
(.right false 249000000000000000000000000
(.left false 343750000000000000000000000
(.stop 127 t03744 t03627)
(.right true 6875000000000000000000000
(.stop 95 t03745 t03621)
(.stop 95 t03745 t03625)))
(.left false 343750000000000000000000000
(.stop 127 t03744 t03631)
(.stop 127 t03745 t03631)))))
(.right false 166000000000000000000000000
(.left true 817775726318359375000000000
(.left false 343750000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 783226490020751953125000000
(.stop 95 t03747 t03601)
(.stop 95 t03748 t03601))
(.stop 95 t03749 t03643))
(.right true 6875000000000000000000000
(.left true 783226490020751953125000000
(.stop 95 t03747 t03607)
(.stop 95 t03748 t03607))
(.stop 95 t03749 t03644)))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 783226490020751953125000000
(.stop 95 t03750 t03601)
(.stop 127 t03751 t03601))
(.stop 95 t03752 t03643))
(.right true 6875000000000000000000000
(.left true 783226490020751953125000000
(.stop 95 t03750 t03607)
(.stop 127 t03751 t03607))
(.stop 95 t03752 t03644))))
(.left false 343750000000000000000000000
(.right false 83000000000000000000000000
(.left true 853326320648193359375000000
(.right true 6875000000000000000000000
(.stop 95 t03753 t03601)
(.stop 63 t03753 t03643))
(.right true 6875000000000000000000000
(.stop 95 t03754 t03601)
(.stop 63 t03754 t03643)))
(.right true 6875000000000000000000000
(.left true 853326320648193359375000000
(.stop 95 t03753 t03607)
(.stop 95 t03754 t03607))
(.stop 95 t03755 t03644)))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 853326320648193359375000000
(.stop 159 t03756 t03601)
(.stop 127 t03757 t03601))
(.stop 95 t03758 t03643))
(.right true 6875000000000000000000000
(.left true 853326320648193359375000000
(.stop 159 t03756 t03607)
(.stop 159 t03757 t03607))
(.stop 95 t03758 t03644)))))
(.left true 817775726318359375000000000
(.left false 343750000000000000000000000
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.left true 783226490020751953125000000
(.stop 95 t03747 t03621)
(.stop 95 t03748 t03621))
(.stop 95 t03749 t03625))
(.right true 6875000000000000000000000
(.left true 783226490020751953125000000
(.stop 95 t03747 t03628)
(.stop 95 t03748 t03628))
(.stop 95 t03749 t03632)))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.left true 783226490020751953125000000
(.stop 95 t03750 t03621)
(.stop 127 t03751 t03621))
(.stop 95 t03752 t03625))
(.right true 6875000000000000000000000
(.left true 783226490020751953125000000
(.stop 95 t03750 t03628)
(.stop 127 t03751 t03628))
(.stop 95 t03752 t03632))))
(.left false 343750000000000000000000000
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.left true 853326320648193359375000000
(.stop 95 t03753 t03621)
(.stop 95 t03754 t03621))
(.stop 95 t03755 t03625))
(.left true 853326320648193359375000000
(.right true 6875000000000000000000000
(.stop 95 t03753 t03628)
(.stop 95 t03753 t03632))
(.right true 6875000000000000000000000
(.stop 95 t03754 t03628)
(.stop 63 t03754 t03632))))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.left true 853326320648193359375000000
(.stop 159 t03756 t03621)
(.stop 159 t03757 t03621))
(.stop 95 t03758 t03625))
(.left true 853326320648193359375000000
(.right true 6875000000000000000000000
(.stop 159 t03756 t03628)
(.stop 95 t03756 t03632))
(.right true 6875000000000000000000000
(.stop 159 t03757 t03628)
(.stop 95 t03757 t03632)))))))))
(.left true 1046600341796875000000000000
(.left false 312500000000000000000000000
(.right false 166000000000000000000000000
(.left true 966129302978515625000000000
(.left false 281250000000000000000000000
(.stop 95 t03759 t03637)
(.right false 83000000000000000000000000
(.stop 95 t03760 t03634)
(.stop 95 t03760 t03635)))
(.stop 95 t03761 t03637))
(.left true 966129302978515625000000000
(.left false 281250000000000000000000000
(.stop 95 t03759 t03639)
(.right false 249000000000000000000000000
(.stop 95 t03760 t03627)
(.stop 95 t03760 t03631)))
(.stop 95 t03761 t03639)))
(.right false 166000000000000000000000000
(.left true 966129302978515625000000000
(.left false 343750000000000000000000000
(.right false 83000000000000000000000000
(.left true 927488803863525390625000000
(.stop 95 t03762 t03634)
(.stop 95 t03763 t03634))
(.left true 927488803863525390625000000
(.stop 127 t03762 t03635)
(.stop 95 t03763 t03635)))
(.right false 83000000000000000000000000
(.left true 927488803863525390625000000
(.right true 6875000000000000000000000
(.stop 95 t03764 t03601)
(.stop 63 t03764 t03643))
(.stop 95 t03765 t03634))
(.left true 927488803863525390625000000
(.right true 6875000000000000000000000
(.stop 95 t03764 t03607)
(.stop 63 t03764 t03644))
(.stop 95 t03765 t03635))))
(.left false 343750000000000000000000000
(.stop 63 t03766 t03637)
(.stop 95 t03767 t03637)))
(.left true 966129302978515625000000000
(.left false 343750000000000000000000000
(.right false 249000000000000000000000000
(.left true 927488803863525390625000000
(.stop 127 t03762 t03627)
(.stop 95 t03763 t03627))
(.left true 927488803863525390625000000
(.stop 127 t03762 t03631)
(.stop 95 t03763 t03631)))
(.right false 249000000000000000000000000
(.left true 927488803863525390625000000
(.right true 6875000000000000000000000
(.stop 95 t03764 t03621)
(.stop 63 t03764 t03625))
(.stop 95 t03765 t03627))
(.left true 927488803863525390625000000
(.right true 6875000000000000000000000
(.stop 95 t03764 t03628)
(.stop 63 t03764 t03632))
(.stop 95 t03765 t03631))))
(.left false 343750000000000000000000000
(.stop 63 t03766 t03639)
(.stop 95 t03767 t03639)))))
(.left false 312500000000000000000000000
(.left true 1131420135498046875000000000
(.stop 63 t03768 t03706)
(.stop 47 t03769 t03706))
(.left true 1131420135498046875000000000
(.stop 95 t03770 t03706)
(.stop 47 t03771 t03706)))))
(.left true 889892578125000000000000000
(.left false 437500000000000000000000000
(.left true 749664306640625000000000000
(.right false 166000000000000000000000000
(.left true 685443878173828125000000000
(.right false 83000000000000000000000000
(.stop 127 t03772 t03634)
(.stop 159 t03772 t03635))
(.right false 83000000000000000000000000
(.left false 406250000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t03773 t03601)
(.stop 95 t03773 t03643))
(.right true 6875000000000000000000000
(.stop 127 t03774 t03601)
(.stop 95 t03774 t03643)))
(.left false 406250000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t03773 t03607)
(.stop 95 t03773 t03644))
(.right true 6875000000000000000000000
(.stop 127 t03774 t03607)
(.stop 95 t03774 t03644)))))
(.right false 249000000000000000000000000
(.left true 685443878173828125000000000
(.stop 127 t03772 t03627)
(.left false 406250000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t03773 t03621)
(.stop 95 t03773 t03625))
(.right true 6875000000000000000000000
(.stop 127 t03774 t03621)
(.stop 95 t03774 t03625))))
(.left true 685443878173828125000000000
(.stop 127 t03772 t03631)
(.left false 406250000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t03773 t03628)
(.stop 95 t03773 t03632))
(.right true 6875000000000000000000000
(.stop 127 t03774 t03628)
(.stop 95 t03774 t03632))))))
(.right false 166000000000000000000000000
(.left true 817775726318359375000000000
(.left false 406250000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 783226490020751953125000000
(.stop 95 t03775 t03601)
(.stop 127 t03776 t03601))
(.stop 95 t03777 t03643))
(.right true 6875000000000000000000000
(.left true 783226490020751953125000000
(.stop 95 t03775 t03607)
(.stop 159 t03776 t03607))
(.stop 95 t03777 t03644)))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 783226490020751953125000000
(.stop 127 t03778 t03601)
(.stop 159 t03779 t03601))
(.stop 95 t03780 t03643))
(.right true 6875000000000000000000000
(.left true 783226490020751953125000000
(.stop 127 t03778 t03607)
(.stop 159 t03779 t03607))
(.stop 127 t03780 t03644))))
(.left false 406250000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 853326320648193359375000000
(.left false 390625000000000000000000000
(.stop 127 t03781 t03601)
(.stop 127 t03782 t03601))
(.left false 390625000000000000000000000
(.stop 127 t03783 t03601)
(.stop 127 t03784 t03601)))
(.stop 95 t03785 t03643))
(.right true 6875000000000000000000000
(.left true 853326320648193359375000000
(.left false 390625000000000000000000000
(.stop 127 t03781 t03607)
(.stop 127 t03782 t03607))
(.left false 390625000000000000000000000
(.stop 127 t03783 t03607)
(.stop 127 t03784 t03607)))
(.stop 95 t03785 t03644)))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 853326320648193359375000000
(.left false 421875000000000000000000000
(.stop 127 t03786 t03601)
(.stop 159 t03787 t03601))
(.left false 421875000000000000000000000
(.stop 127 t03788 t03601)
(.stop 127 t03789 t03601)))
(.stop 95 t03790 t03643))
(.right true 6875000000000000000000000
(.left true 853326320648193359375000000
(.left false 421875000000000000000000000
(.stop 127 t03786 t03607)
(.stop 159 t03787 t03607))
(.left false 421875000000000000000000000
(.stop 127 t03788 t03607)
(.stop 127 t03789 t03607)))
(.stop 95 t03790 t03644)))))
(.left true 817775726318359375000000000
(.right false 249000000000000000000000000
(.left false 406250000000000000000000000
(.right true 6875000000000000000000000
(.left true 783226490020751953125000000
(.stop 95 t03775 t03621)
(.stop 159 t03776 t03621))
(.stop 127 t03777 t03625))
(.right true 6875000000000000000000000
(.left true 783226490020751953125000000
(.stop 127 t03778 t03621)
(.stop 159 t03779 t03621))
(.stop 127 t03780 t03625)))
(.left false 406250000000000000000000000
(.right true 6875000000000000000000000
(.left true 783226490020751953125000000
(.stop 95 t03775 t03628)
(.stop 127 t03776 t03628))
(.stop 127 t03777 t03632))
(.right true 6875000000000000000000000
(.left true 783226490020751953125000000
(.stop 127 t03778 t03628)
(.stop 159 t03779 t03628))
(.stop 159 t03780 t03632))))
(.left false 406250000000000000000000000
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.left true 853326320648193359375000000
(.left false 390625000000000000000000000
(.stop 127 t03781 t03621)
(.stop 127 t03782 t03621))
(.left false 390625000000000000000000000
(.stop 127 t03783 t03621)
(.stop 127 t03784 t03621)))
(.stop 95 t03785 t03625))
(.left true 853326320648193359375000000
(.right true 6875000000000000000000000
(.left false 390625000000000000000000000
(.stop 127 t03781 t03628)
(.stop 127 t03782 t03628))
(.stop 95 t03791 t03632))
(.right true 6875000000000000000000000
(.left false 390625000000000000000000000
(.stop 127 t03783 t03628)
(.stop 127 t03784 t03628))
(.stop 95 t03792 t03632))))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.left true 853326320648193359375000000
(.left false 421875000000000000000000000
(.stop 127 t03786 t03621)
(.stop 159 t03787 t03621))
(.left false 421875000000000000000000000
(.stop 127 t03788 t03621)
(.stop 127 t03789 t03621)))
(.stop 127 t03790 t03625))
(.right true 6875000000000000000000000
(.left true 853326320648193359375000000
(.left false 421875000000000000000000000
(.stop 127 t03786 t03628)
(.stop 159 t03787 t03628))
(.left false 421875000000000000000000000
(.stop 127 t03788 t03628)
(.stop 127 t03789 t03628)))
(.stop 127 t03790 t03632)))))))
(.right false 166000000000000000000000000
(.left true 749664306640625000000000000
(.right false 83000000000000000000000000
(.left true 685443878173828125000000000
(.right true 6875000000000000000000000
(.stop 127 t03793 t03601)
(.stop 95 t03793 t03643))
(.right true 6875000000000000000000000
(.left false 468750000000000000000000000
(.stop 127 t03794 t03601)
(.stop 127 t03795 t03601))
(.left false 468750000000000000000000000
(.stop 95 t03794 t03643)
(.stop 95 t03795 t03643))))
(.left true 685443878173828125000000000
(.right true 6875000000000000000000000
(.stop 127 t03793 t03607)
(.stop 127 t03793 t03644))
(.right true 6875000000000000000000000
(.left false 468750000000000000000000000
(.stop 127 t03794 t03607)
(.stop 127 t03795 t03607))
(.left false 468750000000000000000000000
(.stop 95 t03794 t03644)
(.stop 127 t03795 t03644)))))
(.left true 817775726318359375000000000
(.right false 83000000000000000000000000
(.left false 468750000000000000000000000
(.right true 6875000000000000000000000
(.left true 783226490020751953125000000
(.stop 127 t03796 t03601)
(.stop 159 t03797 t03601))
(.stop 127 t03798 t03643))
(.right true 6875000000000000000000000
(.left true 783226490020751953125000000
(.stop 127 t03799 t03601)
(.stop 127 t03800 t03601))
(.stop 127 t03801 t03643)))
(.left false 468750000000000000000000000
(.right true 6875000000000000000000000
(.left true 783226490020751953125000000
(.stop 127 t03796 t03607)
(.stop 159 t03797 t03607))
(.stop 127 t03798 t03644))
(.right true 6875000000000000000000000
(.left true 783226490020751953125000000
(.stop 127 t03799 t03607)
(.stop 127 t03800 t03607))
(.stop 159 t03801 t03644))))
(.left false 468750000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 853326320648193359375000000
(.left false 453125000000000000000000000
(.stop 159 t03802 t03601)
(.stop 159 t03803 t03601))
(.left false 453125000000000000000000000
(.stop 127 t03804 t03601)
(.stop 127 t03805 t03601)))
(.stop 95 t03806 t03643))
(.right true 6875000000000000000000000
(.left true 853326320648193359375000000
(.left false 453125000000000000000000000
(.stop 159 t03802 t03607)
(.stop 159 t03803 t03607))
(.left false 453125000000000000000000000
(.stop 127 t03804 t03607)
(.stop 127 t03805 t03607)))
(.stop 127 t03806 t03644)))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 853326320648193359375000000
(.left false 484375000000000000000000000
(.stop 127 t03807 t03601)
(.stop 127 t03808 t03601))
(.left false 484375000000000000000000000
(.stop 127 t03809 t03601)
(.stop 127 t03810 t03601)))
(.stop 95 t03811 t03643))
(.right true 6875000000000000000000000
(.left true 853326320648193359375000000
(.left false 484375000000000000000000000
(.stop 127 t03807 t03607)
(.stop 127 t03808 t03607))
(.left false 484375000000000000000000000
(.stop 127 t03809 t03607)
(.stop 127 t03810 t03607)))
(.stop 127 t03811 t03644))))))
(.left true 749664306640625000000000000
(.right false 249000000000000000000000000
(.left true 685443878173828125000000000
(.stop 159 t03793 t03627)
(.left false 468750000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t03794 t03621)
(.stop 127 t03794 t03625))
(.right true 6875000000000000000000000
(.stop 127 t03795 t03621)
(.stop 127 t03795 t03625))))
(.left true 685443878173828125000000000
(.stop 127 t03793 t03631)
(.left false 468750000000000000000000000
(.stop 191 t03794 t03631)
(.stop 159 t03795 t03631))))
(.left true 817775726318359375000000000
(.right false 249000000000000000000000000
(.left false 468750000000000000000000000
(.right true 6875000000000000000000000
(.left true 783226490020751953125000000
(.stop 127 t03796 t03621)
(.stop 159 t03797 t03621))
(.stop 159 t03798 t03625))
(.right true 6875000000000000000000000
(.left true 783226490020751953125000000
(.stop 127 t03799 t03621)
(.stop 127 t03800 t03621))
(.stop 159 t03801 t03625)))
(.left false 468750000000000000000000000
(.right true 6875000000000000000000000
(.left true 783226490020751953125000000
(.stop 127 t03796 t03628)
(.stop 159 t03797 t03628))
(.stop 159 t03798 t03632))
(.right true 6875000000000000000000000
(.left true 783226490020751953125000000
(.stop 127 t03799 t03628)
(.stop 127 t03800 t03628))
(.stop 159 t03801 t03632))))
(.right false 249000000000000000000000000
(.left false 468750000000000000000000000
(.right true 6875000000000000000000000
(.left true 853326320648193359375000000
(.left false 453125000000000000000000000
(.stop 159 t03802 t03621)
(.stop 159 t03803 t03621))
(.left false 453125000000000000000000000
(.stop 127 t03804 t03621)
(.stop 127 t03805 t03621)))
(.stop 127 t03806 t03625))
(.right true 6875000000000000000000000
(.left true 853326320648193359375000000
(.stop 255 t03812 t03621)
(.stop 319 t03813 t03621))
(.stop 127 t03811 t03625)))
(.left false 468750000000000000000000000
(.right true 6875000000000000000000000
(.left true 853326320648193359375000000
(.left false 453125000000000000000000000
(.stop 159 t03802 t03628)
(.stop 127 t03803 t03628))
(.left false 453125000000000000000000000
(.stop 127 t03804 t03628)
(.stop 127 t03805 t03628)))
(.stop 127 t03806 t03632))
(.right true 6875000000000000000000000
(.left true 853326320648193359375000000
(.stop 255 t03812 t03628)
(.stop 255 t03813 t03628))
(.stop 127 t03811 t03632))))))))
(.left true 1046600341796875000000000000
(.left false 437500000000000000000000000
(.right false 166000000000000000000000000
(.left true 966129302978515625000000000
(.left false 406250000000000000000000000
(.right false 83000000000000000000000000
(.left true 927488803863525390625000000
(.right true 6875000000000000000000000
(.stop 127 t03814 t03601)
(.stop 63 t03814 t03643))
(.right true 6875000000000000000000000
(.stop 95 t03815 t03601)
(.stop 63 t03815 t03643)))
(.left true 927488803863525390625000000
(.right true 6875000000000000000000000
(.stop 127 t03814 t03607)
(.stop 95 t03814 t03644))
(.right true 6875000000000000000000000
(.stop 95 t03815 t03607)
(.stop 63 t03815 t03644))))
(.right false 83000000000000000000000000
(.left true 927488803863525390625000000
(.right true 6875000000000000000000000
(.left false 421875000000000000000000000
(.stop 127 t03816 t03601)
(.stop 127 t03817 t03601))
(.stop 95 t03818 t03643))
(.right true 6875000000000000000000000
(.stop 95 t03819 t03601)
(.stop 63 t03819 t03643)))
(.right true 6875000000000000000000000
(.left true 927488803863525390625000000
(.left false 421875000000000000000000000
(.stop 127 t03816 t03607)
(.stop 127 t03817 t03607))
(.stop 95 t03819 t03607))
(.stop 95 t03820 t03644))))
(.left false 406250000000000000000000000
(.left true 1005828380584716796875000000
(.stop 95 t03821 t03637)
(.stop 63 t03822 t03637))
(.right false 83000000000000000000000000
(.stop 95 t03823 t03634)
(.stop 127 t03823 t03635))))
(.left true 966129302978515625000000000
(.left false 406250000000000000000000000
(.right false 249000000000000000000000000
(.left true 927488803863525390625000000
(.right true 6875000000000000000000000
(.stop 127 t03814 t03621)
(.stop 95 t03814 t03625))
(.right true 6875000000000000000000000
(.stop 95 t03815 t03621)
(.stop 63 t03815 t03625)))
(.left true 927488803863525390625000000
(.right true 6875000000000000000000000
(.stop 127 t03814 t03628)
(.stop 95 t03814 t03632))
(.right true 6875000000000000000000000
(.stop 95 t03815 t03628)
(.stop 63 t03815 t03632))))
(.right false 249000000000000000000000000
(.left true 927488803863525390625000000
(.right true 6875000000000000000000000
(.left false 421875000000000000000000000
(.stop 127 t03816 t03621)
(.stop 127 t03817 t03621))
(.stop 95 t03818 t03625))
(.right true 6875000000000000000000000
(.stop 95 t03819 t03621)
(.stop 63 t03819 t03625)))
(.left true 927488803863525390625000000
(.right true 6875000000000000000000000
(.left false 421875000000000000000000000
(.stop 127 t03816 t03628)
(.stop 127 t03817 t03628))
(.stop 95 t03818 t03632))
(.right true 6875000000000000000000000
(.stop 95 t03819 t03628)
(.stop 95 t03819 t03632)))))
(.left false 406250000000000000000000000
(.right false 249000000000000000000000000
(.stop 95 t03824 t03627)
(.stop 95 t03824 t03631))
(.right false 249000000000000000000000000
(.stop 127 t03823 t03627)
(.stop 127 t03823 t03631)))))
(.right false 166000000000000000000000000
(.left true 966129302978515625000000000
(.left false 468750000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 927488803863525390625000000
(.left false 453125000000000000000000000
(.stop 127 t03825 t03601)
(.stop 127 t03826 t03601))
(.stop 127 t03827 t03601))
(.stop 95 t03828 t03643))
(.right true 6875000000000000000000000
(.left true 927488803863525390625000000
(.left false 453125000000000000000000000
(.stop 127 t03825 t03607)
(.stop 127 t03826 t03607))
(.stop 127 t03827 t03607))
(.stop 95 t03828 t03644)))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 927488803863525390625000000
(.stop 319 t03829 t03601)
(.stop 127 t03830 t03601))
(.stop 95 t03831 t03643))
(.right true 6875000000000000000000000
(.left true 927488803863525390625000000
(.left false 484375000000000000000000000
(.stop 127 t03832 t03607)
(.stop 127 t03833 t03607))
(.stop 127 t03830 t03607))
(.stop 95 t03831 t03644))))
(.left false 468750000000000000000000000
(.right false 83000000000000000000000000
(.left true 1005828380584716796875000000
(.stop 95 t03834 t03634)
(.stop 63 t03835 t03634))
(.left true 1005828380584716796875000000
(.stop 95 t03834 t03635)
(.stop 95 t03835 t03635)))
(.right false 83000000000000000000000000
(.left true 1005828380584716796875000000
(.stop 95 t03836 t03634)
(.stop 95 t03837 t03634))
(.right true 6875000000000000000000000
(.stop 95 t03838 t03607)
(.stop 95 t03838 t03644)))))
(.left true 966129302978515625000000000
(.left false 468750000000000000000000000
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.left true 927488803863525390625000000
(.left false 453125000000000000000000000
(.stop 127 t03825 t03621)
(.stop 127 t03826 t03621))
(.stop 127 t03827 t03621))
(.stop 95 t03828 t03625))
(.left true 927488803863525390625000000
(.right true 6875000000000000000000000
(.left false 453125000000000000000000000
(.stop 127 t03825 t03628)
(.stop 127 t03826 t03628))
(.stop 95 t03839 t03632))
(.right true 6875000000000000000000000
(.stop 127 t03827 t03628)
(.stop 95 t03827 t03632))))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.left true 927488803863525390625000000
(.stop 255 t03829 t03621)
(.stop 127 t03830 t03621))
(.stop 127 t03831 t03625))
(.left true 927488803863525390625000000
(.right true 6875000000000000000000000
(.stop 255 t03829 t03628)
(.stop 95 t03829 t03632))
(.right true 6875000000000000000000000
(.stop 127 t03830 t03628)
(.stop 95 t03830 t03632)))))
(.left false 468750000000000000000000000
(.right false 249000000000000000000000000
(.left true 1005828380584716796875000000
(.stop 95 t03834 t03627)
(.stop 95 t03835 t03627))
(.stop 159 t03840 t03631))
(.right false 249000000000000000000000000
(.left true 1005828380584716796875000000
(.stop 127 t03836 t03627)
(.stop 95 t03837 t03627))
(.left true 1005828380584716796875000000
(.stop 95 t03836 t03631)
(.stop 95 t03837 t03631)))))))
(.left false 437500000000000000000000000
(.right false 166000000000000000000000000
(.left true 1131420135498046875000000000
(.stop 63 t03841 t03637)
(.stop 47 t03842 t03637))
(.left true 1131420135498046875000000000
(.stop 63 t03841 t03639)
(.stop 47 t03842 t03639)))
(.right false 166000000000000000000000000
(.left true 1131420135498046875000000000
(.stop 95 t03843 t03637)
(.stop 63 t03844 t03637))
(.left true 1131420135498046875000000000
(.stop 95 t03843 t03639)
(.stop 63 t03844 t03639)))))))
(.left false 375000000000000000000000000
(.left true 1624755859375000000000000000
(.left true 1413116455078125000000000000
(.stop 63 t03845 t03706)
(.stop 47 t03846 t03706))
(.stop 31 t03847 t03706))
(.left true 1624755859375000000000000000
(.left true 1413116455078125000000000000
(.left false 437500000000000000000000000
(.stop 47 t03848 t03706)
(.stop 47 t03849 t03706))
(.stop 47 t03850 t03706))
(.stop 31 t03851 t03706)))))
(.left false 250000000000000000000000000
(.left true 3349609375000000000000000000
(.left true 2681884765625000000000000000
(.stop 31 t03852 t03706)
(.stop 23 t03853 t03706))
(.left true 4119873046875000000000000000
(.stop 23 t03854 t03706)
(.stop 23 t03855 t03706)))
(.left true 3349609375000000000000000000
(.left true 2681884765625000000000000000
(.left false 375000000000000000000000000
(.stop 23 t03856 t03706)
(.stop 23 t03857 t03706))
(.stop 23 t03858 t03706))
(.left true 4119873046875000000000000000
(.stop 23 t03859 t03706)
(.stop 15 t03860 t03706))))))
(.left true 625000000000000000000000000
(.left false 750000000000000000000000000
(.left true 78125000000000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t03861 t03601)
(.right true 23203125000000000000000000
(.stop 95 t03861 t03604)
(.stop 95 t03861 t03605)))
(.right true 6875000000000000000000000
(.stop 95 t03861 t03607)
(.right true 23203125000000000000000000
(.right false 124500000000000000000000000
(.stop 95 t03861 t03669)
(.stop 95 t03861 t03670))
(.right false 124500000000000000000000000
(.stop 95 t03861 t03617)
(.stop 95 t03861 t03618)))))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t03861 t03621)
(.right true 23203125000000000000000000
(.stop 95 t03861 t03622)
(.right false 207500000000000000000000000
(.stop 95 t03861 t03671)
(.stop 127 t03861 t03672))))
(.right true 6875000000000000000000000
(.stop 95 t03861 t03628)
(.right true 23203125000000000000000000
(.stop 95 t03861 t03629)
(.left true 9765625000000000000000000
(.stop 95 t03862 t03630)
(.stop 127 t03863 t03630))))))
(.left true 263671875000000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.left false 625000000000000000000000000
(.right true 6875000000000000000000000
(.left true 152587890625000000000000000
(.stop 95 t03864 t03601)
(.stop 95 t03865 t03601))
(.left true 152587890625000000000000000
(.right true 23203125000000000000000000
(.stop 95 t03864 t03604)
(.stop 95 t03864 t03605))
(.right true 23203125000000000000000000
(.stop 95 t03865 t03604)
(.stop 95 t03865 t03605))))
(.right true 6875000000000000000000000
(.left true 152587890625000000000000000
(.stop 95 t03866 t03601)
(.stop 95 t03867 t03601))
(.right true 23203125000000000000000000
(.left true 152587890625000000000000000
(.stop 95 t03866 t03604)
(.stop 95 t03867 t03604))
(.stop 127 t03868 t03605))))
(.left false 625000000000000000000000000
(.right true 6875000000000000000000000
(.left true 152587890625000000000000000
(.stop 95 t03864 t03607)
(.stop 95 t03865 t03607))
(.left true 152587890625000000000000000
(.right true 23203125000000000000000000
(.stop 95 t03864 t03608)
(.stop 95 t03864 t03609))
(.right true 23203125000000000000000000
(.stop 95 t03865 t03608)
(.stop 95 t03865 t03609))))
(.right true 6875000000000000000000000
(.left true 152587890625000000000000000
(.stop 95 t03866 t03607)
(.stop 95 t03867 t03607))
(.right true 23203125000000000000000000
(.left true 152587890625000000000000000
(.stop 95 t03866 t03608)
(.stop 95 t03867 t03608))
(.left true 152587890625000000000000000
(.stop 95 t03866 t03609)
(.stop 95 t03867 t03609))))))
(.right false 249000000000000000000000000
(.left false 625000000000000000000000000
(.left true 152587890625000000000000000
(.right true 6875000000000000000000000
(.stop 95 t03864 t03621)
(.right true 23203125000000000000000000
(.stop 95 t03864 t03622)
(.stop 95 t03864 t03623)))
(.right true 6875000000000000000000000
(.stop 95 t03865 t03621)
(.right true 23203125000000000000000000
(.stop 95 t03865 t03622)
(.stop 127 t03865 t03623))))
(.right true 6875000000000000000000000
(.stop 127 t03868 t03621)
(.left true 152587890625000000000000000
(.right true 23203125000000000000000000
(.stop 95 t03866 t03622)
(.stop 95 t03866 t03623))
(.right true 23203125000000000000000000
(.stop 95 t03867 t03622)
(.stop 95 t03867 t03623)))))
(.left false 625000000000000000000000000
(.left true 152587890625000000000000000
(.right true 6875000000000000000000000
(.stop 95 t03864 t03628)
(.stop 127 t03864 t03632))
(.right true 6875000000000000000000000
(.stop 95 t03865 t03628)
(.left true 203094482421875000000000000
(.stop 95 t03869 t03632)
(.stop 95 t03870 t03632))))
(.left true 152587890625000000000000000
(.right true 6875000000000000000000000
(.stop 95 t03866 t03628)
(.stop 127 t03866 t03632))
(.right true 6875000000000000000000000
(.stop 95 t03867 t03628)
(.right true 23203125000000000000000000
(.stop 95 t03867 t03629)
(.stop 95 t03867 t03630)))))))
(.left false 625000000000000000000000000
(.left true 418701171875000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 335235595703125000000000000
(.stop 95 t03871 t03601)
(.stop 95 t03872 t03601))
(.right true 23203125000000000000000000
(.left true 335235595703125000000000000
(.stop 95 t03871 t03604)
(.stop 95 t03872 t03604))
(.stop 127 t03873 t03605)))
(.right true 6875000000000000000000000
(.left true 335235595703125000000000000
(.stop 95 t03871 t03607)
(.stop 95 t03872 t03607))
(.right true 23203125000000000000000000
(.left true 335235595703125000000000000
(.stop 95 t03871 t03608)
(.stop 95 t03872 t03608))
(.left true 335235595703125000000000000
(.stop 95 t03871 t03609)
(.stop 95 t03872 t03609)))))
(.right false 249000000000000000000000000
(.left true 335235595703125000000000000
(.right true 6875000000000000000000000
(.stop 95 t03871 t03621)
(.stop 127 t03871 t03625))
(.right true 6875000000000000000000000
(.stop 95 t03872 t03621)
(.left false 562500000000000000000000000
(.stop 95 t03874 t03625)
(.stop 95 t03875 t03625))))
(.left true 335235595703125000000000000
(.stop 127 t03871 t03631)
(.left false 562500000000000000000000000
(.stop 95 t03874 t03631)
(.stop 95 t03875 t03631)))))
(.right false 166000000000000000000000000
(.left true 514984130859375000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t03876 t03601)
(.left false 562500000000000000000000000
(.stop 95 t03877 t03643)
(.stop 95 t03878 t03643)))
(.right true 6875000000000000000000000
(.stop 127 t03876 t03607)
(.left false 562500000000000000000000000
(.stop 95 t03877 t03644)
(.stop 95 t03878 t03644))))
(.right false 83000000000000000000000000
(.left false 562500000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t03879 t03601)
(.stop 127 t03879 t03643))
(.right true 6875000000000000000000000
(.stop 127 t03880 t03601)
(.stop 127 t03880 t03643)))
(.left false 562500000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t03879 t03607)
(.stop 127 t03879 t03644))
(.right true 6875000000000000000000000
(.stop 127 t03880 t03607)
(.right true 23203125000000000000000000
(.stop 95 t03880 t03608)
(.stop 95 t03880 t03609))))))
(.left true 514984130859375000000000000
(.right false 249000000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t03877 t03627)
(.stop 127 t03878 t03627))
(.left false 562500000000000000000000000
(.stop 127 t03877 t03631)
(.stop 127 t03878 t03631)))
(.right false 249000000000000000000000000
(.left false 562500000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t03879 t03621)
(.stop 127 t03879 t03625))
(.right true 6875000000000000000000000
(.stop 127 t03880 t03621)
(.stop 127 t03880 t03625)))
(.left false 562500000000000000000000000
(.stop 127 t03879 t03631)
(.stop 127 t03880 t03631))))))
(.right false 166000000000000000000000000
(.left true 418701171875000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 335235595703125000000000000
(.stop 95 t03881 t03601)
(.stop 95 t03882 t03601))
(.right true 23203125000000000000000000
(.stop 127 t03883 t03604)
(.stop 127 t03883 t03605)))
(.right true 6875000000000000000000000
(.stop 127 t03883 t03607)
(.right true 23203125000000000000000000
(.left true 335235595703125000000000000
(.stop 95 t03881 t03608)
(.stop 95 t03882 t03608))
(.right false 124500000000000000000000000
(.stop 127 t03883 t03617)
(.stop 127 t03883 t03618)))))
(.right false 83000000000000000000000000
(.left true 514984130859375000000000000
(.right true 6875000000000000000000000
(.stop 127 t03884 t03601)
(.right true 23203125000000000000000000
(.stop 95 t03884 t03604)
(.stop 95 t03884 t03605)))
(.right true 6875000000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t03885 t03601)
(.stop 95 t03886 t03601))
(.left false 687500000000000000000000000
(.stop 127 t03885 t03643)
(.stop 127 t03886 t03643))))
(.left true 514984130859375000000000000
(.right true 6875000000000000000000000
(.stop 127 t03884 t03607)
(.right true 23203125000000000000000000
(.stop 127 t03884 t03608)
(.stop 127 t03884 t03609)))
(.right true 6875000000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t03885 t03607)
(.stop 95 t03886 t03607))
(.right true 23203125000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t03885 t03608)
(.stop 95 t03886 t03608))
(.left false 687500000000000000000000000
(.stop 95 t03885 t03609)
(.stop 95 t03886 t03609)))))))
(.left true 418701171875000000000000000
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t03883 t03621)
(.right true 23203125000000000000000000
(.stop 127 t03883 t03622)
(.left true 335235595703125000000000000
(.stop 95 t03881 t03623)
(.stop 95 t03882 t03623))))
(.left true 335235595703125000000000000
(.stop 127 t03881 t03631)
(.right true 6875000000000000000000000
(.stop 95 t03882 t03628)
(.stop 127 t03882 t03632))))
(.right false 249000000000000000000000000
(.left true 514984130859375000000000000
(.right true 6875000000000000000000000
(.stop 127 t03884 t03621)
(.right true 23203125000000000000000000
(.stop 127 t03884 t03622)
(.stop 127 t03884 t03623)))
(.right true 6875000000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t03885 t03621)
(.stop 95 t03886 t03621))
(.left false 687500000000000000000000000
(.stop 127 t03885 t03625)
(.stop 127 t03886 t03625))))
(.left true 514984130859375000000000000
(.right true 6875000000000000000000000
(.stop 127 t03884 t03628)
(.left false 687500000000000000000000000
(.stop 127 t03887 t03632)
(.stop 95 t03888 t03632)))
(.left false 687500000000000000000000000
(.stop 127 t03885 t03631)
(.stop 127 t03886 t03631)))))))))
(.left true 78125000000000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t03889 t03601)
(.right true 23203125000000000000000000
(.stop 95 t03889 t03604)
(.stop 95 t03889 t03605)))
(.right true 6875000000000000000000000
(.stop 95 t03889 t03607)
(.right true 23203125000000000000000000
(.stop 95 t03889 t03608)
(.stop 95 t03889 t03609))))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t03889 t03621)
(.right true 23203125000000000000000000
(.stop 95 t03889 t03622)
(.stop 95 t03889 t03623)))
(.right true 6875000000000000000000000
(.stop 95 t03889 t03628)
(.right true 23203125000000000000000000
(.stop 95 t03889 t03629)
(.stop 95 t03889 t03630)))))
(.left true 263671875000000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 152587890625000000000000000
(.stop 95 t03890 t03601)
(.stop 95 t03891 t03601))
(.right true 23203125000000000000000000
(.left true 152587890625000000000000000
(.stop 95 t03890 t03604)
(.stop 127 t03891 t03604))
(.left false 875000000000000000000000000
(.stop 95 t03892 t03605)
(.stop 95 t03893 t03605))))
(.right true 6875000000000000000000000
(.left true 152587890625000000000000000
(.stop 95 t03890 t03607)
(.stop 95 t03891 t03607))
(.right true 23203125000000000000000000
(.left true 152587890625000000000000000
(.stop 95 t03890 t03608)
(.left false 875000000000000000000000000
(.stop 95 t03894 t03608)
(.stop 95 t03895 t03608)))
(.right false 124500000000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t03892 t03617)
(.stop 95 t03893 t03617))
(.left true 152587890625000000000000000
(.stop 95 t03890 t03618)
(.stop 127 t03891 t03618))))))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.left true 152587890625000000000000000
(.stop 95 t03890 t03621)
(.stop 95 t03891 t03621))
(.right true 23203125000000000000000000
(.left true 152587890625000000000000000
(.stop 95 t03890 t03622)
(.stop 127 t03891 t03622))
(.left true 152587890625000000000000000
(.stop 95 t03890 t03623)
(.left false 875000000000000000000000000
(.stop 95 t03894 t03623)
(.stop 95 t03895 t03623)))))
(.left true 152587890625000000000000000
(.right true 6875000000000000000000000
(.stop 95 t03890 t03628)
(.right true 23203125000000000000000000
(.stop 95 t03890 t03629)
(.stop 127 t03890 t03630)))
(.right true 6875000000000000000000000
(.stop 95 t03891 t03628)
(.left false 875000000000000000000000000
(.stop 127 t03894 t03632)
(.stop 127 t03895 t03632))))))
(.right false 166000000000000000000000000
(.left false 875000000000000000000000000
(.left true 418701171875000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t03896 t03601)
(.right true 23203125000000000000000000
(.stop 95 t03896 t03604)
(.stop 95 t03896 t03605)))
(.right true 6875000000000000000000000
(.stop 95 t03896 t03607)
(.right true 23203125000000000000000000
(.stop 127 t03896 t03608)
(.stop 127 t03896 t03609))))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 514984130859375000000000000
(.stop 95 t03897 t03601)
(.stop 159 t03898 t03601))
(.left true 514984130859375000000000000
(.right true 23203125000000000000000000
(.stop 95 t03897 t03604)
(.stop 95 t03897 t03605))
(.right true 23203125000000000000000000
(.stop 127 t03898 t03604)
(.stop 95 t03898 t03605))))
(.right true 6875000000000000000000000
(.left true 514984130859375000000000000
(.stop 95 t03897 t03607)
(.stop 159 t03898 t03607))
(.right true 23203125000000000000000000
(.left true 514984130859375000000000000
(.stop 95 t03897 t03608)
(.left false 812500000000000000000000000
(.stop 95 t03899 t03608)
(.stop 95 t03900 t03608)))
(.left true 514984130859375000000000000
(.stop 95 t03897 t03609)
(.stop 127 t03898 t03609))))))
(.left true 418701171875000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t03901 t03601)
(.right true 23203125000000000000000000
(.stop 95 t03901 t03604)
(.stop 95 t03901 t03605)))
(.right true 6875000000000000000000000
(.stop 95 t03901 t03607)
(.right true 23203125000000000000000000
(.stop 95 t03901 t03608)
(.stop 95 t03901 t03609))))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 514984130859375000000000000
(.stop 95 t03902 t03601)
(.stop 127 t03903 t03601))
(.right true 23203125000000000000000000
(.left true 514984130859375000000000000
(.stop 95 t03902 t03604)
(.stop 127 t03903 t03604))
(.stop 159 t03904 t03605)))
(.right true 6875000000000000000000000
(.left true 514984130859375000000000000
(.stop 95 t03902 t03607)
(.stop 127 t03903 t03607))
(.right true 23203125000000000000000000
(.left true 514984130859375000000000000
(.stop 95 t03902 t03608)
(.stop 127 t03903 t03608))
(.left true 514984130859375000000000000
(.stop 95 t03902 t03609)
(.stop 127 t03903 t03609)))))))
(.left false 875000000000000000000000000
(.left true 418701171875000000000000000
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t03896 t03621)
(.right true 23203125000000000000000000
(.stop 127 t03896 t03622)
(.stop 127 t03896 t03623)))
(.right true 6875000000000000000000000
(.stop 95 t03896 t03628)
(.left true 335235595703125000000000000
(.stop 95 t03905 t03632)
(.stop 127 t03906 t03632))))
(.right false 249000000000000000000000000
(.left true 514984130859375000000000000
(.right true 6875000000000000000000000
(.stop 95 t03897 t03621)
(.right true 23203125000000000000000000
(.stop 95 t03897 t03622)
(.stop 95 t03897 t03623)))
(.right true 6875000000000000000000000
(.stop 159 t03898 t03621)
(.right true 23203125000000000000000000
(.stop 127 t03898 t03622)
(.stop 127 t03898 t03623))))
(.left true 514984130859375000000000000
(.right true 6875000000000000000000000
(.stop 95 t03897 t03628)
(.stop 127 t03897 t03632))
(.right true 6875000000000000000000000
(.stop 159 t03898 t03628)
(.left false 812500000000000000000000000
(.stop 127 t03899 t03632)
(.stop 95 t03900 t03632))))))
(.left true 418701171875000000000000000
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t03901 t03621)
(.right true 23203125000000000000000000
(.stop 95 t03901 t03622)
(.stop 127 t03901 t03623)))
(.right true 6875000000000000000000000
(.stop 95 t03901 t03628)
(.right true 23203125000000000000000000
(.stop 95 t03901 t03629)
(.stop 127 t03901 t03630))))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.left true 514984130859375000000000000
(.stop 95 t03902 t03621)
(.stop 127 t03903 t03621))
(.left true 514984130859375000000000000
(.right true 23203125000000000000000000
(.stop 95 t03902 t03622)
(.stop 95 t03902 t03623))
(.right true 23203125000000000000000000
(.stop 127 t03903 t03622)
(.stop 127 t03903 t03623))))
(.left true 514984130859375000000000000
(.stop 127 t03902 t03631)
(.right true 6875000000000000000000000
(.stop 127 t03903 t03628)
(.stop 127 t03903 t03632))))))))))
(.left false 750000000000000000000000000
(.left true 2109375000000000000000000000
(.left true 1220703125000000000000000000
(.left false 625000000000000000000000000
(.left true 889892578125000000000000000
(.right false 166000000000000000000000000
(.left true 749664306640625000000000000
(.left false 562500000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 685443878173828125000000000
(.stop 127 t03907 t03601)
(.stop 159 t03908 t03601))
(.left true 685443878173828125000000000
(.stop 127 t03907 t03643)
(.right true 23203125000000000000000000
(.stop 127 t03908 t03604)
(.stop 95 t03908 t03605))))
(.right true 6875000000000000000000000
(.left true 685443878173828125000000000
(.stop 127 t03907 t03607)
(.stop 159 t03908 t03607))
(.left true 685443878173828125000000000
(.stop 127 t03907 t03644)
(.right true 23203125000000000000000000
(.stop 127 t03908 t03608)
(.stop 95 t03908 t03609)))))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 685443878173828125000000000
(.stop 127 t03909 t03601)
(.stop 127 t03910 t03601))
(.right true 23203125000000000000000000
(.left true 685443878173828125000000000
(.stop 95 t03909 t03604)
(.stop 127 t03910 t03604))
(.stop 95 t03911 t03605)))
(.right true 6875000000000000000000000
(.left true 685443878173828125000000000
(.stop 127 t03909 t03607)
(.stop 127 t03910 t03607))
(.right true 23203125000000000000000000
(.left true 685443878173828125000000000
(.stop 95 t03909 t03608)
(.stop 127 t03910 t03608))
(.stop 127 t03911 t03609)))))
(.left false 562500000000000000000000000
(.right false 83000000000000000000000000
(.left true 817775726318359375000000000
(.right true 6875000000000000000000000
(.left false 531250000000000000000000000
(.stop 191 t03912 t03601)
(.stop 159 t03913 t03601))
(.left false 531250000000000000000000000
(.stop 127 t03912 t03643)
(.stop 127 t03913 t03643)))
(.left false 531250000000000000000000000
(.right true 6875000000000000000000000
(.left true 853326320648193359375000000
(.stop 159 t03914 t03601)
(.stop 159 t03915 t03601))
(.stop 127 t03916 t03643))
(.right true 6875000000000000000000000
(.left true 853326320648193359375000000
(.stop 127 t03917 t03601)
(.stop 127 t03918 t03601))
(.stop 127 t03919 t03643))))
(.left true 817775726318359375000000000
(.right true 6875000000000000000000000
(.left false 531250000000000000000000000
(.stop 191 t03912 t03607)
(.stop 159 t03913 t03607))
(.left false 531250000000000000000000000
(.stop 191 t03912 t03644)
(.stop 159 t03913 t03644)))
(.left false 531250000000000000000000000
(.right true 6875000000000000000000000
(.left true 853326320648193359375000000
(.stop 159 t03914 t03607)
(.stop 159 t03915 t03607))
(.stop 127 t03916 t03644))
(.right true 6875000000000000000000000
(.left true 853326320648193359375000000
(.stop 127 t03917 t03607)
(.stop 127 t03918 t03607))
(.stop 127 t03919 t03644)))))
(.right false 83000000000000000000000000
(.left true 817775726318359375000000000
(.right true 6875000000000000000000000
(.left false 593750000000000000000000000
(.stop 127 t03920 t03601)
(.stop 127 t03921 t03601))
(.right true 23203125000000000000000000
(.stop 127 t03922 t03604)
(.stop 95 t03922 t03605)))
(.right true 6875000000000000000000000
(.left false 593750000000000000000000000
(.stop 159 t03923 t03601)
(.stop 159 t03924 t03601))
(.left false 593750000000000000000000000
(.stop 127 t03923 t03643)
(.stop 127 t03924 t03643))))
(.left true 817775726318359375000000000
(.right true 6875000000000000000000000
(.left false 593750000000000000000000000
(.stop 127 t03920 t03607)
(.stop 127 t03921 t03607))
(.right true 23203125000000000000000000
(.stop 159 t03922 t03608)
(.stop 95 t03922 t03609)))
(.right true 6875000000000000000000000
(.left false 593750000000000000000000000
(.stop 159 t03923 t03607)
(.stop 159 t03924 t03607))
(.left false 593750000000000000000000000
(.stop 127 t03923 t03644)
(.stop 127 t03924 t03644)))))))
(.left true 749664306640625000000000000
(.left false 562500000000000000000000000
(.right false 249000000000000000000000000
(.left true 685443878173828125000000000
(.stop 159 t03907 t03627)
(.right true 6875000000000000000000000
(.stop 159 t03908 t03621)
(.left false 531250000000000000000000000
(.stop 127 t03925 t03625)
(.stop 127 t03926 t03625))))
(.left true 685443878173828125000000000
(.stop 127 t03907 t03631)
(.left false 531250000000000000000000000
(.stop 159 t03925 t03631)
(.stop 127 t03926 t03631))))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.left true 685443878173828125000000000
(.stop 127 t03909 t03621)
(.stop 127 t03910 t03621))
(.left true 685443878173828125000000000
(.stop 127 t03909 t03625)
(.stop 191 t03910 t03625)))
(.left true 685443878173828125000000000
(.stop 127 t03909 t03631)
(.right true 6875000000000000000000000
(.stop 127 t03910 t03628)
(.stop 159 t03910 t03632)))))
(.left false 562500000000000000000000000
(.right false 249000000000000000000000000
(.left true 817775726318359375000000000
(.left false 531250000000000000000000000
(.right true 6875000000000000000000000
(.stop 191 t03912 t03621)
(.stop 159 t03912 t03625))
(.right true 6875000000000000000000000
(.stop 159 t03913 t03621)
(.stop 159 t03913 t03625)))
(.left false 531250000000000000000000000
(.right true 6875000000000000000000000
(.left true 853326320648193359375000000
(.stop 159 t03914 t03621)
(.stop 159 t03915 t03621))
(.stop 127 t03916 t03625))
(.right true 6875000000000000000000000
(.stop 319 t03919 t03621)
(.stop 127 t03919 t03625))))
(.left true 817775726318359375000000000
(.left false 531250000000000000000000000
(.right true 6875000000000000000000000
(.stop 159 t03912 t03628)
(.stop 159 t03912 t03632))
(.right true 6875000000000000000000000
(.stop 159 t03913 t03628)
(.stop 127 t03913 t03632)))
(.left false 531250000000000000000000000
(.right true 6875000000000000000000000
(.left true 853326320648193359375000000
(.stop 159 t03914 t03628)
(.stop 159 t03915 t03628))
(.stop 127 t03916 t03632))
(.right true 6875000000000000000000000
(.stop 255 t03919 t03628)
(.stop 127 t03919 t03632)))))
(.right false 249000000000000000000000000
(.left true 817775726318359375000000000
(.right true 6875000000000000000000000
(.left false 593750000000000000000000000
(.stop 127 t03920 t03621)
(.stop 127 t03921 t03621))
(.left false 593750000000000000000000000
(.stop 127 t03920 t03625)
(.stop 127 t03921 t03625)))
(.right true 6875000000000000000000000
(.left false 593750000000000000000000000
(.stop 159 t03923 t03621)
(.stop 159 t03924 t03621))
(.left false 593750000000000000000000000
(.stop 127 t03923 t03625)
(.stop 127 t03924 t03625))))
(.left true 817775726318359375000000000
(.left false 593750000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t03920 t03628)
(.stop 127 t03920 t03632))
(.stop 191 t03921 t03631))
(.left false 593750000000000000000000000
(.right true 6875000000000000000000000
(.stop 159 t03923 t03628)
(.stop 127 t03923 t03632))
(.right true 6875000000000000000000000
(.stop 159 t03924 t03628)
(.stop 127 t03924 t03632))))))))
(.left true 1046600341796875000000000000
(.left false 562500000000000000000000000
(.right false 166000000000000000000000000
(.left true 966129302978515625000000000
(.left false 531250000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 927488803863525390625000000
(.stop 159 t03927 t03601)
(.stop 127 t03928 t03601))
(.stop 95 t03929 t03643))
(.right true 6875000000000000000000000
(.left true 927488803863525390625000000
(.stop 159 t03927 t03607)
(.stop 127 t03928 t03607))
(.stop 127 t03929 t03644)))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 255 t03930 t03601)
(.stop 95 t03930 t03643))
(.right true 6875000000000000000000000
(.stop 255 t03930 t03607)
(.stop 127 t03930 t03644))))
(.left false 531250000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t03931 t03601)
(.stop 95 t03931 t03643))
(.right true 6875000000000000000000000
(.stop 127 t03931 t03607)
(.stop 95 t03931 t03644)))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t03932 t03601)
(.stop 95 t03932 t03643))
(.right true 6875000000000000000000000
(.stop 127 t03932 t03607)
(.stop 95 t03932 t03644)))))
(.left true 966129302978515625000000000
(.right false 249000000000000000000000000
(.left false 531250000000000000000000000
(.right true 6875000000000000000000000
(.left true 927488803863525390625000000
(.stop 159 t03927 t03621)
(.stop 127 t03928 t03621))
(.stop 127 t03929 t03625))
(.right true 6875000000000000000000000
(.stop 255 t03930 t03621)
(.stop 127 t03930 t03625)))
(.left false 531250000000000000000000000
(.right true 6875000000000000000000000
(.left true 927488803863525390625000000
(.stop 159 t03927 t03628)
(.stop 127 t03928 t03628))
(.stop 127 t03929 t03632))
(.right true 6875000000000000000000000
(.stop 255 t03930 t03628)
(.stop 127 t03930 t03632))))
(.left false 531250000000000000000000000
(.right false 249000000000000000000000000
(.left true 1005828380584716796875000000
(.stop 127 t03933 t03627)
(.stop 95 t03934 t03627))
(.left true 1005828380584716796875000000
(.stop 127 t03933 t03631)
(.stop 95 t03934 t03631)))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t03932 t03621)
(.stop 95 t03932 t03625))
(.stop 255 t03932 t03631)))))
(.right false 166000000000000000000000000
(.left true 966129302978515625000000000
(.right false 83000000000000000000000000
(.left false 593750000000000000000000000
(.right true 6875000000000000000000000
(.stop 159 t03935 t03601)
(.stop 95 t03935 t03643))
(.right true 6875000000000000000000000
(.stop 127 t03936 t03601)
(.stop 95 t03936 t03643)))
(.left false 593750000000000000000000000
(.right true 6875000000000000000000000
(.stop 159 t03935 t03607)
(.stop 127 t03935 t03644))
(.right true 6875000000000000000000000
(.stop 127 t03936 t03607)
(.stop 127 t03936 t03644))))
(.right false 83000000000000000000000000
(.left false 593750000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t03937 t03601)
(.stop 95 t03937 t03643))
(.right true 6875000000000000000000000
(.stop 127 t03938 t03601)
(.stop 95 t03938 t03643)))
(.left false 593750000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t03937 t03607)
(.stop 95 t03937 t03644))
(.right true 6875000000000000000000000
(.stop 127 t03938 t03607)
(.stop 95 t03938 t03644)))))
(.left true 966129302978515625000000000
(.right false 249000000000000000000000000
(.left false 593750000000000000000000000
(.right true 6875000000000000000000000
(.stop 159 t03935 t03621)
(.stop 127 t03935 t03625))
(.right true 6875000000000000000000000
(.stop 127 t03936 t03621)
(.stop 127 t03936 t03625)))
(.left false 593750000000000000000000000
(.right true 6875000000000000000000000
(.stop 159 t03935 t03628)
(.stop 127 t03935 t03632))
(.right true 6875000000000000000000000
(.stop 127 t03936 t03628)
(.stop 127 t03936 t03632))))
(.right false 249000000000000000000000000
(.left false 593750000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t03937 t03621)
(.stop 95 t03937 t03625))
(.stop 159 t03938 t03627))
(.left false 593750000000000000000000000
(.stop 159 t03937 t03631)
(.stop 127 t03938 t03631))))))
(.left false 562500000000000000000000000
(.right false 166000000000000000000000000
(.left true 1131420135498046875000000000
(.stop 159 t03939 t03637)
(.stop 63 t03940 t03637))
(.left true 1131420135498046875000000000
(.left false 531250000000000000000000000
(.stop 95 t03941 t03639)
(.stop 95 t03942 t03639))
(.stop 63 t03940 t03639)))
(.right false 166000000000000000000000000
(.left true 1131420135498046875000000000
(.left false 593750000000000000000000000
(.stop 95 t03943 t03637)
(.stop 95 t03944 t03637))
(.stop 63 t03945 t03637))
(.left true 1131420135498046875000000000
(.left false 593750000000000000000000000
(.stop 95 t03943 t03639)
(.stop 95 t03944 t03639))
(.stop 63 t03945 t03639))))))
(.left true 889892578125000000000000000
(.right false 166000000000000000000000000
(.left true 749664306640625000000000000
(.right false 83000000000000000000000000
(.left false 687500000000000000000000000
(.right true 6875000000000000000000000
(.left true 685443878173828125000000000
(.stop 95 t03946 t03601)
(.stop 127 t03947 t03601))
(.right true 23203125000000000000000000
(.stop 159 t03948 t03604)
(.stop 95 t03948 t03605)))
(.right true 6875000000000000000000000
(.stop 159 t03949 t03601)
(.right true 23203125000000000000000000
(.stop 127 t03949 t03604)
(.stop 95 t03949 t03605))))
(.left false 687500000000000000000000000
(.right true 6875000000000000000000000
(.stop 255 t03948 t03607)
(.right true 23203125000000000000000000
(.left true 685443878173828125000000000
(.stop 95 t03946 t03608)
(.stop 127 t03947 t03608))
(.stop 127 t03948 t03609)))
(.right true 6875000000000000000000000
(.stop 159 t03949 t03607)
(.right true 23203125000000000000000000
(.stop 159 t03949 t03608)
(.stop 127 t03949 t03609)))))
(.left false 687500000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 817775726318359375000000000
(.stop 159 t03950 t03601)
(.left false 656250000000000000000000000
(.stop 127 t03951 t03601)
(.stop 127 t03952 t03601)))
(.left true 817775726318359375000000000
(.right true 23203125000000000000000000
(.stop 127 t03950 t03604)
(.stop 95 t03950 t03605))
(.right true 23203125000000000000000000
(.stop 127 t03953 t03604)
(.stop 95 t03953 t03605))))
(.right true 6875000000000000000000000
(.left true 817775726318359375000000000
(.stop 159 t03950 t03607)
(.left false 656250000000000000000000000
(.stop 127 t03951 t03607)
(.stop 127 t03952 t03607)))
(.left true 817775726318359375000000000
(.right true 23203125000000000000000000
(.stop 127 t03950 t03608)
(.stop 95 t03950 t03609))
(.right true 23203125000000000000000000
(.stop 127 t03953 t03608)
(.stop 95 t03953 t03609)))))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 817775726318359375000000000
(.stop 127 t03954 t03601)
(.stop 159 t03955 t03601))
(.right true 23203125000000000000000000
(.left true 817775726318359375000000000
(.stop 127 t03954 t03604)
(.stop 127 t03955 t03604))
(.stop 95 t03956 t03605)))
(.right true 6875000000000000000000000
(.left true 817775726318359375000000000
(.stop 127 t03954 t03607)
(.stop 159 t03955 t03607))
(.right true 23203125000000000000000000
(.left true 817775726318359375000000000
(.stop 127 t03954 t03608)
(.stop 127 t03955 t03608))
(.stop 127 t03956 t03609))))))
(.left true 749664306640625000000000000
(.right false 249000000000000000000000000
(.left false 687500000000000000000000000
(.right true 6875000000000000000000000
(.stop 191 t03948 t03621)
(.right true 23203125000000000000000000
(.stop 159 t03948 t03622)
(.stop 127 t03948 t03623)))
(.right true 6875000000000000000000000
(.stop 159 t03949 t03621)
(.right true 23203125000000000000000000
(.stop 159 t03949 t03622)
(.stop 127 t03949 t03623))))
(.left false 687500000000000000000000000
(.left true 685443878173828125000000000
(.stop 127 t03946 t03631)
(.stop 159 t03947 t03631))
(.right true 6875000000000000000000000
(.stop 159 t03949 t03628)
(.left true 685443878173828125000000000
(.stop 95 t03957 t03632)
(.stop 127 t03958 t03632)))))
(.left false 687500000000000000000000000
(.right false 249000000000000000000000000
(.left true 817775726318359375000000000
(.right true 6875000000000000000000000
(.stop 159 t03950 t03621)
(.right true 23203125000000000000000000
(.stop 127 t03950 t03622)
(.stop 95 t03950 t03623)))
(.right true 6875000000000000000000000
(.stop 255 t03953 t03621)
(.right true 23203125000000000000000000
(.stop 127 t03953 t03622)
(.stop 95 t03953 t03623))))
(.left true 817775726318359375000000000
(.right true 6875000000000000000000000
(.stop 159 t03950 t03628)
(.stop 159 t03950 t03632))
(.left false 656250000000000000000000000
(.stop 255 t03951 t03631)
(.stop 159 t03952 t03631))))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.left true 817775726318359375000000000
(.stop 127 t03954 t03621)
(.stop 159 t03955 t03621))
(.left true 817775726318359375000000000
(.stop 159 t03954 t03625)
(.right true 23203125000000000000000000
(.stop 127 t03955 t03622)
(.stop 95 t03955 t03623))))
(.left true 817775726318359375000000000
(.stop 191 t03954 t03631)
(.right true 6875000000000000000000000
(.stop 159 t03955 t03628)
(.stop 159 t03955 t03632)))))))
(.left true 1046600341796875000000000000
(.right false 166000000000000000000000000
(.left false 687500000000000000000000000
(.right false 83000000000000000000000000
(.left true 966129302978515625000000000
(.right true 6875000000000000000000000
(.stop 255 t03959 t03601)
(.stop 191 t03959 t03643))
(.left false 656250000000000000000000000
(.stop 159 t03960 t03634)
(.stop 127 t03961 t03634)))
(.left true 966129302978515625000000000
(.right true 6875000000000000000000000
(.stop 255 t03959 t03607)
(.right true 23203125000000000000000000
(.stop 127 t03959 t03608)
(.stop 95 t03959 t03609)))
(.right true 6875000000000000000000000
(.stop 159 t03962 t03607)
(.stop 127 t03962 t03644))))
(.right false 83000000000000000000000000
(.left true 966129302978515625000000000
(.right true 6875000000000000000000000
(.stop 159 t03963 t03601)
(.stop 127 t03963 t03643))
(.right true 6875000000000000000000000
(.stop 127 t03964 t03601)
(.stop 127 t03964 t03643)))
(.left true 966129302978515625000000000
(.right true 6875000000000000000000000
(.stop 159 t03963 t03607)
(.stop 159 t03963 t03644))
(.right true 6875000000000000000000000
(.stop 127 t03964 t03607)
(.stop 127 t03964 t03644)))))
(.left false 687500000000000000000000000
(.right false 249000000000000000000000000
(.left true 966129302978515625000000000
(.right true 6875000000000000000000000
(.stop 191 t03959 t03621)
(.left false 656250000000000000000000000
(.stop 127 t03965 t03625)
(.stop 95 t03966 t03625)))
(.left false 656250000000000000000000000
(.stop 127 t03960 t03627)
(.stop 127 t03961 t03627)))
(.left true 966129302978515625000000000
(.left false 656250000000000000000000000
(.stop 159 t03965 t03631)
(.stop 127 t03966 t03631))
(.left false 656250000000000000000000000
(.stop 127 t03960 t03631)
(.stop 127 t03961 t03631))))
(.right false 249000000000000000000000000
(.left true 966129302978515625000000000
(.right true 6875000000000000000000000
(.stop 159 t03963 t03621)
(.stop 127 t03963 t03625))
(.right true 6875000000000000000000000
(.stop 127 t03964 t03621)
(.stop 127 t03964 t03625)))
(.left true 966129302978515625000000000
(.left false 718750000000000000000000000
(.stop 127 t03967 t03631)
(.stop 127 t03968 t03631))
(.stop 191 t03964 t03631)))))
(.left false 687500000000000000000000000
(.right false 166000000000000000000000000
(.left true 1131420135498046875000000000
(.right false 83000000000000000000000000
(.stop 127 t03969 t03634)
(.stop 127 t03969 t03635))
(.stop 95 t03970 t03637))
(.left true 1131420135498046875000000000
(.right false 249000000000000000000000000
(.stop 127 t03969 t03627)
(.stop 127 t03969 t03631))
(.stop 95 t03970 t03639)))
(.right false 166000000000000000000000000
(.left true 1131420135498046875000000000
(.right false 83000000000000000000000000
(.stop 127 t03971 t03634)
(.stop 127 t03971 t03635))
(.stop 95 t03972 t03637))
(.left true 1131420135498046875000000000
(.right false 249000000000000000000000000
(.stop 127 t03971 t03627)
(.stop 127 t03971 t03631))
(.stop 95 t03972 t03639)))))))
(.left false 625000000000000000000000000
(.left true 1624755859375000000000000000
(.left true 1413116455078125000000000000
(.left false 562500000000000000000000000
(.stop 63 t03973 t03706)
(.stop 63 t03974 t03706))
(.stop 47 t03975 t03706))
(.stop 47 t03976 t03706))
(.left true 1624755859375000000000000000
(.left true 1413116455078125000000000000
(.left false 687500000000000000000000000
(.stop 63 t03977 t03706)
(.stop 95 t03978 t03706))
(.stop 63 t03979 t03706))
(.stop 47 t03980 t03706))))
(.left true 3349609375000000000000000000
(.left false 625000000000000000000000000
(.left true 2681884765625000000000000000
(.stop 23 t03981 t03706)
(.stop 23 t03982 t03706))
(.left true 2681884765625000000000000000
(.stop 23 t03983 t03706)
(.stop 23 t03984 t03706)))
(.left false 625000000000000000000000000
(.left true 4119873046875000000000000000
(.stop 15 t03985 t03706)
(.stop 15 t03986 t03706))
(.left true 4119873046875000000000000000
(.stop 15 t03987 t03706)
(.stop 15 t03988 t03706)))))
(.left true 2109375000000000000000000000
(.left true 1220703125000000000000000000
(.left false 875000000000000000000000000
(.left true 889892578125000000000000000
(.right false 166000000000000000000000000
(.left true 749664306640625000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t03989 t03601)
(.stop 127 t03990 t03601))
(.left false 812500000000000000000000000
(.right true 23203125000000000000000000
(.stop 127 t03989 t03604)
(.stop 95 t03989 t03605))
(.stop 159 t03990 t03643)))
(.right true 6875000000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t03989 t03607)
(.stop 127 t03990 t03607))
(.right true 23203125000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t03989 t03608)
(.stop 127 t03990 t03608))
(.left false 812500000000000000000000000
(.stop 95 t03989 t03609)
(.stop 95 t03990 t03609)))))
(.right false 83000000000000000000000000
(.left false 812500000000000000000000000
(.right true 6875000000000000000000000
(.left true 817775726318359375000000000
(.stop 127 t03991 t03601)
(.stop 127 t03992 t03601))
(.right true 23203125000000000000000000
(.stop 159 t03993 t03604)
(.stop 95 t03993 t03605)))
(.right true 6875000000000000000000000
(.stop 159 t03994 t03601)
(.right true 23203125000000000000000000
(.stop 127 t03994 t03604)
(.stop 95 t03994 t03605))))
(.left false 812500000000000000000000000
(.right true 6875000000000000000000000
(.left true 817775726318359375000000000
(.stop 127 t03991 t03607)
(.stop 127 t03992 t03607))
(.right true 23203125000000000000000000
(.left true 817775726318359375000000000
(.stop 127 t03991 t03608)
(.stop 127 t03992 t03608))
(.stop 95 t03993 t03609)))
(.right true 6875000000000000000000000
(.stop 159 t03994 t03607)
(.right true 23203125000000000000000000
(.stop 159 t03994 t03608)
(.stop 95 t03994 t03609))))))
(.left true 749664306640625000000000000
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t03989 t03621)
(.stop 127 t03990 t03621))
(.left false 812500000000000000000000000
(.right true 23203125000000000000000000
(.stop 127 t03989 t03622)
(.stop 95 t03989 t03623))
(.right true 23203125000000000000000000
(.stop 127 t03990 t03622)
(.stop 95 t03990 t03623))))
(.left false 812500000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t03989 t03628)
(.stop 159 t03989 t03632))
(.stop 159 t03990 t03631)))
(.right false 249000000000000000000000000
(.left false 812500000000000000000000000
(.right true 6875000000000000000000000
(.stop 255 t03993 t03621)
(.right true 23203125000000000000000000
(.stop 159 t03993 t03622)
(.stop 127 t03993 t03623)))
(.right true 6875000000000000000000000
(.stop 159 t03994 t03621)
(.right true 23203125000000000000000000
(.stop 159 t03994 t03622)
(.stop 95 t03994 t03623))))
(.left false 812500000000000000000000000
(.left true 817775726318359375000000000
(.stop 159 t03991 t03631)
(.stop 159 t03992 t03631))
(.right true 6875000000000000000000000
(.stop 159 t03994 t03628)
(.left true 817775726318359375000000000
(.stop 127 t03995 t03632)
(.stop 127 t03996 t03632)))))))
(.right false 166000000000000000000000000
(.left true 1046600341796875000000000000
(.left false 812500000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 159 t03997 t03601)
(.left true 966129302978515625000000000
(.stop 127 t03998 t03643)
(.stop 95 t03999 t03643)))
(.right true 6875000000000000000000000
(.stop 159 t03997 t03607)
(.left true 966129302978515625000000000
(.stop 127 t03998 t03644)
(.stop 127 t03999 t03644))))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 159 t04000 t03601)
(.stop 127 t04000 t03643))
(.right true 6875000000000000000000000
(.stop 159 t04000 t03607)
(.right true 23203125000000000000000000
(.stop 127 t04000 t03608)
(.stop 95 t04000 t03609)))))
(.left false 812500000000000000000000000
(.right false 83000000000000000000000000
(.left true 1131420135498046875000000000
(.stop 127 t04001 t03634)
(.stop 95 t04002 t03634))
(.left true 1131420135498046875000000000
(.stop 127 t04001 t03635)
(.stop 95 t04002 t03635)))
(.right false 83000000000000000000000000
(.left true 1131420135498046875000000000
(.stop 127 t04003 t03634)
(.stop 95 t04004 t03634))
(.left true 1131420135498046875000000000
(.stop 127 t04003 t03635)
(.stop 95 t04004 t03635)))))
(.left true 1046600341796875000000000000
(.left false 812500000000000000000000000
(.right false 249000000000000000000000000
(.left true 966129302978515625000000000
(.right true 6875000000000000000000000
(.stop 127 t03998 t03621)
(.stop 127 t03998 t03625))
(.right true 6875000000000000000000000
(.stop 127 t03999 t03621)
(.stop 127 t03999 t03625)))
(.left true 966129302978515625000000000
(.stop 159 t03998 t03631)
(.stop 127 t03999 t03631)))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 159 t04000 t03621)
(.stop 159 t04000 t03625))
(.left true 966129302978515625000000000
(.stop 127 t04005 t03631)
(.stop 127 t04006 t03631))))
(.left false 812500000000000000000000000
(.right false 249000000000000000000000000
(.left true 1131420135498046875000000000
(.stop 127 t04001 t03627)
(.stop 95 t04002 t03627))
(.left true 1131420135498046875000000000
(.stop 127 t04001 t03631)
(.stop 95 t04002 t03631)))
(.right false 249000000000000000000000000
(.left true 1131420135498046875000000000
(.stop 95 t04003 t03627)
(.stop 95 t04004 t03627))
(.stop 159 t04007 t03631))))))
(.left true 889892578125000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.left true 749664306640625000000000000
(.right true 6875000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t04008 t03601)
(.stop 95 t04009 t03601))
(.right true 23203125000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t04008 t03604)
(.stop 95 t04009 t03604))
(.stop 127 t04010 t03605)))
(.right true 6875000000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t04011 t03601)
(.stop 127 t04012 t03601))
(.left false 937500000000000000000000000
(.right true 23203125000000000000000000
(.stop 127 t04011 t03604)
(.stop 95 t04011 t03605))
(.stop 127 t04012 t03643))))
(.left true 749664306640625000000000000
(.right true 6875000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t04008 t03607)
(.stop 95 t04009 t03607))
(.right true 23203125000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t04008 t03608)
(.stop 95 t04009 t03608))
(.left false 937500000000000000000000000
(.stop 95 t04008 t03609)
(.stop 95 t04009 t03609))))
(.right true 6875000000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t04011 t03607)
(.stop 127 t04012 t03607))
(.left false 937500000000000000000000000
(.right true 23203125000000000000000000
(.stop 127 t04011 t03608)
(.stop 95 t04011 t03609))
(.right true 23203125000000000000000000
(.stop 127 t04012 t03608)
(.stop 95 t04012 t03609))))))
(.right false 249000000000000000000000000
(.left true 749664306640625000000000000
(.right true 6875000000000000000000000
(.stop 255 t04010 t03621)
(.right true 23203125000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t04008 t03622)
(.stop 95 t04009 t03622))
(.left false 937500000000000000000000000
(.stop 95 t04008 t03623)
(.stop 95 t04009 t03623))))
(.left false 937500000000000000000000000
(.right true 6875000000000000000000000
(.stop 159 t04011 t03621)
(.right true 23203125000000000000000000
(.stop 127 t04011 t03622)
(.stop 95 t04011 t03623)))
(.right true 6875000000000000000000000
(.stop 127 t04012 t03621)
(.right true 23203125000000000000000000
(.stop 127 t04012 t03622)
(.stop 95 t04012 t03623)))))
(.left true 749664306640625000000000000
(.left false 937500000000000000000000000
(.stop 127 t04008 t03631)
(.stop 127 t04009 t03631))
(.left false 937500000000000000000000000
(.right true 6875000000000000000000000
(.stop 159 t04011 t03628)
(.stop 159 t04011 t03632))
(.stop 159 t04012 t03631)))))
(.right false 166000000000000000000000000
(.left true 1046600341796875000000000000
(.left false 937500000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t04013 t03601)
(.stop 127 t04013 t03643))
(.right true 6875000000000000000000000
(.stop 127 t04013 t03607)
(.right true 23203125000000000000000000
(.stop 127 t04013 t03608)
(.stop 95 t04013 t03609))))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t04014 t03601)
(.stop 127 t04014 t03643))
(.right true 6875000000000000000000000
(.stop 127 t04014 t03607)
(.right true 23203125000000000000000000
(.stop 95 t04014 t03608)
(.stop 95 t04014 t03609)))))
(.left false 937500000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t04015 t03601)
(.stop 95 t04015 t03643))
(.right true 6875000000000000000000000
(.stop 127 t04015 t03607)
(.stop 95 t04015 t03644)))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t04016 t03601)
(.stop 95 t04016 t03643))
(.right true 6875000000000000000000000
(.stop 95 t04016 t03607)
(.stop 95 t04016 t03644)))))
(.left true 1046600341796875000000000000
(.left false 937500000000000000000000000
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t04013 t03621)
(.stop 127 t04013 t03625))
(.left true 966129302978515625000000000
(.stop 127 t04017 t03631)
(.stop 127 t04018 t03631)))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t04014 t03621)
(.stop 127 t04014 t03625))
(.stop 159 t04014 t03631)))
(.left false 937500000000000000000000000
(.right false 249000000000000000000000000
(.left true 1131420135498046875000000000
(.stop 95 t04019 t03627)
(.stop 95 t04020 t03627))
(.stop 127 t04015 t03631))
(.right false 249000000000000000000000000
(.stop 127 t04016 t03627)
(.stop 127 t04016 t03631)))))))
(.left false 875000000000000000000000000
(.left true 1624755859375000000000000000
(.left true 1413116455078125000000000000
(.left false 812500000000000000000000000
(.right false 166000000000000000000000000
(.stop 63 t04021 t03637)
(.stop 63 t04021 t03639))
(.right false 166000000000000000000000000
(.stop 63 t04022 t03637)
(.stop 95 t04022 t03639)))
(.left false 812500000000000000000000000
(.stop 47 t04023 t03706)
(.stop 47 t04024 t03706)))
(.left true 1856536865234375000000000000
(.stop 47 t04025 t03706)
(.stop 31 t04026 t03706)))
(.left true 1624755859375000000000000000
(.left false 937500000000000000000000000
(.left true 1413116455078125000000000000
(.right false 166000000000000000000000000
(.stop 95 t04027 t03637)
(.stop 95 t04027 t03639))
(.stop 47 t04028 t03706))
(.left true 1413116455078125000000000000
(.right false 166000000000000000000000000
(.stop 95 t04029 t03637)
(.stop 95 t04029 t03639))
(.stop 47 t04030 t03706)))
(.left false 937500000000000000000000000
(.stop 47 t04031 t03706)
(.stop 47 t04032 t03706)))))
(.left true 3349609375000000000000000000
(.left false 875000000000000000000000000
(.left true 2681884765625000000000000000
(.stop 31 t04033 t03706)
(.stop 23 t04034 t03706))
(.left true 2681884765625000000000000000
(.left false 937500000000000000000000000
(.stop 23 t04035 t03706)
(.stop 23 t04036 t03706))
(.stop 31 t04037 t03706)))
(.left false 875000000000000000000000000
(.left true 4119873046875000000000000000
(.stop 15 t04038 t03706)
(.stop 15 t04039 t03706))
(.left true 4119873046875000000000000000
(.stop 23 t04040 t03706)
(.left false 937500000000000000000000000
(.stop 11 t04041 t03706)
(.stop 15 t04042 t03706)))))))))

theorem tree00_ok : Route.test 92 359 61303724755211 tree00 x0 y0 = true := by
  decide +kernel

theorem proved (h : row ∈ pairs) : Packed.Proved (valid_wide row.band) (valid_narrow row.band)
    (pairForm row h) 92 359 row.intermediate := by
  intro i j hi hj
  have ha : i = false := hi.resolve_right (by norm_num [wide,row,Band.L])
  have hb : j = false := hj.resolve_right (by norm_num [narrow,row,Band.L])
  subst i j
  exact Route.sound (gx_ok h) (gy_ok h) x0_ok y0_ok tree00_ok

end Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R011
