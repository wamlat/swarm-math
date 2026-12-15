import Subthree.CheckedTree
import Subthree.Sides.Part054
import Subthree.Sides.Part055
import Subthree.Sides.Part096
import Subthree.Sides.Part097
import Subthree.Sides.Part098

/-! All 848 leaves for one intermediate bound. -/
noncomputable section
namespace Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R018
open Curve Tables Kernel

set_option maxHeartbeats 1500000000
set_option maxRecDepth 100000

def row : PairRow := ⟨.b0,11,0,-23,80188879,56427910520396⟩
theorem member : row ∈ pairs := by decide +kernel
def gx : Grid := ⟨220,92,0,230⟩
def gy : Grid := ⟨0,92,0,0⟩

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

def t06638 : Card gx false := ⟨Group096.side06638,Group096.side06638_sound⟩
def t01957 : Card gy true := ⟨Group054.side01957,Group054.side01957_sound⟩
def t06639 : Card gx false := ⟨Group096.side06639,Group096.side06639_sound⟩
def t01960 : Card gy true := ⟨Group054.side01960,Group054.side01960_sound⟩
def t01964 : Card gy true := ⟨Group054.side01964,Group054.side01964_sound⟩
def t01965 : Card gy true := ⟨Group054.side01965,Group054.side01965_sound⟩
def t06640 : Card gx false := ⟨Group096.side06640,Group096.side06640_sound⟩
def t01966 : Card gy true := ⟨Group054.side01966,Group054.side01966_sound⟩
def t06641 : Card gx false := ⟨Group096.side06641,Group096.side06641_sound⟩
def t06642 : Card gx false := ⟨Group096.side06642,Group096.side06642_sound⟩
def t02012 : Card gy true := ⟨Group055.side02012,Group055.side02012_sound⟩
def t06643 : Card gx false := ⟨Group096.side06643,Group096.side06643_sound⟩
def t06644 : Card gx false := ⟨Group096.side06644,Group096.side06644_sound⟩
def t01972 : Card gy true := ⟨Group054.side01972,Group054.side01972_sound⟩
def t01979 : Card gy true := ⟨Group055.side01979,Group055.side01979_sound⟩
def t06645 : Card gx false := ⟨Group096.side06645,Group096.side06645_sound⟩
def t01976 : Card gy true := ⟨Group055.side01976,Group055.side01976_sound⟩
def t06646 : Card gx false := ⟨Group096.side06646,Group096.side06646_sound⟩
def t06647 : Card gx false := ⟨Group096.side06647,Group096.side06647_sound⟩
def t01984 : Card gy true := ⟨Group055.side01984,Group055.side01984_sound⟩
def t06648 : Card gx false := ⟨Group096.side06648,Group096.side06648_sound⟩
def t06649 : Card gx false := ⟨Group096.side06649,Group096.side06649_sound⟩
def t06650 : Card gx false := ⟨Group096.side06650,Group096.side06650_sound⟩
def t06651 : Card gx false := ⟨Group096.side06651,Group096.side06651_sound⟩
def t01989 : Card gy true := ⟨Group055.side01989,Group055.side01989_sound⟩
def t01991 : Card gy true := ⟨Group055.side01991,Group055.side01991_sound⟩
def t06652 : Card gx false := ⟨Group096.side06652,Group096.side06652_sound⟩
def t06653 : Card gx false := ⟨Group096.side06653,Group096.side06653_sound⟩
def t06654 : Card gx false := ⟨Group096.side06654,Group096.side06654_sound⟩
def t01998 : Card gy true := ⟨Group055.side01998,Group055.side01998_sound⟩
def t06655 : Card gx false := ⟨Group096.side06655,Group096.side06655_sound⟩
def t06656 : Card gx false := ⟨Group096.side06656,Group096.side06656_sound⟩
def t06657 : Card gx false := ⟨Group096.side06657,Group096.side06657_sound⟩
def t06658 : Card gx false := ⟨Group096.side06658,Group096.side06658_sound⟩
def t01973 : Card gy true := ⟨Group055.side01973,Group055.side01973_sound⟩
def t01974 : Card gy true := ⟨Group055.side01974,Group055.side01974_sound⟩
def t06659 : Card gx false := ⟨Group096.side06659,Group096.side06659_sound⟩
def t06660 : Card gx false := ⟨Group096.side06660,Group096.side06660_sound⟩
def t01981 : Card gy true := ⟨Group055.side01981,Group055.side01981_sound⟩
def t01985 : Card gy true := ⟨Group055.side01985,Group055.side01985_sound⟩
def t06661 : Card gx false := ⟨Group096.side06661,Group096.side06661_sound⟩
def t02011 : Card gy true := ⟨Group055.side02011,Group055.side02011_sound⟩
def t02016 : Card gy true := ⟨Group055.side02016,Group055.side02016_sound⟩
def t06662 : Card gx false := ⟨Group096.side06662,Group096.side06662_sound⟩
def t06663 : Card gx false := ⟨Group096.side06663,Group096.side06663_sound⟩
def t06664 : Card gx false := ⟨Group096.side06664,Group096.side06664_sound⟩
def t06665 : Card gx false := ⟨Group096.side06665,Group096.side06665_sound⟩
def t06666 : Card gx false := ⟨Group096.side06666,Group096.side06666_sound⟩
def t06667 : Card gx false := ⟨Group096.side06667,Group096.side06667_sound⟩
def t06668 : Card gx false := ⟨Group096.side06668,Group096.side06668_sound⟩
def t06669 : Card gx false := ⟨Group096.side06669,Group096.side06669_sound⟩
def t06670 : Card gx false := ⟨Group096.side06670,Group096.side06670_sound⟩
def t06671 : Card gx false := ⟨Group096.side06671,Group096.side06671_sound⟩
def t06672 : Card gx false := ⟨Group096.side06672,Group096.side06672_sound⟩
def t06673 : Card gx false := ⟨Group096.side06673,Group096.side06673_sound⟩
def t06674 : Card gx false := ⟨Group096.side06674,Group096.side06674_sound⟩
def t06675 : Card gx false := ⟨Group096.side06675,Group096.side06675_sound⟩
def t06676 : Card gx false := ⟨Group096.side06676,Group096.side06676_sound⟩
def t06677 : Card gx false := ⟨Group096.side06677,Group096.side06677_sound⟩
def t06678 : Card gx false := ⟨Group096.side06678,Group096.side06678_sound⟩
def t06679 : Card gx false := ⟨Group096.side06679,Group096.side06679_sound⟩
def t06680 : Card gx false := ⟨Group096.side06680,Group096.side06680_sound⟩
def t06681 : Card gx false := ⟨Group096.side06681,Group096.side06681_sound⟩
def t06682 : Card gx false := ⟨Group096.side06682,Group096.side06682_sound⟩
def t06683 : Card gx false := ⟨Group096.side06683,Group096.side06683_sound⟩
def t06684 : Card gx false := ⟨Group096.side06684,Group096.side06684_sound⟩
def t06685 : Card gx false := ⟨Group096.side06685,Group096.side06685_sound⟩
def t06686 : Card gx false := ⟨Group096.side06686,Group096.side06686_sound⟩
def t06687 : Card gx false := ⟨Group096.side06687,Group096.side06687_sound⟩
def t06688 : Card gx false := ⟨Group096.side06688,Group096.side06688_sound⟩
def t06689 : Card gx false := ⟨Group096.side06689,Group096.side06689_sound⟩
def t06690 : Card gx false := ⟨Group096.side06690,Group096.side06690_sound⟩
def t06691 : Card gx false := ⟨Group096.side06691,Group096.side06691_sound⟩
def t06692 : Card gx false := ⟨Group096.side06692,Group096.side06692_sound⟩
def t06693 : Card gx false := ⟨Group096.side06693,Group096.side06693_sound⟩
def t06694 : Card gx false := ⟨Group096.side06694,Group096.side06694_sound⟩
def t06695 : Card gx false := ⟨Group096.side06695,Group096.side06695_sound⟩
def t06696 : Card gx false := ⟨Group096.side06696,Group096.side06696_sound⟩
def t06697 : Card gx false := ⟨Group096.side06697,Group096.side06697_sound⟩
def t06698 : Card gx false := ⟨Group096.side06698,Group096.side06698_sound⟩
def t06699 : Card gx false := ⟨Group096.side06699,Group096.side06699_sound⟩
def t06700 : Card gx false := ⟨Group096.side06700,Group096.side06700_sound⟩
def t06701 : Card gx false := ⟨Group096.side06701,Group096.side06701_sound⟩
def t06702 : Card gx false := ⟨Group096.side06702,Group096.side06702_sound⟩
def t06703 : Card gx false := ⟨Group096.side06703,Group096.side06703_sound⟩
def t06704 : Card gx false := ⟨Group096.side06704,Group096.side06704_sound⟩
def t06705 : Card gx false := ⟨Group096.side06705,Group096.side06705_sound⟩
def t06706 : Card gx false := ⟨Group096.side06706,Group096.side06706_sound⟩
def t06707 : Card gx false := ⟨Group096.side06707,Group096.side06707_sound⟩
def t06708 : Card gx false := ⟨Group096.side06708,Group096.side06708_sound⟩
def t06709 : Card gx false := ⟨Group096.side06709,Group096.side06709_sound⟩
def t06710 : Card gx false := ⟨Group096.side06710,Group096.side06710_sound⟩
def t06711 : Card gx false := ⟨Group096.side06711,Group096.side06711_sound⟩
def t06712 : Card gx false := ⟨Group096.side06712,Group096.side06712_sound⟩
def t06713 : Card gx false := ⟨Group096.side06713,Group096.side06713_sound⟩
def t06714 : Card gx false := ⟨Group096.side06714,Group096.side06714_sound⟩
def t06715 : Card gx false := ⟨Group096.side06715,Group096.side06715_sound⟩
def t06716 : Card gx false := ⟨Group096.side06716,Group096.side06716_sound⟩
def t06717 : Card gx false := ⟨Group096.side06717,Group096.side06717_sound⟩
def t06718 : Card gx false := ⟨Group096.side06718,Group096.side06718_sound⟩
def t06719 : Card gx false := ⟨Group096.side06719,Group096.side06719_sound⟩
def t06720 : Card gx false := ⟨Group096.side06720,Group096.side06720_sound⟩
def t06721 : Card gx false := ⟨Group096.side06721,Group096.side06721_sound⟩
def t06722 : Card gx false := ⟨Group096.side06722,Group096.side06722_sound⟩
def t06723 : Card gx false := ⟨Group096.side06723,Group096.side06723_sound⟩
def t06724 : Card gx false := ⟨Group096.side06724,Group096.side06724_sound⟩
def t06725 : Card gx false := ⟨Group096.side06725,Group096.side06725_sound⟩
def t06726 : Card gx false := ⟨Group096.side06726,Group096.side06726_sound⟩
def t06727 : Card gx false := ⟨Group096.side06727,Group096.side06727_sound⟩
def t06728 : Card gx false := ⟨Group096.side06728,Group096.side06728_sound⟩
def t06729 : Card gx false := ⟨Group096.side06729,Group096.side06729_sound⟩
def t06730 : Card gx false := ⟨Group096.side06730,Group096.side06730_sound⟩
def t06731 : Card gx false := ⟨Group096.side06731,Group096.side06731_sound⟩
def t06732 : Card gx false := ⟨Group096.side06732,Group096.side06732_sound⟩
def t06733 : Card gx false := ⟨Group096.side06733,Group096.side06733_sound⟩
def t06734 : Card gx false := ⟨Group096.side06734,Group096.side06734_sound⟩
def t06735 : Card gx false := ⟨Group096.side06735,Group096.side06735_sound⟩
def t06736 : Card gx false := ⟨Group096.side06736,Group096.side06736_sound⟩
def t06737 : Card gx false := ⟨Group096.side06737,Group096.side06737_sound⟩
def t06738 : Card gx false := ⟨Group097.side06738,Group097.side06738_sound⟩
def t06739 : Card gx false := ⟨Group097.side06739,Group097.side06739_sound⟩
def t06740 : Card gx false := ⟨Group097.side06740,Group097.side06740_sound⟩
def t06741 : Card gx false := ⟨Group097.side06741,Group097.side06741_sound⟩
def t06742 : Card gx false := ⟨Group097.side06742,Group097.side06742_sound⟩
def t06743 : Card gx false := ⟨Group097.side06743,Group097.side06743_sound⟩
def t06744 : Card gx false := ⟨Group097.side06744,Group097.side06744_sound⟩
def t06745 : Card gx false := ⟨Group097.side06745,Group097.side06745_sound⟩
def t06746 : Card gx false := ⟨Group097.side06746,Group097.side06746_sound⟩
def t06747 : Card gx false := ⟨Group097.side06747,Group097.side06747_sound⟩
def t06748 : Card gx false := ⟨Group097.side06748,Group097.side06748_sound⟩
def t06749 : Card gx false := ⟨Group097.side06749,Group097.side06749_sound⟩
def t06750 : Card gx false := ⟨Group097.side06750,Group097.side06750_sound⟩
def t06751 : Card gx false := ⟨Group097.side06751,Group097.side06751_sound⟩
def t06752 : Card gx false := ⟨Group097.side06752,Group097.side06752_sound⟩
def t06753 : Card gx false := ⟨Group097.side06753,Group097.side06753_sound⟩
def t06754 : Card gx false := ⟨Group097.side06754,Group097.side06754_sound⟩
def t06755 : Card gx false := ⟨Group097.side06755,Group097.side06755_sound⟩
def t06756 : Card gx false := ⟨Group097.side06756,Group097.side06756_sound⟩
def t06757 : Card gx false := ⟨Group097.side06757,Group097.side06757_sound⟩
def t06758 : Card gx false := ⟨Group097.side06758,Group097.side06758_sound⟩
def t06759 : Card gx false := ⟨Group097.side06759,Group097.side06759_sound⟩
def t06760 : Card gx false := ⟨Group097.side06760,Group097.side06760_sound⟩
def t06761 : Card gx false := ⟨Group097.side06761,Group097.side06761_sound⟩
def t06762 : Card gx false := ⟨Group097.side06762,Group097.side06762_sound⟩
def t06763 : Card gx false := ⟨Group097.side06763,Group097.side06763_sound⟩
def t06764 : Card gx false := ⟨Group097.side06764,Group097.side06764_sound⟩
def t06765 : Card gx false := ⟨Group097.side06765,Group097.side06765_sound⟩
def t06766 : Card gx false := ⟨Group097.side06766,Group097.side06766_sound⟩
def t06767 : Card gx false := ⟨Group097.side06767,Group097.side06767_sound⟩
def t06768 : Card gx false := ⟨Group097.side06768,Group097.side06768_sound⟩
def t06769 : Card gx false := ⟨Group097.side06769,Group097.side06769_sound⟩
def t06770 : Card gx false := ⟨Group097.side06770,Group097.side06770_sound⟩
def t06771 : Card gx false := ⟨Group097.side06771,Group097.side06771_sound⟩
def t06772 : Card gx false := ⟨Group097.side06772,Group097.side06772_sound⟩
def t06773 : Card gx false := ⟨Group097.side06773,Group097.side06773_sound⟩
def t06774 : Card gx false := ⟨Group097.side06774,Group097.side06774_sound⟩
def t06775 : Card gx false := ⟨Group097.side06775,Group097.side06775_sound⟩
def t06776 : Card gx false := ⟨Group097.side06776,Group097.side06776_sound⟩
def t06777 : Card gx false := ⟨Group097.side06777,Group097.side06777_sound⟩
def t06778 : Card gx false := ⟨Group097.side06778,Group097.side06778_sound⟩
def t06779 : Card gx false := ⟨Group097.side06779,Group097.side06779_sound⟩
def t06780 : Card gx false := ⟨Group097.side06780,Group097.side06780_sound⟩
def t06781 : Card gx false := ⟨Group097.side06781,Group097.side06781_sound⟩
def t06782 : Card gx false := ⟨Group097.side06782,Group097.side06782_sound⟩
def t06783 : Card gx false := ⟨Group097.side06783,Group097.side06783_sound⟩
def t06784 : Card gx false := ⟨Group097.side06784,Group097.side06784_sound⟩
def t06785 : Card gx false := ⟨Group097.side06785,Group097.side06785_sound⟩
def t06786 : Card gx false := ⟨Group097.side06786,Group097.side06786_sound⟩
def t06787 : Card gx false := ⟨Group097.side06787,Group097.side06787_sound⟩
def t06788 : Card gx false := ⟨Group097.side06788,Group097.side06788_sound⟩
def t06789 : Card gx false := ⟨Group097.side06789,Group097.side06789_sound⟩
def t06790 : Card gx false := ⟨Group097.side06790,Group097.side06790_sound⟩
def t06791 : Card gx false := ⟨Group097.side06791,Group097.side06791_sound⟩
def t06792 : Card gx false := ⟨Group097.side06792,Group097.side06792_sound⟩
def t06793 : Card gx false := ⟨Group097.side06793,Group097.side06793_sound⟩
def t06794 : Card gx false := ⟨Group097.side06794,Group097.side06794_sound⟩
def t06795 : Card gx false := ⟨Group097.side06795,Group097.side06795_sound⟩
def t06796 : Card gx false := ⟨Group097.side06796,Group097.side06796_sound⟩
def t06797 : Card gx false := ⟨Group097.side06797,Group097.side06797_sound⟩
def t06798 : Card gx false := ⟨Group097.side06798,Group097.side06798_sound⟩
def t06799 : Card gx false := ⟨Group097.side06799,Group097.side06799_sound⟩
def t06800 : Card gx false := ⟨Group097.side06800,Group097.side06800_sound⟩
def t06801 : Card gx false := ⟨Group097.side06801,Group097.side06801_sound⟩
def t06802 : Card gx false := ⟨Group097.side06802,Group097.side06802_sound⟩
def t06803 : Card gx false := ⟨Group097.side06803,Group097.side06803_sound⟩
def t06804 : Card gx false := ⟨Group097.side06804,Group097.side06804_sound⟩
def t06805 : Card gx false := ⟨Group097.side06805,Group097.side06805_sound⟩
def t06806 : Card gx false := ⟨Group097.side06806,Group097.side06806_sound⟩
def t06807 : Card gx false := ⟨Group097.side06807,Group097.side06807_sound⟩
def t06808 : Card gx false := ⟨Group097.side06808,Group097.side06808_sound⟩
def t06809 : Card gx false := ⟨Group097.side06809,Group097.side06809_sound⟩
def t06810 : Card gx false := ⟨Group097.side06810,Group097.side06810_sound⟩
def t06811 : Card gx false := ⟨Group097.side06811,Group097.side06811_sound⟩
def t06812 : Card gx false := ⟨Group097.side06812,Group097.side06812_sound⟩
def t06813 : Card gx false := ⟨Group097.side06813,Group097.side06813_sound⟩
def t06814 : Card gx false := ⟨Group097.side06814,Group097.side06814_sound⟩
def t06815 : Card gx false := ⟨Group097.side06815,Group097.side06815_sound⟩
def t06816 : Card gx false := ⟨Group097.side06816,Group097.side06816_sound⟩
def t06817 : Card gx false := ⟨Group097.side06817,Group097.side06817_sound⟩
def t06818 : Card gx false := ⟨Group097.side06818,Group097.side06818_sound⟩
def t06819 : Card gx false := ⟨Group097.side06819,Group097.side06819_sound⟩
def t06820 : Card gx false := ⟨Group097.side06820,Group097.side06820_sound⟩
def t06821 : Card gx false := ⟨Group097.side06821,Group097.side06821_sound⟩
def t06822 : Card gx false := ⟨Group097.side06822,Group097.side06822_sound⟩
def t06823 : Card gx false := ⟨Group097.side06823,Group097.side06823_sound⟩
def t06824 : Card gx false := ⟨Group097.side06824,Group097.side06824_sound⟩
def t06825 : Card gx false := ⟨Group097.side06825,Group097.side06825_sound⟩
def t06826 : Card gx false := ⟨Group097.side06826,Group097.side06826_sound⟩
def t06827 : Card gx false := ⟨Group097.side06827,Group097.side06827_sound⟩
def t06828 : Card gx false := ⟨Group097.side06828,Group097.side06828_sound⟩
def t06829 : Card gx false := ⟨Group097.side06829,Group097.side06829_sound⟩
def t06830 : Card gx false := ⟨Group097.side06830,Group097.side06830_sound⟩
def t06831 : Card gx false := ⟨Group097.side06831,Group097.side06831_sound⟩
def t06832 : Card gx false := ⟨Group097.side06832,Group097.side06832_sound⟩
def t06833 : Card gx false := ⟨Group097.side06833,Group097.side06833_sound⟩
def t06834 : Card gx false := ⟨Group097.side06834,Group097.side06834_sound⟩
def t06835 : Card gx false := ⟨Group097.side06835,Group097.side06835_sound⟩
def t06836 : Card gx false := ⟨Group097.side06836,Group097.side06836_sound⟩
def t06837 : Card gx false := ⟨Group097.side06837,Group097.side06837_sound⟩
def t06838 : Card gx false := ⟨Group097.side06838,Group097.side06838_sound⟩
def t06839 : Card gx false := ⟨Group097.side06839,Group097.side06839_sound⟩
def t06840 : Card gx false := ⟨Group097.side06840,Group097.side06840_sound⟩
def t06841 : Card gx false := ⟨Group097.side06841,Group097.side06841_sound⟩
def t06842 : Card gx false := ⟨Group097.side06842,Group097.side06842_sound⟩
def t06843 : Card gx false := ⟨Group097.side06843,Group097.side06843_sound⟩
def t06844 : Card gx false := ⟨Group097.side06844,Group097.side06844_sound⟩
def t06845 : Card gx false := ⟨Group097.side06845,Group097.side06845_sound⟩
def t06846 : Card gx false := ⟨Group097.side06846,Group097.side06846_sound⟩
def t06847 : Card gx false := ⟨Group097.side06847,Group097.side06847_sound⟩
def t06848 : Card gx false := ⟨Group097.side06848,Group097.side06848_sound⟩
def t06849 : Card gx false := ⟨Group097.side06849,Group097.side06849_sound⟩
def t06850 : Card gx false := ⟨Group097.side06850,Group097.side06850_sound⟩
def t06851 : Card gx false := ⟨Group097.side06851,Group097.side06851_sound⟩
def t06852 : Card gx false := ⟨Group097.side06852,Group097.side06852_sound⟩
def t06853 : Card gx false := ⟨Group097.side06853,Group097.side06853_sound⟩
def t06854 : Card gx false := ⟨Group097.side06854,Group097.side06854_sound⟩
def t06855 : Card gx false := ⟨Group097.side06855,Group097.side06855_sound⟩
def t06856 : Card gx false := ⟨Group097.side06856,Group097.side06856_sound⟩
def t06857 : Card gx false := ⟨Group097.side06857,Group097.side06857_sound⟩
def t06858 : Card gx false := ⟨Group097.side06858,Group097.side06858_sound⟩
def t06859 : Card gx false := ⟨Group097.side06859,Group097.side06859_sound⟩
def t06860 : Card gx false := ⟨Group097.side06860,Group097.side06860_sound⟩
def t06861 : Card gx false := ⟨Group097.side06861,Group097.side06861_sound⟩
def t06862 : Card gx false := ⟨Group097.side06862,Group097.side06862_sound⟩
def t06863 : Card gx false := ⟨Group097.side06863,Group097.side06863_sound⟩
def t06864 : Card gx false := ⟨Group097.side06864,Group097.side06864_sound⟩
def t06865 : Card gx false := ⟨Group097.side06865,Group097.side06865_sound⟩
def t06866 : Card gx false := ⟨Group097.side06866,Group097.side06866_sound⟩
def t06867 : Card gx false := ⟨Group097.side06867,Group097.side06867_sound⟩
def t06868 : Card gx false := ⟨Group097.side06868,Group097.side06868_sound⟩
def t06869 : Card gx false := ⟨Group097.side06869,Group097.side06869_sound⟩
def t06870 : Card gx false := ⟨Group097.side06870,Group097.side06870_sound⟩
def t06871 : Card gx false := ⟨Group097.side06871,Group097.side06871_sound⟩
def t06872 : Card gx false := ⟨Group097.side06872,Group097.side06872_sound⟩
def t06873 : Card gx false := ⟨Group097.side06873,Group097.side06873_sound⟩
def t06874 : Card gx false := ⟨Group097.side06874,Group097.side06874_sound⟩
def t06875 : Card gx false := ⟨Group097.side06875,Group097.side06875_sound⟩
def t06876 : Card gx false := ⟨Group097.side06876,Group097.side06876_sound⟩
def t06877 : Card gx false := ⟨Group097.side06877,Group097.side06877_sound⟩
def t06878 : Card gx false := ⟨Group097.side06878,Group097.side06878_sound⟩
def t06879 : Card gx false := ⟨Group097.side06879,Group097.side06879_sound⟩
def t06880 : Card gx false := ⟨Group097.side06880,Group097.side06880_sound⟩
def t06881 : Card gx false := ⟨Group098.side06881,Group098.side06881_sound⟩
def t06882 : Card gx false := ⟨Group098.side06882,Group098.side06882_sound⟩
def t06883 : Card gx false := ⟨Group098.side06883,Group098.side06883_sound⟩
def t06884 : Card gx false := ⟨Group098.side06884,Group098.side06884_sound⟩
def t06885 : Card gx false := ⟨Group098.side06885,Group098.side06885_sound⟩
def t06886 : Card gx false := ⟨Group098.side06886,Group098.side06886_sound⟩
def t06887 : Card gx false := ⟨Group098.side06887,Group098.side06887_sound⟩
def t06888 : Card gx false := ⟨Group098.side06888,Group098.side06888_sound⟩
def t06889 : Card gx false := ⟨Group098.side06889,Group098.side06889_sound⟩
def t06890 : Card gx false := ⟨Group098.side06890,Group098.side06890_sound⟩
def t06891 : Card gx false := ⟨Group098.side06891,Group098.side06891_sound⟩
def t06892 : Card gx false := ⟨Group098.side06892,Group098.side06892_sound⟩
def t06893 : Card gx false := ⟨Group098.side06893,Group098.side06893_sound⟩
def t06894 : Card gx false := ⟨Group098.side06894,Group098.side06894_sound⟩
def t06895 : Card gx false := ⟨Group098.side06895,Group098.side06895_sound⟩
def t06896 : Card gx false := ⟨Group098.side06896,Group098.side06896_sound⟩
def t06897 : Card gx false := ⟨Group098.side06897,Group098.side06897_sound⟩
def t06898 : Card gx false := ⟨Group098.side06898,Group098.side06898_sound⟩
def t06899 : Card gx false := ⟨Group098.side06899,Group098.side06899_sound⟩
def t06900 : Card gx false := ⟨Group098.side06900,Group098.side06900_sound⟩
def t06901 : Card gx false := ⟨Group098.side06901,Group098.side06901_sound⟩
def t06902 : Card gx false := ⟨Group098.side06902,Group098.side06902_sound⟩
def t06903 : Card gx false := ⟨Group098.side06903,Group098.side06903_sound⟩
def t06904 : Card gx false := ⟨Group098.side06904,Group098.side06904_sound⟩
def t06905 : Card gx false := ⟨Group098.side06905,Group098.side06905_sound⟩
def t06906 : Card gx false := ⟨Group098.side06906,Group098.side06906_sound⟩
def t06907 : Card gx false := ⟨Group098.side06907,Group098.side06907_sound⟩
def t06908 : Card gx false := ⟨Group098.side06908,Group098.side06908_sound⟩
def t06909 : Card gx false := ⟨Group098.side06909,Group098.side06909_sound⟩
def t06910 : Card gx false := ⟨Group098.side06910,Group098.side06910_sound⟩
def t06911 : Card gx false := ⟨Group098.side06911,Group098.side06911_sound⟩
def t06912 : Card gx false := ⟨Group098.side06912,Group098.side06912_sound⟩
def t06913 : Card gx false := ⟨Group098.side06913,Group098.side06913_sound⟩
def t06914 : Card gx false := ⟨Group098.side06914,Group098.side06914_sound⟩
def t06915 : Card gx false := ⟨Group098.side06915,Group098.side06915_sound⟩
def t06916 : Card gx false := ⟨Group098.side06916,Group098.side06916_sound⟩
def t06917 : Card gx false := ⟨Group098.side06917,Group098.side06917_sound⟩
def t06918 : Card gx false := ⟨Group098.side06918,Group098.side06918_sound⟩
def t06919 : Card gx false := ⟨Group098.side06919,Group098.side06919_sound⟩
def t06920 : Card gx false := ⟨Group098.side06920,Group098.side06920_sound⟩
def t06921 : Card gx false := ⟨Group098.side06921,Group098.side06921_sound⟩
def t06922 : Card gx false := ⟨Group098.side06922,Group098.side06922_sound⟩
def t06923 : Card gx false := ⟨Group098.side06923,Group098.side06923_sound⟩
def t06924 : Card gx false := ⟨Group098.side06924,Group098.side06924_sound⟩
def t06925 : Card gx false := ⟨Group098.side06925,Group098.side06925_sound⟩
def t06926 : Card gx false := ⟨Group098.side06926,Group098.side06926_sound⟩
def t06927 : Card gx false := ⟨Group098.side06927,Group098.side06927_sound⟩
def t06928 : Card gx false := ⟨Group098.side06928,Group098.side06928_sound⟩
def t06929 : Card gx false := ⟨Group098.side06929,Group098.side06929_sound⟩
def t06930 : Card gx false := ⟨Group098.side06930,Group098.side06930_sound⟩
def t06931 : Card gx false := ⟨Group098.side06931,Group098.side06931_sound⟩
def t06932 : Card gx false := ⟨Group098.side06932,Group098.side06932_sound⟩
def t06933 : Card gx false := ⟨Group098.side06933,Group098.side06933_sound⟩
def t06934 : Card gx false := ⟨Group098.side06934,Group098.side06934_sound⟩
def t06935 : Card gx false := ⟨Group098.side06935,Group098.side06935_sound⟩
def t06936 : Card gx false := ⟨Group098.side06936,Group098.side06936_sound⟩
def t06937 : Card gx false := ⟨Group098.side06937,Group098.side06937_sound⟩
def t06938 : Card gx false := ⟨Group098.side06938,Group098.side06938_sound⟩
def t06939 : Card gx false := ⟨Group098.side06939,Group098.side06939_sound⟩
def t06940 : Card gx false := ⟨Group098.side06940,Group098.side06940_sound⟩
def t06941 : Card gx false := ⟨Group098.side06941,Group098.side06941_sound⟩
def t06942 : Card gx false := ⟨Group098.side06942,Group098.side06942_sound⟩
def t06943 : Card gx false := ⟨Group098.side06943,Group098.side06943_sound⟩
def t06944 : Card gx false := ⟨Group098.side06944,Group098.side06944_sound⟩
def t06945 : Card gx false := ⟨Group098.side06945,Group098.side06945_sound⟩
def t06946 : Card gx false := ⟨Group098.side06946,Group098.side06946_sound⟩
def t06947 : Card gx false := ⟨Group098.side06947,Group098.side06947_sound⟩
def t06948 : Card gx false := ⟨Group098.side06948,Group098.side06948_sound⟩
def t06949 : Card gx false := ⟨Group098.side06949,Group098.side06949_sound⟩
def t06950 : Card gx false := ⟨Group098.side06950,Group098.side06950_sound⟩
def t06951 : Card gx false := ⟨Group098.side06951,Group098.side06951_sound⟩
def t06952 : Card gx false := ⟨Group098.side06952,Group098.side06952_sound⟩
def t06953 : Card gx false := ⟨Group098.side06953,Group098.side06953_sound⟩
def t06954 : Card gx false := ⟨Group098.side06954,Group098.side06954_sound⟩
def t06955 : Card gx false := ⟨Group098.side06955,Group098.side06955_sound⟩
def t06956 : Card gx false := ⟨Group098.side06956,Group098.side06956_sound⟩
def t06957 : Card gx false := ⟨Group098.side06957,Group098.side06957_sound⟩
def t06958 : Card gx false := ⟨Group098.side06958,Group098.side06958_sound⟩
def t06959 : Card gx false := ⟨Group098.side06959,Group098.side06959_sound⟩
def t06960 : Card gx false := ⟨Group098.side06960,Group098.side06960_sound⟩
def t06961 : Card gx false := ⟨Group098.side06961,Group098.side06961_sound⟩
def t06962 : Card gx false := ⟨Group098.side06962,Group098.side06962_sound⟩
def t06963 : Card gx false := ⟨Group098.side06963,Group098.side06963_sound⟩
def t06964 : Card gx false := ⟨Group098.side06964,Group098.side06964_sound⟩
def t06965 : Card gx false := ⟨Group098.side06965,Group098.side06965_sound⟩
def t06966 : Card gx false := ⟨Group098.side06966,Group098.side06966_sound⟩
def t06967 : Card gx false := ⟨Group098.side06967,Group098.side06967_sound⟩
def t06968 : Card gx false := ⟨Group098.side06968,Group098.side06968_sound⟩
def t06969 : Card gx false := ⟨Group098.side06969,Group098.side06969_sound⟩
def t06970 : Card gx false := ⟨Group098.side06970,Group098.side06970_sound⟩
def t06971 : Card gx false := ⟨Group098.side06971,Group098.side06971_sound⟩
def t06972 : Card gx false := ⟨Group098.side06972,Group098.side06972_sound⟩
def t06973 : Card gx false := ⟨Group098.side06973,Group098.side06973_sound⟩
def t06974 : Card gx false := ⟨Group098.side06974,Group098.side06974_sound⟩
def t06975 : Card gx false := ⟨Group098.side06975,Group098.side06975_sound⟩
def t06976 : Card gx false := ⟨Group098.side06976,Group098.side06976_sound⟩
def t06977 : Card gx false := ⟨Group098.side06977,Group098.side06977_sound⟩
def t06978 : Card gx false := ⟨Group098.side06978,Group098.side06978_sound⟩
def t06979 : Card gx false := ⟨Group098.side06979,Group098.side06979_sound⟩
def t06980 : Card gx false := ⟨Group098.side06980,Group098.side06980_sound⟩
def t06981 : Card gx false := ⟨Group098.side06981,Group098.side06981_sound⟩
def t06982 : Card gx false := ⟨Group098.side06982,Group098.side06982_sound⟩
def t06983 : Card gx false := ⟨Group098.side06983,Group098.side06983_sound⟩
def t06984 : Card gx false := ⟨Group098.side06984,Group098.side06984_sound⟩
def t06985 : Card gx false := ⟨Group098.side06985,Group098.side06985_sound⟩
def t06986 : Card gx false := ⟨Group098.side06986,Group098.side06986_sound⟩
def t06987 : Card gx false := ⟨Group098.side06987,Group098.side06987_sound⟩
def t06988 : Card gx false := ⟨Group098.side06988,Group098.side06988_sound⟩
def t06989 : Card gx false := ⟨Group098.side06989,Group098.side06989_sound⟩
def t06990 : Card gx false := ⟨Group098.side06990,Group098.side06990_sound⟩
def t06991 : Card gx false := ⟨Group098.side06991,Group098.side06991_sound⟩
def t06992 : Card gx false := ⟨Group098.side06992,Group098.side06992_sound⟩
def t06993 : Card gx false := ⟨Group098.side06993,Group098.side06993_sound⟩
def t06994 : Card gx false := ⟨Group098.side06994,Group098.side06994_sound⟩
def t06995 : Card gx false := ⟨Group098.side06995,Group098.side06995_sound⟩
def t06996 : Card gx false := ⟨Group098.side06996,Group098.side06996_sound⟩
def t06997 : Card gx false := ⟨Group098.side06997,Group098.side06997_sound⟩
def t06998 : Card gx false := ⟨Group098.side06998,Group098.side06998_sound⟩
def t06999 : Card gx false := ⟨Group098.side06999,Group098.side06999_sound⟩
def t07000 : Card gx false := ⟨Group098.side07000,Group098.side07000_sound⟩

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
(.stop 47 t06638 t01957)
(.stop 47 t06639 t01957))
(.left true 9765625000000000000000000
(.stop 47 t06638 t01960)
(.stop 47 t06639 t01960)))
(.right true 6875000000000000000000000
(.left true 9765625000000000000000000
(.stop 47 t06638 t01964)
(.stop 47 t06639 t01964))
(.right true 23203125000000000000000000
(.left true 9765625000000000000000000
(.stop 47 t06638 t01965)
(.stop 47 t06639 t01965))
(.stop 47 t06640 t01966))))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 9765625000000000000000000
(.stop 47 t06641 t01957)
(.stop 47 t06642 t01957))
(.left true 9765625000000000000000000
(.stop 47 t06641 t01960)
(.stop 47 t06642 t01960)))
(.right true 6875000000000000000000000
(.left true 9765625000000000000000000
(.stop 47 t06641 t01964)
(.stop 47 t06642 t01964))
(.left true 9765625000000000000000000
(.stop 47 t06641 t02012)
(.left false 187500000000000000000000000
(.right true 23203125000000000000000000
(.stop 47 t06643 t01965)
(.stop 47 t06643 t01966))
(.stop 63 t06644 t02012))))))
(.left false 125000000000000000000000000
(.right false 249000000000000000000000000
(.left true 9765625000000000000000000
(.right true 6875000000000000000000000
(.stop 47 t06638 t01972)
(.stop 47 t06638 t01979))
(.left false 62500000000000000000000000
(.stop 63 t06645 t01976)
(.left true 32958984375000000000000000
(.stop 47 t06646 t01976)
(.stop 47 t06647 t01976))))
(.left true 9765625000000000000000000
(.stop 63 t06638 t01984)
(.left false 62500000000000000000000000
(.stop 63 t06645 t01984)
(.stop 63 t06648 t01984))))
(.right false 249000000000000000000000000
(.left true 9765625000000000000000000
(.stop 63 t06641 t01976)
(.left false 187500000000000000000000000
(.right true 6875000000000000000000000
(.stop 47 t06643 t01972)
(.left true 32958984375000000000000000
(.stop 47 t06649 t01979)
(.stop 47 t06650 t01979)))
(.right true 6875000000000000000000000
(.stop 47 t06644 t01972)
(.stop 63 t06644 t01979))))
(.left true 9765625000000000000000000
(.stop 63 t06641 t01984)
(.left false 187500000000000000000000000
(.left true 32958984375000000000000000
(.stop 63 t06649 t01984)
(.stop 47 t06650 t01984))
(.stop 63 t06644 t01984))))))
(.left true 263671875000000000000000000
(.left false 125000000000000000000000000
(.right false 166000000000000000000000000
(.stop 63 t06651 t01989)
(.stop 63 t06651 t01991))
(.right false 166000000000000000000000000
(.left true 152587890625000000000000000
(.stop 47 t06652 t01989)
(.stop 47 t06653 t01989))
(.left true 152587890625000000000000000
(.stop 47 t06652 t01991)
(.stop 47 t06653 t01991))))
(.left false 125000000000000000000000000
(.stop 95 t06654 t01998)
(.left true 418701171875000000000000000
(.stop 47 t06655 t01998)
(.stop 47 t06656 t01998)))))
(.left true 78125000000000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.left false 375000000000000000000000000
(.right true 6875000000000000000000000
(.stop 47 t06657 t01957)
(.stop 63 t06657 t01960))
(.right true 6875000000000000000000000
(.stop 47 t06658 t01957)
(.stop 63 t06658 t01960)))
(.left false 375000000000000000000000000
(.right true 6875000000000000000000000
(.stop 47 t06657 t01964)
(.right true 23203125000000000000000000
(.stop 47 t06657 t01965)
(.stop 47 t06657 t01966)))
(.right true 6875000000000000000000000
(.stop 47 t06658 t01964)
(.right true 23203125000000000000000000
(.stop 47 t06658 t01965)
(.stop 47 t06658 t01966)))))
(.right false 249000000000000000000000000
(.left false 375000000000000000000000000
(.right true 6875000000000000000000000
(.stop 47 t06657 t01972)
(.right true 23203125000000000000000000
(.stop 47 t06657 t01973)
(.stop 47 t06657 t01974)))
(.right true 6875000000000000000000000
(.stop 47 t06658 t01972)
(.right true 23203125000000000000000000
(.stop 47 t06658 t01973)
(.stop 47 t06658 t01974))))
(.left false 375000000000000000000000000
(.left true 9765625000000000000000000
(.stop 63 t06659 t01984)
(.right true 6875000000000000000000000
(.stop 47 t06660 t01981)
(.stop 63 t06660 t01985)))
(.right true 6875000000000000000000000
(.stop 47 t06658 t01981)
(.stop 63 t06658 t01985)))))
(.left true 263671875000000000000000000
(.left false 375000000000000000000000000
(.right false 166000000000000000000000000
(.left true 152587890625000000000000000
(.right false 83000000000000000000000000
(.stop 47 t06661 t02011)
(.stop 47 t06661 t02016))
(.stop 47 t06662 t01989))
(.left true 152587890625000000000000000
(.right false 249000000000000000000000000
(.stop 47 t06661 t01976)
(.stop 47 t06661 t01984))
(.stop 47 t06662 t01991)))
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.left true 152587890625000000000000000
(.stop 47 t06663 t02011)
(.stop 47 t06664 t02011))
(.left true 152587890625000000000000000
(.stop 47 t06663 t02016)
(.stop 47 t06664 t02016)))
(.right false 249000000000000000000000000
(.left true 152587890625000000000000000
(.stop 63 t06663 t01976)
(.stop 47 t06664 t01976))
(.left true 152587890625000000000000000
(.stop 63 t06663 t01984)
(.stop 47 t06664 t01984)))))
(.left false 375000000000000000000000000
(.left true 418701171875000000000000000
(.stop 47 t06665 t01998)
(.stop 47 t06666 t01998))
(.left true 418701171875000000000000000
(.right false 166000000000000000000000000
(.stop 47 t06667 t01989)
(.stop 47 t06667 t01991))
(.stop 63 t06668 t01998))))))
(.left true 2109375000000000000000000000
(.left false 250000000000000000000000000
(.left true 1220703125000000000000000000
(.left false 125000000000000000000000000
(.left true 889892578125000000000000000
(.stop 47 t06669 t01998)
(.stop 47 t06670 t01998))
(.left true 889892578125000000000000000
(.stop 47 t06671 t01998)
(.stop 47 t06672 t01998)))
(.left true 1624755859375000000000000000
(.left false 125000000000000000000000000
(.stop 47 t06673 t01998)
(.left true 1413116455078125000000000000
(.stop 47 t06674 t01998)
(.stop 47 t06675 t01998)))
(.left false 125000000000000000000000000
(.stop 47 t06676 t01998)
(.left true 1856536865234375000000000000
(.stop 31 t06677 t01998)
(.stop 31 t06678 t01998)))))
(.left true 1220703125000000000000000000
(.left false 375000000000000000000000000
(.left true 889892578125000000000000000
(.stop 47 t06679 t01998)
(.stop 95 t06680 t01998))
(.left true 889892578125000000000000000
(.stop 63 t06681 t01998)
(.left true 1046600341796875000000000000
(.stop 47 t06682 t01998)
(.stop 47 t06683 t01998))))
(.left false 375000000000000000000000000
(.left true 1624755859375000000000000000
(.left true 1413116455078125000000000000
(.stop 47 t06684 t01998)
(.stop 47 t06685 t01998))
(.left true 1856536865234375000000000000
(.stop 47 t06686 t01998)
(.stop 47 t06687 t01998)))
(.left true 1624755859375000000000000000
(.left true 1413116455078125000000000000
(.left false 437500000000000000000000000
(.stop 47 t06688 t01998)
(.stop 47 t06689 t01998))
(.left false 437500000000000000000000000
(.stop 47 t06690 t01998)
(.stop 47 t06691 t01998)))
(.left true 1856536865234375000000000000
(.left false 437500000000000000000000000
(.stop 47 t06692 t01998)
(.stop 47 t06693 t01998))
(.left false 437500000000000000000000000
(.stop 31 t06694 t01998)
(.stop 47 t06695 t01998)))))))
(.left true 3349609375000000000000000000
(.left false 250000000000000000000000000
(.left true 2681884765625000000000000000
(.left false 125000000000000000000000000
(.stop 31 t06696 t01998)
(.left true 2384185791015625000000000000
(.stop 31 t06697 t01998)
(.stop 23 t06698 t01998)))
(.left false 125000000000000000000000000
(.stop 23 t06699 t01998)
(.stop 23 t06700 t01998)))
(.left true 2681884765625000000000000000
(.left false 375000000000000000000000000
(.left true 2384185791015625000000000000
(.stop 31 t06701 t01998)
(.stop 31 t06702 t01998))
(.left true 2384185791015625000000000000
(.left false 437500000000000000000000000
(.stop 31 t06703 t01998)
(.stop 31 t06704 t01998))
(.stop 31 t06705 t01998)))
(.left false 375000000000000000000000000
(.stop 31 t06706 t01998)
(.left true 3003387451171875000000000000
(.stop 23 t06707 t01998)
(.stop 23 t06708 t01998)))))
(.left false 250000000000000000000000000
(.left true 4119873046875000000000000000
(.left false 125000000000000000000000000
(.stop 23 t06709 t01998)
(.stop 23 t06710 t01998))
(.stop 23 t06711 t01998))
(.left true 4119873046875000000000000000
(.left false 375000000000000000000000000
(.stop 23 t06712 t01998)
(.stop 23 t06713 t01998))
(.left false 375000000000000000000000000
(.stop 23 t06714 t01998)
(.stop 23 t06715 t01998)))))))
(.left true 625000000000000000000000000
(.left false 750000000000000000000000000
(.left true 78125000000000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 47 t06716 t01957)
(.stop 63 t06716 t01960))
(.right true 6875000000000000000000000
(.stop 47 t06716 t01964)
(.right true 23203125000000000000000000
(.stop 47 t06716 t01965)
(.stop 47 t06716 t01966))))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 47 t06716 t01972)
(.right true 23203125000000000000000000
(.stop 47 t06716 t01973)
(.stop 47 t06716 t01974)))
(.right true 6875000000000000000000000
(.stop 47 t06716 t01981)
(.stop 63 t06716 t01985))))
(.left true 263671875000000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.left false 625000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t06717 t01957)
(.stop 63 t06717 t01960))
(.right true 6875000000000000000000000
(.stop 63 t06718 t01957)
(.stop 63 t06718 t01960)))
(.left false 625000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t06717 t01964)
(.left true 152587890625000000000000000
(.stop 47 t06719 t02012)
(.stop 47 t06720 t02012)))
(.right true 6875000000000000000000000
(.stop 63 t06718 t01964)
(.right true 23203125000000000000000000
(.stop 63 t06718 t01965)
(.stop 63 t06718 t01966)))))
(.right false 249000000000000000000000000
(.left false 625000000000000000000000000
(.left true 152587890625000000000000000
(.stop 63 t06719 t01976)
(.stop 63 t06720 t01976))
(.right true 6875000000000000000000000
(.stop 63 t06718 t01972)
(.left true 152587890625000000000000000
(.stop 47 t06721 t01979)
(.stop 47 t06722 t01979))))
(.left false 625000000000000000000000000
(.left true 152587890625000000000000000
(.stop 63 t06719 t01984)
(.stop 63 t06720 t01984))
(.left true 152587890625000000000000000
(.stop 63 t06721 t01984)
(.stop 63 t06722 t01984)))))
(.left false 625000000000000000000000000
(.right false 166000000000000000000000000
(.left true 418701171875000000000000000
(.stop 63 t06723 t01989)
(.stop 63 t06724 t01989))
(.left true 418701171875000000000000000
(.stop 63 t06723 t01991)
(.stop 63 t06724 t01991)))
(.right false 166000000000000000000000000
(.left true 418701171875000000000000000
(.stop 63 t06725 t01989)
(.stop 63 t06726 t01989))
(.left true 418701171875000000000000000
(.stop 63 t06725 t01991)
(.stop 63 t06726 t01991))))))
(.left true 78125000000000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 47 t06727 t01957)
(.stop 47 t06727 t01960))
(.right true 6875000000000000000000000
(.stop 47 t06727 t01964)
(.stop 63 t06727 t02012)))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 47 t06727 t01972)
(.stop 63 t06727 t01979))
(.stop 63 t06727 t01984)))
(.left true 263671875000000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t06728 t01957)
(.stop 63 t06728 t01960))
(.right true 6875000000000000000000000
(.stop 63 t06728 t01964)
(.right true 23203125000000000000000000
(.stop 63 t06728 t01965)
(.stop 63 t06728 t01966))))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t06728 t01972)
(.right true 23203125000000000000000000
(.stop 63 t06728 t01973)
(.stop 63 t06728 t01974)))
(.left true 152587890625000000000000000
(.stop 63 t06729 t01984)
(.stop 63 t06730 t01984))))
(.right false 166000000000000000000000000
(.left true 418701171875000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t06731 t01957)
(.stop 63 t06731 t01960))
(.right true 6875000000000000000000000
(.stop 63 t06731 t01964)
(.left false 875000000000000000000000000
(.stop 63 t06732 t02012)
(.stop 63 t06733 t02012))))
(.left false 875000000000000000000000000
(.right false 83000000000000000000000000
(.stop 63 t06734 t02011)
(.stop 63 t06734 t02016))
(.right false 83000000000000000000000000
(.stop 63 t06735 t02011)
(.stop 63 t06735 t02016))))
(.left true 418701171875000000000000000
(.right false 249000000000000000000000000
(.left false 875000000000000000000000000
(.stop 63 t06732 t01976)
(.stop 63 t06733 t01976))
(.stop 63 t06731 t01984))
(.left false 875000000000000000000000000
(.right false 249000000000000000000000000
(.stop 63 t06734 t01976)
(.stop 63 t06734 t01984))
(.right false 249000000000000000000000000
(.stop 63 t06735 t01976)
(.stop 63 t06735 t01984))))))))
(.left false 750000000000000000000000000
(.left true 2109375000000000000000000000
(.left true 1220703125000000000000000000
(.left false 625000000000000000000000000
(.left true 889892578125000000000000000
(.right false 166000000000000000000000000
(.stop 63 t06736 t01989)
(.stop 63 t06736 t01991))
(.left true 1046600341796875000000000000
(.stop 47 t06737 t01998)
(.stop 63 t06738 t01998)))
(.left true 889892578125000000000000000
(.right false 166000000000000000000000000
(.left true 749664306640625000000000000
(.stop 47 t06739 t01989)
(.stop 47 t06740 t01989))
(.left true 749664306640625000000000000
(.stop 47 t06739 t01991)
(.stop 47 t06740 t01991)))
(.left true 1046600341796875000000000000
(.stop 63 t06741 t01998)
(.right false 166000000000000000000000000
(.stop 95 t06742 t01989)
(.stop 95 t06742 t01991)))))
(.left false 625000000000000000000000000
(.left true 1624755859375000000000000000
(.left true 1413116455078125000000000000
(.left false 562500000000000000000000000
(.stop 47 t06743 t01998)
(.stop 63 t06744 t01998))
(.left false 562500000000000000000000000
(.stop 63 t06745 t01998)
(.left true 1516475677490234375000000000
(.stop 47 t06746 t01998)
(.stop 63 t06747 t01998))))
(.left true 1856536865234375000000000000
(.left false 562500000000000000000000000
(.stop 47 t06748 t01998)
(.left true 1738071441650390625000000000
(.stop 63 t06749 t01998)
(.stop 47 t06750 t01998)))
(.left false 562500000000000000000000000
(.stop 47 t06751 t01998)
(.left true 1980266571044921875000000000
(.stop 47 t06752 t01998)
(.stop 47 t06753 t01998)))))
(.left true 1624755859375000000000000000
(.left true 1413116455078125000000000000
(.left false 687500000000000000000000000
(.stop 95 t06754 t01998)
(.right false 166000000000000000000000000
(.stop 63 t06755 t01989)
(.stop 95 t06755 t01991)))
(.left false 687500000000000000000000000
(.left true 1516475677490234375000000000
(.stop 63 t06756 t01998)
(.right false 166000000000000000000000000
(.stop 63 t06757 t01989)
(.stop 63 t06757 t01991)))
(.right false 166000000000000000000000000
(.left true 1516475677490234375000000000
(.stop 63 t06758 t01989)
(.stop 95 t06759 t01989))
(.left true 1516475677490234375000000000
(.stop 63 t06758 t01991)
(.stop 159 t06759 t01991)))))
(.left true 1856536865234375000000000000
(.left false 687500000000000000000000000
(.left true 1738071441650390625000000000
(.right false 166000000000000000000000000
(.stop 95 t06760 t01989)
(.stop 95 t06760 t01991))
(.left false 656250000000000000000000000
(.stop 47 t06761 t01998)
(.stop 63 t06762 t01998)))
(.left true 1738071441650390625000000000
(.right false 166000000000000000000000000
(.left false 718750000000000000000000000
(.stop 63 t06763 t01989)
(.stop 95 t06764 t01989))
(.left false 718750000000000000000000000
(.stop 63 t06763 t01991)
(.stop 95 t06764 t01991)))
(.left false 718750000000000000000000000
(.right false 166000000000000000000000000
(.stop 63 t06765 t01989)
(.stop 63 t06765 t01991))
(.right false 166000000000000000000000000
(.stop 95 t06766 t01989)
(.stop 95 t06766 t01991)))))
(.left false 687500000000000000000000000
(.left true 1980266571044921875000000000
(.left false 656250000000000000000000000
(.stop 47 t06767 t01998)
(.stop 63 t06768 t01998))
(.stop 63 t06769 t01998))
(.left true 1980266571044921875000000000
(.left false 718750000000000000000000000
(.stop 95 t06770 t01998)
(.right false 166000000000000000000000000
(.stop 63 t06771 t01989)
(.stop 95 t06771 t01991)))
(.left false 718750000000000000000000000
(.stop 47 t06772 t01998)
(.stop 63 t06773 t01998))))))))
(.left true 3349609375000000000000000000
(.left false 625000000000000000000000000
(.left true 2681884765625000000000000000
(.left true 2384185791015625000000000000
(.left false 562500000000000000000000000
(.stop 31 t06774 t01998)
(.stop 47 t06775 t01998))
(.left false 562500000000000000000000000
(.stop 31 t06776 t01998)
(.stop 31 t06777 t01998)))
(.left true 3003387451171875000000000000
(.stop 31 t06778 t01998)
(.stop 23 t06779 t01998)))
(.left true 2681884765625000000000000000
(.left true 2384185791015625000000000000
(.left false 687500000000000000000000000
(.left true 2243976593017578125000000000
(.stop 47 t06780 t01998)
(.stop 31 t06781 t01998))
(.left true 2243976593017578125000000000
(.stop 63 t06782 t01998)
(.stop 47 t06783 t01998)))
(.left false 687500000000000000000000000
(.stop 31 t06784 t01998)
(.stop 47 t06785 t01998)))
(.left true 3003387451171875000000000000
(.left false 687500000000000000000000000
(.stop 23 t06786 t01998)
(.stop 31 t06787 t01998))
(.stop 23 t06788 t01998))))
(.left true 4119873046875000000000000000
(.left false 625000000000000000000000000
(.stop 23 t06789 t01998)
(.left true 3721466064453125000000000000
(.stop 23 t06790 t01998)
(.stop 23 t06791 t01998)))
(.left false 625000000000000000000000000
(.stop 23 t06792 t01998)
(.stop 23 t06793 t01998)))))
(.left true 2109375000000000000000000000
(.left true 1220703125000000000000000000
(.left false 875000000000000000000000000
(.left true 889892578125000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.left true 749664306640625000000000000
(.stop 47 t06794 t02011)
(.stop 47 t06795 t02011))
(.left true 749664306640625000000000000
(.stop 47 t06794 t02016)
(.stop 63 t06795 t02016)))
(.right false 249000000000000000000000000
(.stop 95 t06796 t01976)
(.stop 95 t06796 t01984)))
(.right false 166000000000000000000000000
(.left true 1046600341796875000000000000
(.stop 63 t06797 t01989)
(.left false 812500000000000000000000000
(.stop 63 t06798 t01989)
(.stop 63 t06799 t01989)))
(.left true 1046600341796875000000000000
(.stop 63 t06797 t01991)
(.left false 812500000000000000000000000
(.stop 63 t06798 t01991)
(.stop 63 t06799 t01991)))))
(.left true 889892578125000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.left true 749664306640625000000000000
(.stop 63 t06800 t02011)
(.stop 63 t06801 t02011))
(.right true 6875000000000000000000000
(.stop 63 t06802 t01964)
(.stop 63 t06802 t02012)))
(.right false 249000000000000000000000000
(.left true 749664306640625000000000000
(.stop 63 t06800 t01976)
(.stop 63 t06801 t01976))
(.stop 95 t06802 t01984)))
(.right false 166000000000000000000000000
(.left true 1046600341796875000000000000
(.stop 63 t06803 t01989)
(.left false 937500000000000000000000000
(.stop 63 t06804 t01989)
(.stop 63 t06805 t01989)))
(.left true 1046600341796875000000000000
(.stop 63 t06803 t01991)
(.left false 937500000000000000000000000
(.stop 63 t06804 t01991)
(.stop 63 t06805 t01991))))))
(.left false 875000000000000000000000000
(.left true 1624755859375000000000000000
(.left true 1413116455078125000000000000
(.left false 812500000000000000000000000
(.right false 166000000000000000000000000
(.stop 95 t06806 t01989)
(.stop 95 t06806 t01991))
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.stop 95 t06807 t02011)
(.stop 95 t06807 t02016))
(.right false 249000000000000000000000000
(.stop 95 t06807 t01976)
(.stop 95 t06807 t01984))))
(.left false 812500000000000000000000000
(.right false 166000000000000000000000000
(.left true 1516475677490234375000000000
(.stop 95 t06808 t01989)
(.left false 781250000000000000000000000
(.stop 95 t06809 t01989)
(.stop 95 t06810 t01989)))
(.left true 1516475677490234375000000000
(.stop 95 t06808 t01991)
(.left false 781250000000000000000000000
(.stop 95 t06809 t01991)
(.stop 95 t06810 t01991))))
(.right false 166000000000000000000000000
(.left true 1516475677490234375000000000
(.stop 127 t06811 t01989)
(.left false 843750000000000000000000000
(.stop 95 t06812 t01989)
(.right false 83000000000000000000000000
(.stop 95 t06813 t02011)
(.stop 95 t06813 t02016))))
(.left true 1516475677490234375000000000
(.right false 249000000000000000000000000
(.stop 95 t06811 t01976)
(.stop 95 t06811 t01984))
(.left false 843750000000000000000000000
(.right false 249000000000000000000000000
(.stop 95 t06812 t01976)
(.stop 95 t06812 t01984))
(.right false 249000000000000000000000000
(.stop 95 t06813 t01976)
(.stop 95 t06813 t01984)))))))
(.left true 1856536865234375000000000000
(.left false 812500000000000000000000000
(.left true 1738071441650390625000000000
(.right false 166000000000000000000000000
(.left false 781250000000000000000000000
(.left true 1680777072906494140625000000
(.stop 95 t06814 t01989)
(.stop 95 t06815 t01989))
(.right false 83000000000000000000000000
(.stop 191 t06816 t02011)
(.left true 1680777072906494140625000000
(.stop 95 t06817 t02016)
(.stop 95 t06818 t02016))))
(.left false 781250000000000000000000000
(.right false 249000000000000000000000000
(.stop 95 t06819 t01976)
(.stop 95 t06819 t01984))
(.right false 249000000000000000000000000
(.stop 127 t06816 t01976)
(.stop 127 t06816 t01984))))
(.right false 166000000000000000000000000
(.left false 781250000000000000000000000
(.left true 1796653270721435546875000000
(.stop 95 t06820 t01989)
(.stop 95 t06821 t01989))
(.left true 1796653270721435546875000000
(.right false 83000000000000000000000000
(.stop 95 t06822 t02011)
(.stop 95 t06822 t02016))
(.right false 83000000000000000000000000
(.stop 95 t06823 t02011)
(.stop 95 t06823 t02016))))
(.left false 781250000000000000000000000
(.left true 1796653270721435546875000000
(.stop 95 t06820 t01991)
(.stop 95 t06821 t01991))
(.left true 1796653270721435546875000000
(.right false 249000000000000000000000000
(.stop 95 t06822 t01976)
(.stop 95 t06822 t01984))
(.right false 249000000000000000000000000
(.stop 95 t06823 t01976)
(.stop 95 t06823 t01984))))))
(.right false 166000000000000000000000000
(.left true 1738071441650390625000000000
(.left false 843750000000000000000000000
(.right false 83000000000000000000000000
(.left true 1680777072906494140625000000
(.stop 95 t06824 t02011)
(.stop 95 t06825 t02011))
(.left true 1680777072906494140625000000
(.stop 95 t06824 t02016)
(.stop 95 t06825 t02016)))
(.right false 83000000000000000000000000
(.left true 1680777072906494140625000000
(.stop 95 t06826 t02011)
(.stop 127 t06827 t02011))
(.right true 6875000000000000000000000
(.stop 127 t06828 t01964)
(.stop 95 t06828 t02012))))
(.left false 843750000000000000000000000
(.left true 1796653270721435546875000000
(.right false 83000000000000000000000000
(.stop 191 t06829 t02011)
(.right true 6875000000000000000000000
(.stop 95 t06829 t01964)
(.stop 63 t06829 t02012)))
(.right false 83000000000000000000000000
(.left false 828125000000000000000000000
(.stop 95 t06830 t02011)
(.stop 95 t06831 t02011))
(.left false 828125000000000000000000000
(.stop 95 t06830 t02016)
(.stop 95 t06831 t02016))))
(.right false 83000000000000000000000000
(.left true 1796653270721435546875000000
(.right true 6875000000000000000000000
(.stop 127 t06832 t01957)
(.stop 63 t06832 t01960))
(.right true 6875000000000000000000000
(.stop 127 t06833 t01957)
(.stop 63 t06833 t01960)))
(.left true 1796653270721435546875000000
(.right true 6875000000000000000000000
(.stop 127 t06832 t01964)
(.stop 63 t06832 t02012))
(.right true 6875000000000000000000000
(.stop 127 t06833 t01964)
(.stop 63 t06833 t02012))))))
(.left true 1738071441650390625000000000
(.left false 843750000000000000000000000
(.right false 249000000000000000000000000
(.left true 1680777072906494140625000000
(.stop 95 t06824 t01976)
(.stop 95 t06825 t01976))
(.left true 1680777072906494140625000000
(.stop 95 t06824 t01984)
(.stop 95 t06825 t01984)))
(.right false 249000000000000000000000000
(.left true 1680777072906494140625000000
(.stop 95 t06826 t01976)
(.stop 127 t06827 t01976))
(.left true 1680777072906494140625000000
(.stop 95 t06826 t01984)
(.stop 95 t06827 t01984))))
(.left false 843750000000000000000000000
(.right false 249000000000000000000000000
(.left true 1796653270721435546875000000
(.stop 127 t06829 t01976)
(.left false 828125000000000000000000000
(.stop 95 t06830 t01976)
(.stop 95 t06831 t01976)))
(.left true 1796653270721435546875000000
(.stop 127 t06829 t01984)
(.stop 127 t06834 t01984)))
(.right false 249000000000000000000000000
(.left true 1796653270721435546875000000
(.right true 6875000000000000000000000
(.stop 127 t06832 t01972)
(.stop 63 t06832 t01979))
(.left false 859375000000000000000000000
(.stop 127 t06835 t01976)
(.stop 191 t06836 t01976)))
(.left true 1796653270721435546875000000
(.left false 859375000000000000000000000
(.stop 95 t06837 t01984)
(.stop 127 t06838 t01984))
(.left false 859375000000000000000000000
(.stop 95 t06835 t01984)
(.stop 127 t06836 t01984))))))))
(.left false 812500000000000000000000000
(.left true 1980266571044921875000000000
(.left false 781250000000000000000000000
(.right false 166000000000000000000000000
(.left true 1917736530303955078125000000
(.stop 95 t06839 t01989)
(.stop 63 t06840 t01989))
(.left true 1917736530303955078125000000
(.stop 95 t06839 t01991)
(.stop 63 t06840 t01991)))
(.right false 166000000000000000000000000
(.left true 1917736530303955078125000000
(.stop 127 t06841 t01989)
(.stop 95 t06842 t01989))
(.left true 1917736530303955078125000000
(.right false 249000000000000000000000000
(.stop 95 t06841 t01976)
(.stop 95 t06841 t01984))
(.stop 95 t06842 t01991))))
(.left false 781250000000000000000000000
(.right false 166000000000000000000000000
(.stop 63 t06843 t01989)
(.stop 63 t06843 t01991))
(.right false 166000000000000000000000000
(.stop 127 t06844 t01989)
(.left true 2044141292572021484375000000
(.stop 63 t06845 t01991)
(.stop 63 t06846 t01991)))))
(.left true 1980266571044921875000000000
(.right false 166000000000000000000000000
(.left false 843750000000000000000000000
(.left true 1917736530303955078125000000
(.right false 83000000000000000000000000
(.left false 828125000000000000000000000
(.stop 95 t06847 t02011)
(.stop 95 t06848 t02011))
(.left false 828125000000000000000000000
(.stop 95 t06847 t02016)
(.stop 95 t06848 t02016)))
(.left false 828125000000000000000000000
(.stop 95 t06849 t01989)
(.stop 95 t06850 t01989)))
(.left true 1917736530303955078125000000
(.right false 83000000000000000000000000
(.left false 859375000000000000000000000
(.stop 95 t06851 t02011)
(.stop 191 t06852 t02011))
(.left false 859375000000000000000000000
(.stop 127 t06851 t02016)
(.right true 6875000000000000000000000
(.stop 95 t06852 t01964)
(.stop 63 t06852 t02012))))
(.right false 83000000000000000000000000
(.left false 859375000000000000000000000
(.stop 95 t06853 t02011)
(.stop 127 t06854 t02011))
(.left false 859375000000000000000000000
(.stop 95 t06853 t02016)
(.stop 127 t06854 t02016)))))
(.left false 843750000000000000000000000
(.left true 1917736530303955078125000000
(.right false 249000000000000000000000000
(.stop 191 t06855 t01976)
(.stop 127 t06855 t01984))
(.right false 249000000000000000000000000
(.stop 127 t06856 t01976)
(.stop 95 t06856 t01984)))
(.left true 1917736530303955078125000000
(.right false 249000000000000000000000000
(.left false 859375000000000000000000000
(.stop 95 t06851 t01976)
(.stop 127 t06852 t01976))
(.left false 859375000000000000000000000
(.stop 95 t06851 t01984)
(.stop 127 t06852 t01984)))
(.right false 249000000000000000000000000
(.left false 859375000000000000000000000
(.stop 95 t06853 t01976)
(.stop 127 t06854 t01976))
(.left false 859375000000000000000000000
(.stop 95 t06853 t01984)
(.stop 95 t06854 t01984))))))
(.left false 843750000000000000000000000
(.right false 166000000000000000000000000
(.left true 2044141292572021484375000000
(.stop 95 t06857 t01989)
(.stop 63 t06858 t01989))
(.left true 2044141292572021484375000000
(.stop 127 t06857 t01991)
(.stop 63 t06858 t01991)))
(.right false 166000000000000000000000000
(.left true 2044141292572021484375000000
(.left false 859375000000000000000000000
(.stop 95 t06859 t01989)
(.stop 95 t06860 t01989))
(.stop 95 t06861 t01989))
(.left true 2044141292572021484375000000
(.right false 249000000000000000000000000
(.stop 127 t06862 t01976)
(.stop 127 t06862 t01984))
(.stop 95 t06861 t01991))))))))
(.left true 1624755859375000000000000000
(.left true 1413116455078125000000000000
(.right false 166000000000000000000000000
(.left false 937500000000000000000000000
(.right false 83000000000000000000000000
(.left true 1314563751220703125000000000
(.stop 63 t06863 t02011)
(.stop 95 t06864 t02011))
(.left true 1314563751220703125000000000
(.stop 63 t06863 t02016)
(.stop 95 t06864 t02016)))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t06865 t01957)
(.stop 95 t06865 t01960))
(.right true 6875000000000000000000000
(.stop 95 t06865 t01964)
(.stop 95 t06865 t02012))))
(.left false 937500000000000000000000000
(.right false 249000000000000000000000000
(.stop 127 t06866 t01976)
(.stop 95 t06866 t01984))
(.right false 249000000000000000000000000
(.left true 1314563751220703125000000000
(.stop 63 t06867 t01976)
(.stop 95 t06868 t01976))
(.stop 127 t06865 t01984))))
(.left false 937500000000000000000000000
(.right false 166000000000000000000000000
(.left true 1516475677490234375000000000
(.right false 83000000000000000000000000
(.stop 95 t06869 t02011)
(.stop 95 t06869 t02016))
(.right false 83000000000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t06870 t02011)
(.stop 127 t06871 t02011))
(.left false 906250000000000000000000000
(.stop 95 t06870 t02016)
(.stop 159 t06871 t02016))))
(.left true 1516475677490234375000000000
(.right false 249000000000000000000000000
(.stop 95 t06869 t01976)
(.stop 95 t06869 t01984))
(.right false 249000000000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t06870 t01976)
(.stop 127 t06871 t01976))
(.left false 906250000000000000000000000
(.stop 95 t06870 t01984)
(.stop 95 t06871 t01984)))))
(.right false 166000000000000000000000000
(.left true 1516475677490234375000000000
(.right false 83000000000000000000000000
(.stop 127 t06872 t02011)
(.right true 6875000000000000000000000
(.stop 95 t06872 t01964)
(.stop 95 t06872 t02012)))
(.right false 83000000000000000000000000
(.left false 968750000000000000000000000
(.stop 159 t06873 t02011)
(.right true 6875000000000000000000000
(.stop 95 t06874 t01957)
(.stop 95 t06874 t01960)))
(.left false 968750000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t06873 t01964)
(.stop 95 t06873 t02012))
(.right true 6875000000000000000000000
(.stop 95 t06874 t01964)
(.stop 95 t06874 t02012)))))
(.left true 1516475677490234375000000000
(.right false 249000000000000000000000000
(.stop 127 t06872 t01976)
(.stop 95 t06872 t01984))
(.right false 249000000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t06873 t01976)
(.stop 127 t06874 t01976))
(.left false 968750000000000000000000000
(.stop 127 t06873 t01984)
(.stop 127 t06874 t01984)))))))
(.left true 1856536865234375000000000000
(.left false 937500000000000000000000000
(.right false 166000000000000000000000000
(.left true 1738071441650390625000000000
(.left false 906250000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 159 t06875 t01957)
(.stop 95 t06875 t01960))
(.right true 6875000000000000000000000
(.stop 159 t06875 t01964)
(.stop 95 t06875 t02012)))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 191 t06876 t01957)
(.stop 95 t06876 t01960))
(.right true 6875000000000000000000000
(.stop 191 t06876 t01964)
(.stop 95 t06876 t02012))))
(.left false 906250000000000000000000000
(.right false 83000000000000000000000000
(.left true 1796653270721435546875000000
(.right true 6875000000000000000000000
(.stop 127 t06877 t01957)
(.stop 63 t06877 t01960))
(.right true 6875000000000000000000000
(.stop 359 t06878 t01957)
(.stop 63 t06878 t01960)))
(.left true 1796653270721435546875000000
(.right true 6875000000000000000000000
(.stop 127 t06877 t01964)
(.stop 95 t06877 t02012))
(.right true 6875000000000000000000000
(.stop 319 t06878 t01964)
(.stop 63 t06878 t02012))))
(.right false 83000000000000000000000000
(.left true 1796653270721435546875000000
(.right true 6875000000000000000000000
(.stop 159 t06879 t01957)
(.stop 95 t06879 t01960))
(.right true 6875000000000000000000000
(.left false 921875000000000000000000000
(.stop 127 t06880 t01957)
(.stop 127 t06881 t01957))
(.stop 95 t06882 t01960)))
(.right true 6875000000000000000000000
(.left true 1796653270721435546875000000
(.stop 159 t06879 t01964)
(.left false 921875000000000000000000000
(.stop 127 t06880 t01964)
(.stop 127 t06881 t01964)))
(.stop 95 t06883 t02012)))))
(.left true 1738071441650390625000000000
(.left false 906250000000000000000000000
(.right false 249000000000000000000000000
(.left true 1680777072906494140625000000
(.stop 95 t06884 t01976)
(.stop 191 t06885 t01976))
(.left true 1680777072906494140625000000
(.stop 95 t06884 t01984)
(.stop 127 t06885 t01984)))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 191 t06876 t01972)
(.stop 95 t06876 t01979))
(.left true 1680777072906494140625000000
(.stop 95 t06886 t01984)
(.stop 159 t06887 t01984))))
(.left false 906250000000000000000000000
(.right false 249000000000000000000000000
(.left true 1796653270721435546875000000
(.right true 6875000000000000000000000
(.stop 127 t06877 t01972)
(.stop 95 t06877 t01979))
(.left false 890625000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t06888 t01972)
(.stop 63 t06888 t01979))
(.right true 6875000000000000000000000
(.stop 127 t06889 t01972)
(.stop 63 t06889 t01979))))
(.left true 1796653270721435546875000000
(.left false 890625000000000000000000000
(.stop 127 t06890 t01984)
(.stop 127 t06891 t01984))
(.left false 890625000000000000000000000
(.stop 159 t06888 t01984)
(.right true 6875000000000000000000000
(.stop 127 t06889 t01981)
(.stop 63 t06889 t01985)))))
(.right false 249000000000000000000000000
(.left true 1796653270721435546875000000
(.right true 6875000000000000000000000
(.stop 159 t06879 t01972)
(.stop 95 t06879 t01979))
(.right true 6875000000000000000000000
(.left false 921875000000000000000000000
(.stop 127 t06880 t01972)
(.stop 127 t06881 t01972))
(.stop 95 t06882 t01979)))
(.left true 1796653270721435546875000000
(.left false 921875000000000000000000000
(.stop 159 t06892 t01984)
(.stop 159 t06893 t01984))
(.left false 921875000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t06880 t01981)
(.stop 63 t06880 t01985))
(.right true 6875000000000000000000000
(.stop 127 t06881 t01981)
(.stop 95 t06881 t01985))))))))
(.right false 166000000000000000000000000
(.left true 1738071441650390625000000000
(.left false 968750000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 255 t06894 t01957)
(.stop 95 t06894 t01960))
(.right true 6875000000000000000000000
(.stop 255 t06894 t01964)
(.stop 95 t06894 t02012)))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 191 t06895 t01957)
(.stop 95 t06895 t01960))
(.right true 6875000000000000000000000
(.stop 191 t06895 t01964)
(.stop 95 t06895 t02012))))
(.left false 968750000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 1796653270721435546875000000
(.stop 159 t06896 t01957)
(.left false 953125000000000000000000000
(.stop 127 t06897 t01957)
(.stop 159 t06898 t01957)))
(.stop 95 t06899 t01960))
(.right true 6875000000000000000000000
(.left true 1796653270721435546875000000
(.stop 159 t06896 t01964)
(.left false 953125000000000000000000000
(.stop 127 t06897 t01964)
(.stop 159 t06898 t01964)))
(.stop 95 t06899 t02012)))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 1796653270721435546875000000
(.stop 159 t06900 t01957)
(.left false 984375000000000000000000000
(.stop 159 t06901 t01957)
(.stop 159 t06902 t01957)))
(.stop 127 t06903 t01960))
(.right true 6875000000000000000000000
(.left true 1796653270721435546875000000
(.stop 159 t06900 t01964)
(.left false 984375000000000000000000000
(.stop 159 t06901 t01964)
(.stop 159 t06902 t01964)))
(.stop 255 t06903 t02012)))))
(.left true 1738071441650390625000000000
(.left false 968750000000000000000000000
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 191 t06894 t01972)
(.stop 95 t06894 t01979))
(.left true 1680777072906494140625000000
(.stop 95 t06904 t01984)
(.stop 191 t06905 t01984)))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 191 t06895 t01972)
(.stop 95 t06895 t01979))
(.left true 1680777072906494140625000000
(.stop 127 t06906 t01984)
(.stop 191 t06907 t01984))))
(.left false 968750000000000000000000000
(.right false 249000000000000000000000000
(.left true 1796653270721435546875000000
(.right true 6875000000000000000000000
(.stop 159 t06896 t01972)
(.stop 95 t06896 t01979))
(.right true 6875000000000000000000000
(.left false 953125000000000000000000000
(.stop 127 t06897 t01972)
(.stop 159 t06898 t01972))
(.stop 95 t06908 t01979)))
(.left true 1796653270721435546875000000
(.right true 6875000000000000000000000
(.stop 159 t06896 t01981)
(.stop 95 t06896 t01985))
(.left false 953125000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t06897 t01981)
(.stop 95 t06897 t01985))
(.right true 6875000000000000000000000
(.stop 159 t06898 t01981)
(.stop 95 t06898 t01985)))))
(.right false 249000000000000000000000000
(.left true 1796653270721435546875000000
(.right true 6875000000000000000000000
(.stop 159 t06900 t01972)
(.stop 95 t06900 t01979))
(.right true 6875000000000000000000000
(.left false 984375000000000000000000000
(.stop 159 t06901 t01972)
(.stop 159 t06902 t01972))
(.stop 95 t06909 t01979)))
(.left true 1796653270721435546875000000
(.right true 6875000000000000000000000
(.stop 159 t06900 t01981)
(.stop 95 t06900 t01985))
(.left false 984375000000000000000000000
(.right true 6875000000000000000000000
(.stop 159 t06901 t01981)
(.stop 95 t06901 t01985))
(.right true 6875000000000000000000000
(.stop 159 t06902 t01981)
(.stop 95 t06902 t01985)))))))))
(.left false 937500000000000000000000000
(.left true 1980266571044921875000000000
(.right false 166000000000000000000000000
(.left false 906250000000000000000000000
(.left true 1917736530303955078125000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left false 890625000000000000000000000
(.stop 95 t06910 t01957)
(.stop 127 t06911 t01957))
(.stop 63 t06912 t01960))
(.right true 6875000000000000000000000
(.left false 890625000000000000000000000
(.stop 95 t06910 t01964)
(.stop 127 t06911 t01964))
(.stop 63 t06912 t02012)))
(.right false 83000000000000000000000000
(.left false 890625000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t06913 t01957)
(.stop 63 t06913 t01960))
(.right true 6875000000000000000000000
(.stop 95 t06914 t01957)
(.stop 63 t06914 t01960)))
(.left false 890625000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t06913 t01964)
(.stop 63 t06913 t02012))
(.right true 6875000000000000000000000
(.stop 95 t06914 t01964)
(.stop 63 t06914 t02012)))))
(.right false 83000000000000000000000000
(.left true 1917736530303955078125000000
(.right true 6875000000000000000000000
(.left false 921875000000000000000000000
(.stop 127 t06915 t01957)
(.stop 127 t06916 t01957))
(.stop 95 t06917 t01960))
(.left false 921875000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t06918 t01957)
(.stop 63 t06918 t01960))
(.right true 6875000000000000000000000
(.stop 127 t06919 t01957)
(.stop 63 t06919 t01960))))
(.left true 1917736530303955078125000000
(.right true 6875000000000000000000000
(.left false 921875000000000000000000000
(.stop 127 t06915 t01964)
(.stop 127 t06916 t01964))
(.stop 95 t06917 t02012))
(.right true 6875000000000000000000000
(.left false 921875000000000000000000000
(.stop 127 t06918 t01964)
(.stop 127 t06919 t01964))
(.stop 63 t06920 t02012)))))
(.left false 906250000000000000000000000
(.left true 1917736530303955078125000000
(.right false 249000000000000000000000000
(.left false 890625000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t06910 t01972)
(.stop 63 t06910 t01979))
(.right true 6875000000000000000000000
(.stop 127 t06911 t01972)
(.stop 63 t06911 t01979)))
(.left false 890625000000000000000000000
(.stop 159 t06910 t01984)
(.right true 6875000000000000000000000
(.stop 127 t06911 t01981)
(.stop 63 t06911 t01985))))
(.right false 249000000000000000000000000
(.left false 890625000000000000000000000
(.stop 255 t06913 t01976)
(.right true 6875000000000000000000000
(.stop 95 t06914 t01972)
(.stop 63 t06914 t01979)))
(.left false 890625000000000000000000000
(.stop 127 t06913 t01984)
(.stop 255 t06914 t01984))))
(.right false 249000000000000000000000000
(.left true 1917736530303955078125000000
(.left false 921875000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t06915 t01972)
(.stop 63 t06915 t01979))
(.right true 6875000000000000000000000
(.stop 127 t06916 t01972)
(.stop 63 t06916 t01979)))
(.left false 921875000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t06918 t01972)
(.stop 63 t06918 t01979))
(.right true 6875000000000000000000000
(.stop 127 t06919 t01972)
(.stop 63 t06919 t01979))))
(.left true 1917736530303955078125000000
(.left false 921875000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t06915 t01981)
(.stop 63 t06915 t01985))
(.right true 6875000000000000000000000
(.stop 127 t06916 t01981)
(.stop 63 t06916 t01985)))
(.left false 921875000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t06918 t01981)
(.stop 63 t06918 t01985))
(.right true 6875000000000000000000000
(.stop 127 t06919 t01981)
(.stop 63 t06919 t01985)))))))
(.left false 906250000000000000000000000
(.right false 166000000000000000000000000
(.left true 2044141292572021484375000000
(.right false 83000000000000000000000000
(.left false 890625000000000000000000000
(.stop 95 t06921 t02011)
(.stop 127 t06922 t02011))
(.left false 890625000000000000000000000
(.stop 95 t06921 t02016)
(.stop 127 t06922 t02016)))
(.left false 890625000000000000000000000
(.stop 95 t06923 t01989)
(.stop 95 t06924 t01989)))
(.left true 2044141292572021484375000000
(.right false 249000000000000000000000000
(.left false 890625000000000000000000000
(.stop 95 t06921 t01976)
(.stop 127 t06922 t01976))
(.left false 890625000000000000000000000
(.stop 95 t06921 t01984)
(.stop 95 t06922 t01984)))
(.right false 249000000000000000000000000
(.stop 95 t06925 t01976)
(.stop 95 t06925 t01984))))
(.right false 166000000000000000000000000
(.left true 2044141292572021484375000000
(.right false 83000000000000000000000000
(.left false 921875000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t06926 t01957)
(.stop 63 t06926 t01960))
(.right true 6875000000000000000000000
(.stop 95 t06927 t01957)
(.stop 63 t06927 t01960)))
(.left false 921875000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t06926 t01964)
(.stop 63 t06926 t02012))
(.right true 6875000000000000000000000
(.stop 95 t06927 t01964)
(.stop 63 t06927 t02012))))
(.left false 921875000000000000000000000
(.stop 127 t06928 t01989)
(.right false 83000000000000000000000000
(.stop 95 t06929 t02011)
(.stop 95 t06929 t02016))))
(.left true 2044141292572021484375000000
(.right false 249000000000000000000000000
(.left false 921875000000000000000000000
(.stop 255 t06926 t01976)
(.right true 6875000000000000000000000
(.stop 95 t06927 t01972)
(.stop 63 t06927 t01979)))
(.left false 921875000000000000000000000
(.stop 127 t06926 t01984)
(.stop 191 t06927 t01984)))
(.right false 249000000000000000000000000
(.left false 921875000000000000000000000
(.stop 95 t06928 t01976)
(.stop 95 t06929 t01976))
(.left false 921875000000000000000000000
(.stop 95 t06928 t01984)
(.stop 95 t06929 t01984)))))))
(.left true 1980266571044921875000000000
(.right false 166000000000000000000000000
(.left false 968750000000000000000000000
(.right false 83000000000000000000000000
(.left true 1917736530303955078125000000
(.right true 6875000000000000000000000
(.left false 953125000000000000000000000
(.stop 159 t06930 t01957)
(.stop 159 t06931 t01957))
(.stop 95 t06932 t01960))
(.right true 6875000000000000000000000
(.left false 953125000000000000000000000
(.stop 127 t06933 t01957)
(.stop 159 t06934 t01957))
(.stop 95 t06935 t01960)))
(.left true 1917736530303955078125000000
(.right true 6875000000000000000000000
(.left false 953125000000000000000000000
(.stop 159 t06930 t01964)
(.stop 159 t06931 t01964))
(.stop 95 t06932 t02012))
(.right true 6875000000000000000000000
(.left false 953125000000000000000000000
(.stop 159 t06933 t01964)
(.stop 159 t06934 t01964))
(.stop 95 t06935 t02012))))
(.right false 83000000000000000000000000
(.left true 1917736530303955078125000000
(.right true 6875000000000000000000000
(.left false 984375000000000000000000000
(.stop 159 t06936 t01957)
(.stop 191 t06937 t01957))
(.stop 95 t06938 t01960))
(.right true 6875000000000000000000000
(.left false 984375000000000000000000000
(.stop 159 t06939 t01957)
(.stop 159 t06940 t01957))
(.stop 95 t06941 t01960)))
(.left true 1917736530303955078125000000
(.right true 6875000000000000000000000
(.left false 984375000000000000000000000
(.stop 159 t06936 t01964)
(.stop 191 t06937 t01964))
(.stop 95 t06938 t02012))
(.right true 6875000000000000000000000
(.left false 984375000000000000000000000
(.stop 159 t06939 t01964)
(.stop 159 t06940 t01964))
(.stop 95 t06941 t02012)))))
(.left false 968750000000000000000000000
(.right false 249000000000000000000000000
(.left true 1917736530303955078125000000
(.right true 6875000000000000000000000
(.left false 953125000000000000000000000
(.stop 159 t06930 t01972)
(.stop 159 t06931 t01972))
(.stop 95 t06932 t01979))
(.left false 953125000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t06933 t01972)
(.stop 63 t06933 t01979))
(.right true 6875000000000000000000000
(.stop 159 t06934 t01972)
(.stop 95 t06934 t01979))))
(.left true 1917736530303955078125000000
(.left false 953125000000000000000000000
(.right true 6875000000000000000000000
(.stop 159 t06930 t01981)
(.stop 95 t06930 t01985))
(.right true 6875000000000000000000000
(.stop 159 t06931 t01981)
(.stop 95 t06931 t01985)))
(.left false 953125000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t06933 t01981)
(.stop 63 t06933 t01985))
(.right true 6875000000000000000000000
(.stop 159 t06934 t01981)
(.stop 95 t06934 t01985)))))
(.right false 249000000000000000000000000
(.left true 1917736530303955078125000000
(.right true 6875000000000000000000000
(.left false 984375000000000000000000000
(.stop 159 t06936 t01972)
(.stop 159 t06937 t01972))
(.stop 95 t06938 t01979))
(.left false 984375000000000000000000000
(.right true 6875000000000000000000000
(.stop 159 t06939 t01972)
(.stop 95 t06939 t01979))
(.right true 6875000000000000000000000
(.stop 159 t06940 t01972)
(.stop 95 t06940 t01979))))
(.left true 1917736530303955078125000000
(.left false 984375000000000000000000000
(.right true 6875000000000000000000000
(.stop 159 t06936 t01981)
(.stop 95 t06936 t01985))
(.right true 6875000000000000000000000
(.stop 159 t06937 t01981)
(.stop 95 t06937 t01985)))
(.left false 984375000000000000000000000
(.right true 6875000000000000000000000
(.stop 159 t06939 t01981)
(.stop 95 t06939 t01985))
(.right true 6875000000000000000000000
(.stop 159 t06940 t01981)
(.stop 95 t06940 t01985)))))))
(.left false 968750000000000000000000000
(.right false 166000000000000000000000000
(.left true 2044141292572021484375000000
(.right false 83000000000000000000000000
(.left false 953125000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t06942 t01957)
(.stop 63 t06942 t01960))
(.right true 6875000000000000000000000
(.stop 127 t06943 t01957)
(.stop 63 t06943 t01960)))
(.left false 953125000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t06942 t01964)
(.stop 63 t06942 t02012))
(.right true 6875000000000000000000000
(.stop 127 t06943 t01964)
(.stop 63 t06943 t02012))))
(.right false 83000000000000000000000000
(.left false 953125000000000000000000000
(.stop 127 t06944 t02011)
(.stop 191 t06945 t02011))
(.left false 953125000000000000000000000
(.stop 127 t06944 t02016)
(.right true 6875000000000000000000000
(.stop 95 t06945 t01964)
(.stop 63 t06945 t02012)))))
(.left true 2044141292572021484375000000
(.right false 249000000000000000000000000
(.left false 953125000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t06942 t01972)
(.stop 63 t06942 t01979))
(.right true 6875000000000000000000000
(.stop 127 t06943 t01972)
(.stop 63 t06943 t01979)))
(.left false 953125000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t06942 t01981)
(.stop 63 t06942 t01985))
(.right true 6875000000000000000000000
(.stop 127 t06943 t01981)
(.stop 63 t06943 t01985))))
(.right false 249000000000000000000000000
(.left false 953125000000000000000000000
(.stop 127 t06944 t01976)
(.stop 127 t06945 t01976))
(.left false 953125000000000000000000000
(.stop 95 t06944 t01984)
(.stop 127 t06945 t01984)))))
(.right false 166000000000000000000000000
(.left true 2044141292572021484375000000
(.right false 83000000000000000000000000
(.left false 984375000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t06946 t01957)
(.stop 63 t06946 t01960))
(.right true 6875000000000000000000000
(.stop 159 t06947 t01957)
(.stop 63 t06947 t01960)))
(.right true 6875000000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t06946 t01964)
(.stop 159 t06947 t01964))
(.stop 95 t06948 t02012)))
(.right false 83000000000000000000000000
(.left false 984375000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t06949 t01957)
(.stop 63 t06949 t01960))
(.right true 6875000000000000000000000
(.stop 95 t06950 t01957)
(.stop 63 t06950 t01960)))
(.left false 984375000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t06949 t01964)
(.stop 63 t06949 t02012))
(.right true 6875000000000000000000000
(.stop 95 t06950 t01964)
(.stop 63 t06950 t02012)))))
(.right false 249000000000000000000000000
(.left true 2044141292572021484375000000
(.left false 984375000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t06946 t01972)
(.stop 63 t06946 t01979))
(.right true 6875000000000000000000000
(.stop 159 t06947 t01972)
(.stop 63 t06947 t01979)))
(.left false 984375000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t06949 t01972)
(.stop 63 t06949 t01979))
(.right true 6875000000000000000000000
(.stop 95 t06950 t01972)
(.stop 63 t06950 t01979))))
(.left true 2044141292572021484375000000
(.left false 984375000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t06946 t01981)
(.stop 63 t06946 t01985))
(.right true 6875000000000000000000000
(.stop 159 t06947 t01981)
(.stop 63 t06947 t01985)))
(.left false 984375000000000000000000000
(.stop 127 t06949 t01984)
(.stop 159 t06950 t01984))))))))))))
(.left true 3349609375000000000000000000
(.left false 875000000000000000000000000
(.left true 2681884765625000000000000000
(.left true 2384185791015625000000000000
(.left false 812500000000000000000000000
(.left true 2243976593017578125000000000
(.left false 781250000000000000000000000
(.stop 47 t06951 t01998)
(.stop 63 t06952 t01998))
(.stop 47 t06953 t01998))
(.left true 2243976593017578125000000000
(.left false 843750000000000000000000000
(.right false 166000000000000000000000000
(.stop 63 t06954 t01989)
(.stop 63 t06954 t01991))
(.right false 166000000000000000000000000
(.stop 95 t06955 t01989)
(.stop 95 t06955 t01991)))
(.left false 843750000000000000000000000
(.stop 47 t06956 t01998)
(.stop 47 t06957 t01998))))
(.left false 812500000000000000000000000
(.stop 63 t06958 t01998)
(.left true 2530117034912109375000000000
(.stop 47 t06959 t01998)
(.stop 31 t06960 t01998))))
(.left true 3003387451171875000000000000
(.left false 812500000000000000000000000
(.stop 31 t06961 t01998)
(.stop 31 t06962 t01998))
(.left false 812500000000000000000000000
(.stop 23 t06963 t01998)
(.stop 23 t06964 t01998))))
(.left true 2681884765625000000000000000
(.left false 937500000000000000000000000
(.left true 2384185791015625000000000000
(.left true 2243976593017578125000000000
(.left false 906250000000000000000000000
(.right false 166000000000000000000000000
(.left true 2175981998443603515625000000
(.stop 95 t06965 t01989)
(.stop 63 t06966 t01989))
(.left true 2175981998443603515625000000
(.stop 95 t06965 t01991)
(.stop 63 t06966 t01991)))
(.right false 166000000000000000000000000
(.left true 2175981998443603515625000000
(.stop 95 t06967 t01989)
(.stop 63 t06968 t01989))
(.left true 2175981998443603515625000000
(.stop 159 t06967 t01991)
(.stop 63 t06968 t01991))))
(.left false 906250000000000000000000000
(.stop 63 t06969 t01998)
(.stop 95 t06970 t01998)))
(.left true 2530117034912109375000000000
(.stop 63 t06971 t01998)
(.stop 47 t06972 t01998)))
(.left true 2384185791015625000000000000
(.left true 2243976593017578125000000000
(.left false 968750000000000000000000000
(.right false 166000000000000000000000000
(.left true 2175981998443603515625000000
(.left false 953125000000000000000000000
(.stop 95 t06973 t01989)
(.stop 95 t06974 t01989))
(.stop 95 t06975 t01989))
(.left true 2175981998443603515625000000
(.right false 249000000000000000000000000
(.stop 95 t06976 t01976)
(.stop 95 t06976 t01984))
(.stop 95 t06975 t01991)))
(.right false 166000000000000000000000000
(.left true 2175981998443603515625000000
(.right false 83000000000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t06977 t02011)
(.stop 95 t06978 t02011))
(.left false 984375000000000000000000000
(.stop 95 t06977 t02016)
(.stop 95 t06978 t02016)))
(.stop 95 t06979 t01989))
(.left true 2175981998443603515625000000
(.right false 249000000000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t06977 t01976)
(.stop 95 t06978 t01976))
(.stop 159 t06980 t01984))
(.stop 95 t06979 t01991))))
(.left false 968750000000000000000000000
(.right false 166000000000000000000000000
(.stop 63 t06981 t01989)
(.stop 63 t06981 t01991))
(.right false 166000000000000000000000000
(.stop 95 t06982 t01989)
(.stop 95 t06982 t01991))))
(.left true 2530117034912109375000000000
(.left false 968750000000000000000000000
(.stop 47 t06983 t01998)
(.stop 47 t06984 t01998))
(.stop 47 t06985 t01998))))
(.left false 937500000000000000000000000
(.left true 3003387451171875000000000000
(.stop 47 t06986 t01998)
(.stop 23 t06987 t01998))
(.left true 3003387451171875000000000000
(.stop 47 t06988 t01998)
(.stop 31 t06989 t01998)))))
(.left false 875000000000000000000000000
(.left true 4119873046875000000000000000
(.left true 3721466064453125000000000000
(.stop 23 t06990 t01998)
(.stop 23 t06991 t01998))
(.left true 4545745849609375000000000000
(.stop 15 t06992 t01998)
(.stop 15 t06993 t01998)))
(.left true 4119873046875000000000000000
(.left false 937500000000000000000000000
(.left true 3721466064453125000000000000
(.stop 23 t06994 t01998)
(.stop 15 t06995 t01998))
(.left true 3721466064453125000000000000
(.stop 23 t06996 t01998)
(.stop 23 t06997 t01998)))
(.left false 937500000000000000000000000
(.stop 23 t06998 t01998)
(.left true 4545745849609375000000000000
(.stop 15 t06999 t01998)
(.stop 15 t07000 t01998))))))))))

theorem tree00_ok : Route.test 92 359 56427910520396 tree00 x0 y0 = true := by
  decide +kernel

theorem proved (h : row ∈ pairs) : Packed.Proved (valid_wide row.band) (valid_narrow row.band)
    (pairForm row h) 92 359 row.intermediate := by
  intro i j hi hj
  have ha : i = false := hi.resolve_right (by norm_num [wide,row,Band.L])
  have hb : j = false := hj.resolve_right (by norm_num [narrow,row,Band.L])
  subst i j
  exact Route.sound (gx_ok h) (gy_ok h) x0_ok y0_ok tree00_ok

end Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R018
