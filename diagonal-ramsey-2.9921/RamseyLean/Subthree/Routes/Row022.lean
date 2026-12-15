import Subthree.CheckedTree
import Subthree.Sides.Part117
import Subthree.Sides.Part118
import Subthree.Sides.Part119
import Subthree.Sides.Part120
import Subthree.Sides.Part121
import Subthree.Sides.Part122

/-! All 2397 leaves for one intermediate bound. -/
noncomputable section
namespace Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R022
open Curve Tables Kernel

set_option maxHeartbeats 1500000000
set_option maxRecDepth 100000

def row : PairRow := ⟨.b1,11,6,-34,79014046,55601196665633⟩
theorem member : row ∈ pairs := by decide +kernel
def gx : Grid := ⟨220,92,0,340⟩
def gy : Grid := ⟨120,92,0,0⟩

lemma gx_ok (h : row ∈ pairs) : gx.Matches (pairForm row h) 92 false := by
  norm_num [Grid.Matches,Grid.param,Grid.offset,gx,pairForm,row,PairRow.s,PairRow.t,PairRow.z]

def x0 : Box := ⟨0,55000000000000000000000000,0,5000000000000000000000000000,0,1000000000000000000000000000,false⟩
lemma x0_ok : x0.Matches ((valid_wide row.band).initial false) := by
  constructor <;> norm_num [x0,Cells.Valid.initial,wide,row,Band.L,val,D]

def x1 : Box := ⟨55000000000000000000000000,0,0,55000000000000000000000000,0,1000000000000000000000000000,true⟩
lemma x1_ok : x1.Matches ((valid_wide row.band).initial true) := by
  constructor <;> norm_num [x1,Cells.Valid.initial,wide,row,Band.L,val,D]

lemma gy_ok (h : row ∈ pairs) : gy.Matches (pairForm row h) 92 true := by
  norm_num [Grid.Matches,Grid.param,Grid.offset,gy,pairForm,row,PairRow.s,PairRow.t,PairRow.z]

def y0 : Box := ⟨0,55000000000000000000000000,0,140000000000000000000000000,0,530000000000000000000000000,false⟩
lemma y0_ok : y0.Matches ((valid_narrow row.band).initial false) := by
  constructor <;> norm_num [y0,Cells.Valid.initial,narrow,row,Band.L,Band.U,Band.cap,val,D]

def y1 : Box := ⟨55000000000000000000000000,0,0,55000000000000000000000000,0,530000000000000000000000000,true⟩
lemma y1_ok : y1.Matches ((valid_narrow row.band).initial true) := by
  constructor <;> norm_num [y1,Cells.Valid.initial,narrow,row,Band.L,Band.U,Band.cap,val,D]

def t08655 : Card gx false := ⟨Group117.side08655,Group117.side08655_sound⟩
def t08656 : Card gy true := ⟨Group118.side08656,Group118.side08656_sound⟩
def t08657 : Card gx false := ⟨Group118.side08657,Group118.side08657_sound⟩
def t08658 : Card gy true := ⟨Group118.side08658,Group118.side08658_sound⟩
def t08659 : Card gy true := ⟨Group118.side08659,Group118.side08659_sound⟩
def t08660 : Card gx false := ⟨Group118.side08660,Group118.side08660_sound⟩
def t08661 : Card gy true := ⟨Group118.side08661,Group118.side08661_sound⟩
def t08662 : Card gx false := ⟨Group118.side08662,Group118.side08662_sound⟩
def t08663 : Card gx false := ⟨Group118.side08663,Group118.side08663_sound⟩
def t08664 : Card gy true := ⟨Group118.side08664,Group118.side08664_sound⟩
def t08665 : Card gy true := ⟨Group118.side08665,Group118.side08665_sound⟩
def t08666 : Card gx false := ⟨Group118.side08666,Group118.side08666_sound⟩
def t08667 : Card gx false := ⟨Group118.side08667,Group118.side08667_sound⟩
def t08668 : Card gy true := ⟨Group118.side08668,Group118.side08668_sound⟩
def t08669 : Card gy true := ⟨Group118.side08669,Group118.side08669_sound⟩
def t08670 : Card gy true := ⟨Group118.side08670,Group118.side08670_sound⟩
def t08671 : Card gy true := ⟨Group118.side08671,Group118.side08671_sound⟩
def t08672 : Card gy true := ⟨Group118.side08672,Group118.side08672_sound⟩
def t08673 : Card gy true := ⟨Group118.side08673,Group118.side08673_sound⟩
def t08674 : Card gy true := ⟨Group118.side08674,Group118.side08674_sound⟩
def t08675 : Card gy true := ⟨Group118.side08675,Group118.side08675_sound⟩
def t08676 : Card gy true := ⟨Group118.side08676,Group118.side08676_sound⟩
def t08677 : Card gy true := ⟨Group118.side08677,Group118.side08677_sound⟩
def t08678 : Card gy true := ⟨Group118.side08678,Group118.side08678_sound⟩
def t08679 : Card gx false := ⟨Group118.side08679,Group118.side08679_sound⟩
def t08680 : Card gx false := ⟨Group118.side08680,Group118.side08680_sound⟩
def t08681 : Card gx false := ⟨Group118.side08681,Group118.side08681_sound⟩
def t08682 : Card gx false := ⟨Group118.side08682,Group118.side08682_sound⟩
def t08683 : Card gx false := ⟨Group118.side08683,Group118.side08683_sound⟩
def t08684 : Card gx false := ⟨Group118.side08684,Group118.side08684_sound⟩
def t08685 : Card gx false := ⟨Group118.side08685,Group118.side08685_sound⟩
def t08686 : Card gx false := ⟨Group118.side08686,Group118.side08686_sound⟩
def t08687 : Card gx false := ⟨Group118.side08687,Group118.side08687_sound⟩
def t08688 : Card gx false := ⟨Group118.side08688,Group118.side08688_sound⟩
def t08689 : Card gx false := ⟨Group118.side08689,Group118.side08689_sound⟩
def t08690 : Card gx false := ⟨Group118.side08690,Group118.side08690_sound⟩
def t08691 : Card gx false := ⟨Group118.side08691,Group118.side08691_sound⟩
def t08692 : Card gy true := ⟨Group118.side08692,Group118.side08692_sound⟩
def t08693 : Card gx false := ⟨Group118.side08693,Group118.side08693_sound⟩
def t08694 : Card gx false := ⟨Group118.side08694,Group118.side08694_sound⟩
def t08695 : Card gx false := ⟨Group118.side08695,Group118.side08695_sound⟩
def t08696 : Card gx false := ⟨Group118.side08696,Group118.side08696_sound⟩
def t08697 : Card gx false := ⟨Group118.side08697,Group118.side08697_sound⟩
def t08698 : Card gx false := ⟨Group118.side08698,Group118.side08698_sound⟩
def t08699 : Card gx false := ⟨Group118.side08699,Group118.side08699_sound⟩
def t08700 : Card gx false := ⟨Group118.side08700,Group118.side08700_sound⟩
def t08701 : Card gx false := ⟨Group118.side08701,Group118.side08701_sound⟩
def t08702 : Card gx false := ⟨Group118.side08702,Group118.side08702_sound⟩
def t08703 : Card gx false := ⟨Group118.side08703,Group118.side08703_sound⟩
def t08704 : Card gx false := ⟨Group118.side08704,Group118.side08704_sound⟩
def t08705 : Card gx false := ⟨Group118.side08705,Group118.side08705_sound⟩
def t08706 : Card gx false := ⟨Group118.side08706,Group118.side08706_sound⟩
def t08707 : Card gx false := ⟨Group118.side08707,Group118.side08707_sound⟩
def t08708 : Card gx false := ⟨Group118.side08708,Group118.side08708_sound⟩
def t08709 : Card gx false := ⟨Group118.side08709,Group118.side08709_sound⟩
def t08710 : Card gx false := ⟨Group118.side08710,Group118.side08710_sound⟩
def t08711 : Card gx false := ⟨Group118.side08711,Group118.side08711_sound⟩
def t08712 : Card gx false := ⟨Group118.side08712,Group118.side08712_sound⟩
def t08713 : Card gx false := ⟨Group118.side08713,Group118.side08713_sound⟩
def t08714 : Card gx false := ⟨Group118.side08714,Group118.side08714_sound⟩
def t08715 : Card gx false := ⟨Group118.side08715,Group118.side08715_sound⟩
def t08716 : Card gx false := ⟨Group118.side08716,Group118.side08716_sound⟩
def t08717 : Card gx false := ⟨Group118.side08717,Group118.side08717_sound⟩
def t08718 : Card gx false := ⟨Group118.side08718,Group118.side08718_sound⟩
def t08719 : Card gx false := ⟨Group118.side08719,Group118.side08719_sound⟩
def t08720 : Card gx false := ⟨Group118.side08720,Group118.side08720_sound⟩
def t08721 : Card gx false := ⟨Group118.side08721,Group118.side08721_sound⟩
def t08722 : Card gx false := ⟨Group118.side08722,Group118.side08722_sound⟩
def t08723 : Card gx false := ⟨Group118.side08723,Group118.side08723_sound⟩
def t08724 : Card gx false := ⟨Group118.side08724,Group118.side08724_sound⟩
def t08725 : Card gx false := ⟨Group118.side08725,Group118.side08725_sound⟩
def t08726 : Card gx false := ⟨Group118.side08726,Group118.side08726_sound⟩
def t08727 : Card gx false := ⟨Group118.side08727,Group118.side08727_sound⟩
def t08728 : Card gx false := ⟨Group118.side08728,Group118.side08728_sound⟩
def t08729 : Card gx false := ⟨Group118.side08729,Group118.side08729_sound⟩
def t08730 : Card gx false := ⟨Group118.side08730,Group118.side08730_sound⟩
def t08731 : Card gx false := ⟨Group118.side08731,Group118.side08731_sound⟩
def t08732 : Card gx false := ⟨Group118.side08732,Group118.side08732_sound⟩
def t08733 : Card gx false := ⟨Group118.side08733,Group118.side08733_sound⟩
def t08734 : Card gx false := ⟨Group118.side08734,Group118.side08734_sound⟩
def t08735 : Card gx false := ⟨Group118.side08735,Group118.side08735_sound⟩
def t08736 : Card gx false := ⟨Group118.side08736,Group118.side08736_sound⟩
def t08737 : Card gx false := ⟨Group118.side08737,Group118.side08737_sound⟩
def t08738 : Card gx false := ⟨Group118.side08738,Group118.side08738_sound⟩
def t08739 : Card gx false := ⟨Group118.side08739,Group118.side08739_sound⟩
def t08740 : Card gx false := ⟨Group118.side08740,Group118.side08740_sound⟩
def t08741 : Card gx false := ⟨Group118.side08741,Group118.side08741_sound⟩
def t08742 : Card gx false := ⟨Group118.side08742,Group118.side08742_sound⟩
def t08743 : Card gx false := ⟨Group118.side08743,Group118.side08743_sound⟩
def t08744 : Card gx false := ⟨Group118.side08744,Group118.side08744_sound⟩
def t08745 : Card gx false := ⟨Group118.side08745,Group118.side08745_sound⟩
def t08746 : Card gx false := ⟨Group118.side08746,Group118.side08746_sound⟩
def t08747 : Card gx false := ⟨Group118.side08747,Group118.side08747_sound⟩
def t08748 : Card gx false := ⟨Group118.side08748,Group118.side08748_sound⟩
def t08749 : Card gx false := ⟨Group118.side08749,Group118.side08749_sound⟩
def t08750 : Card gx false := ⟨Group118.side08750,Group118.side08750_sound⟩
def t08751 : Card gx false := ⟨Group118.side08751,Group118.side08751_sound⟩
def t08752 : Card gx false := ⟨Group118.side08752,Group118.side08752_sound⟩
def t08753 : Card gx false := ⟨Group118.side08753,Group118.side08753_sound⟩
def t08754 : Card gx false := ⟨Group118.side08754,Group118.side08754_sound⟩
def t08755 : Card gx false := ⟨Group118.side08755,Group118.side08755_sound⟩
def t08756 : Card gx false := ⟨Group118.side08756,Group118.side08756_sound⟩
def t08757 : Card gx false := ⟨Group118.side08757,Group118.side08757_sound⟩
def t08758 : Card gx false := ⟨Group118.side08758,Group118.side08758_sound⟩
def t08759 : Card gx false := ⟨Group118.side08759,Group118.side08759_sound⟩
def t08760 : Card gx false := ⟨Group118.side08760,Group118.side08760_sound⟩
def t08761 : Card gx false := ⟨Group118.side08761,Group118.side08761_sound⟩
def t08762 : Card gx false := ⟨Group118.side08762,Group118.side08762_sound⟩
def t08763 : Card gx false := ⟨Group118.side08763,Group118.side08763_sound⟩
def t08764 : Card gx false := ⟨Group118.side08764,Group118.side08764_sound⟩
def t08765 : Card gx false := ⟨Group118.side08765,Group118.side08765_sound⟩
def t08766 : Card gx false := ⟨Group118.side08766,Group118.side08766_sound⟩
def t08767 : Card gx false := ⟨Group118.side08767,Group118.side08767_sound⟩
def t08768 : Card gx false := ⟨Group118.side08768,Group118.side08768_sound⟩
def t08769 : Card gx false := ⟨Group118.side08769,Group118.side08769_sound⟩
def t08770 : Card gx false := ⟨Group118.side08770,Group118.side08770_sound⟩
def t08771 : Card gx false := ⟨Group118.side08771,Group118.side08771_sound⟩
def t08772 : Card gx false := ⟨Group118.side08772,Group118.side08772_sound⟩
def t08773 : Card gx false := ⟨Group118.side08773,Group118.side08773_sound⟩
def t08774 : Card gx false := ⟨Group118.side08774,Group118.side08774_sound⟩
def t08775 : Card gx false := ⟨Group118.side08775,Group118.side08775_sound⟩
def t08776 : Card gx false := ⟨Group118.side08776,Group118.side08776_sound⟩
def t08777 : Card gx false := ⟨Group118.side08777,Group118.side08777_sound⟩
def t08778 : Card gx false := ⟨Group118.side08778,Group118.side08778_sound⟩
def t08779 : Card gx false := ⟨Group118.side08779,Group118.side08779_sound⟩
def t08780 : Card gx false := ⟨Group118.side08780,Group118.side08780_sound⟩
def t08781 : Card gx false := ⟨Group118.side08781,Group118.side08781_sound⟩
def t08782 : Card gx false := ⟨Group118.side08782,Group118.side08782_sound⟩
def t08783 : Card gx false := ⟨Group118.side08783,Group118.side08783_sound⟩
def t08784 : Card gx false := ⟨Group118.side08784,Group118.side08784_sound⟩
def t08785 : Card gx false := ⟨Group118.side08785,Group118.side08785_sound⟩
def t08786 : Card gx false := ⟨Group118.side08786,Group118.side08786_sound⟩
def t08787 : Card gx false := ⟨Group118.side08787,Group118.side08787_sound⟩
def t08788 : Card gx false := ⟨Group118.side08788,Group118.side08788_sound⟩
def t08789 : Card gx false := ⟨Group118.side08789,Group118.side08789_sound⟩
def t08790 : Card gx false := ⟨Group118.side08790,Group118.side08790_sound⟩
def t08791 : Card gx false := ⟨Group118.side08791,Group118.side08791_sound⟩
def t08792 : Card gx false := ⟨Group118.side08792,Group118.side08792_sound⟩
def t08793 : Card gx false := ⟨Group118.side08793,Group118.side08793_sound⟩
def t08794 : Card gx false := ⟨Group118.side08794,Group118.side08794_sound⟩
def t08795 : Card gx false := ⟨Group118.side08795,Group118.side08795_sound⟩
def t08796 : Card gx false := ⟨Group118.side08796,Group118.side08796_sound⟩
def t08797 : Card gx false := ⟨Group118.side08797,Group118.side08797_sound⟩
def t08798 : Card gx false := ⟨Group118.side08798,Group118.side08798_sound⟩
def t08799 : Card gx false := ⟨Group118.side08799,Group118.side08799_sound⟩
def t08800 : Card gx false := ⟨Group118.side08800,Group118.side08800_sound⟩
def t08801 : Card gx false := ⟨Group118.side08801,Group118.side08801_sound⟩
def t08802 : Card gx false := ⟨Group118.side08802,Group118.side08802_sound⟩
def t08803 : Card gx false := ⟨Group118.side08803,Group118.side08803_sound⟩
def t08804 : Card gx false := ⟨Group118.side08804,Group118.side08804_sound⟩
def t08805 : Card gx false := ⟨Group118.side08805,Group118.side08805_sound⟩
def t08806 : Card gx false := ⟨Group118.side08806,Group118.side08806_sound⟩
def t08807 : Card gx false := ⟨Group118.side08807,Group118.side08807_sound⟩
def t08808 : Card gx false := ⟨Group118.side08808,Group118.side08808_sound⟩
def t08809 : Card gx false := ⟨Group118.side08809,Group118.side08809_sound⟩
def t08810 : Card gx false := ⟨Group118.side08810,Group118.side08810_sound⟩
def t08811 : Card gx false := ⟨Group118.side08811,Group118.side08811_sound⟩
def t08812 : Card gx false := ⟨Group118.side08812,Group118.side08812_sound⟩
def t08813 : Card gx false := ⟨Group118.side08813,Group118.side08813_sound⟩
def t08814 : Card gx false := ⟨Group118.side08814,Group118.side08814_sound⟩
def t08815 : Card gx false := ⟨Group118.side08815,Group118.side08815_sound⟩
def t08816 : Card gx false := ⟨Group118.side08816,Group118.side08816_sound⟩
def t08817 : Card gx false := ⟨Group118.side08817,Group118.side08817_sound⟩
def t08818 : Card gx false := ⟨Group118.side08818,Group118.side08818_sound⟩
def t08819 : Card gx false := ⟨Group118.side08819,Group118.side08819_sound⟩
def t08820 : Card gx false := ⟨Group118.side08820,Group118.side08820_sound⟩
def t08821 : Card gx false := ⟨Group118.side08821,Group118.side08821_sound⟩
def t08822 : Card gx false := ⟨Group118.side08822,Group118.side08822_sound⟩
def t08823 : Card gx false := ⟨Group118.side08823,Group118.side08823_sound⟩
def t08824 : Card gx false := ⟨Group118.side08824,Group118.side08824_sound⟩
def t08825 : Card gx false := ⟨Group118.side08825,Group118.side08825_sound⟩
def t08826 : Card gx false := ⟨Group118.side08826,Group118.side08826_sound⟩
def t08827 : Card gx false := ⟨Group118.side08827,Group118.side08827_sound⟩
def t08828 : Card gx false := ⟨Group118.side08828,Group118.side08828_sound⟩
def t08829 : Card gx false := ⟨Group118.side08829,Group118.side08829_sound⟩
def t08830 : Card gx false := ⟨Group118.side08830,Group118.side08830_sound⟩
def t08831 : Card gx false := ⟨Group118.side08831,Group118.side08831_sound⟩
def t08832 : Card gx false := ⟨Group118.side08832,Group118.side08832_sound⟩
def t08833 : Card gx false := ⟨Group118.side08833,Group118.side08833_sound⟩
def t08834 : Card gx false := ⟨Group118.side08834,Group118.side08834_sound⟩
def t08835 : Card gx false := ⟨Group118.side08835,Group118.side08835_sound⟩
def t08836 : Card gx false := ⟨Group118.side08836,Group118.side08836_sound⟩
def t08837 : Card gx false := ⟨Group118.side08837,Group118.side08837_sound⟩
def t08838 : Card gx false := ⟨Group118.side08838,Group118.side08838_sound⟩
def t08839 : Card gx false := ⟨Group118.side08839,Group118.side08839_sound⟩
def t08840 : Card gx false := ⟨Group118.side08840,Group118.side08840_sound⟩
def t08841 : Card gx false := ⟨Group118.side08841,Group118.side08841_sound⟩
def t08842 : Card gx false := ⟨Group118.side08842,Group118.side08842_sound⟩
def t08843 : Card gx false := ⟨Group118.side08843,Group118.side08843_sound⟩
def t08844 : Card gx false := ⟨Group118.side08844,Group118.side08844_sound⟩
def t08845 : Card gx false := ⟨Group118.side08845,Group118.side08845_sound⟩
def t08846 : Card gx false := ⟨Group118.side08846,Group118.side08846_sound⟩
def t08847 : Card gx false := ⟨Group119.side08847,Group119.side08847_sound⟩
def t08848 : Card gx false := ⟨Group119.side08848,Group119.side08848_sound⟩
def t08849 : Card gx false := ⟨Group119.side08849,Group119.side08849_sound⟩
def t08850 : Card gx false := ⟨Group119.side08850,Group119.side08850_sound⟩
def t08851 : Card gx false := ⟨Group119.side08851,Group119.side08851_sound⟩
def t08852 : Card gx false := ⟨Group119.side08852,Group119.side08852_sound⟩
def t08853 : Card gx false := ⟨Group119.side08853,Group119.side08853_sound⟩
def t08854 : Card gx false := ⟨Group119.side08854,Group119.side08854_sound⟩
def t08855 : Card gx false := ⟨Group119.side08855,Group119.side08855_sound⟩
def t08856 : Card gx false := ⟨Group119.side08856,Group119.side08856_sound⟩
def t08857 : Card gx false := ⟨Group119.side08857,Group119.side08857_sound⟩
def t08858 : Card gx false := ⟨Group119.side08858,Group119.side08858_sound⟩
def t08859 : Card gx false := ⟨Group119.side08859,Group119.side08859_sound⟩
def t08860 : Card gx false := ⟨Group119.side08860,Group119.side08860_sound⟩
def t08861 : Card gx false := ⟨Group119.side08861,Group119.side08861_sound⟩
def t08862 : Card gx false := ⟨Group119.side08862,Group119.side08862_sound⟩
def t08863 : Card gx false := ⟨Group119.side08863,Group119.side08863_sound⟩
def t08864 : Card gx false := ⟨Group119.side08864,Group119.side08864_sound⟩
def t08865 : Card gx false := ⟨Group119.side08865,Group119.side08865_sound⟩
def t08866 : Card gx false := ⟨Group119.side08866,Group119.side08866_sound⟩
def t08867 : Card gx false := ⟨Group119.side08867,Group119.side08867_sound⟩
def t08868 : Card gx false := ⟨Group119.side08868,Group119.side08868_sound⟩
def t08869 : Card gx false := ⟨Group119.side08869,Group119.side08869_sound⟩
def t08870 : Card gx false := ⟨Group119.side08870,Group119.side08870_sound⟩
def t08871 : Card gx false := ⟨Group119.side08871,Group119.side08871_sound⟩
def t08872 : Card gx false := ⟨Group119.side08872,Group119.side08872_sound⟩
def t08873 : Card gx false := ⟨Group119.side08873,Group119.side08873_sound⟩
def t08874 : Card gx false := ⟨Group119.side08874,Group119.side08874_sound⟩
def t08875 : Card gx false := ⟨Group119.side08875,Group119.side08875_sound⟩
def t08876 : Card gx false := ⟨Group119.side08876,Group119.side08876_sound⟩
def t08877 : Card gx false := ⟨Group119.side08877,Group119.side08877_sound⟩
def t08878 : Card gx false := ⟨Group119.side08878,Group119.side08878_sound⟩
def t08879 : Card gx false := ⟨Group119.side08879,Group119.side08879_sound⟩
def t08880 : Card gx false := ⟨Group119.side08880,Group119.side08880_sound⟩
def t08881 : Card gx false := ⟨Group119.side08881,Group119.side08881_sound⟩
def t08882 : Card gx false := ⟨Group119.side08882,Group119.side08882_sound⟩
def t08883 : Card gx false := ⟨Group119.side08883,Group119.side08883_sound⟩
def t08884 : Card gx false := ⟨Group119.side08884,Group119.side08884_sound⟩
def t08885 : Card gx false := ⟨Group119.side08885,Group119.side08885_sound⟩
def t08886 : Card gx false := ⟨Group119.side08886,Group119.side08886_sound⟩
def t08887 : Card gx false := ⟨Group119.side08887,Group119.side08887_sound⟩
def t08888 : Card gx false := ⟨Group119.side08888,Group119.side08888_sound⟩
def t08889 : Card gx false := ⟨Group119.side08889,Group119.side08889_sound⟩
def t08890 : Card gx false := ⟨Group119.side08890,Group119.side08890_sound⟩
def t08891 : Card gx false := ⟨Group119.side08891,Group119.side08891_sound⟩
def t08892 : Card gx false := ⟨Group119.side08892,Group119.side08892_sound⟩
def t08893 : Card gx false := ⟨Group119.side08893,Group119.side08893_sound⟩
def t08894 : Card gx false := ⟨Group119.side08894,Group119.side08894_sound⟩
def t08895 : Card gx false := ⟨Group119.side08895,Group119.side08895_sound⟩
def t08896 : Card gx false := ⟨Group119.side08896,Group119.side08896_sound⟩
def t08897 : Card gx false := ⟨Group119.side08897,Group119.side08897_sound⟩
def t08898 : Card gx false := ⟨Group119.side08898,Group119.side08898_sound⟩
def t08899 : Card gx false := ⟨Group119.side08899,Group119.side08899_sound⟩
def t08900 : Card gx false := ⟨Group119.side08900,Group119.side08900_sound⟩
def t08901 : Card gx false := ⟨Group119.side08901,Group119.side08901_sound⟩
def t08902 : Card gx false := ⟨Group119.side08902,Group119.side08902_sound⟩
def t08903 : Card gx false := ⟨Group119.side08903,Group119.side08903_sound⟩
def t08904 : Card gx false := ⟨Group119.side08904,Group119.side08904_sound⟩
def t08905 : Card gx false := ⟨Group119.side08905,Group119.side08905_sound⟩
def t08906 : Card gx false := ⟨Group119.side08906,Group119.side08906_sound⟩
def t08907 : Card gx false := ⟨Group119.side08907,Group119.side08907_sound⟩
def t08908 : Card gx false := ⟨Group119.side08908,Group119.side08908_sound⟩
def t08909 : Card gx false := ⟨Group119.side08909,Group119.side08909_sound⟩
def t08910 : Card gx false := ⟨Group119.side08910,Group119.side08910_sound⟩
def t08911 : Card gx false := ⟨Group119.side08911,Group119.side08911_sound⟩
def t08912 : Card gx false := ⟨Group119.side08912,Group119.side08912_sound⟩
def t08913 : Card gx false := ⟨Group119.side08913,Group119.side08913_sound⟩
def t08914 : Card gx false := ⟨Group119.side08914,Group119.side08914_sound⟩
def t08915 : Card gx false := ⟨Group119.side08915,Group119.side08915_sound⟩
def t08916 : Card gx false := ⟨Group119.side08916,Group119.side08916_sound⟩
def t08917 : Card gx false := ⟨Group119.side08917,Group119.side08917_sound⟩
def t08918 : Card gx false := ⟨Group119.side08918,Group119.side08918_sound⟩
def t08919 : Card gx false := ⟨Group119.side08919,Group119.side08919_sound⟩
def t08920 : Card gx false := ⟨Group119.side08920,Group119.side08920_sound⟩
def t08921 : Card gx false := ⟨Group119.side08921,Group119.side08921_sound⟩
def t08922 : Card gx false := ⟨Group119.side08922,Group119.side08922_sound⟩
def t08923 : Card gx false := ⟨Group119.side08923,Group119.side08923_sound⟩
def t08924 : Card gx false := ⟨Group119.side08924,Group119.side08924_sound⟩
def t08925 : Card gx false := ⟨Group119.side08925,Group119.side08925_sound⟩
def t08926 : Card gx false := ⟨Group119.side08926,Group119.side08926_sound⟩
def t08927 : Card gx false := ⟨Group119.side08927,Group119.side08927_sound⟩
def t08928 : Card gx false := ⟨Group119.side08928,Group119.side08928_sound⟩
def t08929 : Card gx false := ⟨Group119.side08929,Group119.side08929_sound⟩
def t08930 : Card gx false := ⟨Group119.side08930,Group119.side08930_sound⟩
def t08931 : Card gx false := ⟨Group119.side08931,Group119.side08931_sound⟩
def t08932 : Card gx false := ⟨Group119.side08932,Group119.side08932_sound⟩
def t08933 : Card gx false := ⟨Group119.side08933,Group119.side08933_sound⟩
def t08934 : Card gx false := ⟨Group119.side08934,Group119.side08934_sound⟩
def t08935 : Card gx false := ⟨Group119.side08935,Group119.side08935_sound⟩
def t08936 : Card gx false := ⟨Group119.side08936,Group119.side08936_sound⟩
def t08937 : Card gx false := ⟨Group119.side08937,Group119.side08937_sound⟩
def t08938 : Card gx false := ⟨Group119.side08938,Group119.side08938_sound⟩
def t08939 : Card gx false := ⟨Group119.side08939,Group119.side08939_sound⟩
def t08940 : Card gx false := ⟨Group119.side08940,Group119.side08940_sound⟩
def t08941 : Card gx false := ⟨Group119.side08941,Group119.side08941_sound⟩
def t08942 : Card gx false := ⟨Group119.side08942,Group119.side08942_sound⟩
def t08943 : Card gx false := ⟨Group119.side08943,Group119.side08943_sound⟩
def t08944 : Card gx false := ⟨Group119.side08944,Group119.side08944_sound⟩
def t08945 : Card gx false := ⟨Group119.side08945,Group119.side08945_sound⟩
def t08946 : Card gx false := ⟨Group119.side08946,Group119.side08946_sound⟩
def t08947 : Card gx false := ⟨Group119.side08947,Group119.side08947_sound⟩
def t08948 : Card gx false := ⟨Group119.side08948,Group119.side08948_sound⟩
def t08949 : Card gx false := ⟨Group119.side08949,Group119.side08949_sound⟩
def t08950 : Card gx false := ⟨Group119.side08950,Group119.side08950_sound⟩
def t08951 : Card gx false := ⟨Group119.side08951,Group119.side08951_sound⟩
def t08952 : Card gx false := ⟨Group119.side08952,Group119.side08952_sound⟩
def t08953 : Card gx false := ⟨Group119.side08953,Group119.side08953_sound⟩
def t08954 : Card gx false := ⟨Group119.side08954,Group119.side08954_sound⟩
def t08955 : Card gx false := ⟨Group119.side08955,Group119.side08955_sound⟩
def t08956 : Card gx false := ⟨Group119.side08956,Group119.side08956_sound⟩
def t08957 : Card gx false := ⟨Group119.side08957,Group119.side08957_sound⟩
def t08958 : Card gx false := ⟨Group119.side08958,Group119.side08958_sound⟩
def t08959 : Card gx false := ⟨Group119.side08959,Group119.side08959_sound⟩
def t08960 : Card gx false := ⟨Group119.side08960,Group119.side08960_sound⟩
def t08961 : Card gx false := ⟨Group119.side08961,Group119.side08961_sound⟩
def t08962 : Card gx false := ⟨Group119.side08962,Group119.side08962_sound⟩
def t08963 : Card gx false := ⟨Group119.side08963,Group119.side08963_sound⟩
def t08964 : Card gx false := ⟨Group119.side08964,Group119.side08964_sound⟩
def t08965 : Card gx false := ⟨Group119.side08965,Group119.side08965_sound⟩
def t08966 : Card gx false := ⟨Group119.side08966,Group119.side08966_sound⟩
def t08967 : Card gx false := ⟨Group119.side08967,Group119.side08967_sound⟩
def t08968 : Card gx false := ⟨Group119.side08968,Group119.side08968_sound⟩
def t08969 : Card gx false := ⟨Group119.side08969,Group119.side08969_sound⟩
def t08970 : Card gx false := ⟨Group119.side08970,Group119.side08970_sound⟩
def t08971 : Card gx false := ⟨Group119.side08971,Group119.side08971_sound⟩
def t08972 : Card gx false := ⟨Group119.side08972,Group119.side08972_sound⟩
def t08973 : Card gx false := ⟨Group119.side08973,Group119.side08973_sound⟩
def t08974 : Card gx false := ⟨Group119.side08974,Group119.side08974_sound⟩
def t08975 : Card gx false := ⟨Group119.side08975,Group119.side08975_sound⟩
def t08976 : Card gx false := ⟨Group119.side08976,Group119.side08976_sound⟩
def t08977 : Card gx false := ⟨Group119.side08977,Group119.side08977_sound⟩
def t08978 : Card gx false := ⟨Group119.side08978,Group119.side08978_sound⟩
def t08979 : Card gx false := ⟨Group119.side08979,Group119.side08979_sound⟩
def t08980 : Card gx false := ⟨Group119.side08980,Group119.side08980_sound⟩
def t08981 : Card gx false := ⟨Group119.side08981,Group119.side08981_sound⟩
def t08982 : Card gx false := ⟨Group119.side08982,Group119.side08982_sound⟩
def t08983 : Card gx false := ⟨Group119.side08983,Group119.side08983_sound⟩
def t08984 : Card gx false := ⟨Group119.side08984,Group119.side08984_sound⟩
def t08985 : Card gx false := ⟨Group119.side08985,Group119.side08985_sound⟩
def t08986 : Card gx false := ⟨Group119.side08986,Group119.side08986_sound⟩
def t08987 : Card gx false := ⟨Group119.side08987,Group119.side08987_sound⟩
def t08988 : Card gx false := ⟨Group119.side08988,Group119.side08988_sound⟩
def t08989 : Card gx false := ⟨Group119.side08989,Group119.side08989_sound⟩
def t08990 : Card gx false := ⟨Group119.side08990,Group119.side08990_sound⟩
def t08991 : Card gx false := ⟨Group119.side08991,Group119.side08991_sound⟩
def t08992 : Card gx false := ⟨Group119.side08992,Group119.side08992_sound⟩
def t08993 : Card gx false := ⟨Group119.side08993,Group119.side08993_sound⟩
def t08994 : Card gx false := ⟨Group119.side08994,Group119.side08994_sound⟩
def t08995 : Card gx false := ⟨Group119.side08995,Group119.side08995_sound⟩
def t08996 : Card gx false := ⟨Group120.side08996,Group120.side08996_sound⟩
def t08997 : Card gx false := ⟨Group120.side08997,Group120.side08997_sound⟩
def t08998 : Card gx false := ⟨Group120.side08998,Group120.side08998_sound⟩
def t08999 : Card gx false := ⟨Group120.side08999,Group120.side08999_sound⟩
def t09000 : Card gx false := ⟨Group120.side09000,Group120.side09000_sound⟩
def t09001 : Card gx false := ⟨Group120.side09001,Group120.side09001_sound⟩
def t09002 : Card gx false := ⟨Group120.side09002,Group120.side09002_sound⟩
def t09003 : Card gy true := ⟨Group120.side09003,Group120.side09003_sound⟩
def t09004 : Card gy true := ⟨Group120.side09004,Group120.side09004_sound⟩
def t09005 : Card gx false := ⟨Group120.side09005,Group120.side09005_sound⟩
def t09006 : Card gx false := ⟨Group120.side09006,Group120.side09006_sound⟩
def t09007 : Card gx false := ⟨Group120.side09007,Group120.side09007_sound⟩
def t09008 : Card gx false := ⟨Group120.side09008,Group120.side09008_sound⟩
def t09009 : Card gx false := ⟨Group120.side09009,Group120.side09009_sound⟩
def t09010 : Card gx false := ⟨Group120.side09010,Group120.side09010_sound⟩
def t09011 : Card gx false := ⟨Group120.side09011,Group120.side09011_sound⟩
def t09012 : Card gx false := ⟨Group120.side09012,Group120.side09012_sound⟩
def t09013 : Card gx false := ⟨Group120.side09013,Group120.side09013_sound⟩
def t09014 : Card gx false := ⟨Group120.side09014,Group120.side09014_sound⟩
def t09015 : Card gx false := ⟨Group120.side09015,Group120.side09015_sound⟩
def t09016 : Card gx false := ⟨Group120.side09016,Group120.side09016_sound⟩
def t09017 : Card gx false := ⟨Group120.side09017,Group120.side09017_sound⟩
def t09018 : Card gx false := ⟨Group120.side09018,Group120.side09018_sound⟩
def t09019 : Card gx false := ⟨Group120.side09019,Group120.side09019_sound⟩
def t09020 : Card gx false := ⟨Group120.side09020,Group120.side09020_sound⟩
def t09021 : Card gx false := ⟨Group120.side09021,Group120.side09021_sound⟩
def t09022 : Card gx false := ⟨Group120.side09022,Group120.side09022_sound⟩
def t09023 : Card gx false := ⟨Group120.side09023,Group120.side09023_sound⟩
def t09024 : Card gx false := ⟨Group120.side09024,Group120.side09024_sound⟩
def t09025 : Card gx false := ⟨Group120.side09025,Group120.side09025_sound⟩
def t09026 : Card gx false := ⟨Group120.side09026,Group120.side09026_sound⟩
def t09027 : Card gx false := ⟨Group120.side09027,Group120.side09027_sound⟩
def t09028 : Card gx false := ⟨Group120.side09028,Group120.side09028_sound⟩
def t09029 : Card gx false := ⟨Group120.side09029,Group120.side09029_sound⟩
def t09030 : Card gx false := ⟨Group120.side09030,Group120.side09030_sound⟩
def t09031 : Card gx false := ⟨Group120.side09031,Group120.side09031_sound⟩
def t09032 : Card gx false := ⟨Group120.side09032,Group120.side09032_sound⟩
def t09033 : Card gx false := ⟨Group120.side09033,Group120.side09033_sound⟩
def t09034 : Card gx false := ⟨Group120.side09034,Group120.side09034_sound⟩
def t09035 : Card gx false := ⟨Group120.side09035,Group120.side09035_sound⟩
def t09036 : Card gx false := ⟨Group120.side09036,Group120.side09036_sound⟩
def t09037 : Card gx false := ⟨Group120.side09037,Group120.side09037_sound⟩
def t09038 : Card gx false := ⟨Group120.side09038,Group120.side09038_sound⟩
def t09039 : Card gx false := ⟨Group120.side09039,Group120.side09039_sound⟩
def t09040 : Card gx false := ⟨Group120.side09040,Group120.side09040_sound⟩
def t09041 : Card gx false := ⟨Group120.side09041,Group120.side09041_sound⟩
def t09042 : Card gx false := ⟨Group120.side09042,Group120.side09042_sound⟩
def t09043 : Card gx false := ⟨Group120.side09043,Group120.side09043_sound⟩
def t09044 : Card gx false := ⟨Group120.side09044,Group120.side09044_sound⟩
def t09045 : Card gx false := ⟨Group120.side09045,Group120.side09045_sound⟩
def t09046 : Card gx false := ⟨Group120.side09046,Group120.side09046_sound⟩
def t09047 : Card gx false := ⟨Group120.side09047,Group120.side09047_sound⟩
def t09048 : Card gx false := ⟨Group120.side09048,Group120.side09048_sound⟩
def t09049 : Card gx false := ⟨Group120.side09049,Group120.side09049_sound⟩
def t09050 : Card gx false := ⟨Group120.side09050,Group120.side09050_sound⟩
def t09051 : Card gx false := ⟨Group120.side09051,Group120.side09051_sound⟩
def t09052 : Card gx false := ⟨Group120.side09052,Group120.side09052_sound⟩
def t09053 : Card gx false := ⟨Group120.side09053,Group120.side09053_sound⟩
def t09054 : Card gx false := ⟨Group120.side09054,Group120.side09054_sound⟩
def t09055 : Card gx false := ⟨Group120.side09055,Group120.side09055_sound⟩
def t09056 : Card gx false := ⟨Group120.side09056,Group120.side09056_sound⟩
def t09057 : Card gx false := ⟨Group120.side09057,Group120.side09057_sound⟩
def t09058 : Card gx false := ⟨Group120.side09058,Group120.side09058_sound⟩
def t09059 : Card gx false := ⟨Group120.side09059,Group120.side09059_sound⟩
def t09060 : Card gx false := ⟨Group120.side09060,Group120.side09060_sound⟩
def t09061 : Card gx false := ⟨Group120.side09061,Group120.side09061_sound⟩
def t09062 : Card gx false := ⟨Group120.side09062,Group120.side09062_sound⟩
def t09063 : Card gx false := ⟨Group120.side09063,Group120.side09063_sound⟩
def t09064 : Card gx false := ⟨Group120.side09064,Group120.side09064_sound⟩
def t09065 : Card gx false := ⟨Group120.side09065,Group120.side09065_sound⟩
def t09066 : Card gx false := ⟨Group120.side09066,Group120.side09066_sound⟩
def t09067 : Card gx false := ⟨Group120.side09067,Group120.side09067_sound⟩
def t09068 : Card gx false := ⟨Group120.side09068,Group120.side09068_sound⟩
def t09069 : Card gx false := ⟨Group120.side09069,Group120.side09069_sound⟩
def t09070 : Card gx false := ⟨Group120.side09070,Group120.side09070_sound⟩
def t09071 : Card gx false := ⟨Group120.side09071,Group120.side09071_sound⟩
def t09072 : Card gx false := ⟨Group120.side09072,Group120.side09072_sound⟩
def t09073 : Card gx false := ⟨Group120.side09073,Group120.side09073_sound⟩
def t09074 : Card gx false := ⟨Group120.side09074,Group120.side09074_sound⟩
def t09075 : Card gx false := ⟨Group120.side09075,Group120.side09075_sound⟩
def t09076 : Card gx false := ⟨Group120.side09076,Group120.side09076_sound⟩
def t09077 : Card gx false := ⟨Group120.side09077,Group120.side09077_sound⟩
def t09078 : Card gx false := ⟨Group120.side09078,Group120.side09078_sound⟩
def t09079 : Card gx false := ⟨Group120.side09079,Group120.side09079_sound⟩
def t09080 : Card gx false := ⟨Group120.side09080,Group120.side09080_sound⟩
def t09081 : Card gx false := ⟨Group120.side09081,Group120.side09081_sound⟩
def t09082 : Card gx false := ⟨Group120.side09082,Group120.side09082_sound⟩
def t09083 : Card gx false := ⟨Group120.side09083,Group120.side09083_sound⟩
def t09084 : Card gx false := ⟨Group120.side09084,Group120.side09084_sound⟩
def t09085 : Card gx false := ⟨Group120.side09085,Group120.side09085_sound⟩
def t09086 : Card gx false := ⟨Group120.side09086,Group120.side09086_sound⟩
def t09087 : Card gx false := ⟨Group120.side09087,Group120.side09087_sound⟩
def t09088 : Card gx false := ⟨Group120.side09088,Group120.side09088_sound⟩
def t09089 : Card gx false := ⟨Group120.side09089,Group120.side09089_sound⟩
def t09090 : Card gx false := ⟨Group120.side09090,Group120.side09090_sound⟩
def t09091 : Card gx false := ⟨Group120.side09091,Group120.side09091_sound⟩
def t09092 : Card gx false := ⟨Group120.side09092,Group120.side09092_sound⟩
def t09093 : Card gx false := ⟨Group120.side09093,Group120.side09093_sound⟩
def t09094 : Card gx false := ⟨Group120.side09094,Group120.side09094_sound⟩
def t09095 : Card gx false := ⟨Group120.side09095,Group120.side09095_sound⟩
def t09096 : Card gx false := ⟨Group120.side09096,Group120.side09096_sound⟩
def t09097 : Card gx false := ⟨Group120.side09097,Group120.side09097_sound⟩
def t09098 : Card gx false := ⟨Group120.side09098,Group120.side09098_sound⟩
def t09099 : Card gx false := ⟨Group120.side09099,Group120.side09099_sound⟩
def t09100 : Card gx false := ⟨Group120.side09100,Group120.side09100_sound⟩
def t09101 : Card gx false := ⟨Group120.side09101,Group120.side09101_sound⟩
def t09102 : Card gx false := ⟨Group120.side09102,Group120.side09102_sound⟩
def t09103 : Card gx false := ⟨Group120.side09103,Group120.side09103_sound⟩
def t09104 : Card gx false := ⟨Group121.side09104,Group121.side09104_sound⟩
def t09105 : Card gx false := ⟨Group121.side09105,Group121.side09105_sound⟩
def t09106 : Card gx false := ⟨Group121.side09106,Group121.side09106_sound⟩
def t09107 : Card gx false := ⟨Group121.side09107,Group121.side09107_sound⟩
def t09108 : Card gx false := ⟨Group121.side09108,Group121.side09108_sound⟩
def t09109 : Card gx false := ⟨Group121.side09109,Group121.side09109_sound⟩
def t09110 : Card gx false := ⟨Group121.side09110,Group121.side09110_sound⟩
def t09111 : Card gx false := ⟨Group121.side09111,Group121.side09111_sound⟩
def t09112 : Card gx false := ⟨Group121.side09112,Group121.side09112_sound⟩
def t09113 : Card gx false := ⟨Group121.side09113,Group121.side09113_sound⟩
def t09114 : Card gx false := ⟨Group121.side09114,Group121.side09114_sound⟩
def t09115 : Card gx false := ⟨Group121.side09115,Group121.side09115_sound⟩
def t09116 : Card gx false := ⟨Group121.side09116,Group121.side09116_sound⟩
def t09117 : Card gx false := ⟨Group121.side09117,Group121.side09117_sound⟩
def t09118 : Card gx false := ⟨Group121.side09118,Group121.side09118_sound⟩
def t09119 : Card gx false := ⟨Group121.side09119,Group121.side09119_sound⟩
def t09120 : Card gx false := ⟨Group121.side09120,Group121.side09120_sound⟩
def t09121 : Card gx false := ⟨Group121.side09121,Group121.side09121_sound⟩
def t09122 : Card gx false := ⟨Group121.side09122,Group121.side09122_sound⟩
def t09123 : Card gx false := ⟨Group121.side09123,Group121.side09123_sound⟩
def t09124 : Card gx false := ⟨Group121.side09124,Group121.side09124_sound⟩
def t09125 : Card gx false := ⟨Group121.side09125,Group121.side09125_sound⟩
def t09126 : Card gx false := ⟨Group121.side09126,Group121.side09126_sound⟩
def t09127 : Card gx false := ⟨Group121.side09127,Group121.side09127_sound⟩
def t09128 : Card gx false := ⟨Group121.side09128,Group121.side09128_sound⟩
def t09129 : Card gx false := ⟨Group121.side09129,Group121.side09129_sound⟩
def t09130 : Card gx false := ⟨Group121.side09130,Group121.side09130_sound⟩
def t09131 : Card gx false := ⟨Group121.side09131,Group121.side09131_sound⟩
def t09132 : Card gx false := ⟨Group121.side09132,Group121.side09132_sound⟩
def t09133 : Card gx false := ⟨Group121.side09133,Group121.side09133_sound⟩
def t09134 : Card gx false := ⟨Group121.side09134,Group121.side09134_sound⟩
def t09135 : Card gx false := ⟨Group121.side09135,Group121.side09135_sound⟩
def t09136 : Card gx false := ⟨Group121.side09136,Group121.side09136_sound⟩
def t09137 : Card gx false := ⟨Group121.side09137,Group121.side09137_sound⟩
def t09138 : Card gx false := ⟨Group121.side09138,Group121.side09138_sound⟩
def t09139 : Card gx false := ⟨Group121.side09139,Group121.side09139_sound⟩
def t09140 : Card gx false := ⟨Group121.side09140,Group121.side09140_sound⟩
def t09141 : Card gx false := ⟨Group121.side09141,Group121.side09141_sound⟩
def t09142 : Card gx false := ⟨Group121.side09142,Group121.side09142_sound⟩
def t09143 : Card gx false := ⟨Group121.side09143,Group121.side09143_sound⟩
def t09144 : Card gx false := ⟨Group121.side09144,Group121.side09144_sound⟩
def t09145 : Card gx false := ⟨Group121.side09145,Group121.side09145_sound⟩
def t09146 : Card gx false := ⟨Group121.side09146,Group121.side09146_sound⟩
def t09147 : Card gx false := ⟨Group121.side09147,Group121.side09147_sound⟩
def t09148 : Card gx false := ⟨Group121.side09148,Group121.side09148_sound⟩
def t09149 : Card gx false := ⟨Group121.side09149,Group121.side09149_sound⟩
def t09150 : Card gx false := ⟨Group121.side09150,Group121.side09150_sound⟩
def t09151 : Card gx false := ⟨Group121.side09151,Group121.side09151_sound⟩
def t09152 : Card gx false := ⟨Group121.side09152,Group121.side09152_sound⟩
def t09153 : Card gx false := ⟨Group121.side09153,Group121.side09153_sound⟩
def t09154 : Card gx false := ⟨Group121.side09154,Group121.side09154_sound⟩
def t09155 : Card gx false := ⟨Group121.side09155,Group121.side09155_sound⟩
def t09156 : Card gx false := ⟨Group121.side09156,Group121.side09156_sound⟩
def t09157 : Card gx false := ⟨Group121.side09157,Group121.side09157_sound⟩
def t09158 : Card gx false := ⟨Group121.side09158,Group121.side09158_sound⟩
def t09159 : Card gx false := ⟨Group121.side09159,Group121.side09159_sound⟩
def t09160 : Card gx false := ⟨Group121.side09160,Group121.side09160_sound⟩
def t09161 : Card gx false := ⟨Group121.side09161,Group121.side09161_sound⟩
def t09162 : Card gx false := ⟨Group121.side09162,Group121.side09162_sound⟩
def t09163 : Card gx false := ⟨Group121.side09163,Group121.side09163_sound⟩
def t09164 : Card gx false := ⟨Group121.side09164,Group121.side09164_sound⟩
def t09165 : Card gy true := ⟨Group121.side09165,Group121.side09165_sound⟩
def t09166 : Card gx false := ⟨Group121.side09166,Group121.side09166_sound⟩
def t09167 : Card gx false := ⟨Group121.side09167,Group121.side09167_sound⟩
def t09168 : Card gx false := ⟨Group121.side09168,Group121.side09168_sound⟩
def t09169 : Card gx false := ⟨Group121.side09169,Group121.side09169_sound⟩
def t09170 : Card gx false := ⟨Group121.side09170,Group121.side09170_sound⟩
def t09171 : Card gx false := ⟨Group121.side09171,Group121.side09171_sound⟩
def t09172 : Card gx false := ⟨Group121.side09172,Group121.side09172_sound⟩
def t09173 : Card gx false := ⟨Group121.side09173,Group121.side09173_sound⟩
def t09174 : Card gx false := ⟨Group121.side09174,Group121.side09174_sound⟩
def t09175 : Card gx false := ⟨Group121.side09175,Group121.side09175_sound⟩
def t09176 : Card gx false := ⟨Group121.side09176,Group121.side09176_sound⟩
def t09177 : Card gx false := ⟨Group121.side09177,Group121.side09177_sound⟩
def t09178 : Card gx false := ⟨Group121.side09178,Group121.side09178_sound⟩
def t09179 : Card gx false := ⟨Group121.side09179,Group121.side09179_sound⟩
def t09180 : Card gx false := ⟨Group121.side09180,Group121.side09180_sound⟩
def t09181 : Card gx false := ⟨Group121.side09181,Group121.side09181_sound⟩
def t09182 : Card gx false := ⟨Group121.side09182,Group121.side09182_sound⟩
def t09183 : Card gy true := ⟨Group121.side09183,Group121.side09183_sound⟩
def t09184 : Card gx false := ⟨Group121.side09184,Group121.side09184_sound⟩
def t09185 : Card gx false := ⟨Group121.side09185,Group121.side09185_sound⟩
def t09186 : Card gx false := ⟨Group121.side09186,Group121.side09186_sound⟩
def t09187 : Card gx false := ⟨Group121.side09187,Group121.side09187_sound⟩
def t09188 : Card gx false := ⟨Group121.side09188,Group121.side09188_sound⟩
def t09189 : Card gx false := ⟨Group121.side09189,Group121.side09189_sound⟩
def t09190 : Card gx false := ⟨Group121.side09190,Group121.side09190_sound⟩
def t09191 : Card gx false := ⟨Group121.side09191,Group121.side09191_sound⟩
def t09192 : Card gx false := ⟨Group121.side09192,Group121.side09192_sound⟩
def t09193 : Card gx false := ⟨Group121.side09193,Group121.side09193_sound⟩
def t09194 : Card gx false := ⟨Group121.side09194,Group121.side09194_sound⟩
def t09195 : Card gx false := ⟨Group121.side09195,Group121.side09195_sound⟩
def t09196 : Card gx false := ⟨Group121.side09196,Group121.side09196_sound⟩
def t09197 : Card gx false := ⟨Group121.side09197,Group121.side09197_sound⟩
def t09198 : Card gx false := ⟨Group121.side09198,Group121.side09198_sound⟩
def t09199 : Card gx false := ⟨Group121.side09199,Group121.side09199_sound⟩
def t09200 : Card gx false := ⟨Group121.side09200,Group121.side09200_sound⟩
def t09201 : Card gx false := ⟨Group121.side09201,Group121.side09201_sound⟩
def t09202 : Card gx false := ⟨Group121.side09202,Group121.side09202_sound⟩
def t09203 : Card gy true := ⟨Group121.side09203,Group121.side09203_sound⟩
def t09204 : Card gy true := ⟨Group121.side09204,Group121.side09204_sound⟩
def t09205 : Card gx false := ⟨Group121.side09205,Group121.side09205_sound⟩
def t09206 : Card gx false := ⟨Group121.side09206,Group121.side09206_sound⟩
def t09207 : Card gx false := ⟨Group121.side09207,Group121.side09207_sound⟩
def t09208 : Card gx false := ⟨Group121.side09208,Group121.side09208_sound⟩
def t09209 : Card gx false := ⟨Group121.side09209,Group121.side09209_sound⟩
def t09210 : Card gx false := ⟨Group121.side09210,Group121.side09210_sound⟩
def t09211 : Card gx false := ⟨Group121.side09211,Group121.side09211_sound⟩
def t09212 : Card gx false := ⟨Group121.side09212,Group121.side09212_sound⟩
def t09213 : Card gx false := ⟨Group121.side09213,Group121.side09213_sound⟩
def t09214 : Card gx false := ⟨Group121.side09214,Group121.side09214_sound⟩
def t09215 : Card gx false := ⟨Group121.side09215,Group121.side09215_sound⟩
def t09216 : Card gx false := ⟨Group121.side09216,Group121.side09216_sound⟩
def t09217 : Card gx false := ⟨Group121.side09217,Group121.side09217_sound⟩
def t09218 : Card gx false := ⟨Group121.side09218,Group121.side09218_sound⟩
def t09219 : Card gx false := ⟨Group121.side09219,Group121.side09219_sound⟩
def t09220 : Card gx false := ⟨Group121.side09220,Group121.side09220_sound⟩
def t09221 : Card gx false := ⟨Group121.side09221,Group121.side09221_sound⟩
def t09222 : Card gy true := ⟨Group121.side09222,Group121.side09222_sound⟩
def t09223 : Card gy true := ⟨Group121.side09223,Group121.side09223_sound⟩
def t09224 : Card gx false := ⟨Group121.side09224,Group121.side09224_sound⟩
def t09225 : Card gx false := ⟨Group121.side09225,Group121.side09225_sound⟩
def t09226 : Card gx false := ⟨Group121.side09226,Group121.side09226_sound⟩
def t09227 : Card gx false := ⟨Group121.side09227,Group121.side09227_sound⟩
def t09228 : Card gx false := ⟨Group121.side09228,Group121.side09228_sound⟩
def t09229 : Card gx false := ⟨Group121.side09229,Group121.side09229_sound⟩
def t09230 : Card gx false := ⟨Group121.side09230,Group121.side09230_sound⟩
def t09231 : Card gx false := ⟨Group121.side09231,Group121.side09231_sound⟩
def t09232 : Card gx false := ⟨Group121.side09232,Group121.side09232_sound⟩
def t09233 : Card gx false := ⟨Group121.side09233,Group121.side09233_sound⟩
def t09234 : Card gx false := ⟨Group121.side09234,Group121.side09234_sound⟩
def t09235 : Card gx false := ⟨Group121.side09235,Group121.side09235_sound⟩
def t09236 : Card gx false := ⟨Group121.side09236,Group121.side09236_sound⟩
def t09237 : Card gx false := ⟨Group121.side09237,Group121.side09237_sound⟩
def t09238 : Card gx false := ⟨Group121.side09238,Group121.side09238_sound⟩
def t09239 : Card gx false := ⟨Group121.side09239,Group121.side09239_sound⟩
def t09240 : Card gy true := ⟨Group121.side09240,Group121.side09240_sound⟩
def t09241 : Card gy true := ⟨Group121.side09241,Group121.side09241_sound⟩
def t09242 : Card gx false := ⟨Group121.side09242,Group121.side09242_sound⟩
def t09243 : Card gx false := ⟨Group121.side09243,Group121.side09243_sound⟩
def t09244 : Card gx false := ⟨Group121.side09244,Group121.side09244_sound⟩
def t09245 : Card gx false := ⟨Group121.side09245,Group121.side09245_sound⟩
def t09246 : Card gx false := ⟨Group121.side09246,Group121.side09246_sound⟩
def t09247 : Card gx false := ⟨Group121.side09247,Group121.side09247_sound⟩
def t09248 : Card gx false := ⟨Group121.side09248,Group121.side09248_sound⟩
def t09249 : Card gy true := ⟨Group121.side09249,Group121.side09249_sound⟩
def t09250 : Card gy true := ⟨Group121.side09250,Group121.side09250_sound⟩
def t09251 : Card gx false := ⟨Group121.side09251,Group121.side09251_sound⟩
def t09252 : Card gx false := ⟨Group121.side09252,Group121.side09252_sound⟩
def t09253 : Card gx false := ⟨Group121.side09253,Group121.side09253_sound⟩
def t09254 : Card gx false := ⟨Group121.side09254,Group121.side09254_sound⟩
def t09255 : Card gx false := ⟨Group121.side09255,Group121.side09255_sound⟩
def t09256 : Card gx false := ⟨Group121.side09256,Group121.side09256_sound⟩
def t09257 : Card gx false := ⟨Group121.side09257,Group121.side09257_sound⟩
def t09258 : Card gx false := ⟨Group121.side09258,Group121.side09258_sound⟩
def t09259 : Card gx false := ⟨Group121.side09259,Group121.side09259_sound⟩
def t09260 : Card gx false := ⟨Group121.side09260,Group121.side09260_sound⟩
def t09261 : Card gx false := ⟨Group121.side09261,Group121.side09261_sound⟩
def t09262 : Card gx false := ⟨Group121.side09262,Group121.side09262_sound⟩
def t09263 : Card gx false := ⟨Group121.side09263,Group121.side09263_sound⟩
def t09264 : Card gx false := ⟨Group121.side09264,Group121.side09264_sound⟩
def t09265 : Card gx false := ⟨Group121.side09265,Group121.side09265_sound⟩
def t09266 : Card gx false := ⟨Group121.side09266,Group121.side09266_sound⟩
def t09267 : Card gx false := ⟨Group121.side09267,Group121.side09267_sound⟩
def t09268 : Card gx false := ⟨Group121.side09268,Group121.side09268_sound⟩
def t09269 : Card gx false := ⟨Group121.side09269,Group121.side09269_sound⟩
def t09270 : Card gx false := ⟨Group121.side09270,Group121.side09270_sound⟩
def t09271 : Card gx false := ⟨Group121.side09271,Group121.side09271_sound⟩
def t09272 : Card gx false := ⟨Group121.side09272,Group121.side09272_sound⟩
def t09273 : Card gx false := ⟨Group121.side09273,Group121.side09273_sound⟩
def t09274 : Card gx false := ⟨Group121.side09274,Group121.side09274_sound⟩
def t09275 : Card gx false := ⟨Group121.side09275,Group121.side09275_sound⟩
def t09276 : Card gx false := ⟨Group121.side09276,Group121.side09276_sound⟩
def t09277 : Card gx false := ⟨Group121.side09277,Group121.side09277_sound⟩
def t09278 : Card gx false := ⟨Group121.side09278,Group121.side09278_sound⟩
def t09279 : Card gx false := ⟨Group121.side09279,Group121.side09279_sound⟩
def t09280 : Card gx false := ⟨Group121.side09280,Group121.side09280_sound⟩
def t09281 : Card gy true := ⟨Group121.side09281,Group121.side09281_sound⟩
def t09282 : Card gy true := ⟨Group121.side09282,Group121.side09282_sound⟩
def t09283 : Card gx false := ⟨Group121.side09283,Group121.side09283_sound⟩
def t09284 : Card gx false := ⟨Group121.side09284,Group121.side09284_sound⟩
def t09285 : Card gy true := ⟨Group121.side09285,Group121.side09285_sound⟩
def t09286 : Card gy true := ⟨Group121.side09286,Group121.side09286_sound⟩
def t09287 : Card gy true := ⟨Group121.side09287,Group121.side09287_sound⟩
def t09288 : Card gy true := ⟨Group121.side09288,Group121.side09288_sound⟩
def t09289 : Card gx false := ⟨Group121.side09289,Group121.side09289_sound⟩
def t09290 : Card gx false := ⟨Group122.side09290,Group122.side09290_sound⟩
def t09291 : Card gx false := ⟨Group122.side09291,Group122.side09291_sound⟩
def t09292 : Card gx false := ⟨Group122.side09292,Group122.side09292_sound⟩
def t09293 : Card gx false := ⟨Group122.side09293,Group122.side09293_sound⟩
def t09294 : Card gx false := ⟨Group122.side09294,Group122.side09294_sound⟩
def t09295 : Card gx false := ⟨Group122.side09295,Group122.side09295_sound⟩
def t09296 : Card gy true := ⟨Group122.side09296,Group122.side09296_sound⟩
def t09297 : Card gy true := ⟨Group122.side09297,Group122.side09297_sound⟩
def t09298 : Card gx false := ⟨Group122.side09298,Group122.side09298_sound⟩
def t09299 : Card gy true := ⟨Group122.side09299,Group122.side09299_sound⟩
def t09300 : Card gy true := ⟨Group122.side09300,Group122.side09300_sound⟩
def t09301 : Card gx false := ⟨Group122.side09301,Group122.side09301_sound⟩
def t09302 : Card gx false := ⟨Group122.side09302,Group122.side09302_sound⟩
def t09303 : Card gx false := ⟨Group122.side09303,Group122.side09303_sound⟩
def t09304 : Card gx false := ⟨Group122.side09304,Group122.side09304_sound⟩
def t09305 : Card gx false := ⟨Group122.side09305,Group122.side09305_sound⟩
def t09306 : Card gx false := ⟨Group122.side09306,Group122.side09306_sound⟩
def t09307 : Card gx false := ⟨Group122.side09307,Group122.side09307_sound⟩
def t09308 : Card gx false := ⟨Group122.side09308,Group122.side09308_sound⟩
def t09309 : Card gx false := ⟨Group122.side09309,Group122.side09309_sound⟩
def t09310 : Card gx false := ⟨Group122.side09310,Group122.side09310_sound⟩
def t09311 : Card gx false := ⟨Group122.side09311,Group122.side09311_sound⟩
def t09312 : Card gx false := ⟨Group122.side09312,Group122.side09312_sound⟩
def t09313 : Card gx false := ⟨Group122.side09313,Group122.side09313_sound⟩
def t09314 : Card gx false := ⟨Group122.side09314,Group122.side09314_sound⟩
def t09315 : Card gx false := ⟨Group122.side09315,Group122.side09315_sound⟩
def t09316 : Card gx false := ⟨Group122.side09316,Group122.side09316_sound⟩
def t09317 : Card gx false := ⟨Group122.side09317,Group122.side09317_sound⟩
def t09318 : Card gx false := ⟨Group122.side09318,Group122.side09318_sound⟩
def t09319 : Card gx false := ⟨Group122.side09319,Group122.side09319_sound⟩
def t09320 : Card gx false := ⟨Group122.side09320,Group122.side09320_sound⟩
def t09321 : Card gx false := ⟨Group122.side09321,Group122.side09321_sound⟩
def t09322 : Card gx false := ⟨Group122.side09322,Group122.side09322_sound⟩
def t09323 : Card gx false := ⟨Group122.side09323,Group122.side09323_sound⟩
def t09324 : Card gx false := ⟨Group122.side09324,Group122.side09324_sound⟩
def t09325 : Card gx false := ⟨Group122.side09325,Group122.side09325_sound⟩
def t09326 : Card gx false := ⟨Group122.side09326,Group122.side09326_sound⟩
def t09327 : Card gx false := ⟨Group122.side09327,Group122.side09327_sound⟩
def t09328 : Card gx false := ⟨Group122.side09328,Group122.side09328_sound⟩
def t09329 : Card gx false := ⟨Group122.side09329,Group122.side09329_sound⟩
def t09330 : Card gx false := ⟨Group122.side09330,Group122.side09330_sound⟩
def t09331 : Card gx false := ⟨Group122.side09331,Group122.side09331_sound⟩
def t09332 : Card gx false := ⟨Group122.side09332,Group122.side09332_sound⟩
def t09333 : Card gx false := ⟨Group122.side09333,Group122.side09333_sound⟩
def t09334 : Card gx false := ⟨Group122.side09334,Group122.side09334_sound⟩
def t09335 : Card gx false := ⟨Group122.side09335,Group122.side09335_sound⟩
def t09336 : Card gx false := ⟨Group122.side09336,Group122.side09336_sound⟩
def t09337 : Card gx false := ⟨Group122.side09337,Group122.side09337_sound⟩
def t09338 : Card gx false := ⟨Group122.side09338,Group122.side09338_sound⟩
def t09339 : Card gx false := ⟨Group122.side09339,Group122.side09339_sound⟩
def t09340 : Card gx false := ⟨Group122.side09340,Group122.side09340_sound⟩
def t09341 : Card gx false := ⟨Group122.side09341,Group122.side09341_sound⟩
def t09342 : Card gx false := ⟨Group122.side09342,Group122.side09342_sound⟩
def t09343 : Card gx false := ⟨Group122.side09343,Group122.side09343_sound⟩
def t09344 : Card gx false := ⟨Group122.side09344,Group122.side09344_sound⟩
def t09345 : Card gx false := ⟨Group122.side09345,Group122.side09345_sound⟩
def t09346 : Card gx false := ⟨Group122.side09346,Group122.side09346_sound⟩
def t09347 : Card gx false := ⟨Group122.side09347,Group122.side09347_sound⟩
def t09348 : Card gx false := ⟨Group122.side09348,Group122.side09348_sound⟩
def t09349 : Card gx false := ⟨Group122.side09349,Group122.side09349_sound⟩
def t09350 : Card gx false := ⟨Group122.side09350,Group122.side09350_sound⟩
def t09351 : Card gx false := ⟨Group122.side09351,Group122.side09351_sound⟩
def t09352 : Card gx false := ⟨Group122.side09352,Group122.side09352_sound⟩
def t09353 : Card gx false := ⟨Group122.side09353,Group122.side09353_sound⟩
def t09354 : Card gx false := ⟨Group122.side09354,Group122.side09354_sound⟩
def t09355 : Card gx false := ⟨Group122.side09355,Group122.side09355_sound⟩
def t09356 : Card gx false := ⟨Group122.side09356,Group122.side09356_sound⟩
def t09357 : Card gx false := ⟨Group122.side09357,Group122.side09357_sound⟩
def t09358 : Card gx false := ⟨Group122.side09358,Group122.side09358_sound⟩
def t09359 : Card gx false := ⟨Group122.side09359,Group122.side09359_sound⟩
def t09360 : Card gx false := ⟨Group122.side09360,Group122.side09360_sound⟩
def t09361 : Card gx false := ⟨Group122.side09361,Group122.side09361_sound⟩
def t09362 : Card gx false := ⟨Group122.side09362,Group122.side09362_sound⟩
def t09363 : Card gx false := ⟨Group122.side09363,Group122.side09363_sound⟩
def t09364 : Card gx false := ⟨Group122.side09364,Group122.side09364_sound⟩
def t09365 : Card gx false := ⟨Group122.side09365,Group122.side09365_sound⟩
def t09366 : Card gx false := ⟨Group122.side09366,Group122.side09366_sound⟩
def t09367 : Card gx false := ⟨Group122.side09367,Group122.side09367_sound⟩
def t09368 : Card gx false := ⟨Group122.side09368,Group122.side09368_sound⟩
def t09369 : Card gx false := ⟨Group122.side09369,Group122.side09369_sound⟩
def t09370 : Card gx false := ⟨Group122.side09370,Group122.side09370_sound⟩
def t09371 : Card gx false := ⟨Group122.side09371,Group122.side09371_sound⟩
def t09372 : Card gx false := ⟨Group122.side09372,Group122.side09372_sound⟩
def t09373 : Card gx false := ⟨Group122.side09373,Group122.side09373_sound⟩
def t09374 : Card gx false := ⟨Group122.side09374,Group122.side09374_sound⟩
def t09375 : Card gx false := ⟨Group122.side09375,Group122.side09375_sound⟩
def t09376 : Card gx false := ⟨Group122.side09376,Group122.side09376_sound⟩
def t09377 : Card gx false := ⟨Group122.side09377,Group122.side09377_sound⟩
def t09378 : Card gx false := ⟨Group122.side09378,Group122.side09378_sound⟩

def tree11 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 265000000000000000000000000
(.left false 250000000000000000000000000
(.stop 47 t08655 t08656)
(.stop 47 t08657 t08656))
(.left false 250000000000000000000000000
(.stop 47 t08655 t08658)
(.right false 397500000000000000000000000
(.stop 47 t08657 t08659)
(.left false 375000000000000000000000000
(.stop 47 t08660 t08661)
(.stop 47 t08662 t08661)))))
(.right false 265000000000000000000000000
(.right false 132500000000000000000000000
(.stop 47 t08663 t08664)
(.stop 63 t08663 t08665))
(.right false 397500000000000000000000000
(.left false 750000000000000000000000000
(.stop 47 t08666 t08659)
(.stop 47 t08667 t08659))
(.left false 750000000000000000000000000
(.right true 41250000000000000000000000
(.stop 47 t08666 t08669)
(.stop 47 t08666 t08668))
(.right true 41250000000000000000000000
(.stop 47 t08667 t08669)
(.stop 47 t08667 t08668))))))

theorem tree11_ok : Route.test 92 359 55601196665633 tree11 x1 y1 = true := by
  decide +kernel

def tree10 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 265000000000000000000000000
(.left false 250000000000000000000000000
(.stop 47 t08655 t08670)
(.right false 132500000000000000000000000
(.stop 47 t08657 t08671)
(.stop 47 t08657 t08672)))
(.left false 250000000000000000000000000
(.right false 397500000000000000000000000
(.stop 47 t08655 t08673)
(.stop 63 t08655 t08674))
(.right false 397500000000000000000000000
(.left false 375000000000000000000000000
(.stop 47 t08660 t08673)
(.stop 47 t08662 t08673))
(.left false 375000000000000000000000000
(.stop 63 t08660 t08674)
(.stop 63 t08662 t08674)))))
(.right false 265000000000000000000000000
(.right false 132500000000000000000000000
(.stop 47 t08663 t08671)
(.right false 198750000000000000000000000
(.stop 63 t08663 t08675)
(.stop 63 t08663 t08676)))
(.right false 397500000000000000000000000
(.left false 750000000000000000000000000
(.right false 331250000000000000000000000
(.stop 47 t08666 t08677)
(.stop 63 t08666 t08678))
(.right false 331250000000000000000000000
(.stop 63 t08667 t08677)
(.stop 63 t08667 t08678)))
(.left false 750000000000000000000000000
(.left true 41250000000000000000000000
(.stop 63 t08680 t08674)
(.stop 63 t08679 t08674))
(.left true 41250000000000000000000000
(.stop 63 t08682 t08674)
(.stop 63 t08681 t08674))))))

theorem tree10_ok : Route.test 92 359 55601196665633 tree10 x1 y0 = true := by
  decide +kernel

def tree01 : Route gx gy :=
(.left false 500000000000000000000000000
(.left true 1291250000000000000000000000
(.left false 250000000000000000000000000
(.left true 364062500000000000000000000
(.right false 265000000000000000000000000
(.left false 125000000000000000000000000
(.left true 132265625000000000000000000
(.stop 47 t08683 t08656)
(.stop 63 t08684 t08656))
(.left true 132265625000000000000000000
(.stop 47 t08685 t08656)
(.stop 63 t08686 t08656)))
(.left false 125000000000000000000000000
(.left true 132265625000000000000000000
(.stop 63 t08683 t08658)
(.stop 95 t08684 t08658))
(.left true 132265625000000000000000000
(.left false 187500000000000000000000000
(.stop 63 t08687 t08658)
(.stop 63 t08688 t08658))
(.left true 228847656250000000000000000
(.stop 47 t08689 t08658)
(.stop 47 t08690 t08658)))))
(.left true 750390625000000000000000000
(.left false 125000000000000000000000000
(.left true 537910156250000000000000000
(.stop 47 t08691 t08692)
(.stop 47 t08693 t08692))
(.left true 537910156250000000000000000
(.stop 47 t08694 t08692)
(.stop 47 t08695 t08692)))
(.left false 125000000000000000000000000
(.left true 1001503906250000000000000000
(.right false 265000000000000000000000000
(.stop 47 t08696 t08656)
(.stop 47 t08696 t08658))
(.right false 265000000000000000000000000
(.stop 47 t08697 t08656)
(.left true 1141547851562500000000000000
(.stop 47 t08698 t08658)
(.stop 47 t08699 t08658))))
(.left true 1001503906250000000000000000
(.right false 265000000000000000000000000
(.stop 47 t08700 t08656)
(.stop 47 t08700 t08658))
(.right false 265000000000000000000000000
(.left false 187500000000000000000000000
(.stop 47 t08701 t08656)
(.stop 47 t08702 t08656))
(.left false 187500000000000000000000000
(.stop 47 t08701 t08658)
(.stop 47 t08702 t08658)))))))
(.left true 364062500000000000000000000
(.left false 375000000000000000000000000
(.right false 265000000000000000000000000
(.left true 132265625000000000000000000
(.stop 47 t08703 t08656)
(.left true 228847656250000000000000000
(.stop 47 t08704 t08656)
(.stop 47 t08705 t08656)))
(.left true 132265625000000000000000000
(.right false 397500000000000000000000000
(.stop 47 t08703 t08659)
(.stop 47 t08703 t08661))
(.left true 228847656250000000000000000
(.stop 47 t08704 t08658)
(.stop 47 t08705 t08658))))
(.right false 265000000000000000000000000
(.left true 132265625000000000000000000
(.stop 47 t08706 t08656)
(.stop 63 t08707 t08656))
(.left true 132265625000000000000000000
(.right false 397500000000000000000000000
(.stop 47 t08706 t08659)
(.stop 47 t08706 t08661))
(.left true 228847656250000000000000000
(.stop 47 t08708 t08658)
(.stop 47 t08709 t08658)))))
(.left true 750390625000000000000000000
(.left false 375000000000000000000000000
(.left true 537910156250000000000000000
(.stop 63 t08710 t08692)
(.right false 265000000000000000000000000
(.stop 47 t08711 t08656)
(.stop 47 t08711 t08658)))
(.right false 265000000000000000000000000
(.left true 537910156250000000000000000
(.stop 47 t08712 t08656)
(.stop 47 t08713 t08656))
(.left true 537910156250000000000000000
(.stop 47 t08712 t08658)
(.stop 63 t08713 t08658))))
(.left false 375000000000000000000000000
(.left true 1001503906250000000000000000
(.right false 265000000000000000000000000
(.stop 47 t08714 t08656)
(.stop 63 t08714 t08658))
(.left false 312500000000000000000000000
(.right false 265000000000000000000000000
(.stop 47 t08715 t08656)
(.stop 63 t08715 t08658))
(.right false 265000000000000000000000000
(.stop 47 t08716 t08656)
(.left true 1141547851562500000000000000
(.stop 47 t08717 t08658)
(.stop 47 t08718 t08658)))))
(.left true 1001503906250000000000000000
(.right false 265000000000000000000000000
(.stop 63 t08719 t08656)
(.left false 437500000000000000000000000
(.stop 47 t08720 t08658)
(.stop 63 t08721 t08658)))
(.left false 437500000000000000000000000
(.right false 265000000000000000000000000
(.stop 63 t08722 t08656)
(.left true 1141547851562500000000000000
(.stop 47 t08723 t08658)
(.stop 47 t08724 t08658)))
(.right false 265000000000000000000000000
(.stop 63 t08725 t08656)
(.left true 1141547851562500000000000000
(.stop 47 t08726 t08658)
(.stop 47 t08727 t08658)))))))))
(.left true 2836562500000000000000000000
(.left false 250000000000000000000000000
(.left true 1986640625000000000000000000
(.left false 125000000000000000000000000
(.left true 1619628906250000000000000000
(.left true 1450610351562500000000000000
(.right false 265000000000000000000000000
(.stop 47 t08728 t08656)
(.stop 47 t08728 t08658))
(.right false 265000000000000000000000000
(.stop 47 t08729 t08656)
(.stop 47 t08729 t08658)))
(.left true 1798305664062500000000000000
(.left false 62500000000000000000000000
(.stop 47 t08730 t08692)
(.stop 47 t08731 t08692))
(.stop 47 t08732 t08692)))
(.left true 1619628906250000000000000000
(.left true 1450610351562500000000000000
(.left false 187500000000000000000000000
(.stop 47 t08733 t08692)
(.stop 47 t08734 t08692))
(.left false 187500000000000000000000000
(.stop 47 t08735 t08692)
(.stop 47 t08736 t08692)))
(.left true 1798305664062500000000000000
(.left false 187500000000000000000000000
(.stop 47 t08737 t08692)
(.stop 47 t08738 t08692))
(.left false 187500000000000000000000000
(.stop 31 t08739 t08692)
(.stop 31 t08740 t08692)))))
(.left false 125000000000000000000000000
(.left true 2392285156250000000000000000
(.left true 2184633789062500000000000000
(.stop 31 t08741 t08692)
(.stop 31 t08742 t08692))
(.stop 31 t08743 t08692))
(.left true 2392285156250000000000000000
(.left true 2184633789062500000000000000
(.stop 47 t08744 t08692)
(.stop 31 t08745 t08692))
(.stop 31 t08746 t08692))))
(.left true 1986640625000000000000000000
(.left false 375000000000000000000000000
(.left true 1619628906250000000000000000
(.left false 312500000000000000000000000
(.left true 1450610351562500000000000000
(.right false 265000000000000000000000000
(.stop 47 t08747 t08656)
(.stop 47 t08747 t08658))
(.right false 265000000000000000000000000
(.stop 47 t08748 t08656)
(.stop 47 t08748 t08658)))
(.left true 1450610351562500000000000000
(.right false 265000000000000000000000000
(.stop 47 t08749 t08656)
(.stop 47 t08749 t08658))
(.right false 265000000000000000000000000
(.stop 47 t08750 t08656)
(.stop 47 t08750 t08658))))
(.left false 312500000000000000000000000
(.left true 1798305664062500000000000000
(.right false 265000000000000000000000000
(.stop 47 t08751 t08656)
(.stop 47 t08751 t08658))
(.stop 47 t08752 t08692))
(.left true 1798305664062500000000000000
(.right false 265000000000000000000000000
(.stop 47 t08753 t08656)
(.stop 47 t08753 t08658))
(.right false 265000000000000000000000000
(.stop 47 t08754 t08656)
(.stop 47 t08754 t08658)))))
(.left true 1619628906250000000000000000
(.left false 437500000000000000000000000
(.left true 1450610351562500000000000000
(.right false 265000000000000000000000000
(.stop 47 t08755 t08656)
(.stop 63 t08755 t08658))
(.right false 265000000000000000000000000
(.stop 47 t08756 t08656)
(.left true 1533912353515625000000000000
(.stop 47 t08757 t08658)
(.stop 47 t08758 t08658))))
(.left true 1450610351562500000000000000
(.right false 265000000000000000000000000
(.stop 47 t08759 t08656)
(.stop 95 t08759 t08658))
(.right false 265000000000000000000000000
(.stop 95 t08760 t08656)
(.left true 1533912353515625000000000000
(.stop 63 t08761 t08658)
(.stop 95 t08762 t08658)))))
(.left false 437500000000000000000000000
(.left true 1798305664062500000000000000
(.right false 265000000000000000000000000
(.stop 47 t08763 t08656)
(.left true 1707760009765625000000000000
(.stop 47 t08764 t08658)
(.stop 47 t08765 t08658)))
(.right false 265000000000000000000000000
(.stop 47 t08766 t08656)
(.stop 47 t08766 t08658)))
(.left true 1798305664062500000000000000
(.right false 265000000000000000000000000
(.left true 1707760009765625000000000000
(.stop 47 t08767 t08656)
(.stop 47 t08768 t08656))
(.left true 1707760009765625000000000000
(.stop 63 t08767 t08658)
(.stop 63 t08768 t08658)))
(.right false 265000000000000000000000000
(.left true 1891265869140625000000000000
(.stop 47 t08769 t08656)
(.stop 47 t08770 t08656))
(.left true 1891265869140625000000000000
(.stop 47 t08769 t08658)
(.stop 47 t08770 t08658)))))))
(.left false 375000000000000000000000000
(.left true 2392285156250000000000000000
(.left true 2184633789062500000000000000
(.left false 312500000000000000000000000
(.stop 31 t08771 t08692)
(.stop 47 t08772 t08692))
(.left false 312500000000000000000000000
(.stop 31 t08773 t08692)
(.stop 31 t08774 t08692)))
(.left true 2609594726562500000000000000
(.stop 31 t08775 t08692)
(.stop 23 t08776 t08692)))
(.left true 2392285156250000000000000000
(.left false 437500000000000000000000000
(.left true 2184633789062500000000000000
(.right false 265000000000000000000000000
(.stop 31 t08777 t08656)
(.stop 47 t08777 t08658))
(.stop 31 t08778 t08692))
(.left true 2184633789062500000000000000
(.right false 265000000000000000000000000
(.stop 47 t08779 t08656)
(.stop 47 t08779 t08658))
(.stop 47 t08780 t08692)))
(.left false 437500000000000000000000000
(.stop 31 t08781 t08692)
(.left true 2609594726562500000000000000
(.stop 31 t08782 t08692)
(.stop 23 t08783 t08692)))))))
(.left false 250000000000000000000000000
(.left true 3841015625000000000000000000
(.left false 125000000000000000000000000
(.left true 3319472656250000000000000000
(.stop 23 t08784 t08692)
(.stop 23 t08785 t08692))
(.left true 3319472656250000000000000000
(.stop 23 t08786 t08692)
(.stop 23 t08787 t08692)))
(.left false 125000000000000000000000000
(.stop 23 t08788 t08692)
(.stop 23 t08789 t08692)))
(.left true 3841015625000000000000000000
(.left false 375000000000000000000000000
(.left true 3319472656250000000000000000
(.stop 23 t08790 t08692)
(.stop 23 t08791 t08692))
(.left true 3319472656250000000000000000
(.stop 31 t08792 t08692)
(.stop 23 t08793 t08692)))
(.left false 375000000000000000000000000
(.left true 4401191406250000000000000000
(.stop 23 t08794 t08692)
(.stop 15 t08795 t08692))
(.left true 4401191406250000000000000000
(.stop 23 t08796 t08692)
(.stop 15 t08797 t08692)))))))
(.left true 1291250000000000000000000000
(.left false 750000000000000000000000000
(.left true 364062500000000000000000000
(.right false 265000000000000000000000000
(.left true 132265625000000000000000000
(.stop 47 t08798 t08656)
(.left false 625000000000000000000000000
(.stop 63 t08799 t08656)
(.stop 63 t08800 t08656)))
(.left true 132265625000000000000000000
(.right false 397500000000000000000000000
(.stop 63 t08798 t08659)
(.stop 63 t08798 t08661))
(.left false 625000000000000000000000000
(.left true 228847656250000000000000000
(.stop 63 t08801 t08658)
(.stop 63 t08802 t08658))
(.right false 397500000000000000000000000
(.stop 63 t08800 t08659)
(.stop 63 t08800 t08661)))))
(.left true 750390625000000000000000000
(.left false 625000000000000000000000000
(.right false 265000000000000000000000000
(.left true 537910156250000000000000000
(.stop 47 t08803 t08656)
(.stop 47 t08804 t08656))
(.left true 537910156250000000000000000
(.stop 63 t08803 t08658)
(.stop 63 t08804 t08658)))
(.right false 265000000000000000000000000
(.left true 537910156250000000000000000
(.stop 47 t08805 t08656)
(.stop 63 t08806 t08656))
(.left true 537910156250000000000000000
(.stop 63 t08805 t08658)
(.stop 63 t08806 t08658))))
(.left false 625000000000000000000000000
(.left true 1001503906250000000000000000
(.right false 265000000000000000000000000
(.stop 63 t08807 t08656)
(.left false 562500000000000000000000000
(.stop 63 t08808 t08658)
(.stop 63 t08809 t08658)))
(.right false 265000000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t08810 t08656)
(.left true 1141547851562500000000000000
(.stop 47 t08811 t08656)
(.stop 47 t08812 t08656)))
(.left false 562500000000000000000000000
(.left true 1141547851562500000000000000
(.stop 47 t08813 t08658)
(.stop 63 t08814 t08658))
(.left true 1141547851562500000000000000
(.stop 47 t08811 t08658)
(.stop 63 t08812 t08658)))))
(.left true 1001503906250000000000000000
(.right false 265000000000000000000000000
(.stop 63 t08815 t08656)
(.left true 871118164062500000000000000
(.stop 47 t08816 t08658)
(.stop 63 t08817 t08658)))
(.right false 265000000000000000000000000
(.left false 687500000000000000000000000
(.left true 1141547851562500000000000000
(.stop 47 t08818 t08656)
(.stop 47 t08819 t08656))
(.left true 1141547851562500000000000000
(.stop 47 t08820 t08656)
(.stop 63 t08821 t08656)))
(.left false 687500000000000000000000000
(.left true 1141547851562500000000000000
(.stop 47 t08818 t08658)
(.stop 63 t08819 t08658))
(.left true 1141547851562500000000000000
(.stop 63 t08820 t08658)
(.stop 63 t08821 t08658))))))))
(.left true 364062500000000000000000000
(.right false 265000000000000000000000000
(.right false 132500000000000000000000000
(.stop 63 t08822 t08664)
(.left true 132265625000000000000000000
(.stop 47 t08823 t08665)
(.stop 63 t08824 t08665)))
(.left true 132265625000000000000000000
(.right false 397500000000000000000000000
(.stop 47 t08823 t08659)
(.stop 63 t08823 t08661))
(.right false 397500000000000000000000000
(.left true 228847656250000000000000000
(.stop 47 t08825 t08659)
(.stop 63 t08826 t08659))
(.left true 228847656250000000000000000
(.stop 63 t08825 t08661)
(.stop 63 t08826 t08661)))))
(.left true 750390625000000000000000000
(.right false 265000000000000000000000000
(.left false 875000000000000000000000000
(.left true 537910156250000000000000000
(.stop 47 t08827 t08656)
(.stop 63 t08828 t08656))
(.left true 537910156250000000000000000
(.stop 47 t08829 t08656)
(.stop 63 t08830 t08656)))
(.left false 875000000000000000000000000
(.left true 537910156250000000000000000
(.stop 63 t08827 t08658)
(.stop 63 t08828 t08658))
(.left true 537910156250000000000000000
(.stop 63 t08829 t08658)
(.stop 63 t08830 t08658))))
(.left false 875000000000000000000000000
(.left true 1001503906250000000000000000
(.right false 265000000000000000000000000
(.stop 63 t08831 t08656)
(.left true 871118164062500000000000000
(.stop 63 t08832 t08658)
(.stop 63 t08833 t08658)))
(.right false 265000000000000000000000000
(.left false 812500000000000000000000000
(.left true 1141547851562500000000000000
(.stop 47 t08834 t08656)
(.stop 63 t08835 t08656))
(.left true 1141547851562500000000000000
(.stop 47 t08836 t08656)
(.stop 63 t08837 t08656)))
(.left false 812500000000000000000000000
(.left true 1141547851562500000000000000
(.stop 63 t08834 t08658)
(.stop 63 t08835 t08658))
(.left true 1141547851562500000000000000
(.stop 63 t08836 t08658)
(.stop 63 t08837 t08658)))))
(.right false 265000000000000000000000000
(.left true 1001503906250000000000000000
(.stop 63 t08838 t08656)
(.left false 937500000000000000000000000
(.left true 1141547851562500000000000000
(.stop 47 t08839 t08656)
(.stop 63 t08840 t08656))
(.stop 95 t08841 t08656)))
(.left true 1001503906250000000000000000
(.right false 397500000000000000000000000
(.stop 63 t08838 t08659)
(.stop 63 t08838 t08661))
(.left false 937500000000000000000000000
(.left true 1141547851562500000000000000
(.stop 63 t08839 t08658)
(.stop 63 t08840 t08658))
(.left true 1141547851562500000000000000
(.stop 63 t08842 t08658)
(.stop 63 t08843 t08658)))))))))
(.left false 750000000000000000000000000
(.left true 2836562500000000000000000000
(.left true 1986640625000000000000000000
(.left false 625000000000000000000000000
(.left true 1619628906250000000000000000
(.left false 562500000000000000000000000
(.left true 1450610351562500000000000000
(.right false 265000000000000000000000000
(.stop 63 t08844 t08656)
(.left true 1369722900390625000000000000
(.stop 47 t08845 t08658)
(.stop 63 t08846 t08658)))
(.right false 265000000000000000000000000
(.left true 1533912353515625000000000000
(.stop 47 t08847 t08656)
(.stop 63 t08848 t08656))
(.left true 1533912353515625000000000000
(.stop 95 t08847 t08658)
(.left false 531250000000000000000000000
(.stop 63 t08849 t08658)
(.stop 63 t08850 t08658)))))
(.left true 1450610351562500000000000000
(.right false 265000000000000000000000000
(.stop 63 t08851 t08656)
(.left true 1369722900390625000000000000
(.stop 63 t08852 t08658)
(.stop 63 t08853 t08658)))
(.right false 265000000000000000000000000
(.left true 1533912353515625000000000000
(.stop 63 t08854 t08656)
(.left false 593750000000000000000000000
(.stop 47 t08855 t08656)
(.stop 63 t08856 t08656)))
(.left true 1533912353515625000000000000
(.left false 593750000000000000000000000
(.stop 63 t08857 t08658)
(.stop 63 t08858 t08658))
(.left false 593750000000000000000000000
(.stop 63 t08855 t08658)
(.stop 95 t08856 t08658))))))
(.left false 562500000000000000000000000
(.left true 1798305664062500000000000000
(.right false 265000000000000000000000000
(.left true 1707760009765625000000000000
(.left false 531250000000000000000000000
(.stop 47 t08859 t08656)
(.stop 47 t08860 t08656))
(.left false 531250000000000000000000000
(.stop 47 t08861 t08656)
(.stop 47 t08862 t08656)))
(.left true 1707760009765625000000000000
(.left false 531250000000000000000000000
(.stop 47 t08859 t08658)
(.stop 63 t08860 t08658))
(.left false 531250000000000000000000000
(.stop 47 t08861 t08658)
(.stop 63 t08862 t08658))))
(.right false 265000000000000000000000000
(.left true 1891265869140625000000000000
(.left false 531250000000000000000000000
(.stop 47 t08863 t08656)
(.stop 47 t08864 t08656))
(.stop 63 t08865 t08656))
(.left true 1891265869140625000000000000
(.left false 531250000000000000000000000
(.stop 47 t08863 t08658)
(.stop 47 t08864 t08658))
(.left false 531250000000000000000000000
(.stop 47 t08866 t08658)
(.stop 47 t08867 t08658)))))
(.left true 1798305664062500000000000000
(.right false 265000000000000000000000000
(.left true 1707760009765625000000000000
(.left false 593750000000000000000000000
(.stop 63 t08868 t08656)
(.stop 63 t08869 t08656))
(.left false 593750000000000000000000000
(.stop 63 t08870 t08656)
(.right false 132500000000000000000000000
(.stop 63 t08871 t08664)
(.stop 63 t08871 t08665))))
(.left true 1707760009765625000000000000
(.left false 593750000000000000000000000
(.stop 95 t08868 t08658)
(.right false 397500000000000000000000000
(.stop 63 t08869 t08659)
(.stop 63 t08869 t08661)))
(.left false 593750000000000000000000000
(.right false 397500000000000000000000000
(.stop 47 t08870 t08659)
(.stop 63 t08870 t08661))
(.right false 397500000000000000000000000
(.stop 63 t08871 t08659)
(.stop 63 t08871 t08661)))))
(.right false 265000000000000000000000000
(.left true 1891265869140625000000000000
(.left false 593750000000000000000000000
(.stop 63 t08872 t08656)
(.stop 127 t08873 t08656))
(.left false 593750000000000000000000000
(.stop 47 t08874 t08656)
(.stop 63 t08875 t08656)))
(.left true 1891265869140625000000000000
(.left false 593750000000000000000000000
(.stop 95 t08872 t08658)
(.right false 397500000000000000000000000
(.stop 63 t08873 t08659)
(.stop 63 t08873 t08661)))
(.left false 593750000000000000000000000
(.stop 63 t08874 t08658)
(.right false 397500000000000000000000000
(.stop 47 t08875 t08659)
(.stop 63 t08875 t08661))))))))
(.left true 1619628906250000000000000000
(.left false 687500000000000000000000000
(.right false 265000000000000000000000000
(.left true 1450610351562500000000000000
(.stop 63 t08876 t08656)
(.left true 1533912353515625000000000000
(.stop 63 t08877 t08656)
(.left false 656250000000000000000000000
(.stop 63 t08878 t08656)
(.stop 63 t08879 t08656))))
(.left true 1450610351562500000000000000
(.right false 397500000000000000000000000
(.stop 63 t08876 t08659)
(.stop 95 t08876 t08661))
(.left true 1533912353515625000000000000
(.left false 656250000000000000000000000
(.stop 63 t08880 t08658)
(.stop 63 t08881 t08658))
(.left false 656250000000000000000000000
(.stop 95 t08878 t08658)
(.stop 127 t08879 t08658)))))
(.right false 265000000000000000000000000
(.left true 1450610351562500000000000000
(.stop 95 t08882 t08656)
(.left true 1533912353515625000000000000
(.stop 95 t08883 t08656)
(.left false 718750000000000000000000000
(.stop 63 t08884 t08656)
(.stop 95 t08885 t08656))))
(.left true 1450610351562500000000000000
(.right false 397500000000000000000000000
(.stop 95 t08882 t08659)
(.stop 95 t08882 t08661))
(.left true 1533912353515625000000000000
(.left false 718750000000000000000000000
(.stop 63 t08886 t08658)
(.stop 63 t08887 t08658))
(.left false 718750000000000000000000000
(.stop 127 t08884 t08658)
(.stop 159 t08885 t08658))))))
(.left false 687500000000000000000000000
(.left true 1798305664062500000000000000
(.right false 265000000000000000000000000
(.left true 1707760009765625000000000000
(.left false 656250000000000000000000000
(.stop 191 t08888 t08656)
(.right false 132500000000000000000000000
(.stop 63 t08889 t08664)
(.stop 95 t08889 t08665)))
(.left false 656250000000000000000000000
(.right false 132500000000000000000000000
(.stop 95 t08890 t08664)
(.stop 95 t08890 t08665))
(.right false 132500000000000000000000000
(.left true 1752731018066406250000000000
(.stop 63 t08891 t08664)
(.stop 95 t08892 t08664))
(.left true 1752731018066406250000000000
(.stop 63 t08891 t08665)
(.stop 95 t08892 t08665)))))
(.left true 1707760009765625000000000000
(.left false 656250000000000000000000000
(.right false 397500000000000000000000000
(.stop 63 t08888 t08659)
(.stop 63 t08888 t08661))
(.right false 397500000000000000000000000
(.stop 95 t08889 t08659)
(.stop 95 t08889 t08661)))
(.left false 656250000000000000000000000
(.right false 397500000000000000000000000
(.stop 95 t08890 t08659)
(.stop 127 t08890 t08661))
(.right false 397500000000000000000000000
(.left true 1752731018066406250000000000
(.stop 95 t08891 t08659)
(.stop 95 t08892 t08659))
(.left true 1752731018066406250000000000
(.stop 95 t08891 t08661)
(.stop 95 t08892 t08661))))))
(.right false 265000000000000000000000000
(.left false 656250000000000000000000000
(.left true 1891265869140625000000000000
(.right false 132500000000000000000000000
(.stop 95 t08893 t08664)
(.stop 95 t08893 t08665))
(.right false 132500000000000000000000000
(.stop 63 t08894 t08664)
(.stop 63 t08894 t08665)))
(.left true 1891265869140625000000000000
(.right false 132500000000000000000000000
(.left true 1844483947753906250000000000
(.stop 95 t08895 t08664)
(.stop 95 t08896 t08664))
(.left true 1844483947753906250000000000
(.stop 95 t08895 t08665)
(.stop 95 t08896 t08665)))
(.right false 132500000000000000000000000
(.left true 1938651428222656250000000000
(.stop 63 t08897 t08664)
(.stop 63 t08898 t08664))
(.left true 1938651428222656250000000000
(.stop 63 t08897 t08665)
(.stop 63 t08898 t08665)))))
(.left false 656250000000000000000000000
(.left true 1891265869140625000000000000
(.right false 397500000000000000000000000
(.stop 95 t08893 t08659)
(.stop 127 t08893 t08661))
(.right false 397500000000000000000000000
(.stop 63 t08894 t08659)
(.stop 95 t08894 t08661)))
(.left true 1891265869140625000000000000
(.right false 397500000000000000000000000
(.left true 1844483947753906250000000000
(.stop 95 t08895 t08659)
(.stop 95 t08896 t08659))
(.left true 1844483947753906250000000000
(.stop 95 t08895 t08661)
(.stop 95 t08896 t08661)))
(.right false 397500000000000000000000000
(.left true 1938651428222656250000000000
(.stop 95 t08897 t08659)
(.stop 63 t08898 t08659))
(.left true 1938651428222656250000000000
(.stop 95 t08897 t08661)
(.stop 63 t08898 t08661)))))))
(.left true 1798305664062500000000000000
(.right false 265000000000000000000000000
(.left false 718750000000000000000000000
(.left true 1707760009765625000000000000
(.right false 132500000000000000000000000
(.stop 95 t08899 t08664)
(.stop 95 t08899 t08665))
(.right false 132500000000000000000000000
(.left true 1752731018066406250000000000
(.stop 95 t08900 t08664)
(.stop 95 t08901 t08664))
(.left true 1752731018066406250000000000
(.stop 95 t08900 t08665)
(.stop 127 t08901 t08665))))
(.left true 1707760009765625000000000000
(.right false 132500000000000000000000000
(.stop 95 t08902 t08664)
(.stop 95 t08902 t08665))
(.right false 132500000000000000000000000
(.left true 1752731018066406250000000000
(.stop 95 t08903 t08664)
(.stop 127 t08904 t08664))
(.left true 1752731018066406250000000000
(.stop 95 t08903 t08665)
(.left false 734375000000000000000000000
(.stop 95 t08905 t08665)
(.stop 95 t08906 t08665))))))
(.left false 718750000000000000000000000
(.left true 1707760009765625000000000000
(.right false 397500000000000000000000000
(.stop 95 t08899 t08659)
(.stop 95 t08899 t08661))
(.right false 397500000000000000000000000
(.left true 1752731018066406250000000000
(.stop 95 t08900 t08659)
(.left false 703125000000000000000000000
(.stop 95 t08907 t08659)
(.stop 95 t08908 t08659)))
(.left true 1752731018066406250000000000
(.stop 95 t08900 t08661)
(.left false 703125000000000000000000000
(.stop 95 t08907 t08661)
(.stop 95 t08908 t08661)))))
(.left true 1707760009765625000000000000
(.right false 397500000000000000000000000
(.stop 95 t08902 t08659)
(.stop 95 t08902 t08661))
(.right false 397500000000000000000000000
(.left true 1752731018066406250000000000
(.stop 95 t08903 t08659)
(.left false 734375000000000000000000000
(.stop 95 t08905 t08659)
(.stop 95 t08906 t08659)))
(.left true 1752731018066406250000000000
(.stop 95 t08903 t08661)
(.left false 734375000000000000000000000
(.stop 95 t08905 t08661)
(.stop 95 t08906 t08661)))))))
(.right false 265000000000000000000000000
(.left false 718750000000000000000000000
(.left true 1891265869140625000000000000
(.right false 132500000000000000000000000
(.left true 1844483947753906250000000000
(.left false 703125000000000000000000000
(.stop 63 t08909 t08664)
(.stop 63 t08910 t08664))
(.left false 703125000000000000000000000
(.stop 63 t08911 t08664)
(.stop 63 t08912 t08664)))
(.left true 1844483947753906250000000000
(.left false 703125000000000000000000000
(.stop 63 t08909 t08665)
(.stop 95 t08910 t08665))
(.left false 703125000000000000000000000
(.stop 63 t08911 t08665)
(.stop 95 t08912 t08665))))
(.right false 132500000000000000000000000
(.left true 1938651428222656250000000000
(.stop 95 t08913 t08664)
(.stop 63 t08914 t08664))
(.left true 1938651428222656250000000000
(.left false 703125000000000000000000000
(.stop 63 t08915 t08665)
(.stop 63 t08916 t08665))
(.stop 95 t08914 t08665))))
(.left true 1891265869140625000000000000
(.right false 132500000000000000000000000
(.left true 1844483947753906250000000000
(.left false 734375000000000000000000000
(.stop 95 t08917 t08664)
(.stop 95 t08918 t08664))
(.left false 734375000000000000000000000
(.stop 95 t08919 t08664)
(.stop 95 t08920 t08664)))
(.left true 1844483947753906250000000000
(.left false 734375000000000000000000000
(.stop 95 t08917 t08665)
(.stop 95 t08918 t08665))
(.left false 734375000000000000000000000
(.stop 95 t08919 t08665)
(.stop 95 t08920 t08665))))
(.right false 132500000000000000000000000
(.left true 1938651428222656250000000000
(.left false 734375000000000000000000000
(.stop 63 t08921 t08664)
(.stop 95 t08922 t08664))
(.stop 95 t08923 t08664))
(.left true 1938651428222656250000000000
(.left false 734375000000000000000000000
(.stop 95 t08921 t08665)
(.stop 95 t08922 t08665))
(.left false 734375000000000000000000000
(.stop 63 t08924 t08665)
(.stop 63 t08925 t08665))))))
(.left false 718750000000000000000000000
(.left true 1891265869140625000000000000
(.right false 397500000000000000000000000
(.left true 1844483947753906250000000000
(.left false 703125000000000000000000000
(.stop 95 t08909 t08659)
(.stop 95 t08910 t08659))
(.left false 703125000000000000000000000
(.stop 63 t08911 t08659)
(.stop 95 t08912 t08659)))
(.left true 1844483947753906250000000000
(.left false 703125000000000000000000000
(.stop 95 t08909 t08661)
(.stop 95 t08910 t08661))
(.left false 703125000000000000000000000
(.stop 95 t08911 t08661)
(.stop 95 t08912 t08661))))
(.right false 397500000000000000000000000
(.left true 1938651428222656250000000000
(.left false 703125000000000000000000000
(.stop 63 t08915 t08659)
(.stop 95 t08916 t08659))
(.stop 95 t08914 t08659))
(.left true 1938651428222656250000000000
(.left false 703125000000000000000000000
(.stop 63 t08915 t08661)
(.stop 95 t08916 t08661))
(.stop 95 t08914 t08661))))
(.left true 1891265869140625000000000000
(.right false 397500000000000000000000000
(.left true 1844483947753906250000000000
(.left false 734375000000000000000000000
(.stop 95 t08917 t08659)
(.stop 95 t08918 t08659))
(.left false 734375000000000000000000000
(.stop 95 t08919 t08659)
(.stop 95 t08920 t08659)))
(.left true 1844483947753906250000000000
(.left false 734375000000000000000000000
(.stop 95 t08917 t08661)
(.stop 95 t08918 t08661))
(.left false 734375000000000000000000000
(.stop 95 t08919 t08661)
(.stop 95 t08920 t08661))))
(.right false 397500000000000000000000000
(.left true 1938651428222656250000000000
(.left false 734375000000000000000000000
(.stop 95 t08921 t08659)
(.stop 95 t08922 t08659))
(.left false 734375000000000000000000000
(.stop 63 t08924 t08659)
(.stop 95 t08925 t08659)))
(.left true 1938651428222656250000000000
(.left false 734375000000000000000000000
(.stop 95 t08921 t08661)
(.stop 95 t08922 t08661))
(.left false 734375000000000000000000000
(.stop 63 t08924 t08661)
(.stop 95 t08925 t08661)))))))))))
(.left false 625000000000000000000000000
(.left true 2392285156250000000000000000
(.left false 562500000000000000000000000
(.left true 2184633789062500000000000000
(.right false 265000000000000000000000000
(.left true 2084429931640625000000000000
(.stop 47 t08926 t08656)
(.stop 47 t08927 t08656))
(.left true 2084429931640625000000000000
(.stop 47 t08926 t08658)
(.stop 47 t08927 t08658)))
(.right false 265000000000000000000000000
(.stop 47 t08928 t08656)
(.stop 47 t08928 t08658)))
(.left true 2184633789062500000000000000
(.right false 265000000000000000000000000
(.left true 2084429931640625000000000000
(.left false 593750000000000000000000000
(.stop 47 t08929 t08656)
(.stop 47 t08930 t08656))
(.stop 47 t08931 t08656))
(.left true 2084429931640625000000000000
(.left false 593750000000000000000000000
(.stop 47 t08929 t08658)
(.stop 47 t08930 t08658))
(.stop 47 t08931 t08658)))
(.right false 265000000000000000000000000
(.stop 47 t08932 t08656)
(.stop 47 t08932 t08658))))
(.left false 562500000000000000000000000
(.left true 2609594726562500000000000000
(.stop 31 t08933 t08692)
(.stop 23 t08934 t08692))
(.left true 2609594726562500000000000000
(.stop 31 t08935 t08692)
(.stop 31 t08936 t08692))))
(.left true 2392285156250000000000000000
(.left false 687500000000000000000000000
(.left true 2184633789062500000000000000
(.right false 265000000000000000000000000
(.left false 656250000000000000000000000
(.left true 2084429931640625000000000000
(.stop 47 t08937 t08656)
(.stop 47 t08938 t08656))
(.left true 2084429931640625000000000000
(.stop 63 t08939 t08656)
(.stop 47 t08940 t08656)))
(.left false 656250000000000000000000000
(.left true 2084429931640625000000000000
(.stop 63 t08937 t08658)
(.stop 47 t08938 t08658))
(.left true 2084429931640625000000000000
(.right false 397500000000000000000000000
(.stop 63 t08939 t08659)
(.stop 63 t08939 t08661))
(.stop 47 t08940 t08658))))
(.right false 265000000000000000000000000
(.left false 656250000000000000000000000
(.stop 47 t08941 t08656)
(.stop 47 t08942 t08656))
(.left false 656250000000000000000000000
(.stop 47 t08941 t08658)
(.stop 47 t08942 t08658))))
(.left true 2184633789062500000000000000
(.right false 265000000000000000000000000
(.left false 718750000000000000000000000
(.left true 2084429931640625000000000000
(.right false 132500000000000000000000000
(.stop 63 t08943 t08664)
(.stop 95 t08943 t08665))
(.stop 47 t08944 t08656))
(.left true 2084429931640625000000000000
(.right false 132500000000000000000000000
(.left true 2035233459472656250000000000
(.stop 63 t08945 t08664)
(.stop 63 t08946 t08664))
(.left true 2035233459472656250000000000
(.stop 63 t08945 t08665)
(.stop 63 t08946 t08665)))
(.stop 63 t08947 t08656)))
(.left false 718750000000000000000000000
(.left true 2084429931640625000000000000
(.right false 397500000000000000000000000
(.stop 95 t08943 t08659)
(.stop 95 t08943 t08661))
(.stop 63 t08944 t08658))
(.left true 2084429931640625000000000000
(.right false 397500000000000000000000000
(.left true 2035233459472656250000000000
(.stop 95 t08945 t08659)
(.stop 63 t08946 t08659))
(.left true 2035233459472656250000000000
(.stop 95 t08945 t08661)
(.stop 63 t08946 t08661)))
(.stop 95 t08947 t08658))))
(.right false 265000000000000000000000000
(.left false 718750000000000000000000000
(.stop 47 t08948 t08656)
(.stop 63 t08949 t08656))
(.left false 718750000000000000000000000
(.stop 63 t08948 t08658)
(.left true 2287252197265625000000000000
(.stop 47 t08950 t08658)
(.stop 47 t08951 t08658))))))
(.left false 687500000000000000000000000
(.left true 2609594726562500000000000000
(.stop 47 t08952 t08692)
(.stop 31 t08953 t08692))
(.left true 2609594726562500000000000000
(.stop 63 t08954 t08692)
(.stop 31 t08955 t08692))))))
(.left true 3841015625000000000000000000
(.left false 625000000000000000000000000
(.left true 3319472656250000000000000000
(.left false 562500000000000000000000000
(.stop 23 t08956 t08692)
(.stop 23 t08957 t08692))
(.stop 23 t08958 t08692))
(.left true 3319472656250000000000000000
(.left false 687500000000000000000000000
(.stop 31 t08959 t08692)
(.stop 31 t08960 t08692))
(.stop 31 t08961 t08692)))
(.left false 625000000000000000000000000
(.left true 4401191406250000000000000000
(.stop 23 t08962 t08692)
(.stop 15 t08963 t08692))
(.left true 4401191406250000000000000000
(.stop 23 t08964 t08692)
(.stop 15 t08965 t08692)))))
(.left true 2836562500000000000000000000
(.left true 1986640625000000000000000000
(.left false 875000000000000000000000000
(.left true 1619628906250000000000000000
(.right false 265000000000000000000000000
(.left false 812500000000000000000000000
(.left true 1450610351562500000000000000
(.stop 95 t08966 t08656)
(.left true 1533912353515625000000000000
(.stop 95 t08967 t08656)
(.left false 781250000000000000000000000
(.stop 95 t08968 t08656)
(.stop 95 t08969 t08656))))
(.left true 1450610351562500000000000000
(.stop 95 t08970 t08656)
(.left false 843750000000000000000000000
(.left true 1533912353515625000000000000
(.stop 63 t08971 t08656)
(.stop 95 t08972 t08656))
(.left true 1533912353515625000000000000
(.stop 63 t08973 t08656)
(.stop 95 t08974 t08656)))))
(.left false 812500000000000000000000000
(.left true 1450610351562500000000000000
(.right false 397500000000000000000000000
(.stop 95 t08966 t08659)
(.stop 95 t08966 t08661))
(.left true 1533912353515625000000000000
(.right false 397500000000000000000000000
(.stop 95 t08967 t08659)
(.stop 95 t08967 t08661))
(.left false 781250000000000000000000000
(.right false 397500000000000000000000000
(.stop 63 t08968 t08659)
(.stop 63 t08968 t08661))
(.stop 159 t08969 t08658))))
(.left true 1450610351562500000000000000
(.right false 397500000000000000000000000
(.stop 95 t08970 t08659)
(.stop 95 t08970 t08661))
(.right false 397500000000000000000000000
(.left false 843750000000000000000000000
(.stop 127 t08975 t08659)
(.stop 95 t08976 t08659))
(.left true 1533912353515625000000000000
(.stop 95 t08977 t08661)
(.stop 127 t08978 t08661))))))
(.left false 812500000000000000000000000
(.left true 1798305664062500000000000000
(.right false 265000000000000000000000000
(.left false 781250000000000000000000000
(.left true 1707760009765625000000000000
(.right false 132500000000000000000000000
(.stop 95 t08979 t08664)
(.stop 95 t08979 t08665))
(.right false 132500000000000000000000000
(.left true 1752731018066406250000000000
(.stop 95 t08980 t08664)
(.left false 765625000000000000000000000
(.stop 95 t08981 t08664)
(.stop 95 t08982 t08664)))
(.left true 1752731018066406250000000000
(.stop 95 t08980 t08665)
(.left false 765625000000000000000000000
(.stop 95 t08981 t08665)
(.stop 95 t08982 t08665)))))
(.left true 1707760009765625000000000000
(.right false 132500000000000000000000000
(.stop 95 t08983 t08664)
(.stop 95 t08983 t08665))
(.right false 132500000000000000000000000
(.left true 1752731018066406250000000000
(.stop 95 t08984 t08664)
(.left false 796875000000000000000000000
(.stop 95 t08985 t08664)
(.stop 95 t08986 t08664)))
(.left true 1752731018066406250000000000
(.stop 95 t08984 t08665)
(.left false 796875000000000000000000000
(.stop 95 t08985 t08665)
(.stop 95 t08986 t08665))))))
(.left false 781250000000000000000000000
(.left true 1707760009765625000000000000
(.right false 397500000000000000000000000
(.stop 95 t08979 t08659)
(.stop 127 t08979 t08661))
(.right false 397500000000000000000000000
(.left true 1752731018066406250000000000
(.stop 95 t08980 t08659)
(.left false 765625000000000000000000000
(.stop 95 t08981 t08659)
(.stop 95 t08982 t08659)))
(.left true 1752731018066406250000000000
(.stop 127 t08980 t08661)
(.left false 765625000000000000000000000
(.stop 95 t08981 t08661)
(.stop 95 t08982 t08661)))))
(.left true 1707760009765625000000000000
(.right false 397500000000000000000000000
(.stop 95 t08983 t08659)
(.stop 127 t08983 t08661))
(.right false 397500000000000000000000000
(.left true 1752731018066406250000000000
(.stop 95 t08984 t08659)
(.left false 796875000000000000000000000
(.stop 95 t08985 t08659)
(.stop 95 t08986 t08659)))
(.left true 1752731018066406250000000000
(.stop 127 t08984 t08661)
(.left false 796875000000000000000000000
(.stop 95 t08985 t08661)
(.stop 95 t08986 t08661)))))))
(.right false 265000000000000000000000000
(.left false 781250000000000000000000000
(.left true 1891265869140625000000000000
(.right false 132500000000000000000000000
(.left true 1844483947753906250000000000
(.left false 765625000000000000000000000
(.stop 95 t08987 t08664)
(.stop 95 t08988 t08664))
(.left false 765625000000000000000000000
(.stop 95 t08989 t08664)
(.stop 95 t08990 t08664)))
(.left true 1844483947753906250000000000
(.left false 765625000000000000000000000
(.stop 95 t08987 t08665)
(.stop 95 t08988 t08665))
(.left false 765625000000000000000000000
(.stop 95 t08989 t08665)
(.stop 95 t08990 t08665))))
(.right false 132500000000000000000000000
(.left true 1938651428222656250000000000
(.left false 765625000000000000000000000
(.stop 95 t08991 t08664)
(.stop 95 t08992 t08664))
(.left false 765625000000000000000000000
(.stop 63 t08993 t08664)
(.stop 95 t08994 t08664)))
(.left true 1938651428222656250000000000
(.left false 765625000000000000000000000
(.stop 95 t08991 t08665)
(.stop 95 t08992 t08665))
(.left false 765625000000000000000000000
(.stop 95 t08993 t08665)
(.stop 95 t08994 t08665)))))
(.left true 1891265869140625000000000000
(.right false 132500000000000000000000000
(.left true 1844483947753906250000000000
(.left false 796875000000000000000000000
(.stop 95 t08995 t08664)
(.stop 95 t08996 t08664))
(.left false 796875000000000000000000000
(.stop 95 t08997 t08664)
(.stop 95 t08998 t08664)))
(.left true 1844483947753906250000000000
(.left false 796875000000000000000000000
(.stop 127 t08995 t08665)
(.stop 127 t08996 t08665))
(.left false 796875000000000000000000000
(.stop 127 t08997 t08665)
(.stop 127 t08998 t08665))))
(.right false 132500000000000000000000000
(.left false 796875000000000000000000000
(.left true 1938651428222656250000000000
(.stop 95 t08999 t08664)
(.stop 95 t09000 t08664))
(.left true 1938651428222656250000000000
(.stop 95 t09001 t08664)
(.stop 95 t09002 t08664)))
(.left true 1938651428222656250000000000
(.left false 796875000000000000000000000
(.stop 95 t08999 t08665)
(.stop 127 t09001 t08665))
(.left false 796875000000000000000000000
(.stop 95 t09000 t08665)
(.stop 95 t09002 t08665))))))
(.left false 781250000000000000000000000
(.left true 1891265869140625000000000000
(.right false 397500000000000000000000000
(.left true 1844483947753906250000000000
(.left false 765625000000000000000000000
(.stop 127 t08987 t08659)
(.stop 127 t08988 t08659))
(.left false 765625000000000000000000000
(.stop 95 t08989 t08659)
(.stop 127 t08990 t08659)))
(.left true 1844483947753906250000000000
(.left false 765625000000000000000000000
(.stop 127 t08987 t08661)
(.stop 127 t08988 t08661))
(.left false 765625000000000000000000000
(.stop 127 t08989 t08661)
(.stop 127 t08990 t08661))))
(.right false 397500000000000000000000000
(.left true 1938651428222656250000000000
(.left false 765625000000000000000000000
(.stop 95 t08991 t08659)
(.stop 127 t08992 t08659))
(.left false 765625000000000000000000000
(.stop 95 t08993 t08659)
(.stop 95 t08994 t08659)))
(.left true 1938651428222656250000000000
(.left false 765625000000000000000000000
(.stop 95 t08991 t08661)
(.stop 127 t08992 t08661))
(.left false 765625000000000000000000000
(.stop 95 t08993 t08661)
(.stop 95 t08994 t08661)))))
(.left true 1891265869140625000000000000
(.right false 397500000000000000000000000
(.left true 1844483947753906250000000000
(.left false 796875000000000000000000000
(.stop 127 t08995 t08659)
(.stop 127 t08996 t08659))
(.left false 796875000000000000000000000
(.stop 127 t08997 t08659)
(.stop 191 t08998 t08659)))
(.left true 1844483947753906250000000000
(.left false 796875000000000000000000000
(.stop 127 t08995 t08661)
(.stop 127 t08996 t08661))
(.left false 796875000000000000000000000
(.stop 159 t08997 t08661)
(.right false 463750000000000000000000000
(.stop 95 t08998 t09003)
(.stop 95 t08998 t09004)))))
(.right false 397500000000000000000000000
(.left true 1938651428222656250000000000
(.left false 796875000000000000000000000
(.stop 127 t08999 t08659)
(.stop 127 t09001 t08659))
(.left false 796875000000000000000000000
(.stop 95 t09000 t08659)
(.stop 95 t09002 t08659)))
(.left true 1938651428222656250000000000
(.left false 796875000000000000000000000
(.stop 127 t08999 t08661)
(.stop 159 t09001 t08661))
(.left false 796875000000000000000000000
(.stop 95 t09000 t08661)
(.stop 95 t09002 t08661))))))))
(.left true 1798305664062500000000000000
(.right false 265000000000000000000000000
(.left false 843750000000000000000000000
(.left true 1707760009765625000000000000
(.right false 132500000000000000000000000
(.stop 95 t09005 t08664)
(.stop 95 t09005 t08665))
(.right false 132500000000000000000000000
(.left true 1752731018066406250000000000
(.stop 95 t09006 t08664)
(.stop 127 t09007 t08664))
(.left true 1752731018066406250000000000
(.stop 95 t09006 t08665)
(.left false 828125000000000000000000000
(.stop 95 t09008 t08665)
(.stop 95 t09009 t08665)))))
(.left true 1707760009765625000000000000
(.right false 132500000000000000000000000
(.stop 95 t09010 t08664)
(.stop 95 t09010 t08665))
(.right false 132500000000000000000000000
(.left false 859375000000000000000000000
(.stop 95 t09011 t08664)
(.stop 95 t09012 t08664))
(.left true 1752731018066406250000000000
(.stop 95 t09013 t08665)
(.stop 127 t09014 t08665)))))
(.left false 843750000000000000000000000
(.left true 1707760009765625000000000000
(.right false 397500000000000000000000000
(.stop 95 t09005 t08659)
(.stop 95 t09005 t08661))
(.right false 397500000000000000000000000
(.left true 1752731018066406250000000000
(.stop 95 t09006 t08659)
(.left false 828125000000000000000000000
(.stop 95 t09008 t08659)
(.stop 95 t09009 t08659)))
(.left true 1752731018066406250000000000
(.stop 95 t09006 t08661)
(.left false 828125000000000000000000000
(.stop 95 t09008 t08661)
(.stop 95 t09009 t08661)))))
(.left true 1707760009765625000000000000
(.right false 397500000000000000000000000
(.stop 95 t09010 t08659)
(.stop 95 t09010 t08661))
(.right false 397500000000000000000000000
(.left true 1752731018066406250000000000
(.stop 95 t09013 t08659)
(.stop 159 t09014 t08659))
(.left true 1752731018066406250000000000
(.stop 95 t09013 t08661)
(.stop 159 t09014 t08661))))))
(.right false 265000000000000000000000000
(.left false 843750000000000000000000000
(.left true 1891265869140625000000000000
(.right false 132500000000000000000000000
(.left false 828125000000000000000000000
(.left true 1844483947753906250000000000
(.stop 95 t09015 t08664)
(.stop 95 t09016 t08664))
(.left true 1844483947753906250000000000
(.stop 95 t09017 t08664)
(.stop 95 t09018 t08664)))
(.left false 828125000000000000000000000
(.left true 1844483947753906250000000000
(.stop 95 t09015 t08665)
(.stop 127 t09016 t08665))
(.left true 1844483947753906250000000000
(.stop 95 t09017 t08665)
(.stop 127 t09018 t08665))))
(.right false 132500000000000000000000000
(.left false 828125000000000000000000000
(.left true 1938651428222656250000000000
(.stop 95 t09019 t08664)
(.stop 95 t09020 t08664))
(.left true 1938651428222656250000000000
(.stop 95 t09021 t08664)
(.stop 95 t09022 t08664)))
(.left false 828125000000000000000000000
(.left true 1938651428222656250000000000
(.stop 127 t09019 t08665)
(.stop 95 t09020 t08665))
(.left true 1938651428222656250000000000
(.stop 127 t09021 t08665)
(.stop 95 t09022 t08665)))))
(.left true 1891265869140625000000000000
(.right false 132500000000000000000000000
(.left false 859375000000000000000000000
(.left true 1844483947753906250000000000
(.stop 95 t09023 t08664)
(.stop 95 t09024 t08664))
(.left true 1844483947753906250000000000
(.stop 95 t09025 t08664)
(.stop 95 t09026 t08664)))
(.left false 859375000000000000000000000
(.left true 1844483947753906250000000000
(.stop 95 t09023 t08665)
(.stop 127 t09024 t08665))
(.left true 1844483947753906250000000000
(.stop 95 t09025 t08665)
(.stop 95 t09026 t08665))))
(.right false 132500000000000000000000000
(.left false 859375000000000000000000000
(.left true 1938651428222656250000000000
(.stop 95 t09027 t08664)
(.stop 95 t09028 t08664))
(.left true 1938651428222656250000000000
(.stop 95 t09029 t08664)
(.stop 95 t09030 t08664)))
(.left false 859375000000000000000000000
(.left true 1938651428222656250000000000
(.stop 95 t09027 t08665)
(.stop 95 t09028 t08665))
(.left true 1938651428222656250000000000
(.stop 95 t09029 t08665)
(.stop 95 t09030 t08665))))))
(.left false 843750000000000000000000000
(.left true 1891265869140625000000000000
(.right false 397500000000000000000000000
(.left true 1844483947753906250000000000
(.left false 828125000000000000000000000
(.stop 127 t09015 t08659)
(.stop 127 t09017 t08659))
(.left false 828125000000000000000000000
(.stop 159 t09016 t08659)
(.stop 127 t09018 t08659)))
(.left true 1844483947753906250000000000
(.left false 828125000000000000000000000
(.stop 127 t09015 t08661)
(.stop 127 t09017 t08661))
(.left false 828125000000000000000000000
(.stop 255 t09016 t08661)
(.stop 159 t09018 t08661))))
(.right false 397500000000000000000000000
(.left false 828125000000000000000000000
(.left true 1938651428222656250000000000
(.stop 127 t09019 t08659)
(.stop 95 t09020 t08659))
(.left true 1938651428222656250000000000
(.stop 127 t09021 t08659)
(.stop 95 t09022 t08659)))
(.left false 828125000000000000000000000
(.left true 1938651428222656250000000000
(.stop 159 t09019 t08661)
(.stop 127 t09020 t08661))
(.left true 1938651428222656250000000000
(.stop 127 t09021 t08661)
(.stop 127 t09022 t08661)))))
(.left true 1891265869140625000000000000
(.right false 397500000000000000000000000
(.left false 859375000000000000000000000
(.left true 1844483947753906250000000000
(.stop 95 t09023 t08659)
(.stop 127 t09024 t08659))
(.left true 1844483947753906250000000000
(.stop 95 t09025 t08659)
(.stop 127 t09026 t08659)))
(.left false 859375000000000000000000000
(.left true 1844483947753906250000000000
(.stop 127 t09023 t08661)
(.stop 127 t09024 t08661))
(.left true 1844483947753906250000000000
(.stop 95 t09025 t08661)
(.stop 127 t09026 t08661))))
(.right false 397500000000000000000000000
(.left false 859375000000000000000000000
(.left true 1938651428222656250000000000
(.stop 127 t09027 t08659)
(.stop 95 t09028 t08659))
(.left true 1938651428222656250000000000
(.stop 127 t09029 t08659)
(.stop 95 t09030 t08659)))
(.left false 859375000000000000000000000
(.left true 1938651428222656250000000000
(.stop 127 t09027 t08661)
(.stop 127 t09028 t08661))
(.left true 1938651428222656250000000000
(.stop 127 t09029 t08661)
(.stop 95 t09030 t08661))))))))))
(.left true 1619628906250000000000000000
(.right false 265000000000000000000000000
(.left false 937500000000000000000000000
(.left true 1450610351562500000000000000
(.stop 95 t09031 t08656)
(.right false 132500000000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t09032 t08664)
(.stop 95 t09033 t08664))
(.left false 906250000000000000000000000
(.stop 95 t09032 t08665)
(.stop 95 t09033 t08665))))
(.left true 1450610351562500000000000000
(.stop 63 t09034 t08656)
(.right false 132500000000000000000000000
(.stop 127 t09035 t08664)
(.left false 968750000000000000000000000
(.stop 95 t09036 t08665)
(.stop 95 t09037 t08665)))))
(.left false 937500000000000000000000000
(.left true 1450610351562500000000000000
(.stop 127 t09031 t08658)
(.right false 397500000000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t09032 t08659)
(.stop 95 t09033 t08659))
(.left false 906250000000000000000000000
(.stop 95 t09032 t08661)
(.stop 95 t09033 t08661))))
(.left true 1450610351562500000000000000
(.stop 95 t09034 t08658)
(.right false 397500000000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t09036 t08659)
(.stop 95 t09037 t08659))
(.left false 968750000000000000000000000
(.stop 95 t09036 t08661)
(.stop 95 t09037 t08661))))))
(.left false 937500000000000000000000000
(.left true 1798305664062500000000000000
(.right false 265000000000000000000000000
(.left false 906250000000000000000000000
(.left true 1707760009765625000000000000
(.right false 132500000000000000000000000
(.stop 95 t09038 t08664)
(.stop 95 t09038 t08665))
(.right false 132500000000000000000000000
(.stop 127 t09039 t08664)
(.left false 890625000000000000000000000
(.stop 95 t09040 t08665)
(.stop 95 t09041 t08665))))
(.left true 1707760009765625000000000000
(.stop 127 t09042 t08656)
(.right false 132500000000000000000000000
(.stop 95 t09043 t08664)
(.stop 127 t09043 t08665))))
(.left false 906250000000000000000000000
(.left true 1707760009765625000000000000
(.right false 397500000000000000000000000
(.stop 95 t09038 t08659)
(.stop 95 t09038 t08661))
(.right false 397500000000000000000000000
(.left false 890625000000000000000000000
(.stop 95 t09040 t08659)
(.stop 95 t09041 t08659))
(.left false 890625000000000000000000000
(.stop 127 t09040 t08661)
(.stop 95 t09041 t08661))))
(.left true 1707760009765625000000000000
(.right false 397500000000000000000000000
(.stop 95 t09042 t08659)
(.stop 95 t09042 t08661))
(.right false 397500000000000000000000000
(.stop 159 t09043 t08659)
(.stop 159 t09043 t08661)))))
(.right false 265000000000000000000000000
(.left false 906250000000000000000000000
(.left true 1891265869140625000000000000
(.right false 132500000000000000000000000
(.left false 890625000000000000000000000
(.left true 1844483947753906250000000000
(.stop 95 t09044 t08664)
(.stop 95 t09045 t08664))
(.stop 127 t09046 t08664))
(.left false 890625000000000000000000000
(.left true 1844483947753906250000000000
(.stop 95 t09044 t08665)
(.stop 95 t09045 t08665))
(.left true 1844483947753906250000000000
(.stop 95 t09047 t08665)
(.stop 95 t09048 t08665))))
(.right false 132500000000000000000000000
(.left false 890625000000000000000000000
(.stop 191 t09049 t08664)
(.stop 95 t09050 t08664))
(.left false 890625000000000000000000000
(.left true 1938651428222656250000000000
(.stop 95 t09051 t08665)
(.stop 95 t09052 t08665))
(.left true 1938651428222656250000000000
(.stop 95 t09053 t08665)
(.stop 95 t09054 t08665)))))
(.left true 1891265869140625000000000000
(.right false 132500000000000000000000000
(.left false 921875000000000000000000000
(.stop 95 t09055 t08664)
(.stop 95 t09056 t08664))
(.left false 921875000000000000000000000
(.left true 1844483947753906250000000000
(.stop 95 t09057 t08665)
(.stop 95 t09058 t08665))
(.stop 127 t09056 t08665)))
(.right false 132500000000000000000000000
(.left false 921875000000000000000000000
(.stop 95 t09059 t08664)
(.stop 95 t09060 t08664))
(.left false 921875000000000000000000000
(.stop 191 t09059 t08665)
(.stop 127 t09060 t08665)))))
(.left false 906250000000000000000000000
(.left true 1891265869140625000000000000
(.right false 397500000000000000000000000
(.left false 890625000000000000000000000
(.left true 1844483947753906250000000000
(.stop 95 t09044 t08659)
(.stop 95 t09045 t08659))
(.left true 1844483947753906250000000000
(.stop 95 t09047 t08659)
(.stop 95 t09048 t08659)))
(.left false 890625000000000000000000000
(.left true 1844483947753906250000000000
(.stop 95 t09044 t08661)
(.stop 127 t09045 t08661))
(.left true 1844483947753906250000000000
(.stop 95 t09047 t08661)
(.stop 95 t09048 t08661))))
(.right false 397500000000000000000000000
(.left false 890625000000000000000000000
(.left true 1938651428222656250000000000
(.stop 95 t09051 t08659)
(.stop 95 t09052 t08659))
(.left true 1938651428222656250000000000
(.stop 95 t09053 t08659)
(.stop 95 t09054 t08659)))
(.left false 890625000000000000000000000
(.left true 1938651428222656250000000000
(.stop 95 t09051 t08661)
(.stop 95 t09052 t08661))
(.left true 1938651428222656250000000000
(.stop 95 t09053 t08661)
(.stop 95 t09054 t08661)))))
(.left true 1891265869140625000000000000
(.right false 397500000000000000000000000
(.left false 921875000000000000000000000
(.left true 1844483947753906250000000000
(.stop 95 t09057 t08659)
(.stop 95 t09058 t08659))
(.stop 127 t09056 t08659))
(.left false 921875000000000000000000000
(.left true 1844483947753906250000000000
(.stop 95 t09057 t08661)
(.stop 95 t09058 t08661))
(.stop 127 t09056 t08661)))
(.right false 397500000000000000000000000
(.left false 921875000000000000000000000
(.left true 1938651428222656250000000000
(.stop 95 t09061 t08659)
(.stop 95 t09062 t08659))
(.stop 127 t09060 t08659))
(.left false 921875000000000000000000000
(.left true 1938651428222656250000000000
(.stop 95 t09061 t08661)
(.stop 95 t09062 t08661))
(.stop 127 t09060 t08661)))))))
(.right false 265000000000000000000000000
(.left true 1798305664062500000000000000
(.left false 968750000000000000000000000
(.left true 1707760009765625000000000000
(.stop 95 t09063 t08656)
(.right false 132500000000000000000000000
(.stop 95 t09064 t08664)
(.stop 95 t09064 t08665)))
(.left true 1707760009765625000000000000
(.stop 95 t09065 t08656)
(.right false 132500000000000000000000000
(.stop 95 t09066 t08664)
(.stop 95 t09066 t08665))))
(.left false 968750000000000000000000000
(.left true 1891265869140625000000000000
(.right false 132500000000000000000000000
(.stop 159 t09067 t08664)
(.left false 953125000000000000000000000
(.stop 95 t09068 t08665)
(.stop 95 t09069 t08665)))
(.right false 132500000000000000000000000
(.left false 953125000000000000000000000
(.stop 95 t09070 t08664)
(.stop 95 t09071 t08664))
(.left false 953125000000000000000000000
(.stop 95 t09070 t08665)
(.stop 95 t09071 t08665))))
(.left true 1891265869140625000000000000
(.right false 132500000000000000000000000
(.stop 95 t09072 t08664)
(.stop 255 t09072 t08665))
(.right false 132500000000000000000000000
(.stop 127 t09073 t08664)
(.left false 984375000000000000000000000
(.stop 95 t09074 t08665)
(.stop 95 t09075 t08665))))))
(.left true 1798305664062500000000000000
(.left false 968750000000000000000000000
(.right false 397500000000000000000000000
(.left true 1707760009765625000000000000
(.stop 95 t09063 t08659)
(.stop 95 t09064 t08659))
(.left true 1707760009765625000000000000
(.stop 95 t09063 t08661)
(.stop 127 t09064 t08661)))
(.right false 397500000000000000000000000
(.left true 1707760009765625000000000000
(.stop 95 t09065 t08659)
(.stop 95 t09066 t08659))
(.left true 1707760009765625000000000000
(.stop 95 t09065 t08661)
(.stop 95 t09066 t08661))))
(.left false 968750000000000000000000000
(.left true 1891265869140625000000000000
(.right false 397500000000000000000000000
(.left false 953125000000000000000000000
(.stop 127 t09068 t08659)
(.stop 95 t09069 t08659))
(.left false 953125000000000000000000000
(.stop 127 t09068 t08661)
(.stop 95 t09069 t08661)))
(.right false 397500000000000000000000000
(.left false 953125000000000000000000000
(.stop 127 t09070 t08659)
(.stop 95 t09071 t08659))
(.left false 953125000000000000000000000
(.stop 127 t09070 t08661)
(.stop 127 t09071 t08661))))
(.left true 1891265869140625000000000000
(.right false 397500000000000000000000000
(.stop 319 t09072 t08659)
(.stop 359 t09072 t08661))
(.right false 397500000000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t09074 t08659)
(.stop 95 t09075 t08659))
(.left false 984375000000000000000000000
(.stop 95 t09074 t08661)
(.stop 95 t09075 t08661))))))))))
(.left false 875000000000000000000000000
(.left true 2392285156250000000000000000
(.left false 812500000000000000000000000
(.left true 2184633789062500000000000000
(.right false 265000000000000000000000000
(.left false 781250000000000000000000000
(.left true 2084429931640625000000000000
(.right false 132500000000000000000000000
(.left true 2035233459472656250000000000
(.stop 95 t09076 t08664)
(.stop 63 t09077 t08664))
(.left true 2035233459472656250000000000
(.stop 95 t09076 t08665)
(.stop 63 t09077 t08665)))
(.stop 95 t09078 t08656))
(.left true 2084429931640625000000000000
(.right false 132500000000000000000000000
(.left false 796875000000000000000000000
(.stop 95 t09079 t08664)
(.stop 95 t09080 t08664))
(.left false 796875000000000000000000000
(.stop 159 t09079 t08665)
(.left true 2035233459472656250000000000
(.stop 95 t09081 t08665)
(.stop 63 t09082 t08665))))
(.left false 796875000000000000000000000
(.stop 63 t09083 t08656)
(.stop 63 t09084 t08656))))
(.left false 781250000000000000000000000
(.left true 2084429931640625000000000000
(.right false 397500000000000000000000000
(.left true 2035233459472656250000000000
(.stop 95 t09076 t08659)
(.stop 63 t09077 t08659))
(.left true 2035233459472656250000000000
(.stop 127 t09076 t08661)
(.stop 63 t09077 t08661)))
(.right false 397500000000000000000000000
(.stop 63 t09078 t08659)
(.stop 63 t09078 t08661)))
(.left true 2084429931640625000000000000
(.right false 397500000000000000000000000
(.left false 796875000000000000000000000
(.left true 2035233459472656250000000000
(.stop 95 t09085 t08659)
(.stop 63 t09086 t08659))
(.left true 2035233459472656250000000000
(.stop 95 t09081 t08659)
(.stop 63 t09082 t08659)))
(.left false 796875000000000000000000000
(.left true 2035233459472656250000000000
(.stop 95 t09085 t08661)
(.stop 63 t09086 t08661))
(.left true 2035233459472656250000000000
(.stop 95 t09081 t08661)
(.stop 63 t09082 t08661))))
(.right false 397500000000000000000000000
(.stop 95 t09087 t08659)
(.stop 95 t09087 t08661)))))
(.right false 265000000000000000000000000
(.left false 781250000000000000000000000
(.left true 2287252197265625000000000000
(.stop 47 t09088 t08656)
(.stop 47 t09089 t08656))
(.left true 2287252197265625000000000000
(.stop 47 t09090 t08656)
(.stop 47 t09091 t08656)))
(.left false 781250000000000000000000000
(.left true 2287252197265625000000000000
(.stop 47 t09088 t08658)
(.stop 47 t09089 t08658))
(.left true 2287252197265625000000000000
(.stop 47 t09090 t08658)
(.stop 47 t09091 t08658)))))
(.left true 2184633789062500000000000000
(.right false 265000000000000000000000000
(.left false 843750000000000000000000000
(.left true 2084429931640625000000000000
(.right false 132500000000000000000000000
(.left false 828125000000000000000000000
(.stop 127 t09092 t08664)
(.stop 191 t09093 t08664))
(.left false 828125000000000000000000000
(.left true 2035233459472656250000000000
(.stop 95 t09094 t08665)
(.stop 63 t09095 t08665))
(.left true 2035233459472656250000000000
(.stop 95 t09096 t08665)
(.stop 63 t09097 t08665))))
(.right false 132500000000000000000000000
(.stop 95 t09098 t08664)
(.stop 95 t09098 t08665)))
(.left true 2084429931640625000000000000
(.right false 132500000000000000000000000
(.left false 859375000000000000000000000
(.stop 191 t09099 t08664)
(.stop 127 t09100 t08664))
(.left false 859375000000000000000000000
(.left true 2035233459472656250000000000
(.stop 95 t09101 t08665)
(.stop 63 t09102 t08665))
(.left true 2035233459472656250000000000
(.stop 95 t09103 t08665)
(.stop 63 t09104 t08665))))
(.right false 132500000000000000000000000
(.stop 95 t09105 t08664)
(.stop 95 t09105 t08665))))
(.left false 843750000000000000000000000
(.left true 2084429931640625000000000000
(.right false 397500000000000000000000000
(.left false 828125000000000000000000000
(.left true 2035233459472656250000000000
(.stop 95 t09094 t08659)
(.stop 63 t09095 t08659))
(.left true 2035233459472656250000000000
(.stop 95 t09096 t08659)
(.stop 63 t09097 t08659)))
(.left false 828125000000000000000000000
(.left true 2035233459472656250000000000
(.stop 95 t09094 t08661)
(.stop 63 t09095 t08661))
(.left true 2035233459472656250000000000
(.stop 95 t09096 t08661)
(.stop 63 t09097 t08661))))
(.right false 397500000000000000000000000
(.stop 95 t09098 t08659)
(.stop 95 t09098 t08661)))
(.left true 2084429931640625000000000000
(.right false 397500000000000000000000000
(.left false 859375000000000000000000000
(.left true 2035233459472656250000000000
(.stop 95 t09101 t08659)
(.stop 63 t09102 t08659))
(.left true 2035233459472656250000000000
(.stop 95 t09103 t08659)
(.stop 95 t09104 t08659)))
(.left false 859375000000000000000000000
(.left true 2035233459472656250000000000
(.stop 95 t09101 t08661)
(.stop 95 t09102 t08661))
(.left true 2035233459472656250000000000
(.stop 95 t09103 t08661)
(.stop 95 t09104 t08661))))
(.right false 397500000000000000000000000
(.stop 95 t09105 t08659)
(.stop 95 t09105 t08661)))))
(.right false 265000000000000000000000000
(.left false 843750000000000000000000000
(.left true 2287252197265625000000000000
(.stop 47 t09106 t08656)
(.stop 47 t09107 t08656))
(.left true 2287252197265625000000000000
(.stop 63 t09108 t08656)
(.stop 47 t09109 t08656)))
(.left false 843750000000000000000000000
(.left true 2287252197265625000000000000
(.stop 63 t09106 t08658)
(.stop 47 t09107 t08658))
(.left true 2287252197265625000000000000
(.stop 63 t09108 t08658)
(.stop 47 t09109 t08658))))))
(.left false 812500000000000000000000000
(.left true 2609594726562500000000000000
(.left false 781250000000000000000000000
(.stop 47 t09110 t08692)
(.stop 47 t09111 t08692))
(.stop 31 t09112 t08692))
(.left true 2609594726562500000000000000
(.left false 843750000000000000000000000
(.stop 63 t09113 t08692)
(.right false 265000000000000000000000000
(.stop 47 t09114 t08656)
(.stop 47 t09114 t08658)))
(.stop 47 t09115 t08692))))
(.left true 2392285156250000000000000000
(.left false 937500000000000000000000000
(.left true 2184633789062500000000000000
(.right false 265000000000000000000000000
(.left false 906250000000000000000000000
(.left true 2084429931640625000000000000
(.right false 132500000000000000000000000
(.left false 890625000000000000000000000
(.stop 127 t09116 t08664)
(.stop 95 t09117 t08664))
(.left false 890625000000000000000000000
(.left true 2035233459472656250000000000
(.stop 95 t09118 t08665)
(.stop 63 t09119 t08665))
(.left true 2035233459472656250000000000
(.stop 95 t09120 t08665)
(.stop 95 t09121 t08665))))
(.right false 132500000000000000000000000
(.stop 95 t09122 t08664)
(.stop 127 t09122 t08665)))
(.left true 2084429931640625000000000000
(.right false 132500000000000000000000000
(.left false 921875000000000000000000000
(.stop 95 t09123 t08664)
(.stop 95 t09124 t08664))
(.left false 921875000000000000000000000
(.stop 127 t09123 t08665)
(.stop 95 t09124 t08665)))
(.right false 132500000000000000000000000
(.stop 95 t09125 t08664)
(.stop 127 t09125 t08665))))
(.left false 906250000000000000000000000
(.left true 2084429931640625000000000000
(.right false 397500000000000000000000000
(.left false 890625000000000000000000000
(.left true 2035233459472656250000000000
(.stop 95 t09118 t08659)
(.stop 95 t09119 t08659))
(.left true 2035233459472656250000000000
(.stop 95 t09120 t08659)
(.stop 95 t09121 t08659)))
(.left false 890625000000000000000000000
(.left true 2035233459472656250000000000
(.stop 95 t09118 t08661)
(.stop 95 t09119 t08661))
(.left true 2035233459472656250000000000
(.stop 95 t09120 t08661)
(.stop 95 t09121 t08661))))
(.right false 397500000000000000000000000
(.stop 127 t09122 t08659)
(.stop 159 t09122 t08661)))
(.left true 2084429931640625000000000000
(.right false 397500000000000000000000000
(.left false 921875000000000000000000000
(.stop 159 t09123 t08659)
(.stop 127 t09124 t08659))
(.left false 921875000000000000000000000
(.stop 159 t09123 t08661)
(.stop 127 t09124 t08661)))
(.right false 397500000000000000000000000
(.stop 159 t09125 t08659)
(.stop 255 t09125 t08661)))))
(.right false 265000000000000000000000000
(.left false 906250000000000000000000000
(.left true 2287252197265625000000000000
(.stop 63 t09126 t08656)
(.stop 47 t09127 t08656))
(.left true 2287252197265625000000000000
(.stop 63 t09128 t08656)
(.stop 47 t09129 t08656)))
(.left false 906250000000000000000000000
(.left true 2287252197265625000000000000
(.stop 95 t09126 t08658)
(.stop 47 t09127 t08658))
(.left true 2287252197265625000000000000
(.stop 95 t09128 t08658)
(.stop 47 t09129 t08658)))))
(.left true 2184633789062500000000000000
(.right false 265000000000000000000000000
(.left false 968750000000000000000000000
(.left true 2084429931640625000000000000
(.right false 132500000000000000000000000
(.left false 953125000000000000000000000
(.stop 95 t09130 t08664)
(.stop 95 t09131 t08664))
(.left false 953125000000000000000000000
(.stop 95 t09130 t08665)
(.stop 95 t09131 t08665)))
(.right false 132500000000000000000000000
(.stop 95 t09132 t08664)
(.stop 127 t09132 t08665)))
(.left true 2084429931640625000000000000
(.right false 132500000000000000000000000
(.stop 127 t09133 t08664)
(.left false 984375000000000000000000000
(.stop 95 t09134 t08665)
(.stop 95 t09135 t08665)))
(.right false 132500000000000000000000000
(.stop 95 t09136 t08664)
(.stop 95 t09136 t08665))))
(.left false 968750000000000000000000000
(.left true 2084429931640625000000000000
(.right false 397500000000000000000000000
(.left false 953125000000000000000000000
(.stop 95 t09130 t08659)
(.stop 95 t09131 t08659))
(.left false 953125000000000000000000000
(.stop 127 t09130 t08661)
(.stop 95 t09131 t08661)))
(.right false 397500000000000000000000000
(.stop 127 t09132 t08659)
(.stop 127 t09132 t08661)))
(.left true 2084429931640625000000000000
(.right false 397500000000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t09134 t08659)
(.stop 95 t09135 t08659))
(.left false 984375000000000000000000000
(.stop 95 t09134 t08661)
(.stop 95 t09135 t08661)))
(.right false 397500000000000000000000000
(.stop 127 t09136 t08659)
(.stop 127 t09136 t08661)))))
(.right false 265000000000000000000000000
(.left false 968750000000000000000000000
(.left true 2287252197265625000000000000
(.stop 95 t09137 t08656)
(.stop 47 t09138 t08656))
(.left true 2287252197265625000000000000
(.stop 95 t09139 t08656)
(.stop 47 t09140 t08656)))
(.left false 968750000000000000000000000
(.left true 2287252197265625000000000000
(.stop 127 t09137 t08658)
(.stop 63 t09138 t08658))
(.left true 2287252197265625000000000000
(.right false 397500000000000000000000000
(.stop 63 t09139 t08659)
(.stop 95 t09139 t08661))
(.stop 63 t09140 t08658))))))
(.left false 937500000000000000000000000
(.left true 2609594726562500000000000000
(.left false 906250000000000000000000000
(.right false 265000000000000000000000000
(.stop 47 t09141 t08656)
(.stop 47 t09141 t08658))
(.right false 265000000000000000000000000
(.stop 47 t09142 t08656)
(.stop 47 t09142 t08658)))
(.stop 47 t09143 t08692))
(.left true 2609594726562500000000000000
(.left false 968750000000000000000000000
(.right false 265000000000000000000000000
(.stop 47 t09144 t08656)
(.stop 47 t09144 t08658))
(.right false 265000000000000000000000000
(.stop 47 t09145 t08656)
(.stop 63 t09145 t08658)))
(.left false 968750000000000000000000000
(.stop 47 t09146 t08692)
(.stop 47 t09147 t08692)))))))
(.left true 3841015625000000000000000000
(.left false 875000000000000000000000000
(.left true 3319472656250000000000000000
(.left false 812500000000000000000000000
(.stop 47 t09148 t08692)
(.left true 3073188476562500000000000000
(.stop 31 t09149 t08692)
(.stop 23 t09150 t08692)))
(.left false 812500000000000000000000000
(.stop 23 t09151 t08692)
(.stop 23 t09152 t08692)))
(.left true 3319472656250000000000000000
(.left false 937500000000000000000000000
(.left true 3073188476562500000000000000
(.stop 31 t09153 t08692)
(.stop 23 t09154 t08692))
(.left true 3073188476562500000000000000
(.stop 31 t09155 t08692)
(.stop 23 t09156 t08692)))
(.left false 937500000000000000000000000
(.stop 23 t09157 t08692)
(.stop 31 t09158 t08692))))
(.left false 875000000000000000000000000
(.left true 4401191406250000000000000000
(.stop 31 t09159 t08692)
(.stop 23 t09160 t08692))
(.left true 4401191406250000000000000000
(.left false 937500000000000000000000000
(.stop 23 t09161 t08692)
(.stop 23 t09162 t08692))
(.left false 937500000000000000000000000
(.stop 15 t09163 t08692)
(.stop 15 t09164 t08692)))))))))

theorem tree01_ok : Route.test 92 359 55601196665633 tree01 x0 y1 = true := by
  decide +kernel

def tree00 : Route gx gy :=
(.left false 500000000000000000000000000
(.left true 1291250000000000000000000000
(.left false 250000000000000000000000000
(.left true 364062500000000000000000000
(.right false 265000000000000000000000000
(.left false 125000000000000000000000000
(.left true 132265625000000000000000000
(.stop 47 t08683 t08670)
(.stop 63 t08684 t08670))
(.left true 132265625000000000000000000
(.stop 47 t08685 t08670)
(.right false 132500000000000000000000000
(.stop 63 t08686 t08671)
(.stop 63 t08686 t08672))))
(.left false 125000000000000000000000000
(.left true 132265625000000000000000000
(.right false 397500000000000000000000000
(.stop 63 t08683 t08673)
(.stop 63 t08683 t08674))
(.right false 397500000000000000000000000
(.stop 63 t08684 t08673)
(.stop 63 t08684 t08674)))
(.left true 132265625000000000000000000
(.right false 397500000000000000000000000
(.stop 63 t08685 t08673)
(.stop 63 t08685 t08674))
(.right false 397500000000000000000000000
(.stop 95 t08686 t08673)
(.stop 95 t08686 t08674)))))
(.left true 750390625000000000000000000
(.right false 265000000000000000000000000
(.left false 125000000000000000000000000
(.left true 537910156250000000000000000
(.stop 47 t08691 t08670)
(.stop 47 t08693 t08670))
(.left true 537910156250000000000000000
(.stop 47 t08694 t08670)
(.stop 47 t08695 t08670)))
(.left false 125000000000000000000000000
(.left true 537910156250000000000000000
(.stop 47 t08691 t09165)
(.stop 47 t08693 t09165))
(.left true 537910156250000000000000000
(.stop 47 t08694 t09165)
(.stop 47 t08695 t09165))))
(.left false 125000000000000000000000000
(.right false 265000000000000000000000000
(.left true 1001503906250000000000000000
(.stop 47 t08696 t08670)
(.stop 47 t08697 t08670))
(.left true 1001503906250000000000000000
(.stop 63 t08696 t09165)
(.left true 1141547851562500000000000000
(.stop 47 t08698 t09165)
(.stop 47 t08699 t09165))))
(.left true 1001503906250000000000000000
(.right false 265000000000000000000000000
(.stop 47 t08700 t08670)
(.left false 187500000000000000000000000
(.stop 47 t09166 t09165)
(.stop 47 t09167 t09165)))
(.right false 265000000000000000000000000
(.left false 187500000000000000000000000
(.stop 47 t08701 t08670)
(.stop 47 t08702 t08670))
(.left false 187500000000000000000000000
(.left true 1141547851562500000000000000
(.stop 47 t09168 t09165)
(.stop 47 t09169 t09165))
(.left true 1141547851562500000000000000
(.stop 47 t09170 t09165)
(.stop 47 t09171 t09165))))))))
(.left true 364062500000000000000000000
(.right false 265000000000000000000000000
(.left false 375000000000000000000000000
(.left true 132265625000000000000000000
(.right false 132500000000000000000000000
(.stop 47 t08703 t08671)
(.stop 47 t08703 t08672))
(.right false 132500000000000000000000000
(.stop 63 t09172 t08671)
(.left true 228847656250000000000000000
(.stop 47 t08704 t08672)
(.stop 47 t08705 t08672))))
(.right false 132500000000000000000000000
(.left true 132265625000000000000000000
(.stop 47 t08706 t08671)
(.stop 63 t08707 t08671))
(.left true 132265625000000000000000000
(.stop 47 t08706 t08672)
(.left true 228847656250000000000000000
(.stop 47 t08708 t08672)
(.stop 47 t08709 t08672)))))
(.left false 375000000000000000000000000
(.left true 132265625000000000000000000
(.right false 397500000000000000000000000
(.stop 63 t08703 t08673)
(.stop 63 t08703 t08674))
(.right false 397500000000000000000000000
(.left true 228847656250000000000000000
(.stop 47 t08704 t08673)
(.stop 47 t08705 t08673))
(.left true 228847656250000000000000000
(.stop 63 t08704 t08674)
(.stop 47 t08705 t08674))))
(.right false 397500000000000000000000000
(.left true 132265625000000000000000000
(.stop 63 t08706 t08673)
(.left true 228847656250000000000000000
(.stop 47 t08708 t08673)
(.stop 47 t08709 t08673)))
(.left true 132265625000000000000000000
(.stop 63 t08706 t08674)
(.left true 228847656250000000000000000
(.stop 63 t08708 t08674)
(.stop 47 t08709 t08674))))))
(.left true 750390625000000000000000000
(.left false 375000000000000000000000000
(.right false 265000000000000000000000000
(.left true 537910156250000000000000000
(.stop 47 t08710 t08670)
(.stop 47 t08711 t08670))
(.left true 537910156250000000000000000
(.stop 63 t08710 t09165)
(.stop 63 t08711 t09165)))
(.right false 265000000000000000000000000
(.left true 537910156250000000000000000
(.stop 47 t08712 t08670)
(.stop 47 t08713 t08670))
(.left true 537910156250000000000000000
(.stop 63 t08712 t09165)
(.right false 397500000000000000000000000
(.stop 47 t08713 t08673)
(.stop 63 t08713 t08674)))))
(.left false 375000000000000000000000000
(.left true 1001503906250000000000000000
(.right false 265000000000000000000000000
(.stop 47 t08714 t08670)
(.left false 312500000000000000000000000
(.stop 47 t09173 t09165)
(.stop 63 t09174 t09165)))
(.right false 265000000000000000000000000
(.left false 312500000000000000000000000
(.stop 47 t08715 t08670)
(.stop 63 t08716 t08670))
(.left false 312500000000000000000000000
(.left true 1141547851562500000000000000
(.stop 47 t09175 t09165)
(.stop 47 t09176 t09165))
(.left true 1141547851562500000000000000
(.stop 47 t08717 t09165)
(.stop 47 t08718 t09165)))))
(.right false 265000000000000000000000000
(.left true 1001503906250000000000000000
(.stop 95 t08719 t08670)
(.left false 437500000000000000000000000
(.left true 1141547851562500000000000000
(.stop 47 t08723 t08670)
(.stop 47 t08724 t08670))
(.left true 1141547851562500000000000000
(.stop 47 t08726 t08670)
(.stop 47 t08727 t08670))))
(.left true 1001503906250000000000000000
(.right false 397500000000000000000000000
(.stop 63 t08719 t08673)
(.stop 95 t08719 t08674))
(.left false 437500000000000000000000000
(.left true 1141547851562500000000000000
(.stop 47 t08723 t09165)
(.stop 63 t08724 t09165))
(.left true 1141547851562500000000000000
(.stop 47 t08726 t09165)
(.stop 95 t08727 t09165)))))))))
(.left true 2836562500000000000000000000
(.left false 250000000000000000000000000
(.left true 1986640625000000000000000000
(.left false 125000000000000000000000000
(.left true 1619628906250000000000000000
(.right false 265000000000000000000000000
(.left true 1450610351562500000000000000
(.stop 47 t08728 t08670)
(.stop 47 t08729 t08670))
(.left true 1450610351562500000000000000
(.stop 47 t08728 t09165)
(.stop 47 t08729 t09165)))
(.right false 265000000000000000000000000
(.left true 1798305664062500000000000000
(.stop 47 t09177 t08670)
(.stop 31 t08732 t08670))
(.left true 1798305664062500000000000000
(.stop 47 t09177 t09165)
(.stop 47 t08732 t09165))))
(.left true 1619628906250000000000000000
(.right false 265000000000000000000000000
(.left true 1450610351562500000000000000
(.stop 47 t09178 t08670)
(.stop 47 t09179 t08670))
(.left true 1450610351562500000000000000
(.left false 187500000000000000000000000
(.stop 47 t08733 t09165)
(.stop 47 t08734 t09165))
(.left false 187500000000000000000000000
(.stop 47 t08735 t09165)
(.stop 47 t08736 t09165))))
(.right false 265000000000000000000000000
(.left true 1798305664062500000000000000
(.stop 47 t09180 t08670)
(.stop 47 t09181 t08670))
(.left true 1798305664062500000000000000
(.left false 187500000000000000000000000
(.stop 47 t08737 t09165)
(.stop 47 t08738 t09165))
(.left false 187500000000000000000000000
(.stop 31 t08739 t09165)
(.stop 31 t08740 t09165))))))
(.left false 125000000000000000000000000
(.left true 2392285156250000000000000000
(.right false 265000000000000000000000000
(.stop 47 t09182 t08670)
(.stop 47 t09182 t09165))
(.stop 31 t08743 t09183))
(.left true 2392285156250000000000000000
(.right false 265000000000000000000000000
(.left true 2184633789062500000000000000
(.stop 31 t08744 t08670)
(.stop 31 t08745 t08670))
(.left true 2184633789062500000000000000
(.stop 31 t08744 t09165)
(.stop 31 t08745 t09165)))
(.left true 2609594726562500000000000000
(.stop 31 t09184 t09183)
(.stop 31 t09185 t09183)))))
(.left true 1986640625000000000000000000
(.left false 375000000000000000000000000
(.left true 1619628906250000000000000000
(.right false 265000000000000000000000000
(.left false 312500000000000000000000000
(.left true 1450610351562500000000000000
(.stop 47 t08747 t08670)
(.stop 47 t08748 t08670))
(.left true 1450610351562500000000000000
(.stop 47 t08749 t08670)
(.stop 47 t08750 t08670)))
(.left false 312500000000000000000000000
(.left true 1450610351562500000000000000
(.stop 63 t08747 t09165)
(.stop 63 t08748 t09165))
(.left true 1450610351562500000000000000
(.right false 397500000000000000000000000
(.stop 47 t08749 t08673)
(.stop 47 t08749 t08674))
(.right false 397500000000000000000000000
(.stop 47 t08750 t08673)
(.stop 47 t08750 t08674)))))
(.right false 265000000000000000000000000
(.left false 312500000000000000000000000
(.left true 1798305664062500000000000000
(.stop 47 t08751 t08670)
(.stop 31 t08752 t08670))
(.left true 1798305664062500000000000000
(.stop 47 t08753 t08670)
(.stop 47 t08754 t08670)))
(.left false 312500000000000000000000000
(.left true 1798305664062500000000000000
(.stop 47 t08751 t09165)
(.stop 47 t08752 t09165))
(.left true 1798305664062500000000000000
(.right false 397500000000000000000000000
(.stop 47 t08753 t08673)
(.stop 47 t08753 t08674))
(.stop 47 t08754 t09165)))))
(.left true 1619628906250000000000000000
(.right false 265000000000000000000000000
(.left false 437500000000000000000000000
(.left true 1450610351562500000000000000
(.stop 47 t08755 t08670)
(.right false 132500000000000000000000000
(.stop 47 t08756 t08671)
(.stop 47 t08756 t08672)))
(.left true 1450610351562500000000000000
(.stop 63 t08759 t08670)
(.right false 132500000000000000000000000
(.stop 63 t08760 t08671)
(.left true 1533912353515625000000000000
(.stop 47 t08761 t08672)
(.stop 47 t08762 t08672)))))
(.left false 437500000000000000000000000
(.left true 1450610351562500000000000000
(.right false 397500000000000000000000000
(.stop 47 t08755 t08673)
(.stop 47 t08755 t08674))
(.right false 397500000000000000000000000
(.stop 47 t08756 t08673)
(.left true 1533912353515625000000000000
(.stop 47 t08757 t08674)
(.stop 47 t08758 t08674))))
(.left true 1450610351562500000000000000
(.right false 397500000000000000000000000
(.stop 63 t08759 t08673)
(.stop 63 t08759 t08674))
(.right false 397500000000000000000000000
(.left true 1533912353515625000000000000
(.stop 47 t08761 t08673)
(.stop 47 t08762 t08673))
(.left true 1533912353515625000000000000
(.stop 63 t08761 t08674)
(.stop 63 t08762 t08674))))))
(.right false 265000000000000000000000000
(.left false 437500000000000000000000000
(.left true 1798305664062500000000000000
(.left true 1707760009765625000000000000
(.stop 47 t08764 t08670)
(.stop 47 t08765 t08670))
(.left true 1891265869140625000000000000
(.stop 47 t09186 t08670)
(.stop 47 t09187 t08670)))
(.left true 1798305664062500000000000000
(.left true 1707760009765625000000000000
(.right false 132500000000000000000000000
(.stop 47 t08767 t08671)
(.stop 47 t08767 t08672))
(.left false 468750000000000000000000000
(.stop 47 t09188 t08670)
(.stop 47 t09189 t08670)))
(.left true 1891265869140625000000000000
(.left false 468750000000000000000000000
(.stop 47 t09190 t08670)
(.stop 47 t09191 t08670))
(.stop 47 t08770 t08670))))
(.left false 437500000000000000000000000
(.left true 1798305664062500000000000000
(.right false 397500000000000000000000000
(.stop 47 t08763 t08673)
(.left true 1707760009765625000000000000
(.stop 47 t08764 t08674)
(.stop 47 t08765 t08674)))
(.right false 397500000000000000000000000
(.stop 47 t08766 t08673)
(.stop 47 t08766 t08674)))
(.left true 1798305664062500000000000000
(.right false 397500000000000000000000000
(.left true 1707760009765625000000000000
(.stop 47 t08767 t08673)
(.stop 47 t08768 t08673))
(.left true 1707760009765625000000000000
(.stop 63 t08767 t08674)
(.stop 63 t08768 t08674)))
(.right false 397500000000000000000000000
(.left true 1891265869140625000000000000
(.stop 47 t08769 t08673)
(.stop 47 t08770 t08673))
(.left true 1891265869140625000000000000
(.stop 47 t08769 t08674)
(.stop 47 t08770 t08674))))))))
(.left false 375000000000000000000000000
(.left true 2392285156250000000000000000
(.right false 265000000000000000000000000
(.left true 2184633789062500000000000000
(.left false 312500000000000000000000000
(.stop 31 t08771 t08670)
(.stop 31 t08772 t08670))
(.stop 31 t09192 t08670))
(.left true 2184633789062500000000000000
(.left false 312500000000000000000000000
(.stop 31 t08771 t09165)
(.stop 31 t08772 t09165))
(.stop 31 t09192 t09165)))
(.left true 2609594726562500000000000000
(.right false 265000000000000000000000000
(.stop 31 t08775 t08670)
(.stop 31 t08775 t09165))
(.stop 31 t08776 t09183)))
(.left true 2392285156250000000000000000
(.left false 437500000000000000000000000
(.right false 265000000000000000000000000
(.left true 2184633789062500000000000000
(.stop 47 t08777 t08670)
(.stop 31 t08778 t08670))
(.left true 2184633789062500000000000000
(.stop 47 t08777 t09165)
(.stop 31 t08778 t09165)))
(.right false 265000000000000000000000000
(.left true 2184633789062500000000000000
(.left true 2084429931640625000000000000
(.stop 47 t09193 t08670)
(.stop 31 t09194 t08670))
(.stop 31 t08780 t08670))
(.left true 2184633789062500000000000000
(.right false 397500000000000000000000000
(.stop 47 t08779 t08673)
(.stop 47 t08779 t08674))
(.stop 31 t08780 t09165))))
(.left false 437500000000000000000000000
(.left true 2609594726562500000000000000
(.stop 31 t09195 t09183)
(.stop 23 t09196 t09183))
(.left true 2609594726562500000000000000
(.stop 31 t08782 t09183)
(.stop 23 t08783 t09183)))))))
(.left false 250000000000000000000000000
(.left true 3841015625000000000000000000
(.left false 125000000000000000000000000
(.left true 3319472656250000000000000000
(.stop 23 t08784 t09183)
(.stop 23 t08785 t09183))
(.left true 3319472656250000000000000000
(.stop 23 t08786 t09183)
(.stop 23 t08787 t09183)))
(.left false 125000000000000000000000000
(.stop 23 t08788 t09183)
(.left true 4401191406250000000000000000
(.stop 23 t09197 t09183)
(.stop 15 t09198 t09183))))
(.left true 3841015625000000000000000000
(.left false 375000000000000000000000000
(.left true 3319472656250000000000000000
(.stop 31 t08790 t09183)
(.stop 23 t08791 t09183))
(.left true 3319472656250000000000000000
(.left false 437500000000000000000000000
(.stop 23 t09199 t09183)
(.stop 23 t09200 t09183))
(.stop 23 t08793 t09183)))
(.left false 375000000000000000000000000
(.left true 4401191406250000000000000000
(.stop 23 t08794 t09183)
(.stop 15 t08795 t09183))
(.left true 4401191406250000000000000000
(.stop 23 t08796 t09183)
(.stop 15 t08797 t09183)))))))
(.left true 1291250000000000000000000000
(.left false 750000000000000000000000000
(.left true 364062500000000000000000000
(.right false 265000000000000000000000000
(.right false 132500000000000000000000000
(.left true 132265625000000000000000000
(.stop 47 t08798 t08671)
(.left false 625000000000000000000000000
(.stop 63 t08799 t08671)
(.stop 63 t08800 t08671)))
(.left true 132265625000000000000000000
(.stop 63 t08798 t08672)
(.left false 625000000000000000000000000
(.right false 198750000000000000000000000
(.stop 63 t08799 t08675)
(.stop 63 t08799 t08676))
(.stop 63 t08800 t08672))))
(.right false 397500000000000000000000000
(.left true 132265625000000000000000000
(.right false 331250000000000000000000000
(.stop 63 t08798 t08677)
(.stop 63 t08798 t08678))
(.left false 625000000000000000000000000
(.left true 228847656250000000000000000
(.stop 63 t08801 t08673)
(.stop 47 t08802 t08673))
(.left true 228847656250000000000000000
(.stop 63 t09201 t08673)
(.stop 47 t09202 t08673))))
(.left true 132265625000000000000000000
(.right true 76250000000000000000000000
(.stop 63 t08798 t09203)
(.stop 63 t08798 t09204))
(.left false 625000000000000000000000000
(.left true 228847656250000000000000000
(.stop 63 t08801 t08674)
(.stop 63 t08802 t08674))
(.left true 228847656250000000000000000
(.stop 63 t09201 t08674)
(.stop 63 t09202 t08674))))))
(.left true 750390625000000000000000000
(.right false 265000000000000000000000000
(.left false 625000000000000000000000000
(.left true 537910156250000000000000000
(.stop 47 t08803 t08670)
(.stop 63 t08804 t08670))
(.right false 132500000000000000000000000
(.left true 537910156250000000000000000
(.stop 47 t08805 t08671)
(.stop 47 t08806 t08671))
(.left true 537910156250000000000000000
(.stop 47 t08805 t08672)
(.stop 63 t08806 t08672))))
(.left false 625000000000000000000000000
(.left true 537910156250000000000000000
(.right false 397500000000000000000000000
(.stop 47 t08803 t08673)
(.stop 47 t08803 t08674))
(.right false 397500000000000000000000000
(.stop 63 t08804 t08673)
(.stop 63 t08804 t08674)))
(.right false 397500000000000000000000000
(.left true 537910156250000000000000000
(.stop 47 t08805 t08673)
(.stop 63 t08806 t08673))
(.left true 537910156250000000000000000
(.stop 63 t08805 t08674)
(.stop 63 t08806 t08674)))))
(.left false 625000000000000000000000000
(.right false 265000000000000000000000000
(.left true 1001503906250000000000000000
(.right false 132500000000000000000000000
(.stop 63 t08807 t08671)
(.stop 63 t08807 t08672))
(.left false 562500000000000000000000000
(.left true 1141547851562500000000000000
(.stop 47 t08813 t08670)
(.stop 47 t08814 t08670))
(.left true 1141547851562500000000000000
(.stop 47 t08811 t08670)
(.stop 63 t08812 t08670))))
(.left true 1001503906250000000000000000
(.right false 397500000000000000000000000
(.stop 95 t08807 t08673)
(.stop 95 t08807 t08674))
(.left false 562500000000000000000000000
(.left true 1141547851562500000000000000
(.stop 63 t08813 t09165)
(.right false 397500000000000000000000000
(.stop 47 t08814 t08673)
(.stop 63 t08814 t08674)))
(.right false 397500000000000000000000000
(.left true 1141547851562500000000000000
(.stop 47 t08811 t08673)
(.stop 63 t08812 t08673))
(.left true 1141547851562500000000000000
(.stop 47 t08811 t08674)
(.stop 63 t08812 t08674))))))
(.right false 265000000000000000000000000
(.left true 1001503906250000000000000000
(.right false 132500000000000000000000000
(.stop 63 t08815 t08671)
(.stop 63 t08815 t08672))
(.left false 687500000000000000000000000
(.left true 1141547851562500000000000000
(.stop 47 t08818 t08670)
(.stop 63 t08819 t08670))
(.right false 132500000000000000000000000
(.stop 95 t09205 t08671)
(.left true 1141547851562500000000000000
(.stop 47 t08820 t08672)
(.stop 63 t08821 t08672)))))
(.left true 1001503906250000000000000000
(.right false 397500000000000000000000000
(.stop 95 t08815 t08673)
(.stop 95 t08815 t08674))
(.right false 397500000000000000000000000
(.left false 687500000000000000000000000
(.left true 1141547851562500000000000000
(.stop 47 t08818 t08673)
(.stop 63 t08819 t08673))
(.left true 1141547851562500000000000000
(.stop 47 t08820 t08673)
(.stop 63 t08821 t08673)))
(.left false 687500000000000000000000000
(.left true 1141547851562500000000000000
(.stop 47 t08818 t08674)
(.stop 63 t08819 t08674))
(.left true 1141547851562500000000000000
(.stop 47 t08820 t08674)
(.stop 63 t08821 t08674)))))))))
(.left true 364062500000000000000000000
(.right false 265000000000000000000000000
(.right false 132500000000000000000000000
(.stop 95 t08822 t08671)
(.right false 198750000000000000000000000
(.left true 132265625000000000000000000
(.stop 47 t08823 t08675)
(.stop 63 t08824 t08675))
(.left true 132265625000000000000000000
(.stop 47 t08823 t08676)
(.stop 63 t08824 t08676))))
(.right false 397500000000000000000000000
(.left true 132265625000000000000000000
(.stop 63 t08823 t08673)
(.left true 228847656250000000000000000
(.stop 63 t08825 t08673)
(.stop 63 t08826 t08673)))
(.left true 132265625000000000000000000
(.stop 63 t08823 t08674)
(.left true 228847656250000000000000000
(.stop 63 t08825 t08674)
(.stop 63 t08826 t08674)))))
(.left true 750390625000000000000000000
(.right false 265000000000000000000000000
(.left false 875000000000000000000000000
(.right false 132500000000000000000000000
(.stop 95 t09206 t08671)
(.left true 537910156250000000000000000
(.stop 47 t08827 t08672)
(.stop 63 t08828 t08672)))
(.right false 132500000000000000000000000
(.stop 63 t09207 t08671)
(.left true 537910156250000000000000000
(.stop 47 t08829 t08672)
(.stop 63 t08830 t08672))))
(.right false 397500000000000000000000000
(.left false 875000000000000000000000000
(.left true 537910156250000000000000000
(.stop 47 t08827 t08673)
(.stop 63 t08828 t08673))
(.left true 537910156250000000000000000
(.stop 47 t08829 t08673)
(.stop 63 t08830 t08673)))
(.left false 875000000000000000000000000
(.left true 537910156250000000000000000
(.stop 63 t08827 t08674)
(.stop 63 t08828 t08674))
(.left true 537910156250000000000000000
(.stop 63 t08829 t08674)
(.stop 63 t08830 t08674)))))
(.left false 875000000000000000000000000
(.right false 265000000000000000000000000
(.left true 1001503906250000000000000000
(.right false 132500000000000000000000000
(.stop 63 t08831 t08671)
(.stop 63 t08831 t08672))
(.right false 132500000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t09208 t08671)
(.stop 95 t09209 t08671))
(.left false 812500000000000000000000000
(.left true 1141547851562500000000000000
(.stop 47 t08834 t08672)
(.stop 63 t08835 t08672))
(.left true 1141547851562500000000000000
(.stop 47 t08836 t08672)
(.stop 63 t08837 t08672)))))
(.left true 1001503906250000000000000000
(.right false 397500000000000000000000000
(.stop 95 t08831 t08673)
(.stop 95 t08831 t08674))
(.right false 397500000000000000000000000
(.left false 812500000000000000000000000
(.left true 1141547851562500000000000000
(.stop 47 t08834 t08673)
(.stop 63 t08835 t08673))
(.left true 1141547851562500000000000000
(.stop 47 t08836 t08673)
(.stop 63 t08837 t08673)))
(.left false 812500000000000000000000000
(.left true 1141547851562500000000000000
(.stop 63 t08834 t08674)
(.stop 63 t08835 t08674))
(.left true 1141547851562500000000000000
(.stop 63 t08836 t08674)
(.stop 63 t08837 t08674))))))
(.right false 265000000000000000000000000
(.left true 1001503906250000000000000000
(.right false 132500000000000000000000000
(.stop 63 t08838 t08671)
(.stop 63 t08838 t08672))
(.right false 132500000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t09210 t08671)
(.stop 95 t08841 t08671))
(.left false 937500000000000000000000000
(.left true 1141547851562500000000000000
(.stop 47 t08839 t08672)
(.stop 63 t08840 t08672))
(.left true 1141547851562500000000000000
(.stop 47 t08842 t08672)
(.stop 63 t08843 t08672)))))
(.left true 1001503906250000000000000000
(.right false 397500000000000000000000000
(.stop 63 t08838 t08673)
(.stop 95 t08838 t08674))
(.right false 397500000000000000000000000
(.left false 937500000000000000000000000
(.left true 1141547851562500000000000000
(.stop 47 t08839 t08673)
(.stop 63 t08840 t08673))
(.left true 1141547851562500000000000000
(.stop 47 t08842 t08673)
(.stop 63 t08843 t08673)))
(.left false 937500000000000000000000000
(.stop 95 t09210 t08674)
(.stop 95 t08841 t08674)))))))))
(.left false 750000000000000000000000000
(.left true 2836562500000000000000000000
(.left true 1986640625000000000000000000
(.left false 625000000000000000000000000
(.left true 1619628906250000000000000000
(.right false 265000000000000000000000000
(.left false 562500000000000000000000000
(.left true 1450610351562500000000000000
(.right false 132500000000000000000000000
(.stop 47 t08844 t08671)
(.stop 63 t08844 t08672))
(.right false 132500000000000000000000000
(.left true 1533912353515625000000000000
(.stop 47 t08847 t08671)
(.stop 63 t08848 t08671))
(.left true 1533912353515625000000000000
(.stop 47 t08847 t08672)
(.stop 63 t08848 t08672))))
(.left true 1450610351562500000000000000
(.right false 132500000000000000000000000
(.stop 63 t08851 t08671)
(.stop 63 t08851 t08672))
(.right false 132500000000000000000000000
(.left true 1533912353515625000000000000
(.stop 63 t08854 t08671)
(.left false 593750000000000000000000000
(.stop 47 t08855 t08671)
(.stop 63 t08856 t08671)))
(.left true 1533912353515625000000000000
(.stop 63 t08854 t08672)
(.left false 593750000000000000000000000
(.stop 63 t08855 t08672)
(.stop 63 t08856 t08672))))))
(.left false 562500000000000000000000000
(.left true 1450610351562500000000000000
(.right false 397500000000000000000000000
(.stop 63 t08844 t08673)
(.stop 95 t08844 t08674))
(.right false 397500000000000000000000000
(.left true 1533912353515625000000000000
(.stop 63 t08847 t08673)
(.stop 159 t08848 t08673))
(.left true 1533912353515625000000000000
(.stop 63 t08847 t08674)
(.left false 531250000000000000000000000
(.stop 47 t08849 t08674)
(.stop 63 t08850 t08674)))))
(.left true 1450610351562500000000000000
(.right false 397500000000000000000000000
(.stop 95 t08851 t08673)
(.stop 127 t08851 t08674))
(.right false 397500000000000000000000000
(.left true 1533912353515625000000000000
(.stop 63 t08854 t08673)
(.left false 593750000000000000000000000
(.stop 63 t08855 t08673)
(.stop 63 t08856 t08673)))
(.left true 1533912353515625000000000000
(.stop 95 t08854 t08674)
(.left false 593750000000000000000000000
(.stop 63 t08855 t08674)
(.stop 63 t08856 t08674)))))))
(.right false 265000000000000000000000000
(.left false 562500000000000000000000000
(.left true 1798305664062500000000000000
(.left true 1707760009765625000000000000
(.right false 132500000000000000000000000
(.left false 531250000000000000000000000
(.stop 47 t08859 t08671)
(.stop 47 t08860 t08671))
(.left false 531250000000000000000000000
(.stop 47 t08859 t08672)
(.stop 47 t08860 t08672)))
(.left false 531250000000000000000000000
(.stop 63 t08861 t08670)
(.right false 132500000000000000000000000
(.stop 47 t08862 t08671)
(.stop 47 t08862 t08672))))
(.left true 1891265869140625000000000000
(.left false 531250000000000000000000000
(.stop 47 t08863 t08670)
(.right false 132500000000000000000000000
(.stop 47 t08864 t08671)
(.stop 47 t08864 t08672)))
(.left false 531250000000000000000000000
(.stop 47 t08866 t08670)
(.stop 63 t08867 t08670))))
(.left true 1798305664062500000000000000
(.left true 1707760009765625000000000000
(.right false 132500000000000000000000000
(.left false 593750000000000000000000000
(.stop 63 t08868 t08671)
(.stop 63 t08869 t08671))
(.left false 593750000000000000000000000
(.stop 63 t08868 t08672)
(.stop 63 t08869 t08672)))
(.left false 593750000000000000000000000
(.right false 132500000000000000000000000
(.stop 63 t08870 t08671)
(.stop 63 t08870 t08672))
(.right false 132500000000000000000000000
(.left true 1752731018066406250000000000
(.stop 63 t09211 t08671)
(.stop 63 t09212 t08671))
(.stop 95 t08871 t08672))))
(.left true 1891265869140625000000000000
(.left false 593750000000000000000000000
(.right false 132500000000000000000000000
(.stop 63 t08872 t08671)
(.stop 47 t08872 t08672))
(.right false 132500000000000000000000000
(.left true 1844483947753906250000000000
(.stop 63 t09213 t08671)
(.stop 63 t09214 t08671))
(.stop 63 t08873 t08672)))
(.left false 593750000000000000000000000
(.right false 132500000000000000000000000
(.stop 47 t08874 t08671)
(.stop 47 t08874 t08672))
(.right false 132500000000000000000000000
(.stop 63 t08875 t08671)
(.stop 47 t08875 t08672))))))
(.left false 562500000000000000000000000
(.left true 1798305664062500000000000000
(.right false 397500000000000000000000000
(.left true 1707760009765625000000000000
(.left false 531250000000000000000000000
(.stop 47 t08859 t08673)
(.stop 47 t08860 t08673))
(.left false 531250000000000000000000000
(.stop 47 t08861 t08673)
(.stop 47 t08862 t08673)))
(.left true 1707760009765625000000000000
(.left false 531250000000000000000000000
(.stop 47 t08859 t08674)
(.stop 63 t08860 t08674))
(.left false 531250000000000000000000000
(.stop 47 t08861 t08674)
(.stop 63 t08862 t08674))))
(.right false 397500000000000000000000000
(.left true 1891265869140625000000000000
(.left false 531250000000000000000000000
(.stop 47 t08863 t08673)
(.stop 47 t08864 t08673))
(.stop 47 t08865 t08673))
(.left true 1891265869140625000000000000
(.left false 531250000000000000000000000
(.stop 47 t08863 t08674)
(.stop 47 t08864 t08674))
(.stop 47 t08865 t08674))))
(.left true 1798305664062500000000000000
(.right false 397500000000000000000000000
(.left true 1707760009765625000000000000
(.left false 593750000000000000000000000
(.stop 63 t08868 t08673)
(.stop 63 t08869 t08673))
(.left false 593750000000000000000000000
(.stop 63 t08870 t08673)
(.stop 63 t08871 t08673)))
(.left true 1707760009765625000000000000
(.left false 593750000000000000000000000
(.stop 63 t08868 t08674)
(.stop 95 t08869 t08674))
(.left false 593750000000000000000000000
(.stop 63 t08870 t08674)
(.stop 95 t08871 t08674))))
(.right false 397500000000000000000000000
(.left true 1891265869140625000000000000
(.left false 593750000000000000000000000
(.stop 47 t08872 t08673)
(.stop 63 t08873 t08673))
(.left false 593750000000000000000000000
(.stop 47 t08874 t08673)
(.stop 47 t08875 t08673)))
(.left true 1891265869140625000000000000
(.left false 593750000000000000000000000
(.stop 47 t08872 t08674)
(.stop 63 t08873 t08674))
(.left false 593750000000000000000000000
(.stop 47 t08874 t08674)
(.stop 47 t08875 t08674))))))))
(.left true 1619628906250000000000000000
(.right false 265000000000000000000000000
(.left false 687500000000000000000000000
(.left true 1450610351562500000000000000
(.right false 132500000000000000000000000
(.stop 63 t08876 t08671)
(.stop 95 t08876 t08672))
(.right false 132500000000000000000000000
(.left true 1533912353515625000000000000
(.stop 63 t08877 t08671)
(.left false 656250000000000000000000000
(.stop 63 t08878 t08671)
(.stop 63 t08879 t08671)))
(.left true 1533912353515625000000000000
(.stop 95 t08877 t08672)
(.left false 656250000000000000000000000
(.stop 63 t08878 t08672)
(.stop 63 t08879 t08672)))))
(.left true 1450610351562500000000000000
(.right false 132500000000000000000000000
(.stop 63 t08882 t08671)
(.stop 95 t08882 t08672))
(.right false 132500000000000000000000000
(.left true 1533912353515625000000000000
(.stop 63 t08883 t08671)
(.left false 718750000000000000000000000
(.stop 63 t08884 t08671)
(.stop 63 t08885 t08671)))
(.left true 1533912353515625000000000000
(.stop 95 t08883 t08672)
(.left false 718750000000000000000000000
(.stop 95 t08884 t08672)
(.stop 95 t08885 t08672))))))
(.left false 687500000000000000000000000
(.left true 1450610351562500000000000000
(.right false 397500000000000000000000000
(.stop 95 t08876 t08673)
(.stop 127 t08876 t08674))
(.right false 397500000000000000000000000
(.left true 1533912353515625000000000000
(.stop 95 t08877 t08673)
(.left false 656250000000000000000000000
(.stop 63 t08878 t08673)
(.stop 95 t08879 t08673)))
(.left true 1533912353515625000000000000
(.stop 127 t08877 t08674)
(.left false 656250000000000000000000000
(.stop 95 t08878 t08674)
(.stop 95 t08879 t08674)))))
(.left true 1450610351562500000000000000
(.right false 397500000000000000000000000
(.stop 95 t08882 t08673)
(.stop 95 t08882 t08674))
(.right false 397500000000000000000000000
(.left true 1533912353515625000000000000
(.stop 95 t08883 t08673)
(.left false 718750000000000000000000000
(.stop 95 t08884 t08673)
(.stop 95 t08885 t08673)))
(.left true 1533912353515625000000000000
(.stop 95 t08883 t08674)
(.left false 718750000000000000000000000
(.stop 95 t08884 t08674)
(.stop 95 t08885 t08674)))))))
(.right false 265000000000000000000000000
(.left false 687500000000000000000000000
(.left true 1798305664062500000000000000
(.right false 132500000000000000000000000
(.left true 1707760009765625000000000000
(.left false 656250000000000000000000000
(.left true 1663392639160156250000000000
(.stop 63 t09215 t08671)
(.stop 63 t09216 t08671))
(.left true 1663392639160156250000000000
(.stop 63 t09217 t08671)
(.stop 95 t09218 t08671)))
(.left false 656250000000000000000000000
(.left true 1752731018066406250000000000
(.stop 95 t09219 t08671)
(.left false 640625000000000000000000000
(.stop 63 t09220 t08671)
(.stop 63 t09221 t08671)))
(.left true 1752731018066406250000000000
(.right true 76250000000000000000000000
(.stop 63 t08891 t09222)
(.stop 31 t08891 t09223))
(.left false 671875000000000000000000000
(.stop 95 t09224 t08671)
(.right true 76250000000000000000000000
(.stop 63 t09225 t09222)
(.stop 31 t09225 t09223))))))
(.left true 1707760009765625000000000000
(.left false 656250000000000000000000000
(.stop 127 t08888 t08672)
(.right false 198750000000000000000000000
(.stop 95 t08889 t08675)
(.stop 95 t08889 t08676)))
(.left false 656250000000000000000000000
(.left true 1752731018066406250000000000
(.stop 95 t09219 t08672)
(.stop 95 t09226 t08672))
(.right false 198750000000000000000000000
(.left true 1752731018066406250000000000
(.stop 63 t08891 t08675)
(.stop 95 t08892 t08675))
(.stop 95 t09227 t08676)))))
(.left false 656250000000000000000000000
(.left true 1891265869140625000000000000
(.right false 132500000000000000000000000
(.left true 1844483947753906250000000000
(.left false 640625000000000000000000000
(.stop 63 t09228 t08671)
(.stop 63 t09229 t08671))
(.left false 640625000000000000000000000
(.stop 63 t09230 t08671)
(.stop 63 t09231 t08671)))
(.left true 1844483947753906250000000000
(.stop 63 t09232 t08672)
(.stop 63 t09233 t08672)))
(.right false 132500000000000000000000000
(.left true 1938651428222656250000000000
(.stop 63 t09234 t08671)
(.stop 63 t09235 t08671))
(.stop 63 t08894 t08672)))
(.left true 1891265869140625000000000000
(.right false 132500000000000000000000000
(.left true 1844483947753906250000000000
(.left false 671875000000000000000000000
(.stop 95 t09236 t08671)
(.right true 76250000000000000000000000
(.stop 63 t09237 t09222)
(.stop 31 t09237 t09223)))
(.left false 671875000000000000000000000
(.stop 95 t09238 t08671)
(.right true 76250000000000000000000000
(.stop 63 t09239 t09222)
(.stop 31 t09239 t09223))))
(.left true 1844483947753906250000000000
(.right true 76250000000000000000000000
(.stop 63 t08895 t09240)
(.stop 31 t08895 t09241))
(.left false 671875000000000000000000000
(.stop 63 t09238 t08672)
(.stop 63 t09239 t08672))))
(.right false 132500000000000000000000000
(.left true 1938651428222656250000000000
(.left false 671875000000000000000000000
(.stop 63 t09242 t08671)
(.stop 95 t09243 t08671))
(.stop 95 t08898 t08671))
(.left true 1938651428222656250000000000
(.stop 95 t08897 t08672)
(.stop 63 t08898 t08672))))))
(.left true 1798305664062500000000000000
(.right false 132500000000000000000000000
(.left false 718750000000000000000000000
(.left true 1707760009765625000000000000
(.right true 76250000000000000000000000
(.stop 95 t08899 t09222)
(.stop 47 t08899 t09223))
(.left true 1752731018066406250000000000
(.right true 76250000000000000000000000
(.stop 95 t08900 t09222)
(.stop 47 t08900 t09223))
(.left false 703125000000000000000000000
(.right true 76250000000000000000000000
(.stop 63 t08907 t09222)
(.stop 31 t08907 t09223))
(.right true 76250000000000000000000000
(.stop 95 t08908 t09222)
(.stop 31 t08908 t09223)))))
(.left true 1707760009765625000000000000
(.right true 76250000000000000000000000
(.stop 95 t08902 t09222)
(.stop 47 t08902 t09223))
(.left true 1752731018066406250000000000
(.right true 76250000000000000000000000
(.stop 95 t08903 t09222)
(.stop 47 t08903 t09223))
(.left false 734375000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t08905 t09222)
(.stop 47 t08905 t09223))
(.right true 76250000000000000000000000
(.stop 95 t08906 t09222)
(.stop 47 t08906 t09223))))))
(.left false 718750000000000000000000000
(.left true 1707760009765625000000000000
(.right false 198750000000000000000000000
(.stop 95 t08899 t08675)
(.stop 95 t08899 t08676))
(.right false 198750000000000000000000000
(.left true 1752731018066406250000000000
(.stop 95 t08900 t08675)
(.stop 95 t08901 t08675))
(.left true 1752731018066406250000000000
(.stop 95 t08900 t08676)
(.stop 95 t08901 t08676))))
(.left true 1707760009765625000000000000
(.right false 198750000000000000000000000
(.stop 95 t08902 t08675)
(.stop 95 t08902 t08676))
(.right false 198750000000000000000000000
(.left true 1752731018066406250000000000
(.stop 95 t08903 t08675)
(.stop 127 t08904 t08675))
(.left true 1752731018066406250000000000
(.stop 95 t08903 t08676)
(.stop 95 t08904 t08676))))))
(.left false 718750000000000000000000000
(.left true 1891265869140625000000000000
(.right false 132500000000000000000000000
(.left true 1844483947753906250000000000
(.left false 703125000000000000000000000
(.right true 76250000000000000000000000
(.stop 63 t08909 t09222)
(.stop 31 t08909 t09223))
(.right true 76250000000000000000000000
(.stop 95 t08910 t09222)
(.stop 31 t08910 t09223)))
(.left false 703125000000000000000000000
(.right true 76250000000000000000000000
(.stop 63 t08911 t09222)
(.stop 31 t08911 t09223))
(.right true 76250000000000000000000000
(.stop 95 t08912 t09222)
(.stop 31 t08912 t09223))))
(.left true 1844483947753906250000000000
(.right false 198750000000000000000000000
(.stop 95 t09244 t08675)
(.stop 95 t09244 t08676))
(.left false 703125000000000000000000000
(.stop 95 t08911 t08672)
(.stop 95 t08912 t08672))))
(.right false 132500000000000000000000000
(.left true 1938651428222656250000000000
(.left false 703125000000000000000000000
(.right true 76250000000000000000000000
(.stop 63 t08915 t09222)
(.stop 31 t08915 t09223))
(.right true 76250000000000000000000000
(.stop 63 t08916 t09222)
(.stop 31 t08916 t09223)))
(.left false 703125000000000000000000000
(.stop 63 t09245 t08671)
(.stop 95 t09246 t08671)))
(.left true 1938651428222656250000000000
(.left false 703125000000000000000000000
(.stop 63 t08915 t08672)
(.stop 63 t08916 t08672))
(.stop 95 t08914 t08672))))
(.left true 1891265869140625000000000000
(.right false 132500000000000000000000000
(.left true 1844483947753906250000000000
(.left false 734375000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t08917 t09222)
(.stop 31 t08917 t09223))
(.right true 76250000000000000000000000
(.stop 95 t08918 t09222)
(.stop 31 t08918 t09223)))
(.left false 734375000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t08919 t09222)
(.stop 31 t08919 t09223))
(.right true 76250000000000000000000000
(.stop 95 t08920 t09222)
(.stop 31 t08920 t09223))))
(.right false 198750000000000000000000000
(.left true 1844483947753906250000000000
(.left false 734375000000000000000000000
(.stop 95 t08917 t08675)
(.stop 95 t08918 t08675))
(.left false 734375000000000000000000000
(.stop 63 t08919 t08675)
(.stop 95 t08920 t08675)))
(.left true 1844483947753906250000000000
(.stop 95 t09247 t08676)
(.stop 95 t09248 t08676))))
(.right false 132500000000000000000000000
(.left true 1938651428222656250000000000
(.left false 734375000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t08921 t09222)
(.stop 31 t08921 t09223))
(.right true 76250000000000000000000000
(.stop 95 t08922 t09222)
(.stop 31 t08922 t09223)))
(.left false 734375000000000000000000000
(.right true 76250000000000000000000000
(.stop 63 t08924 t09222)
(.stop 31 t08924 t09223))
(.right true 76250000000000000000000000
(.stop 63 t08925 t09222)
(.stop 31 t08925 t09223))))
(.left true 1938651428222656250000000000
(.left false 734375000000000000000000000
(.stop 95 t08921 t08672)
(.stop 95 t08922 t08672))
(.left false 734375000000000000000000000
(.stop 63 t08924 t08672)
(.stop 63 t08925 t08672))))))))
(.left false 687500000000000000000000000
(.left true 1798305664062500000000000000
(.right false 397500000000000000000000000
(.left true 1707760009765625000000000000
(.left false 656250000000000000000000000
(.stop 95 t08888 t08673)
(.right false 331250000000000000000000000
(.stop 95 t08889 t08677)
(.stop 95 t08889 t08678)))
(.left false 656250000000000000000000000
(.right false 331250000000000000000000000
(.stop 63 t08890 t08677)
(.stop 63 t08890 t08678))
(.right false 331250000000000000000000000
(.stop 95 t09227 t08677)
(.stop 95 t09227 t08678))))
(.left true 1707760009765625000000000000
(.left false 656250000000000000000000000
(.stop 95 t08888 t08674)
(.stop 127 t08889 t08674))
(.left false 656250000000000000000000000
(.stop 95 t08890 t08674)
(.right false 463750000000000000000000000
(.stop 95 t09227 t09249)
(.stop 95 t09227 t09250)))))
(.right false 397500000000000000000000000
(.left false 656250000000000000000000000
(.left true 1891265869140625000000000000
(.stop 95 t08893 t08673)
(.stop 63 t08894 t08673))
(.left true 1891265869140625000000000000
(.left true 1844483947753906250000000000
(.stop 95 t08895 t08673)
(.stop 63 t08896 t08673))
(.stop 95 t09251 t08673)))
(.left false 656250000000000000000000000
(.left true 1891265869140625000000000000
(.stop 95 t08893 t08674)
(.stop 63 t08894 t08674))
(.left true 1891265869140625000000000000
(.left true 1844483947753906250000000000
(.stop 63 t08895 t08674)
(.stop 63 t08896 t08674))
(.stop 63 t09251 t08674)))))
(.left true 1798305664062500000000000000
(.right false 397500000000000000000000000
(.left false 718750000000000000000000000
(.left true 1707760009765625000000000000
(.right false 331250000000000000000000000
(.stop 95 t08899 t08677)
(.stop 95 t08899 t08678))
(.right false 331250000000000000000000000
(.stop 127 t09252 t08677)
(.stop 95 t09252 t08678)))
(.left true 1707760009765625000000000000
(.right false 331250000000000000000000000
(.stop 95 t08902 t08677)
(.stop 95 t08902 t08678))
(.right false 331250000000000000000000000
(.left true 1752731018066406250000000000
(.stop 95 t08903 t08677)
(.stop 95 t08904 t08677))
(.stop 95 t09253 t08678))))
(.left false 718750000000000000000000000
(.left true 1707760009765625000000000000
(.right false 463750000000000000000000000
(.stop 95 t08899 t09249)
(.stop 95 t08899 t09250))
(.right false 463750000000000000000000000
(.stop 95 t09252 t09249)
(.stop 95 t09252 t09250)))
(.left true 1707760009765625000000000000
(.stop 255 t08902 t08674)
(.right false 463750000000000000000000000
(.stop 95 t09253 t09249)
(.stop 95 t09253 t09250)))))
(.right false 397500000000000000000000000
(.left false 718750000000000000000000000
(.left true 1891265869140625000000000000
(.left true 1844483947753906250000000000
(.stop 127 t09244 t08673)
(.stop 95 t09254 t08673))
(.left true 1938651428222656250000000000
(.stop 95 t08913 t08673)
(.stop 63 t08914 t08673)))
(.left true 1891265869140625000000000000
(.left true 1844483947753906250000000000
(.right false 331250000000000000000000000
(.stop 95 t09247 t08677)
(.stop 95 t09247 t08678))
(.right false 331250000000000000000000000
(.stop 95 t09248 t08677)
(.stop 63 t09248 t08678)))
(.left true 1938651428222656250000000000
(.stop 95 t09255 t08673)
(.stop 63 t08923 t08673))))
(.left false 718750000000000000000000000
(.left true 1891265869140625000000000000
(.left true 1844483947753906250000000000
(.stop 95 t09244 t08674)
(.stop 95 t09254 t08674))
(.stop 95 t09256 t08674))
(.left true 1891265869140625000000000000
(.left true 1844483947753906250000000000
(.stop 95 t09247 t08674)
(.stop 95 t09248 t08674))
(.stop 95 t09257 t08674)))))))))
(.left false 625000000000000000000000000
(.left true 2392285156250000000000000000
(.left false 562500000000000000000000000
(.right false 265000000000000000000000000
(.left true 2184633789062500000000000000
(.left true 2084429931640625000000000000
(.left false 531250000000000000000000000
(.stop 47 t09258 t08670)
(.stop 47 t09259 t08670))
(.stop 47 t08927 t08670))
(.stop 47 t08928 t08670))
(.left true 2184633789062500000000000000
(.right false 397500000000000000000000000
(.stop 63 t09260 t08673)
(.stop 47 t09260 t08674))
(.stop 47 t08928 t09165)))
(.right false 265000000000000000000000000
(.left true 2184633789062500000000000000
(.left true 2084429931640625000000000000
(.left false 593750000000000000000000000
(.stop 47 t08929 t08670)
(.right false 132500000000000000000000000
(.stop 47 t08930 t08671)
(.stop 47 t08930 t08672)))
(.left false 593750000000000000000000000
(.stop 47 t09261 t08670)
(.stop 47 t09262 t08670)))
(.left true 2287252197265625000000000000
(.stop 47 t09263 t08670)
(.stop 31 t09264 t08670)))
(.left true 2184633789062500000000000000
(.right false 397500000000000000000000000
(.left true 2084429931640625000000000000
(.stop 47 t09265 t08673)
(.stop 47 t08931 t08673))
(.left true 2084429931640625000000000000
(.stop 47 t09265 t08674)
(.stop 47 t08931 t08674)))
(.stop 47 t08932 t09165))))
(.left false 562500000000000000000000000
(.left true 2609594726562500000000000000
(.stop 47 t08933 t09183)
(.stop 31 t08934 t09183))
(.left true 2609594726562500000000000000
(.right false 265000000000000000000000000
(.stop 31 t08935 t08670)
(.stop 31 t08935 t09165))
(.stop 31 t08936 t09183))))
(.left true 2392285156250000000000000000
(.left false 687500000000000000000000000
(.right false 265000000000000000000000000
(.left true 2184633789062500000000000000
(.left false 656250000000000000000000000
(.left true 2084429931640625000000000000
(.right false 132500000000000000000000000
(.stop 47 t08937 t08671)
(.stop 47 t08937 t08672))
(.stop 47 t08938 t08670))
(.left true 2084429931640625000000000000
(.right false 132500000000000000000000000
(.stop 95 t08939 t08671)
(.stop 63 t08939 t08672))
(.stop 63 t08940 t08670)))
(.left false 656250000000000000000000000
(.stop 47 t08941 t08670)
(.stop 63 t08942 t08670)))
(.left true 2184633789062500000000000000
(.right false 397500000000000000000000000
(.left false 656250000000000000000000000
(.left true 2084429931640625000000000000
(.stop 47 t08937 t08673)
(.stop 47 t08938 t08673))
(.left true 2084429931640625000000000000
(.stop 47 t08939 t08673)
(.stop 47 t08940 t08673)))
(.left false 656250000000000000000000000
(.stop 63 t09266 t08674)
(.left true 2084429931640625000000000000
(.stop 47 t08939 t08674)
(.stop 47 t08940 t08674))))
(.left false 656250000000000000000000000
(.stop 47 t08941 t09165)
(.stop 47 t08942 t09165))))
(.right false 265000000000000000000000000
(.left true 2184633789062500000000000000
(.left false 718750000000000000000000000
(.left true 2084429931640625000000000000
(.right false 132500000000000000000000000
(.left true 2035233459472656250000000000
(.stop 95 t09267 t08671)
(.stop 63 t09268 t08671))
(.stop 63 t08943 t08672))
(.right false 132500000000000000000000000
(.stop 47 t08944 t08671)
(.stop 47 t08944 t08672)))
(.left true 2084429931640625000000000000
(.right false 132500000000000000000000000
(.left true 2035233459472656250000000000
(.left false 734375000000000000000000000
(.stop 63 t09269 t08671)
(.stop 95 t09270 t08671))
(.stop 63 t08946 t08671))
(.left true 2035233459472656250000000000
(.stop 63 t08945 t08672)
(.stop 47 t08946 t08672)))
(.right false 132500000000000000000000000
(.stop 63 t08947 t08671)
(.stop 47 t08947 t08672))))
(.left false 718750000000000000000000000
(.left true 2287252197265625000000000000
(.stop 47 t09271 t08670)
(.stop 47 t09272 t08670))
(.left true 2287252197265625000000000000
(.stop 47 t08950 t08670)
(.stop 47 t08951 t08670))))
(.left true 2184633789062500000000000000
(.right false 397500000000000000000000000
(.left false 718750000000000000000000000
(.left true 2084429931640625000000000000
(.stop 63 t08943 t08673)
(.stop 47 t08944 t08673))
(.left true 2084429931640625000000000000
(.stop 63 t09273 t08673)
(.stop 47 t08947 t08673)))
(.left false 718750000000000000000000000
(.left true 2084429931640625000000000000
(.stop 47 t08943 t08674)
(.stop 47 t08944 t08674))
(.left true 2084429931640625000000000000
(.stop 63 t09273 t08674)
(.stop 47 t08947 t08674))))
(.left false 718750000000000000000000000
(.stop 47 t08948 t09165)
(.left true 2287252197265625000000000000
(.stop 47 t08950 t09165)
(.stop 47 t08951 t09165))))))
(.left false 687500000000000000000000000
(.left true 2609594726562500000000000000
(.right false 265000000000000000000000000
(.stop 31 t08952 t08670)
(.stop 31 t08952 t09165))
(.stop 31 t08953 t09183))
(.left true 2609594726562500000000000000
(.right false 265000000000000000000000000
(.stop 47 t08954 t08670)
(.stop 47 t08954 t09165))
(.stop 47 t08955 t09183))))))
(.left true 3841015625000000000000000000
(.left false 625000000000000000000000000
(.left true 3319472656250000000000000000
(.left false 562500000000000000000000000
(.stop 23 t08956 t09183)
(.stop 31 t08957 t09183))
(.stop 23 t08958 t09183))
(.left true 3319472656250000000000000000
(.left false 687500000000000000000000000
(.stop 31 t08959 t09183)
(.left true 3073188476562500000000000000
(.stop 23 t09274 t09183)
(.stop 23 t09275 t09183)))
(.left false 687500000000000000000000000
(.stop 23 t09276 t09183)
(.stop 23 t09277 t09183))))
(.left false 625000000000000000000000000
(.left true 4401191406250000000000000000
(.stop 23 t08962 t09183)
(.stop 15 t08963 t09183))
(.left true 4401191406250000000000000000
(.stop 23 t08964 t09183)
(.stop 15 t08965 t09183)))))
(.left true 2836562500000000000000000000
(.left true 1986640625000000000000000000
(.left false 875000000000000000000000000
(.left true 1619628906250000000000000000
(.right false 265000000000000000000000000
(.left false 812500000000000000000000000
(.left true 1450610351562500000000000000
(.right false 132500000000000000000000000
(.stop 95 t08966 t08671)
(.stop 95 t08966 t08672))
(.right false 132500000000000000000000000
(.left false 781250000000000000000000000
(.left true 1533912353515625000000000000
(.stop 63 t09278 t08671)
(.stop 95 t08968 t08671))
(.left true 1533912353515625000000000000
(.stop 63 t09279 t08671)
(.stop 95 t08969 t08671)))
(.left true 1533912353515625000000000000
(.stop 95 t08967 t08672)
(.left false 781250000000000000000000000
(.stop 95 t08968 t08672)
(.stop 95 t08969 t08672)))))
(.left true 1450610351562500000000000000
(.right false 132500000000000000000000000
(.stop 63 t08970 t08671)
(.stop 95 t08970 t08672))
(.right false 132500000000000000000000000
(.left false 843750000000000000000000000
(.left true 1533912353515625000000000000
(.stop 63 t08971 t08671)
(.stop 95 t08972 t08671))
(.left true 1533912353515625000000000000
(.stop 63 t08973 t08671)
(.stop 63 t08974 t08671)))
(.left false 843750000000000000000000000
(.left true 1533912353515625000000000000
(.stop 63 t08971 t08672)
(.stop 95 t08972 t08672))
(.left true 1533912353515625000000000000
(.stop 63 t08973 t08672)
(.stop 95 t08974 t08672))))))
(.left false 812500000000000000000000000
(.left true 1450610351562500000000000000
(.right false 397500000000000000000000000
(.stop 95 t08966 t08673)
(.stop 95 t08966 t08674))
(.right false 397500000000000000000000000
(.left true 1533912353515625000000000000
(.stop 95 t08967 t08673)
(.left false 781250000000000000000000000
(.stop 95 t08968 t08673)
(.stop 95 t08969 t08673)))
(.left true 1533912353515625000000000000
(.stop 95 t08967 t08674)
(.left false 781250000000000000000000000
(.stop 95 t08968 t08674)
(.stop 95 t08969 t08674)))))
(.right false 397500000000000000000000000
(.left true 1450610351562500000000000000
(.stop 95 t08970 t08673)
(.left false 843750000000000000000000000
(.left true 1533912353515625000000000000
(.stop 63 t08971 t08673)
(.stop 95 t08972 t08673))
(.left true 1533912353515625000000000000
(.stop 63 t08973 t08673)
(.stop 95 t08974 t08673))))
(.left true 1450610351562500000000000000
(.stop 95 t08970 t08674)
(.left false 843750000000000000000000000
(.left true 1533912353515625000000000000
(.stop 63 t08971 t08674)
(.stop 95 t08972 t08674))
(.stop 127 t08976 t08674))))))
(.right false 265000000000000000000000000
(.left false 812500000000000000000000000
(.left true 1798305664062500000000000000
(.right false 132500000000000000000000000
(.left false 781250000000000000000000000
(.left true 1707760009765625000000000000
(.right true 76250000000000000000000000
(.stop 95 t08979 t09222)
(.stop 47 t08979 t09223))
(.left true 1752731018066406250000000000
(.right true 76250000000000000000000000
(.stop 95 t08980 t09222)
(.stop 47 t08980 t09223))
(.right true 76250000000000000000000000
(.left false 765625000000000000000000000
(.stop 95 t08981 t09222)
(.stop 95 t08982 t09222))
(.stop 47 t09280 t09223))))
(.left true 1707760009765625000000000000
(.right false 66250000000000000000000000
(.stop 127 t08983 t09281)
(.stop 95 t08983 t09282))
(.right true 76250000000000000000000000
(.left true 1752731018066406250000000000
(.stop 95 t08984 t09222)
(.left false 796875000000000000000000000
(.stop 95 t08985 t09222)
(.stop 95 t08986 t09222)))
(.stop 47 t09283 t09223))))
(.left false 781250000000000000000000000
(.left true 1707760009765625000000000000
(.right false 198750000000000000000000000
(.stop 95 t08979 t08675)
(.stop 95 t08979 t08676))
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t09284 t09285)
(.stop 47 t09284 t09286))
(.left true 1752731018066406250000000000
(.stop 95 t08980 t08676)
(.stop 95 t09280 t08676))))
(.left true 1707760009765625000000000000
(.right false 198750000000000000000000000
(.stop 95 t08983 t08675)
(.stop 95 t08983 t08676))
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t09283 t09285)
(.stop 47 t09283 t09286))
(.right true 76250000000000000000000000
(.stop 95 t09283 t09287)
(.stop 47 t09283 t09288))))))
(.left false 781250000000000000000000000
(.left true 1891265869140625000000000000
(.right false 132500000000000000000000000
(.left true 1844483947753906250000000000
(.left false 765625000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t08987 t09222)
(.stop 47 t08987 t09223))
(.right true 76250000000000000000000000
(.stop 95 t08988 t09222)
(.stop 47 t08988 t09223)))
(.left false 765625000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t08989 t09222)
(.stop 31 t08989 t09223))
(.right true 76250000000000000000000000
(.stop 95 t08990 t09222)
(.stop 31 t08990 t09223))))
(.right false 198750000000000000000000000
(.left true 1844483947753906250000000000
(.left false 765625000000000000000000000
(.stop 95 t08987 t08675)
(.stop 95 t08988 t08675))
(.left false 765625000000000000000000000
(.stop 95 t08989 t08675)
(.stop 95 t08990 t08675)))
(.left true 1844483947753906250000000000
(.stop 95 t09289 t08676)
(.stop 95 t09290 t08676))))
(.right false 132500000000000000000000000
(.left true 1938651428222656250000000000
(.left false 765625000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t08991 t09222)
(.stop 31 t08991 t09223))
(.right true 76250000000000000000000000
(.stop 95 t08992 t09222)
(.stop 31 t08992 t09223)))
(.left false 765625000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t08993 t09222)
(.stop 31 t08993 t09223))
(.right true 76250000000000000000000000
(.stop 95 t08994 t09222)
(.stop 31 t08994 t09223))))
(.left true 1938651428222656250000000000
(.left false 765625000000000000000000000
(.right false 198750000000000000000000000
(.stop 63 t08991 t08675)
(.stop 63 t08991 t08676))
(.right false 198750000000000000000000000
(.stop 95 t08992 t08675)
(.stop 63 t08992 t08676)))
(.left false 765625000000000000000000000
(.stop 95 t08993 t08672)
(.stop 95 t08994 t08672)))))
(.right false 132500000000000000000000000
(.left true 1891265869140625000000000000
(.left true 1844483947753906250000000000
(.left false 796875000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t08995 t09222)
(.stop 47 t08995 t09223))
(.right true 76250000000000000000000000
(.stop 95 t08996 t09222)
(.stop 47 t08996 t09223)))
(.left false 796875000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t08997 t09222)
(.stop 47 t08997 t09223))
(.right true 76250000000000000000000000
(.stop 95 t08998 t09222)
(.stop 47 t08998 t09223))))
(.left false 796875000000000000000000000
(.left true 1938651428222656250000000000
(.right true 76250000000000000000000000
(.stop 95 t08999 t09222)
(.stop 31 t08999 t09223))
(.right true 76250000000000000000000000
(.stop 95 t09000 t09222)
(.stop 31 t09000 t09223)))
(.left true 1938651428222656250000000000
(.right true 76250000000000000000000000
(.stop 95 t09001 t09222)
(.stop 31 t09001 t09223))
(.right true 76250000000000000000000000
(.stop 95 t09002 t09222)
(.stop 31 t09002 t09223)))))
(.left true 1891265869140625000000000000
(.right false 198750000000000000000000000
(.left true 1844483947753906250000000000
(.left false 796875000000000000000000000
(.stop 95 t08995 t08675)
(.stop 95 t08996 t08675))
(.left false 796875000000000000000000000
(.stop 95 t08997 t08675)
(.stop 95 t08998 t08675)))
(.left true 1844483947753906250000000000
(.stop 127 t09291 t08676)
(.stop 95 t09292 t08676)))
(.right false 198750000000000000000000000
(.left false 796875000000000000000000000
(.left true 1938651428222656250000000000
(.stop 95 t08999 t08675)
(.stop 63 t09000 t08675))
(.left true 1938651428222656250000000000
(.stop 95 t09001 t08675)
(.stop 63 t09002 t08675)))
(.left false 796875000000000000000000000
(.stop 95 t09293 t08676)
(.stop 95 t09294 t08676)))))))
(.left true 1798305664062500000000000000
(.right false 132500000000000000000000000
(.left false 843750000000000000000000000
(.left true 1707760009765625000000000000
(.right false 66250000000000000000000000
(.stop 95 t09005 t09281)
(.stop 95 t09005 t09282))
(.right false 66250000000000000000000000
(.left true 1752731018066406250000000000
(.stop 95 t09006 t09281)
(.left false 828125000000000000000000000
(.stop 95 t09008 t09281)
(.stop 95 t09009 t09281)))
(.right true 76250000000000000000000000
(.stop 159 t09295 t09296)
(.stop 47 t09295 t09297))))
(.left true 1707760009765625000000000000
(.right false 66250000000000000000000000
(.stop 95 t09010 t09281)
(.stop 95 t09010 t09282))
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 159 t09298 t09299)
(.stop 47 t09298 t09300))
(.right true 76250000000000000000000000
(.stop 95 t09298 t09296)
(.stop 47 t09298 t09297)))))
(.left false 843750000000000000000000000
(.left true 1707760009765625000000000000
(.right false 198750000000000000000000000
(.stop 95 t09005 t08675)
(.stop 95 t09005 t08676))
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t09295 t09285)
(.stop 47 t09295 t09286))
(.right true 76250000000000000000000000
(.stop 95 t09295 t09287)
(.stop 47 t09295 t09288))))
(.left true 1707760009765625000000000000
(.right false 198750000000000000000000000
(.stop 95 t09010 t08675)
(.stop 95 t09010 t08676))
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t09298 t09285)
(.stop 47 t09298 t09286))
(.right true 76250000000000000000000000
(.stop 95 t09298 t09287)
(.stop 47 t09298 t09288))))))
(.left false 843750000000000000000000000
(.right false 132500000000000000000000000
(.left true 1891265869140625000000000000
(.left false 828125000000000000000000000
(.left true 1844483947753906250000000000
(.right true 76250000000000000000000000
(.stop 95 t09015 t09222)
(.stop 47 t09015 t09223))
(.right true 76250000000000000000000000
(.stop 95 t09016 t09222)
(.stop 47 t09016 t09223)))
(.left true 1844483947753906250000000000
(.right true 76250000000000000000000000
(.stop 95 t09017 t09222)
(.stop 47 t09017 t09223))
(.right true 76250000000000000000000000
(.stop 95 t09018 t09222)
(.stop 47 t09018 t09223))))
(.left false 828125000000000000000000000
(.left true 1938651428222656250000000000
(.right true 76250000000000000000000000
(.stop 95 t09019 t09222)
(.stop 47 t09019 t09223))
(.right true 76250000000000000000000000
(.stop 95 t09020 t09222)
(.stop 31 t09020 t09223)))
(.left true 1938651428222656250000000000
(.right true 76250000000000000000000000
(.stop 95 t09021 t09222)
(.stop 47 t09021 t09223))
(.right true 76250000000000000000000000
(.stop 95 t09022 t09222)
(.stop 31 t09022 t09223)))))
(.left true 1891265869140625000000000000
(.right false 198750000000000000000000000
(.left false 828125000000000000000000000
(.left true 1844483947753906250000000000
(.stop 95 t09015 t08675)
(.stop 95 t09016 t08675))
(.left true 1844483947753906250000000000
(.stop 95 t09017 t08675)
(.stop 95 t09018 t08675)))
(.left false 828125000000000000000000000
(.stop 95 t09301 t08676)
(.stop 95 t09302 t08676)))
(.right false 198750000000000000000000000
(.left false 828125000000000000000000000
(.left true 1938651428222656250000000000
(.stop 95 t09019 t08675)
(.stop 95 t09020 t08675))
(.left true 1938651428222656250000000000
(.stop 95 t09021 t08675)
(.stop 95 t09022 t08675)))
(.left false 828125000000000000000000000
(.stop 95 t09303 t08676)
(.stop 95 t09304 t08676)))))
(.right false 132500000000000000000000000
(.left true 1891265869140625000000000000
(.left false 859375000000000000000000000
(.left true 1844483947753906250000000000
(.right true 76250000000000000000000000
(.stop 95 t09023 t09222)
(.stop 47 t09023 t09223))
(.right true 76250000000000000000000000
(.stop 95 t09024 t09222)
(.stop 47 t09024 t09223)))
(.right false 66250000000000000000000000
(.left true 1844483947753906250000000000
(.stop 95 t09025 t09281)
(.right true 76250000000000000000000000
(.stop 95 t09026 t09299)
(.stop 47 t09026 t09300)))
(.right true 76250000000000000000000000
(.stop 95 t09305 t09296)
(.stop 47 t09305 t09297))))
(.left false 859375000000000000000000000
(.left true 1938651428222656250000000000
(.right true 76250000000000000000000000
(.stop 95 t09027 t09222)
(.stop 47 t09027 t09223))
(.right true 76250000000000000000000000
(.stop 95 t09028 t09222)
(.stop 47 t09028 t09223)))
(.left true 1938651428222656250000000000
(.right true 76250000000000000000000000
(.stop 95 t09029 t09222)
(.stop 47 t09029 t09223))
(.right true 76250000000000000000000000
(.stop 95 t09030 t09222)
(.stop 47 t09030 t09223)))))
(.left true 1891265869140625000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 159 t09306 t09285)
(.stop 47 t09306 t09286))
(.left false 859375000000000000000000000
(.stop 95 t09307 t08676)
(.stop 95 t09305 t08676)))
(.right false 198750000000000000000000000
(.left false 859375000000000000000000000
(.left true 1938651428222656250000000000
(.stop 95 t09027 t08675)
(.stop 95 t09028 t08675))
(.stop 127 t09308 t08675))
(.left false 859375000000000000000000000
(.stop 95 t09309 t08676)
(.stop 95 t09308 t08676))))))))
(.left false 812500000000000000000000000
(.left true 1798305664062500000000000000
(.right false 397500000000000000000000000
(.left false 781250000000000000000000000
(.left true 1707760009765625000000000000
(.right false 331250000000000000000000000
(.stop 95 t08979 t08677)
(.stop 95 t08979 t08678))
(.right false 331250000000000000000000000
(.left true 1752731018066406250000000000
(.stop 95 t08980 t08677)
(.stop 95 t09280 t08677))
(.stop 127 t09284 t08678)))
(.left true 1707760009765625000000000000
(.right false 331250000000000000000000000
(.stop 95 t08983 t08677)
(.stop 95 t08983 t08678))
(.right false 331250000000000000000000000
(.left true 1752731018066406250000000000
(.stop 95 t08984 t08677)
(.stop 95 t09310 t08677))
(.stop 127 t09283 t08678))))
(.left false 781250000000000000000000000
(.left true 1707760009765625000000000000
(.stop 127 t08979 t08674)
(.right false 463750000000000000000000000
(.stop 95 t09284 t09249)
(.stop 95 t09284 t09250)))
(.left true 1707760009765625000000000000
(.stop 127 t08983 t08674)
(.right false 463750000000000000000000000
(.stop 95 t09283 t09249)
(.stop 95 t09283 t09250)))))
(.right false 397500000000000000000000000
(.left false 781250000000000000000000000
(.left true 1891265869140625000000000000
(.right false 331250000000000000000000000
(.left true 1844483947753906250000000000
(.stop 95 t09289 t08677)
(.stop 95 t09290 t08677))
(.stop 127 t09311 t08678))
(.left true 1938651428222656250000000000
(.stop 127 t09312 t08673)
(.stop 95 t09313 t08673)))
(.left true 1891265869140625000000000000
(.right false 331250000000000000000000000
(.left true 1844483947753906250000000000
(.stop 95 t09291 t08677)
(.stop 95 t09292 t08677))
(.stop 127 t09314 t08678))
(.left true 1938651428222656250000000000
(.left false 796875000000000000000000000
(.stop 95 t08999 t08673)
(.stop 95 t09001 t08673))
(.stop 95 t09315 t08673))))
(.left false 781250000000000000000000000
(.left true 1891265869140625000000000000
(.left true 1844483947753906250000000000
(.stop 95 t09289 t08674)
(.stop 95 t09290 t08674))
(.stop 127 t09316 t08674))
(.left true 1891265869140625000000000000
(.left true 1844483947753906250000000000
(.stop 95 t09291 t08674)
(.stop 95 t09292 t08674))
(.stop 319 t09317 t08674)))))
(.left true 1798305664062500000000000000
(.right false 397500000000000000000000000
(.left false 843750000000000000000000000
(.left true 1707760009765625000000000000
(.right false 331250000000000000000000000
(.stop 95 t09005 t08677)
(.stop 95 t09005 t08678))
(.right false 331250000000000000000000000
(.stop 159 t09295 t08677)
(.stop 95 t09295 t08678)))
(.left true 1707760009765625000000000000
(.stop 127 t09010 t08673)
(.right false 331250000000000000000000000
(.stop 127 t09298 t08677)
(.stop 95 t09298 t08678))))
(.left false 843750000000000000000000000
(.left true 1707760009765625000000000000
(.stop 95 t09005 t08674)
(.right false 463750000000000000000000000
(.stop 95 t09295 t09249)
(.stop 95 t09295 t09250)))
(.left true 1707760009765625000000000000
(.stop 95 t09010 t08674)
(.stop 127 t09298 t08674))))
(.right false 397500000000000000000000000
(.left false 843750000000000000000000000
(.left true 1891265869140625000000000000
(.right false 331250000000000000000000000
(.left false 828125000000000000000000000
(.stop 95 t09301 t08677)
(.stop 95 t09302 t08677))
(.stop 95 t09318 t08678))
(.left false 828125000000000000000000000
(.left true 1938651428222656250000000000
(.stop 95 t09019 t08673)
(.stop 95 t09020 t08673))
(.right false 331250000000000000000000000
(.stop 95 t09304 t08677)
(.stop 95 t09304 t08678))))
(.left true 1891265869140625000000000000
(.right false 331250000000000000000000000
(.stop 191 t09306 t08677)
(.stop 95 t09306 t08678))
(.right false 331250000000000000000000000
(.stop 159 t09319 t08677)
(.stop 95 t09319 t08678))))
(.left false 843750000000000000000000000
(.left true 1891265869140625000000000000
(.left true 1844483947753906250000000000
(.stop 95 t09320 t08674)
(.stop 95 t09321 t08674))
(.stop 159 t09322 t08674))
(.left true 1891265869140625000000000000
(.stop 127 t09306 t08674)
(.stop 127 t09319 t08674))))))))
(.left true 1619628906250000000000000000
(.right false 265000000000000000000000000
(.left false 937500000000000000000000000
(.left true 1450610351562500000000000000
(.right false 132500000000000000000000000
(.stop 63 t09031 t08671)
(.stop 95 t09031 t08672))
(.right false 132500000000000000000000000
(.left false 906250000000000000000000000
(.stop 159 t09032 t08671)
(.stop 95 t09033 t08671))
(.left false 906250000000000000000000000
(.left true 1533912353515625000000000000
(.stop 63 t09323 t08672)
(.stop 95 t09324 t08672))
(.right false 198750000000000000000000000
(.stop 95 t09033 t08675)
(.stop 95 t09033 t08676)))))
(.left true 1450610351562500000000000000
(.right false 132500000000000000000000000
(.stop 63 t09034 t08671)
(.stop 95 t09034 t08672))
(.right false 132500000000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t09036 t08671)
(.stop 95 t09037 t08671))
(.right false 198750000000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t09036 t08675)
(.stop 95 t09037 t08675))
(.left false 968750000000000000000000000
(.stop 95 t09036 t08676)
(.stop 95 t09037 t08676))))))
(.left false 937500000000000000000000000
(.right false 397500000000000000000000000
(.left true 1450610351562500000000000000
(.stop 95 t09031 t08673)
(.left false 906250000000000000000000000
(.left true 1533912353515625000000000000
(.stop 63 t09323 t08673)
(.stop 95 t09324 t08673))
(.stop 127 t09033 t08673)))
(.left true 1450610351562500000000000000
(.stop 95 t09031 t08674)
(.left false 906250000000000000000000000
(.stop 127 t09032 t08674)
(.stop 95 t09033 t08674))))
(.right false 397500000000000000000000000
(.left true 1450610351562500000000000000
(.stop 95 t09034 t08673)
(.left false 968750000000000000000000000
(.stop 95 t09036 t08673)
(.stop 95 t09037 t08673)))
(.left true 1450610351562500000000000000
(.stop 95 t09034 t08674)
(.left false 968750000000000000000000000
(.stop 95 t09036 t08674)
(.stop 95 t09037 t08674))))))
(.right false 265000000000000000000000000
(.left false 937500000000000000000000000
(.left true 1798305664062500000000000000
(.right false 132500000000000000000000000
(.left false 906250000000000000000000000
(.left true 1707760009765625000000000000
(.stop 127 t09038 t08671)
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t09039 t09299)
(.stop 47 t09039 t09300))
(.right true 76250000000000000000000000
(.stop 95 t09039 t09296)
(.stop 47 t09039 t09297))))
(.left true 1707760009765625000000000000
(.stop 95 t09042 t08671)
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t09043 t09299)
(.stop 47 t09043 t09300))
(.stop 127 t09043 t09282))))
(.left false 906250000000000000000000000
(.left true 1707760009765625000000000000
(.right false 198750000000000000000000000
(.stop 95 t09038 t08675)
(.stop 95 t09038 t08676))
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t09039 t09285)
(.stop 47 t09039 t09286))
(.stop 127 t09039 t08676)))
(.left true 1707760009765625000000000000
(.stop 127 t09042 t08672)
(.right false 198750000000000000000000000
(.stop 95 t09043 t08675)
(.stop 95 t09043 t08676)))))
(.right false 132500000000000000000000000
(.left false 906250000000000000000000000
(.left true 1891265869140625000000000000
(.right false 66250000000000000000000000
(.left false 890625000000000000000000000
(.left true 1844483947753906250000000000
(.stop 95 t09044 t09281)
(.stop 127 t09045 t09281))
(.left true 1844483947753906250000000000
(.stop 95 t09047 t09281)
(.stop 95 t09048 t09281)))
(.right true 76250000000000000000000000
(.left false 890625000000000000000000000
(.stop 95 t09325 t09296)
(.stop 95 t09046 t09296))
(.stop 47 t09326 t09297)))
(.left false 890625000000000000000000000
(.left true 1938651428222656250000000000
(.right true 76250000000000000000000000
(.stop 95 t09051 t09222)
(.stop 47 t09051 t09223))
(.right true 76250000000000000000000000
(.stop 95 t09052 t09222)
(.stop 47 t09052 t09223)))
(.left true 1938651428222656250000000000
(.right false 66250000000000000000000000
(.stop 95 t09053 t09281)
(.stop 95 t09053 t09282))
(.right true 76250000000000000000000000
(.stop 95 t09054 t09222)
(.stop 47 t09054 t09223)))))
(.left true 1891265869140625000000000000
(.right false 66250000000000000000000000
(.left false 921875000000000000000000000
(.left true 1844483947753906250000000000
(.stop 95 t09057 t09281)
(.stop 95 t09058 t09281))
(.right true 76250000000000000000000000
(.stop 95 t09056 t09299)
(.stop 47 t09056 t09300)))
(.right true 76250000000000000000000000
(.stop 127 t09327 t09296)
(.stop 47 t09327 t09297)))
(.left false 921875000000000000000000000
(.left true 1938651428222656250000000000
(.right false 66250000000000000000000000
(.stop 95 t09061 t09281)
(.stop 95 t09061 t09282))
(.right false 66250000000000000000000000
(.stop 95 t09062 t09281)
(.stop 95 t09062 t09282)))
(.right false 66250000000000000000000000
(.left true 1938651428222656250000000000
(.stop 95 t09328 t09281)
(.stop 95 t09329 t09281))
(.stop 95 t09060 t09282)))))
(.left false 906250000000000000000000000
(.left true 1891265869140625000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t09326 t09285)
(.stop 47 t09326 t09286))
(.right true 76250000000000000000000000
(.stop 95 t09326 t09287)
(.stop 47 t09326 t09288)))
(.right false 198750000000000000000000000
(.left false 890625000000000000000000000
(.stop 95 t09049 t08675)
(.stop 95 t09050 t08675))
(.left false 890625000000000000000000000
(.stop 95 t09049 t08676)
(.stop 95 t09050 t08676))))
(.left true 1891265869140625000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t09327 t09285)
(.stop 47 t09327 t09286))
(.stop 159 t09327 t08676))
(.right false 198750000000000000000000000
(.left false 921875000000000000000000000
(.stop 95 t09059 t08675)
(.stop 95 t09060 t08675))
(.stop 127 t09330 t08676))))))
(.left true 1798305664062500000000000000
(.right false 132500000000000000000000000
(.left false 968750000000000000000000000
(.left true 1707760009765625000000000000
(.stop 95 t09063 t08671)
(.right false 66250000000000000000000000
(.stop 95 t09064 t09281)
(.stop 95 t09064 t09282)))
(.left true 1707760009765625000000000000
(.stop 95 t09065 t08671)
(.stop 191 t09066 t08671)))
(.left false 968750000000000000000000000
(.left true 1707760009765625000000000000
(.stop 95 t09063 t08672)
(.right false 198750000000000000000000000
(.stop 95 t09064 t08675)
(.stop 95 t09064 t08676)))
(.left true 1707760009765625000000000000
(.stop 95 t09065 t08672)
(.right false 198750000000000000000000000
(.stop 95 t09066 t08675)
(.stop 95 t09066 t08676)))))
(.right false 132500000000000000000000000
(.left false 968750000000000000000000000
(.left true 1891265869140625000000000000
(.right false 66250000000000000000000000
(.left false 953125000000000000000000000
(.stop 95 t09068 t09281)
(.stop 95 t09069 t09281))
(.right true 76250000000000000000000000
(.stop 95 t09067 t09296)
(.stop 47 t09067 t09297)))
(.left false 953125000000000000000000000
(.right false 66250000000000000000000000
(.stop 127 t09070 t09281)
(.stop 95 t09070 t09282))
(.right false 66250000000000000000000000
(.stop 95 t09071 t09281)
(.stop 95 t09071 t09282))))
(.left true 1891265869140625000000000000
(.right false 66250000000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t09331 t09281)
(.stop 95 t09332 t09281))
(.stop 127 t09072 t09282))
(.left false 984375000000000000000000000
(.right false 66250000000000000000000000
(.stop 95 t09074 t09281)
(.stop 95 t09074 t09282))
(.right false 66250000000000000000000000
(.stop 95 t09075 t09281)
(.stop 95 t09075 t09282)))))
(.left false 968750000000000000000000000
(.left true 1891265869140625000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t09067 t09285)
(.stop 47 t09067 t09286))
(.stop 95 t09067 t08676))
(.right false 198750000000000000000000000
(.left false 953125000000000000000000000
(.stop 95 t09070 t08675)
(.stop 95 t09071 t08675))
(.stop 95 t09333 t08676)))
(.left true 1891265869140625000000000000
(.right false 198750000000000000000000000
(.stop 95 t09072 t08675)
(.stop 95 t09072 t08676))
(.right false 198750000000000000000000000
(.stop 127 t09073 t08675)
(.stop 95 t09073 t08676)))))))
(.left false 937500000000000000000000000
(.left true 1798305664062500000000000000
(.right false 397500000000000000000000000
(.left false 906250000000000000000000000
(.left true 1707760009765625000000000000
(.stop 95 t09038 t08673)
(.right false 331250000000000000000000000
(.stop 95 t09039 t08677)
(.stop 95 t09039 t08678)))
(.left true 1707760009765625000000000000
(.stop 95 t09042 t08673)
(.right false 331250000000000000000000000
(.stop 95 t09043 t08677)
(.stop 95 t09043 t08678))))
(.left false 906250000000000000000000000
(.left true 1707760009765625000000000000
(.stop 95 t09038 t08674)
(.stop 95 t09039 t08674))
(.left true 1707760009765625000000000000
(.stop 95 t09042 t08674)
(.stop 95 t09043 t08674))))
(.right false 397500000000000000000000000
(.left false 906250000000000000000000000
(.left true 1891265869140625000000000000
(.right false 331250000000000000000000000
(.stop 127 t09326 t08677)
(.stop 95 t09326 t08678))
(.right false 331250000000000000000000000
(.stop 127 t09334 t08677)
(.stop 95 t09334 t08678)))
(.left true 1891265869140625000000000000
(.right false 331250000000000000000000000
(.stop 95 t09327 t08677)
(.stop 95 t09327 t08678))
(.right false 331250000000000000000000000
(.stop 95 t09330 t08677)
(.stop 95 t09330 t08678))))
(.left false 906250000000000000000000000
(.left true 1891265869140625000000000000
(.stop 127 t09326 t08674)
(.stop 95 t09334 t08674))
(.left true 1891265869140625000000000000
(.stop 95 t09327 t08674)
(.stop 95 t09330 t08674)))))
(.left true 1798305664062500000000000000
(.right false 397500000000000000000000000
(.left false 968750000000000000000000000
(.left true 1707760009765625000000000000
(.stop 95 t09063 t08673)
(.stop 127 t09064 t08673))
(.left true 1707760009765625000000000000
(.stop 95 t09065 t08673)
(.stop 95 t09066 t08673)))
(.left false 968750000000000000000000000
(.left true 1707760009765625000000000000
(.stop 95 t09063 t08674)
(.stop 95 t09064 t08674))
(.left true 1707760009765625000000000000
(.stop 95 t09065 t08674)
(.stop 95 t09066 t08674))))
(.right false 397500000000000000000000000
(.left false 968750000000000000000000000
(.left true 1891265869140625000000000000
(.right false 331250000000000000000000000
(.stop 95 t09067 t08677)
(.stop 95 t09067 t08678))
(.right false 331250000000000000000000000
(.stop 95 t09333 t08677)
(.stop 95 t09333 t08678)))
(.left true 1891265869140625000000000000
(.stop 159 t09072 t08673)
(.stop 127 t09073 t08673)))
(.left false 968750000000000000000000000
(.left true 1891265869140625000000000000
(.stop 95 t09067 t08674)
(.stop 95 t09333 t08674))
(.left true 1891265869140625000000000000
(.stop 95 t09072 t08674)
(.stop 95 t09073 t08674)))))))))
(.left false 875000000000000000000000000
(.left true 2392285156250000000000000000
(.left false 812500000000000000000000000
(.right false 265000000000000000000000000
(.left true 2184633789062500000000000000
(.left false 781250000000000000000000000
(.left true 2084429931640625000000000000
(.right false 132500000000000000000000000
(.left true 2035233459472656250000000000
(.left false 765625000000000000000000000
(.stop 95 t09335 t08671)
(.stop 159 t09336 t08671))
(.stop 95 t09077 t08671))
(.left true 2035233459472656250000000000
(.stop 95 t09076 t08672)
(.stop 63 t09077 t08672)))
(.right false 132500000000000000000000000
(.stop 95 t09078 t08671)
(.stop 63 t09078 t08672)))
(.left true 2084429931640625000000000000
(.right false 132500000000000000000000000
(.left false 796875000000000000000000000
(.left true 2035233459472656250000000000
(.right true 76250000000000000000000000
(.stop 63 t09085 t09222)
(.stop 31 t09085 t09223))
(.stop 63 t09086 t08671))
(.left true 2035233459472656250000000000
(.right true 76250000000000000000000000
(.stop 95 t09081 t09222)
(.stop 31 t09081 t09223))
(.stop 95 t09082 t08671)))
(.left false 796875000000000000000000000
(.stop 159 t09079 t08672)
(.left true 2035233459472656250000000000
(.stop 95 t09081 t08672)
(.stop 63 t09082 t08672))))
(.right false 132500000000000000000000000
(.left false 796875000000000000000000000
(.stop 63 t09083 t08671)
(.stop 63 t09084 t08671))
(.stop 63 t09087 t08672))))
(.left false 781250000000000000000000000
(.left true 2287252197265625000000000000
(.stop 63 t09088 t08670)
(.stop 47 t09089 t08670))
(.left true 2287252197265625000000000000
(.stop 63 t09090 t08670)
(.stop 47 t09091 t08670))))
(.left true 2184633789062500000000000000
(.right false 397500000000000000000000000
(.left false 781250000000000000000000000
(.left true 2084429931640625000000000000
(.stop 95 t09337 t08673)
(.stop 47 t09078 t08673))
(.left true 2084429931640625000000000000
(.stop 95 t09338 t08673)
(.stop 47 t09087 t08673)))
(.left false 781250000000000000000000000
(.left true 2084429931640625000000000000
(.stop 63 t09337 t08674)
(.stop 47 t09078 t08674))
(.left true 2084429931640625000000000000
(.stop 63 t09338 t08674)
(.stop 47 t09087 t08674))))
(.left false 781250000000000000000000000
(.left true 2287252197265625000000000000
(.stop 47 t09088 t09165)
(.stop 47 t09089 t09165))
(.left true 2287252197265625000000000000
(.stop 47 t09090 t09165)
(.stop 47 t09091 t09165)))))
(.right false 265000000000000000000000000
(.left true 2184633789062500000000000000
(.left false 843750000000000000000000000
(.left true 2084429931640625000000000000
(.right false 132500000000000000000000000
(.left false 828125000000000000000000000
(.left true 2035233459472656250000000000
(.right true 76250000000000000000000000
(.stop 95 t09094 t09222)
(.stop 31 t09094 t09223))
(.stop 95 t09095 t08671))
(.left true 2035233459472656250000000000
(.right true 76250000000000000000000000
(.stop 95 t09096 t09222)
(.stop 31 t09096 t09223))
(.stop 95 t09097 t08671)))
(.left false 828125000000000000000000000
(.left true 2035233459472656250000000000
(.stop 95 t09094 t08672)
(.stop 63 t09095 t08672))
(.left true 2035233459472656250000000000
(.stop 95 t09096 t08672)
(.stop 63 t09097 t08672))))
(.right false 132500000000000000000000000
(.left false 828125000000000000000000000
(.stop 63 t09339 t08671)
(.stop 95 t09340 t08671))
(.stop 63 t09098 t08672)))
(.left true 2084429931640625000000000000
(.right false 132500000000000000000000000
(.left false 859375000000000000000000000
(.left true 2035233459472656250000000000
(.right true 76250000000000000000000000
(.stop 95 t09101 t09222)
(.stop 31 t09101 t09223))
(.stop 95 t09102 t08671))
(.left true 2035233459472656250000000000
(.right true 76250000000000000000000000
(.stop 95 t09103 t09222)
(.stop 31 t09103 t09223))
(.stop 95 t09104 t08671)))
(.left false 859375000000000000000000000
(.left true 2035233459472656250000000000
(.stop 95 t09101 t08672)
(.stop 63 t09102 t08672))
(.right false 198750000000000000000000000
(.stop 95 t09100 t08675)
(.stop 95 t09100 t08676))))
(.right false 132500000000000000000000000
(.left false 859375000000000000000000000
(.stop 95 t09341 t08671)
(.stop 95 t09342 t08671))
(.stop 95 t09105 t08672))))
(.left false 843750000000000000000000000
(.left true 2287252197265625000000000000
(.right false 132500000000000000000000000
(.stop 47 t09106 t08671)
(.stop 47 t09106 t08672))
(.stop 47 t09107 t08670))
(.left true 2287252197265625000000000000
(.right false 132500000000000000000000000
(.stop 63 t09108 t08671)
(.stop 47 t09108 t08672))
(.stop 47 t09109 t08670))))
(.left true 2184633789062500000000000000
(.right false 397500000000000000000000000
(.left false 843750000000000000000000000
(.left true 2084429931640625000000000000
(.stop 159 t09343 t08673)
(.stop 63 t09098 t08673))
(.left true 2084429931640625000000000000
(.left false 859375000000000000000000000
(.stop 95 t09099 t08673)
(.stop 95 t09100 t08673))
(.stop 63 t09105 t08673)))
(.left false 843750000000000000000000000
(.left true 2084429931640625000000000000
(.stop 95 t09343 t08674)
(.stop 47 t09098 t08674))
(.left true 2084429931640625000000000000
(.stop 95 t09344 t08674)
(.stop 63 t09105 t08674))))
(.left false 843750000000000000000000000
(.left true 2287252197265625000000000000
(.stop 63 t09106 t09165)
(.stop 47 t09107 t09165))
(.left true 2287252197265625000000000000
(.stop 95 t09108 t09165)
(.stop 47 t09109 t09165))))))
(.left false 812500000000000000000000000
(.left true 2609594726562500000000000000
(.right false 265000000000000000000000000
(.stop 63 t09345 t08670)
(.stop 47 t09345 t09165))
(.right false 265000000000000000000000000
(.stop 31 t09112 t08670)
(.stop 31 t09112 t09165)))
(.left true 2609594726562500000000000000
(.right false 265000000000000000000000000
(.left false 843750000000000000000000000
(.stop 47 t09113 t08670)
(.stop 47 t09114 t08670))
(.stop 95 t09346 t09165))
(.right false 265000000000000000000000000
(.stop 31 t09115 t08670)
(.stop 31 t09115 t09165)))))
(.left true 2392285156250000000000000000
(.left false 937500000000000000000000000
(.right false 265000000000000000000000000
(.left true 2184633789062500000000000000
(.left false 906250000000000000000000000
(.left true 2084429931640625000000000000
(.right false 132500000000000000000000000
(.left false 890625000000000000000000000
(.left true 2035233459472656250000000000
(.right true 76250000000000000000000000
(.stop 95 t09118 t09222)
(.stop 47 t09118 t09223))
(.stop 95 t09119 t08671))
(.left true 2035233459472656250000000000
(.right true 76250000000000000000000000
(.stop 95 t09120 t09222)
(.stop 47 t09120 t09223))
(.stop 95 t09121 t08671)))
(.right false 198750000000000000000000000
(.left false 890625000000000000000000000
(.stop 95 t09116 t08675)
(.stop 95 t09117 t08675))
(.stop 95 t09347 t08676)))
(.right false 132500000000000000000000000
(.left false 890625000000000000000000000
(.stop 95 t09348 t08671)
(.stop 95 t09349 t08671))
(.stop 95 t09122 t08672)))
(.left true 2084429931640625000000000000
(.right false 132500000000000000000000000
(.left false 921875000000000000000000000
(.left true 2035233459472656250000000000
(.right true 76250000000000000000000000
(.stop 95 t09350 t09222)
(.stop 47 t09350 t09223))
(.stop 95 t09351 t08671))
(.left true 2035233459472656250000000000
(.stop 159 t09352 t08671)
(.stop 95 t09353 t08671)))
(.right false 198750000000000000000000000
(.left false 921875000000000000000000000
(.stop 95 t09123 t08675)
(.stop 95 t09124 t08675))
(.stop 95 t09354 t08676)))
(.right false 132500000000000000000000000
(.left false 921875000000000000000000000
(.stop 95 t09355 t08671)
(.stop 95 t09356 t08671))
(.left false 921875000000000000000000000
(.stop 63 t09355 t08672)
(.stop 63 t09356 t08672)))))
(.left false 906250000000000000000000000
(.left true 2287252197265625000000000000
(.right false 132500000000000000000000000
(.stop 63 t09126 t08671)
(.stop 47 t09126 t08672))
(.stop 47 t09127 t08670))
(.left true 2287252197265625000000000000
(.right false 132500000000000000000000000
(.stop 63 t09128 t08671)
(.stop 63 t09128 t08672))
(.stop 63 t09129 t08670))))
(.left true 2184633789062500000000000000
(.right false 397500000000000000000000000
(.left false 906250000000000000000000000
(.left true 2084429931640625000000000000
(.left false 890625000000000000000000000
(.stop 95 t09116 t08673)
(.stop 95 t09117 t08673))
(.stop 63 t09122 t08673))
(.left true 2084429931640625000000000000
(.left false 921875000000000000000000000
(.stop 95 t09123 t08673)
(.stop 95 t09124 t08673))
(.stop 95 t09125 t08673)))
(.left false 906250000000000000000000000
(.left true 2084429931640625000000000000
(.stop 95 t09347 t08674)
(.stop 63 t09122 t08674))
(.left true 2084429931640625000000000000
(.stop 95 t09354 t08674)
(.stop 63 t09125 t08674))))
(.left false 906250000000000000000000000
(.right false 397500000000000000000000000
(.stop 95 t09357 t08673)
(.stop 63 t09357 t08674))
(.right false 397500000000000000000000000
(.stop 127 t09358 t08673)
(.stop 63 t09358 t08674)))))
(.right false 265000000000000000000000000
(.left true 2184633789062500000000000000
(.left false 968750000000000000000000000
(.left true 2084429931640625000000000000
(.right false 132500000000000000000000000
(.left false 953125000000000000000000000
(.left true 2035233459472656250000000000
(.stop 95 t09359 t08671)
(.stop 95 t09360 t08671))
(.left true 2035233459472656250000000000
(.stop 95 t09361 t08671)
(.stop 95 t09362 t08671)))
(.right false 198750000000000000000000000
(.left false 953125000000000000000000000
(.stop 95 t09130 t08675)
(.stop 95 t09131 t08675))
(.stop 95 t09363 t08676)))
(.right false 132500000000000000000000000
(.left false 953125000000000000000000000
(.stop 95 t09364 t08671)
(.stop 95 t09365 t08671))
(.left false 953125000000000000000000000
(.stop 63 t09364 t08672)
(.stop 95 t09365 t08672))))
(.right false 132500000000000000000000000
(.left true 2084429931640625000000000000
(.left false 984375000000000000000000000
(.left true 2035233459472656250000000000
(.stop 95 t09366 t08671)
(.stop 95 t09367 t08671))
(.stop 159 t09135 t08671))
(.left false 984375000000000000000000000
(.stop 95 t09368 t08671)
(.stop 95 t09369 t08671)))
(.left true 2084429931640625000000000000
(.right false 198750000000000000000000000
(.stop 95 t09133 t08675)
(.stop 95 t09133 t08676))
(.left false 984375000000000000000000000
(.stop 63 t09368 t08672)
(.stop 63 t09369 t08672)))))
(.left false 968750000000000000000000000
(.left true 2287252197265625000000000000
(.right false 132500000000000000000000000
(.stop 63 t09137 t08671)
(.stop 63 t09137 t08672))
(.stop 63 t09138 t08670))
(.left true 2287252197265625000000000000
(.right false 132500000000000000000000000
(.stop 95 t09139 t08671)
(.stop 63 t09139 t08672))
(.stop 63 t09140 t08670))))
(.left true 2184633789062500000000000000
(.right false 397500000000000000000000000
(.left false 968750000000000000000000000
(.left true 2084429931640625000000000000
(.stop 127 t09363 t08673)
(.stop 95 t09132 t08673))
(.left true 2084429931640625000000000000
(.stop 95 t09133 t08673)
(.stop 95 t09136 t08673)))
(.left false 968750000000000000000000000
(.left true 2084429931640625000000000000
(.stop 95 t09363 t08674)
(.stop 63 t09132 t08674))
(.left true 2084429931640625000000000000
(.stop 95 t09133 t08674)
(.stop 63 t09136 t08674))))
(.left false 968750000000000000000000000
(.right false 397500000000000000000000000
(.left true 2287252197265625000000000000
(.stop 47 t09137 t08673)
(.stop 47 t09138 t08673))
(.stop 95 t09370 t08674))
(.right false 397500000000000000000000000
(.left true 2287252197265625000000000000
(.stop 63 t09139 t08673)
(.stop 47 t09140 t08673))
(.stop 95 t09371 t08674))))))
(.left false 937500000000000000000000000
(.left true 2609594726562500000000000000
(.right false 265000000000000000000000000
(.left false 906250000000000000000000000
(.stop 47 t09141 t08670)
(.stop 47 t09142 t08670))
(.left false 906250000000000000000000000
(.stop 47 t09141 t09165)
(.stop 47 t09142 t09165)))
(.right false 265000000000000000000000000
(.stop 47 t09143 t08670)
(.stop 31 t09143 t09165)))
(.left true 2609594726562500000000000000
(.right false 265000000000000000000000000
(.left false 968750000000000000000000000
(.stop 63 t09144 t08670)
(.stop 95 t09145 t08670))
(.left false 968750000000000000000000000
(.stop 47 t09144 t09165)
(.stop 63 t09145 t09165)))
(.right false 265000000000000000000000000
(.stop 47 t09372 t08670)
(.stop 47 t09372 t09165)))))))
(.left true 3841015625000000000000000000
(.left false 875000000000000000000000000
(.left true 3319472656250000000000000000
(.left false 812500000000000000000000000
(.left true 3073188476562500000000000000
(.stop 31 t09373 t09183)
(.stop 23 t09374 t09183))
(.left true 3073188476562500000000000000
(.stop 31 t09149 t09183)
(.stop 23 t09150 t09183)))
(.left false 812500000000000000000000000
(.stop 23 t09151 t09183)
(.stop 23 t09152 t09183)))
(.left true 3319472656250000000000000000
(.left false 937500000000000000000000000
(.left true 3073188476562500000000000000
(.stop 31 t09153 t09183)
(.stop 23 t09154 t09183))
(.left true 3073188476562500000000000000
(.stop 47 t09155 t09183)
(.stop 31 t09156 t09183)))
(.left false 937500000000000000000000000
(.stop 31 t09157 t09183)
(.left true 3575415039062500000000000000
(.stop 23 t09375 t09183)
(.stop 23 t09376 t09183)))))
(.left false 875000000000000000000000000
(.left true 4401191406250000000000000000
(.left false 812500000000000000000000000
(.stop 23 t09377 t09183)
(.stop 23 t09378 t09183))
(.stop 23 t09160 t09183))
(.left true 4401191406250000000000000000
(.left false 937500000000000000000000000
(.stop 23 t09161 t09183)
(.stop 23 t09162 t09183))
(.left false 937500000000000000000000000
(.stop 15 t09163 t09183)
(.stop 15 t09164 t09183)))))))))

theorem tree00_ok : Route.test 92 359 55601196665633 tree00 x0 y0 = true := by
  decide +kernel

theorem proved (h : row ∈ pairs) : Packed.Proved (valid_wide row.band) (valid_narrow row.band)
    (pairForm row h) 92 359 row.intermediate := by
  intro i j hi hj
  cases i <;> cases j
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y0_ok tree00_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y1_ok tree01_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y0_ok tree10_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y1_ok tree11_ok

end Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R022
