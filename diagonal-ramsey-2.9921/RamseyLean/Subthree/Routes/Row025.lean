import Subthree.CheckedTree
import Subthree.Sides.Part138
import Subthree.Sides.Part139
import Subthree.Sides.Part140
import Subthree.Sides.Part141
import Subthree.Sides.Part142
import Subthree.Sides.Part143
import Subthree.Sides.Part144

/-! All 2345 leaves for one intermediate bound. -/
noncomputable section
namespace Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R025
open Curve Tables Kernel

set_option maxHeartbeats 1500000000
set_option maxRecDepth 100000

def row : PairRow := ⟨.b1,12,3,-6,84789902,59665593629575⟩
theorem member : row ∈ pairs := by decide +kernel
def gx : Grid := ⟨240,92,0,60⟩
def gy : Grid := ⟨60,92,0,0⟩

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

def t10691 : Card gx false := ⟨Group138.side10691,Group138.side10691_sound⟩
def t10692 : Card gy true := ⟨Group138.side10692,Group138.side10692_sound⟩
def t10693 : Card gx false := ⟨Group138.side10693,Group138.side10693_sound⟩
def t10694 : Card gy true := ⟨Group138.side10694,Group138.side10694_sound⟩
def t10695 : Card gy true := ⟨Group138.side10695,Group138.side10695_sound⟩
def t10696 : Card gy true := ⟨Group138.side10696,Group138.side10696_sound⟩
def t10697 : Card gx false := ⟨Group138.side10697,Group138.side10697_sound⟩
def t10698 : Card gy true := ⟨Group138.side10698,Group138.side10698_sound⟩
def t10699 : Card gy true := ⟨Group138.side10699,Group138.side10699_sound⟩
def t10700 : Card gx false := ⟨Group138.side10700,Group138.side10700_sound⟩
def t10701 : Card gx false := ⟨Group138.side10701,Group138.side10701_sound⟩
def t10702 : Card gy true := ⟨Group139.side10702,Group139.side10702_sound⟩
def t10703 : Card gy true := ⟨Group139.side10703,Group139.side10703_sound⟩
def t10704 : Card gy true := ⟨Group139.side10704,Group139.side10704_sound⟩
def t10705 : Card gy true := ⟨Group139.side10705,Group139.side10705_sound⟩
def t10706 : Card gy true := ⟨Group139.side10706,Group139.side10706_sound⟩
def t10707 : Card gy true := ⟨Group139.side10707,Group139.side10707_sound⟩
def t10708 : Card gy true := ⟨Group139.side10708,Group139.side10708_sound⟩
def t10709 : Card gx false := ⟨Group139.side10709,Group139.side10709_sound⟩
def t10710 : Card gy true := ⟨Group139.side10710,Group139.side10710_sound⟩
def t10711 : Card gx false := ⟨Group139.side10711,Group139.side10711_sound⟩
def t10712 : Card gx false := ⟨Group139.side10712,Group139.side10712_sound⟩
def t10713 : Card gy true := ⟨Group139.side10713,Group139.side10713_sound⟩
def t10714 : Card gx false := ⟨Group139.side10714,Group139.side10714_sound⟩
def t10715 : Card gy true := ⟨Group139.side10715,Group139.side10715_sound⟩
def t10716 : Card gy true := ⟨Group139.side10716,Group139.side10716_sound⟩
def t10717 : Card gx false := ⟨Group139.side10717,Group139.side10717_sound⟩
def t10718 : Card gx false := ⟨Group139.side10718,Group139.side10718_sound⟩
def t10719 : Card gy true := ⟨Group139.side10719,Group139.side10719_sound⟩
def t10720 : Card gy true := ⟨Group139.side10720,Group139.side10720_sound⟩
def t10721 : Card gy true := ⟨Group139.side10721,Group139.side10721_sound⟩
def t10722 : Card gy true := ⟨Group139.side10722,Group139.side10722_sound⟩
def t10723 : Card gx false := ⟨Group139.side10723,Group139.side10723_sound⟩
def t10724 : Card gy true := ⟨Group139.side10724,Group139.side10724_sound⟩
def t10725 : Card gy true := ⟨Group139.side10725,Group139.side10725_sound⟩
def t10726 : Card gx false := ⟨Group139.side10726,Group139.side10726_sound⟩
def t10727 : Card gx false := ⟨Group139.side10727,Group139.side10727_sound⟩
def t10728 : Card gx false := ⟨Group139.side10728,Group139.side10728_sound⟩
def t10729 : Card gx false := ⟨Group139.side10729,Group139.side10729_sound⟩
def t10730 : Card gx false := ⟨Group139.side10730,Group139.side10730_sound⟩
def t10731 : Card gx false := ⟨Group139.side10731,Group139.side10731_sound⟩
def t10732 : Card gx false := ⟨Group139.side10732,Group139.side10732_sound⟩
def t10733 : Card gx false := ⟨Group139.side10733,Group139.side10733_sound⟩
def t10734 : Card gx false := ⟨Group139.side10734,Group139.side10734_sound⟩
def t10735 : Card gx false := ⟨Group139.side10735,Group139.side10735_sound⟩
def t10736 : Card gx false := ⟨Group139.side10736,Group139.side10736_sound⟩
def t10737 : Card gx false := ⟨Group139.side10737,Group139.side10737_sound⟩
def t10738 : Card gx false := ⟨Group139.side10738,Group139.side10738_sound⟩
def t10739 : Card gx false := ⟨Group139.side10739,Group139.side10739_sound⟩
def t10740 : Card gy true := ⟨Group139.side10740,Group139.side10740_sound⟩
def t10741 : Card gx false := ⟨Group139.side10741,Group139.side10741_sound⟩
def t10742 : Card gx false := ⟨Group139.side10742,Group139.side10742_sound⟩
def t10743 : Card gx false := ⟨Group139.side10743,Group139.side10743_sound⟩
def t10744 : Card gx false := ⟨Group139.side10744,Group139.side10744_sound⟩
def t10745 : Card gx false := ⟨Group139.side10745,Group139.side10745_sound⟩
def t10746 : Card gx false := ⟨Group139.side10746,Group139.side10746_sound⟩
def t10747 : Card gx false := ⟨Group139.side10747,Group139.side10747_sound⟩
def t10748 : Card gx false := ⟨Group139.side10748,Group139.side10748_sound⟩
def t10749 : Card gx false := ⟨Group139.side10749,Group139.side10749_sound⟩
def t10750 : Card gx false := ⟨Group139.side10750,Group139.side10750_sound⟩
def t10751 : Card gx false := ⟨Group139.side10751,Group139.side10751_sound⟩
def t10752 : Card gx false := ⟨Group139.side10752,Group139.side10752_sound⟩
def t10753 : Card gx false := ⟨Group139.side10753,Group139.side10753_sound⟩
def t10754 : Card gx false := ⟨Group139.side10754,Group139.side10754_sound⟩
def t10755 : Card gx false := ⟨Group139.side10755,Group139.side10755_sound⟩
def t10756 : Card gx false := ⟨Group139.side10756,Group139.side10756_sound⟩
def t10757 : Card gx false := ⟨Group139.side10757,Group139.side10757_sound⟩
def t10758 : Card gx false := ⟨Group139.side10758,Group139.side10758_sound⟩
def t10759 : Card gx false := ⟨Group139.side10759,Group139.side10759_sound⟩
def t10760 : Card gx false := ⟨Group139.side10760,Group139.side10760_sound⟩
def t10761 : Card gx false := ⟨Group139.side10761,Group139.side10761_sound⟩
def t10762 : Card gx false := ⟨Group139.side10762,Group139.side10762_sound⟩
def t10763 : Card gx false := ⟨Group139.side10763,Group139.side10763_sound⟩
def t10764 : Card gx false := ⟨Group139.side10764,Group139.side10764_sound⟩
def t10765 : Card gx false := ⟨Group139.side10765,Group139.side10765_sound⟩
def t10766 : Card gx false := ⟨Group139.side10766,Group139.side10766_sound⟩
def t10767 : Card gx false := ⟨Group139.side10767,Group139.side10767_sound⟩
def t10768 : Card gx false := ⟨Group139.side10768,Group139.side10768_sound⟩
def t10769 : Card gx false := ⟨Group139.side10769,Group139.side10769_sound⟩
def t10770 : Card gx false := ⟨Group139.side10770,Group139.side10770_sound⟩
def t10771 : Card gx false := ⟨Group139.side10771,Group139.side10771_sound⟩
def t10772 : Card gx false := ⟨Group139.side10772,Group139.side10772_sound⟩
def t10773 : Card gx false := ⟨Group139.side10773,Group139.side10773_sound⟩
def t10774 : Card gx false := ⟨Group139.side10774,Group139.side10774_sound⟩
def t10775 : Card gx false := ⟨Group139.side10775,Group139.side10775_sound⟩
def t10776 : Card gx false := ⟨Group139.side10776,Group139.side10776_sound⟩
def t10777 : Card gx false := ⟨Group139.side10777,Group139.side10777_sound⟩
def t10778 : Card gx false := ⟨Group139.side10778,Group139.side10778_sound⟩
def t10779 : Card gx false := ⟨Group139.side10779,Group139.side10779_sound⟩
def t10780 : Card gx false := ⟨Group139.side10780,Group139.side10780_sound⟩
def t10781 : Card gx false := ⟨Group139.side10781,Group139.side10781_sound⟩
def t10782 : Card gx false := ⟨Group139.side10782,Group139.side10782_sound⟩
def t10783 : Card gx false := ⟨Group139.side10783,Group139.side10783_sound⟩
def t10784 : Card gx false := ⟨Group139.side10784,Group139.side10784_sound⟩
def t10785 : Card gx false := ⟨Group139.side10785,Group139.side10785_sound⟩
def t10786 : Card gx false := ⟨Group139.side10786,Group139.side10786_sound⟩
def t10787 : Card gx false := ⟨Group139.side10787,Group139.side10787_sound⟩
def t10788 : Card gx false := ⟨Group139.side10788,Group139.side10788_sound⟩
def t10789 : Card gx false := ⟨Group139.side10789,Group139.side10789_sound⟩
def t10790 : Card gx false := ⟨Group139.side10790,Group139.side10790_sound⟩
def t10791 : Card gx false := ⟨Group139.side10791,Group139.side10791_sound⟩
def t10792 : Card gx false := ⟨Group139.side10792,Group139.side10792_sound⟩
def t10793 : Card gx false := ⟨Group139.side10793,Group139.side10793_sound⟩
def t10794 : Card gx false := ⟨Group139.side10794,Group139.side10794_sound⟩
def t10795 : Card gx false := ⟨Group139.side10795,Group139.side10795_sound⟩
def t10796 : Card gx false := ⟨Group139.side10796,Group139.side10796_sound⟩
def t10797 : Card gx false := ⟨Group139.side10797,Group139.side10797_sound⟩
def t10798 : Card gx false := ⟨Group139.side10798,Group139.side10798_sound⟩
def t10799 : Card gx false := ⟨Group139.side10799,Group139.side10799_sound⟩
def t10800 : Card gx false := ⟨Group139.side10800,Group139.side10800_sound⟩
def t10801 : Card gx false := ⟨Group139.side10801,Group139.side10801_sound⟩
def t10802 : Card gx false := ⟨Group139.side10802,Group139.side10802_sound⟩
def t10803 : Card gx false := ⟨Group139.side10803,Group139.side10803_sound⟩
def t10804 : Card gx false := ⟨Group139.side10804,Group139.side10804_sound⟩
def t10805 : Card gx false := ⟨Group139.side10805,Group139.side10805_sound⟩
def t10806 : Card gx false := ⟨Group139.side10806,Group139.side10806_sound⟩
def t10807 : Card gx false := ⟨Group139.side10807,Group139.side10807_sound⟩
def t10808 : Card gx false := ⟨Group139.side10808,Group139.side10808_sound⟩
def t10809 : Card gx false := ⟨Group139.side10809,Group139.side10809_sound⟩
def t10810 : Card gx false := ⟨Group139.side10810,Group139.side10810_sound⟩
def t10811 : Card gx false := ⟨Group139.side10811,Group139.side10811_sound⟩
def t10812 : Card gx false := ⟨Group139.side10812,Group139.side10812_sound⟩
def t10813 : Card gx false := ⟨Group139.side10813,Group139.side10813_sound⟩
def t10814 : Card gx false := ⟨Group139.side10814,Group139.side10814_sound⟩
def t10815 : Card gx false := ⟨Group139.side10815,Group139.side10815_sound⟩
def t10816 : Card gy true := ⟨Group139.side10816,Group139.side10816_sound⟩
def t10817 : Card gy true := ⟨Group139.side10817,Group139.side10817_sound⟩
def t10818 : Card gx false := ⟨Group139.side10818,Group139.side10818_sound⟩
def t10819 : Card gx false := ⟨Group139.side10819,Group139.side10819_sound⟩
def t10820 : Card gx false := ⟨Group139.side10820,Group139.side10820_sound⟩
def t10821 : Card gx false := ⟨Group139.side10821,Group139.side10821_sound⟩
def t10822 : Card gx false := ⟨Group139.side10822,Group139.side10822_sound⟩
def t10823 : Card gx false := ⟨Group140.side10823,Group140.side10823_sound⟩
def t10824 : Card gx false := ⟨Group140.side10824,Group140.side10824_sound⟩
def t10825 : Card gx false := ⟨Group140.side10825,Group140.side10825_sound⟩
def t10826 : Card gx false := ⟨Group140.side10826,Group140.side10826_sound⟩
def t10827 : Card gx false := ⟨Group140.side10827,Group140.side10827_sound⟩
def t10828 : Card gx false := ⟨Group140.side10828,Group140.side10828_sound⟩
def t10829 : Card gx false := ⟨Group140.side10829,Group140.side10829_sound⟩
def t10830 : Card gx false := ⟨Group140.side10830,Group140.side10830_sound⟩
def t10831 : Card gx false := ⟨Group140.side10831,Group140.side10831_sound⟩
def t10832 : Card gx false := ⟨Group140.side10832,Group140.side10832_sound⟩
def t10833 : Card gx false := ⟨Group140.side10833,Group140.side10833_sound⟩
def t10834 : Card gx false := ⟨Group140.side10834,Group140.side10834_sound⟩
def t10835 : Card gx false := ⟨Group140.side10835,Group140.side10835_sound⟩
def t10836 : Card gx false := ⟨Group140.side10836,Group140.side10836_sound⟩
def t10837 : Card gx false := ⟨Group140.side10837,Group140.side10837_sound⟩
def t10838 : Card gx false := ⟨Group140.side10838,Group140.side10838_sound⟩
def t10839 : Card gx false := ⟨Group140.side10839,Group140.side10839_sound⟩
def t10840 : Card gy true := ⟨Group140.side10840,Group140.side10840_sound⟩
def t10841 : Card gy true := ⟨Group140.side10841,Group140.side10841_sound⟩
def t10842 : Card gx false := ⟨Group140.side10842,Group140.side10842_sound⟩
def t10843 : Card gx false := ⟨Group140.side10843,Group140.side10843_sound⟩
def t10844 : Card gx false := ⟨Group140.side10844,Group140.side10844_sound⟩
def t10845 : Card gx false := ⟨Group140.side10845,Group140.side10845_sound⟩
def t10846 : Card gx false := ⟨Group140.side10846,Group140.side10846_sound⟩
def t10847 : Card gx false := ⟨Group140.side10847,Group140.side10847_sound⟩
def t10848 : Card gx false := ⟨Group140.side10848,Group140.side10848_sound⟩
def t10849 : Card gx false := ⟨Group140.side10849,Group140.side10849_sound⟩
def t10850 : Card gx false := ⟨Group140.side10850,Group140.side10850_sound⟩
def t10851 : Card gx false := ⟨Group140.side10851,Group140.side10851_sound⟩
def t10852 : Card gx false := ⟨Group140.side10852,Group140.side10852_sound⟩
def t10853 : Card gx false := ⟨Group140.side10853,Group140.side10853_sound⟩
def t10854 : Card gx false := ⟨Group140.side10854,Group140.side10854_sound⟩
def t10855 : Card gx false := ⟨Group140.side10855,Group140.side10855_sound⟩
def t10856 : Card gx false := ⟨Group140.side10856,Group140.side10856_sound⟩
def t10857 : Card gx false := ⟨Group140.side10857,Group140.side10857_sound⟩
def t10858 : Card gx false := ⟨Group140.side10858,Group140.side10858_sound⟩
def t10859 : Card gx false := ⟨Group140.side10859,Group140.side10859_sound⟩
def t10860 : Card gx false := ⟨Group140.side10860,Group140.side10860_sound⟩
def t10861 : Card gx false := ⟨Group140.side10861,Group140.side10861_sound⟩
def t10862 : Card gx false := ⟨Group140.side10862,Group140.side10862_sound⟩
def t10863 : Card gx false := ⟨Group140.side10863,Group140.side10863_sound⟩
def t10864 : Card gx false := ⟨Group140.side10864,Group140.side10864_sound⟩
def t10865 : Card gx false := ⟨Group140.side10865,Group140.side10865_sound⟩
def t10866 : Card gx false := ⟨Group140.side10866,Group140.side10866_sound⟩
def t10867 : Card gx false := ⟨Group140.side10867,Group140.side10867_sound⟩
def t10868 : Card gx false := ⟨Group140.side10868,Group140.side10868_sound⟩
def t10869 : Card gy true := ⟨Group140.side10869,Group140.side10869_sound⟩
def t10870 : Card gy true := ⟨Group140.side10870,Group140.side10870_sound⟩
def t10871 : Card gx false := ⟨Group140.side10871,Group140.side10871_sound⟩
def t10872 : Card gx false := ⟨Group140.side10872,Group140.side10872_sound⟩
def t10873 : Card gx false := ⟨Group140.side10873,Group140.side10873_sound⟩
def t10874 : Card gx false := ⟨Group140.side10874,Group140.side10874_sound⟩
def t10875 : Card gx false := ⟨Group140.side10875,Group140.side10875_sound⟩
def t10876 : Card gx false := ⟨Group140.side10876,Group140.side10876_sound⟩
def t10877 : Card gy true := ⟨Group140.side10877,Group140.side10877_sound⟩
def t10878 : Card gy true := ⟨Group140.side10878,Group140.side10878_sound⟩
def t10879 : Card gx false := ⟨Group140.side10879,Group140.side10879_sound⟩
def t10880 : Card gx false := ⟨Group140.side10880,Group140.side10880_sound⟩
def t10881 : Card gx false := ⟨Group140.side10881,Group140.side10881_sound⟩
def t10882 : Card gx false := ⟨Group140.side10882,Group140.side10882_sound⟩
def t10883 : Card gx false := ⟨Group140.side10883,Group140.side10883_sound⟩
def t10884 : Card gx false := ⟨Group140.side10884,Group140.side10884_sound⟩
def t10885 : Card gy true := ⟨Group140.side10885,Group140.side10885_sound⟩
def t10886 : Card gy true := ⟨Group140.side10886,Group140.side10886_sound⟩
def t10887 : Card gy true := ⟨Group140.side10887,Group140.side10887_sound⟩
def t10888 : Card gy true := ⟨Group140.side10888,Group140.side10888_sound⟩
def t10889 : Card gx false := ⟨Group140.side10889,Group140.side10889_sound⟩
def t10890 : Card gx false := ⟨Group140.side10890,Group140.side10890_sound⟩
def t10891 : Card gx false := ⟨Group140.side10891,Group140.side10891_sound⟩
def t10892 : Card gx false := ⟨Group141.side10892,Group141.side10892_sound⟩
def t10893 : Card gx false := ⟨Group141.side10893,Group141.side10893_sound⟩
def t10894 : Card gx false := ⟨Group141.side10894,Group141.side10894_sound⟩
def t10895 : Card gx false := ⟨Group141.side10895,Group141.side10895_sound⟩
def t10896 : Card gx false := ⟨Group141.side10896,Group141.side10896_sound⟩
def t10897 : Card gx false := ⟨Group141.side10897,Group141.side10897_sound⟩
def t10898 : Card gx false := ⟨Group141.side10898,Group141.side10898_sound⟩
def t10899 : Card gx false := ⟨Group141.side10899,Group141.side10899_sound⟩
def t10900 : Card gx false := ⟨Group141.side10900,Group141.side10900_sound⟩
def t10901 : Card gy true := ⟨Group141.side10901,Group141.side10901_sound⟩
def t10902 : Card gy true := ⟨Group141.side10902,Group141.side10902_sound⟩
def t10903 : Card gx false := ⟨Group141.side10903,Group141.side10903_sound⟩
def t10904 : Card gx false := ⟨Group141.side10904,Group141.side10904_sound⟩
def t10905 : Card gy true := ⟨Group141.side10905,Group141.side10905_sound⟩
def t10906 : Card gy true := ⟨Group141.side10906,Group141.side10906_sound⟩
def t10907 : Card gy true := ⟨Group141.side10907,Group141.side10907_sound⟩
def t10908 : Card gy true := ⟨Group141.side10908,Group141.side10908_sound⟩
def t10909 : Card gy true := ⟨Group141.side10909,Group141.side10909_sound⟩
def t10910 : Card gx false := ⟨Group141.side10910,Group141.side10910_sound⟩
def t10911 : Card gx false := ⟨Group141.side10911,Group141.side10911_sound⟩
def t10912 : Card gx false := ⟨Group141.side10912,Group141.side10912_sound⟩
def t10913 : Card gx false := ⟨Group141.side10913,Group141.side10913_sound⟩
def t10914 : Card gy true := ⟨Group141.side10914,Group141.side10914_sound⟩
def t10915 : Card gy true := ⟨Group141.side10915,Group141.side10915_sound⟩
def t10916 : Card gx false := ⟨Group141.side10916,Group141.side10916_sound⟩
def t10917 : Card gx false := ⟨Group141.side10917,Group141.side10917_sound⟩
def t10918 : Card gx false := ⟨Group141.side10918,Group141.side10918_sound⟩
def t10919 : Card gx false := ⟨Group141.side10919,Group141.side10919_sound⟩
def t10920 : Card gx false := ⟨Group141.side10920,Group141.side10920_sound⟩
def t10921 : Card gx false := ⟨Group141.side10921,Group141.side10921_sound⟩
def t10922 : Card gx false := ⟨Group141.side10922,Group141.side10922_sound⟩
def t10923 : Card gx false := ⟨Group141.side10923,Group141.side10923_sound⟩
def t10924 : Card gx false := ⟨Group141.side10924,Group141.side10924_sound⟩
def t10925 : Card gx false := ⟨Group141.side10925,Group141.side10925_sound⟩
def t10926 : Card gx false := ⟨Group141.side10926,Group141.side10926_sound⟩
def t10927 : Card gx false := ⟨Group141.side10927,Group141.side10927_sound⟩
def t10928 : Card gx false := ⟨Group141.side10928,Group141.side10928_sound⟩
def t10929 : Card gx false := ⟨Group141.side10929,Group141.side10929_sound⟩
def t10930 : Card gx false := ⟨Group141.side10930,Group141.side10930_sound⟩
def t10931 : Card gx false := ⟨Group141.side10931,Group141.side10931_sound⟩
def t10932 : Card gx false := ⟨Group141.side10932,Group141.side10932_sound⟩
def t10933 : Card gx false := ⟨Group141.side10933,Group141.side10933_sound⟩
def t10934 : Card gx false := ⟨Group141.side10934,Group141.side10934_sound⟩
def t10935 : Card gx false := ⟨Group141.side10935,Group141.side10935_sound⟩
def t10936 : Card gx false := ⟨Group141.side10936,Group141.side10936_sound⟩
def t10937 : Card gx false := ⟨Group141.side10937,Group141.side10937_sound⟩
def t10938 : Card gx false := ⟨Group141.side10938,Group141.side10938_sound⟩
def t10939 : Card gx false := ⟨Group141.side10939,Group141.side10939_sound⟩
def t10940 : Card gy true := ⟨Group141.side10940,Group141.side10940_sound⟩
def t10941 : Card gy true := ⟨Group141.side10941,Group141.side10941_sound⟩
def t10942 : Card gy true := ⟨Group141.side10942,Group141.side10942_sound⟩
def t10943 : Card gy true := ⟨Group142.side10943,Group142.side10943_sound⟩
def t10944 : Card gy true := ⟨Group142.side10944,Group142.side10944_sound⟩
def t10945 : Card gy true := ⟨Group142.side10945,Group142.side10945_sound⟩
def t10946 : Card gx false := ⟨Group142.side10946,Group142.side10946_sound⟩
def t10947 : Card gx false := ⟨Group142.side10947,Group142.side10947_sound⟩
def t10948 : Card gx false := ⟨Group142.side10948,Group142.side10948_sound⟩
def t10949 : Card gx false := ⟨Group142.side10949,Group142.side10949_sound⟩
def t10950 : Card gy true := ⟨Group142.side10950,Group142.side10950_sound⟩
def t10951 : Card gy true := ⟨Group142.side10951,Group142.side10951_sound⟩
def t10952 : Card gx false := ⟨Group142.side10952,Group142.side10952_sound⟩
def t10953 : Card gx false := ⟨Group142.side10953,Group142.side10953_sound⟩
def t10954 : Card gx false := ⟨Group142.side10954,Group142.side10954_sound⟩
def t10955 : Card gx false := ⟨Group142.side10955,Group142.side10955_sound⟩
def t10956 : Card gx false := ⟨Group142.side10956,Group142.side10956_sound⟩
def t10957 : Card gx false := ⟨Group142.side10957,Group142.side10957_sound⟩
def t10958 : Card gx false := ⟨Group142.side10958,Group142.side10958_sound⟩
def t10959 : Card gx false := ⟨Group142.side10959,Group142.side10959_sound⟩
def t10960 : Card gx false := ⟨Group142.side10960,Group142.side10960_sound⟩
def t10961 : Card gx false := ⟨Group142.side10961,Group142.side10961_sound⟩
def t10962 : Card gx false := ⟨Group142.side10962,Group142.side10962_sound⟩
def t10963 : Card gx false := ⟨Group142.side10963,Group142.side10963_sound⟩
def t10964 : Card gx false := ⟨Group142.side10964,Group142.side10964_sound⟩
def t10965 : Card gx false := ⟨Group142.side10965,Group142.side10965_sound⟩
def t10966 : Card gx false := ⟨Group142.side10966,Group142.side10966_sound⟩
def t10967 : Card gx false := ⟨Group142.side10967,Group142.side10967_sound⟩
def t10968 : Card gy true := ⟨Group142.side10968,Group142.side10968_sound⟩
def t10969 : Card gy true := ⟨Group142.side10969,Group142.side10969_sound⟩
def t10970 : Card gy true := ⟨Group142.side10970,Group142.side10970_sound⟩
def t10971 : Card gy true := ⟨Group142.side10971,Group142.side10971_sound⟩
def t10972 : Card gy true := ⟨Group142.side10972,Group142.side10972_sound⟩
def t10973 : Card gy true := ⟨Group142.side10973,Group142.side10973_sound⟩
def t10974 : Card gx false := ⟨Group142.side10974,Group142.side10974_sound⟩
def t10975 : Card gx false := ⟨Group142.side10975,Group142.side10975_sound⟩
def t10976 : Card gx false := ⟨Group142.side10976,Group142.side10976_sound⟩
def t10977 : Card gx false := ⟨Group142.side10977,Group142.side10977_sound⟩
def t10978 : Card gy true := ⟨Group142.side10978,Group142.side10978_sound⟩
def t10979 : Card gy true := ⟨Group142.side10979,Group142.side10979_sound⟩
def t10980 : Card gx false := ⟨Group142.side10980,Group142.side10980_sound⟩
def t10981 : Card gx false := ⟨Group142.side10981,Group142.side10981_sound⟩
def t10982 : Card gx false := ⟨Group142.side10982,Group142.side10982_sound⟩
def t10983 : Card gx false := ⟨Group142.side10983,Group142.side10983_sound⟩
def t10984 : Card gx false := ⟨Group142.side10984,Group142.side10984_sound⟩
def t10985 : Card gx false := ⟨Group142.side10985,Group142.side10985_sound⟩
def t10986 : Card gx false := ⟨Group142.side10986,Group142.side10986_sound⟩
def t10987 : Card gx false := ⟨Group142.side10987,Group142.side10987_sound⟩
def t10988 : Card gx false := ⟨Group142.side10988,Group142.side10988_sound⟩
def t10989 : Card gx false := ⟨Group142.side10989,Group142.side10989_sound⟩
def t10990 : Card gx false := ⟨Group142.side10990,Group142.side10990_sound⟩
def t10991 : Card gx false := ⟨Group142.side10991,Group142.side10991_sound⟩
def t10992 : Card gx false := ⟨Group142.side10992,Group142.side10992_sound⟩
def t10993 : Card gx false := ⟨Group142.side10993,Group142.side10993_sound⟩
def t10994 : Card gx false := ⟨Group142.side10994,Group142.side10994_sound⟩
def t10995 : Card gx false := ⟨Group142.side10995,Group142.side10995_sound⟩
def t10996 : Card gx false := ⟨Group142.side10996,Group142.side10996_sound⟩
def t10997 : Card gx false := ⟨Group142.side10997,Group142.side10997_sound⟩
def t10998 : Card gx false := ⟨Group142.side10998,Group142.side10998_sound⟩
def t10999 : Card gx false := ⟨Group142.side10999,Group142.side10999_sound⟩
def t11000 : Card gx false := ⟨Group142.side11000,Group142.side11000_sound⟩
def t11001 : Card gx false := ⟨Group142.side11001,Group142.side11001_sound⟩
def t11002 : Card gx false := ⟨Group142.side11002,Group142.side11002_sound⟩
def t11003 : Card gx false := ⟨Group142.side11003,Group142.side11003_sound⟩
def t11004 : Card gx false := ⟨Group142.side11004,Group142.side11004_sound⟩
def t11005 : Card gx false := ⟨Group142.side11005,Group142.side11005_sound⟩
def t11006 : Card gx false := ⟨Group142.side11006,Group142.side11006_sound⟩
def t11007 : Card gx false := ⟨Group142.side11007,Group142.side11007_sound⟩
def t11008 : Card gx false := ⟨Group142.side11008,Group142.side11008_sound⟩
def t11009 : Card gx false := ⟨Group142.side11009,Group142.side11009_sound⟩
def t11010 : Card gx false := ⟨Group142.side11010,Group142.side11010_sound⟩
def t11011 : Card gx false := ⟨Group142.side11011,Group142.side11011_sound⟩
def t11012 : Card gx false := ⟨Group142.side11012,Group142.side11012_sound⟩
def t11013 : Card gx false := ⟨Group142.side11013,Group142.side11013_sound⟩
def t11014 : Card gx false := ⟨Group142.side11014,Group142.side11014_sound⟩
def t11015 : Card gx false := ⟨Group142.side11015,Group142.side11015_sound⟩
def t11016 : Card gx false := ⟨Group143.side11016,Group143.side11016_sound⟩
def t11017 : Card gx false := ⟨Group143.side11017,Group143.side11017_sound⟩
def t11018 : Card gx false := ⟨Group143.side11018,Group143.side11018_sound⟩
def t11019 : Card gx false := ⟨Group143.side11019,Group143.side11019_sound⟩
def t11020 : Card gx false := ⟨Group143.side11020,Group143.side11020_sound⟩
def t11021 : Card gx false := ⟨Group143.side11021,Group143.side11021_sound⟩
def t11022 : Card gx false := ⟨Group143.side11022,Group143.side11022_sound⟩
def t11023 : Card gx false := ⟨Group143.side11023,Group143.side11023_sound⟩
def t11024 : Card gx false := ⟨Group143.side11024,Group143.side11024_sound⟩
def t11025 : Card gx false := ⟨Group143.side11025,Group143.side11025_sound⟩
def t11026 : Card gx false := ⟨Group143.side11026,Group143.side11026_sound⟩
def t11027 : Card gx false := ⟨Group143.side11027,Group143.side11027_sound⟩
def t11028 : Card gx false := ⟨Group143.side11028,Group143.side11028_sound⟩
def t11029 : Card gx false := ⟨Group143.side11029,Group143.side11029_sound⟩
def t11030 : Card gx false := ⟨Group143.side11030,Group143.side11030_sound⟩
def t11031 : Card gx false := ⟨Group143.side11031,Group143.side11031_sound⟩
def t11032 : Card gx false := ⟨Group143.side11032,Group143.side11032_sound⟩
def t11033 : Card gx false := ⟨Group143.side11033,Group143.side11033_sound⟩
def t11034 : Card gx false := ⟨Group143.side11034,Group143.side11034_sound⟩
def t11035 : Card gx false := ⟨Group143.side11035,Group143.side11035_sound⟩
def t11036 : Card gx false := ⟨Group143.side11036,Group143.side11036_sound⟩
def t11037 : Card gx false := ⟨Group143.side11037,Group143.side11037_sound⟩
def t11038 : Card gx false := ⟨Group143.side11038,Group143.side11038_sound⟩
def t11039 : Card gx false := ⟨Group143.side11039,Group143.side11039_sound⟩
def t11040 : Card gx false := ⟨Group143.side11040,Group143.side11040_sound⟩
def t11041 : Card gx false := ⟨Group143.side11041,Group143.side11041_sound⟩
def t11042 : Card gx false := ⟨Group143.side11042,Group143.side11042_sound⟩
def t11043 : Card gx false := ⟨Group143.side11043,Group143.side11043_sound⟩
def t11044 : Card gx false := ⟨Group143.side11044,Group143.side11044_sound⟩
def t11045 : Card gx false := ⟨Group143.side11045,Group143.side11045_sound⟩
def t11046 : Card gx false := ⟨Group143.side11046,Group143.side11046_sound⟩
def t11047 : Card gx false := ⟨Group143.side11047,Group143.side11047_sound⟩
def t11048 : Card gx false := ⟨Group143.side11048,Group143.side11048_sound⟩
def t11049 : Card gx false := ⟨Group143.side11049,Group143.side11049_sound⟩
def t11050 : Card gx false := ⟨Group143.side11050,Group143.side11050_sound⟩
def t11051 : Card gx false := ⟨Group143.side11051,Group143.side11051_sound⟩
def t11052 : Card gx false := ⟨Group143.side11052,Group143.side11052_sound⟩
def t11053 : Card gx false := ⟨Group143.side11053,Group143.side11053_sound⟩
def t11054 : Card gx false := ⟨Group143.side11054,Group143.side11054_sound⟩
def t11055 : Card gx false := ⟨Group143.side11055,Group143.side11055_sound⟩
def t11056 : Card gx false := ⟨Group143.side11056,Group143.side11056_sound⟩
def t11057 : Card gx false := ⟨Group143.side11057,Group143.side11057_sound⟩
def t11058 : Card gx false := ⟨Group143.side11058,Group143.side11058_sound⟩
def t11059 : Card gx false := ⟨Group143.side11059,Group143.side11059_sound⟩
def t11060 : Card gx false := ⟨Group143.side11060,Group143.side11060_sound⟩
def t11061 : Card gx false := ⟨Group143.side11061,Group143.side11061_sound⟩
def t11062 : Card gx false := ⟨Group143.side11062,Group143.side11062_sound⟩
def t11063 : Card gx false := ⟨Group143.side11063,Group143.side11063_sound⟩
def t11064 : Card gy true := ⟨Group143.side11064,Group143.side11064_sound⟩
def t11065 : Card gx false := ⟨Group143.side11065,Group143.side11065_sound⟩
def t11066 : Card gx false := ⟨Group143.side11066,Group143.side11066_sound⟩
def t11067 : Card gx false := ⟨Group143.side11067,Group143.side11067_sound⟩
def t11068 : Card gx false := ⟨Group143.side11068,Group143.side11068_sound⟩
def t11069 : Card gy true := ⟨Group143.side11069,Group143.side11069_sound⟩
def t11070 : Card gy true := ⟨Group143.side11070,Group143.side11070_sound⟩
def t11071 : Card gx false := ⟨Group143.side11071,Group143.side11071_sound⟩
def t11072 : Card gx false := ⟨Group143.side11072,Group143.side11072_sound⟩
def t11073 : Card gx false := ⟨Group143.side11073,Group143.side11073_sound⟩
def t11074 : Card gx false := ⟨Group143.side11074,Group143.side11074_sound⟩
def t11075 : Card gx false := ⟨Group143.side11075,Group143.side11075_sound⟩
def t11076 : Card gx false := ⟨Group143.side11076,Group143.side11076_sound⟩
def t11077 : Card gx false := ⟨Group143.side11077,Group143.side11077_sound⟩
def t11078 : Card gx false := ⟨Group143.side11078,Group143.side11078_sound⟩
def t11079 : Card gx false := ⟨Group143.side11079,Group143.side11079_sound⟩
def t11080 : Card gx false := ⟨Group143.side11080,Group143.side11080_sound⟩
def t11081 : Card gx false := ⟨Group143.side11081,Group143.side11081_sound⟩
def t11082 : Card gx false := ⟨Group143.side11082,Group143.side11082_sound⟩
def t11083 : Card gx false := ⟨Group143.side11083,Group143.side11083_sound⟩
def t11084 : Card gx false := ⟨Group143.side11084,Group143.side11084_sound⟩
def t11085 : Card gx false := ⟨Group143.side11085,Group143.side11085_sound⟩
def t11086 : Card gx false := ⟨Group143.side11086,Group143.side11086_sound⟩
def t11087 : Card gx false := ⟨Group143.side11087,Group143.side11087_sound⟩
def t11088 : Card gx false := ⟨Group143.side11088,Group143.side11088_sound⟩
def t11089 : Card gx false := ⟨Group143.side11089,Group143.side11089_sound⟩
def t11090 : Card gx false := ⟨Group143.side11090,Group143.side11090_sound⟩
def t11091 : Card gx false := ⟨Group143.side11091,Group143.side11091_sound⟩
def t11092 : Card gy true := ⟨Group143.side11092,Group143.side11092_sound⟩
def t11093 : Card gx false := ⟨Group143.side11093,Group143.side11093_sound⟩
def t11094 : Card gx false := ⟨Group143.side11094,Group143.side11094_sound⟩
def t11095 : Card gx false := ⟨Group143.side11095,Group143.side11095_sound⟩
def t11096 : Card gx false := ⟨Group143.side11096,Group143.side11096_sound⟩
def t11097 : Card gy true := ⟨Group143.side11097,Group143.side11097_sound⟩
def t11098 : Card gy true := ⟨Group143.side11098,Group143.side11098_sound⟩
def t11099 : Card gy true := ⟨Group143.side11099,Group143.side11099_sound⟩
def t11100 : Card gy true := ⟨Group143.side11100,Group143.side11100_sound⟩
def t11101 : Card gy true := ⟨Group143.side11101,Group143.side11101_sound⟩
def t11102 : Card gy true := ⟨Group143.side11102,Group143.side11102_sound⟩
def t11103 : Card gx false := ⟨Group143.side11103,Group143.side11103_sound⟩
def t11104 : Card gx false := ⟨Group143.side11104,Group143.side11104_sound⟩
def t11105 : Card gx false := ⟨Group143.side11105,Group143.side11105_sound⟩
def t11106 : Card gx false := ⟨Group143.side11106,Group143.side11106_sound⟩
def t11107 : Card gx false := ⟨Group143.side11107,Group143.side11107_sound⟩
def t11108 : Card gx false := ⟨Group143.side11108,Group143.side11108_sound⟩
def t11109 : Card gx false := ⟨Group143.side11109,Group143.side11109_sound⟩
def t11110 : Card gx false := ⟨Group143.side11110,Group143.side11110_sound⟩
def t11111 : Card gx false := ⟨Group143.side11111,Group143.side11111_sound⟩
def t11112 : Card gx false := ⟨Group143.side11112,Group143.side11112_sound⟩
def t11113 : Card gx false := ⟨Group143.side11113,Group143.side11113_sound⟩
def t11114 : Card gx false := ⟨Group143.side11114,Group143.side11114_sound⟩
def t11115 : Card gx false := ⟨Group143.side11115,Group143.side11115_sound⟩
def t11116 : Card gx false := ⟨Group143.side11116,Group143.side11116_sound⟩
def t11117 : Card gx false := ⟨Group143.side11117,Group143.side11117_sound⟩
def t11118 : Card gx false := ⟨Group143.side11118,Group143.side11118_sound⟩
def t11119 : Card gx false := ⟨Group143.side11119,Group143.side11119_sound⟩
def t11120 : Card gx false := ⟨Group143.side11120,Group143.side11120_sound⟩
def t11121 : Card gx false := ⟨Group143.side11121,Group143.side11121_sound⟩
def t11122 : Card gx false := ⟨Group143.side11122,Group143.side11122_sound⟩
def t11123 : Card gx false := ⟨Group143.side11123,Group143.side11123_sound⟩
def t11124 : Card gx false := ⟨Group143.side11124,Group143.side11124_sound⟩
def t11125 : Card gx false := ⟨Group143.side11125,Group143.side11125_sound⟩
def t11126 : Card gx false := ⟨Group143.side11126,Group143.side11126_sound⟩
def t11127 : Card gx false := ⟨Group143.side11127,Group143.side11127_sound⟩
def t11128 : Card gx false := ⟨Group143.side11128,Group143.side11128_sound⟩
def t11129 : Card gy true := ⟨Group143.side11129,Group143.side11129_sound⟩
def t11130 : Card gx false := ⟨Group143.side11130,Group143.side11130_sound⟩
def t11131 : Card gy true := ⟨Group143.side11131,Group143.side11131_sound⟩
def t11132 : Card gx false := ⟨Group143.side11132,Group143.side11132_sound⟩
def t11133 : Card gx false := ⟨Group143.side11133,Group143.side11133_sound⟩
def t11134 : Card gx false := ⟨Group143.side11134,Group143.side11134_sound⟩
def t11135 : Card gx false := ⟨Group143.side11135,Group143.side11135_sound⟩
def t11136 : Card gx false := ⟨Group143.side11136,Group143.side11136_sound⟩
def t11137 : Card gx false := ⟨Group143.side11137,Group143.side11137_sound⟩
def t11138 : Card gx false := ⟨Group143.side11138,Group143.side11138_sound⟩
def t11139 : Card gx false := ⟨Group143.side11139,Group143.side11139_sound⟩
def t11140 : Card gx false := ⟨Group144.side11140,Group144.side11140_sound⟩
def t11141 : Card gx false := ⟨Group144.side11141,Group144.side11141_sound⟩
def t11142 : Card gx false := ⟨Group144.side11142,Group144.side11142_sound⟩
def t11143 : Card gx false := ⟨Group144.side11143,Group144.side11143_sound⟩
def t11144 : Card gx false := ⟨Group144.side11144,Group144.side11144_sound⟩
def t11145 : Card gx false := ⟨Group144.side11145,Group144.side11145_sound⟩
def t11146 : Card gx false := ⟨Group144.side11146,Group144.side11146_sound⟩
def t11147 : Card gx false := ⟨Group144.side11147,Group144.side11147_sound⟩
def t11148 : Card gx false := ⟨Group144.side11148,Group144.side11148_sound⟩
def t11149 : Card gx false := ⟨Group144.side11149,Group144.side11149_sound⟩
def t11150 : Card gx false := ⟨Group144.side11150,Group144.side11150_sound⟩
def t11151 : Card gx false := ⟨Group144.side11151,Group144.side11151_sound⟩
def t11152 : Card gx false := ⟨Group144.side11152,Group144.side11152_sound⟩
def t11153 : Card gy true := ⟨Group144.side11153,Group144.side11153_sound⟩
def t11154 : Card gy true := ⟨Group144.side11154,Group144.side11154_sound⟩
def t11155 : Card gy true := ⟨Group144.side11155,Group144.side11155_sound⟩
def t11156 : Card gy true := ⟨Group144.side11156,Group144.side11156_sound⟩
def t11157 : Card gy true := ⟨Group144.side11157,Group144.side11157_sound⟩
def t11158 : Card gy true := ⟨Group144.side11158,Group144.side11158_sound⟩
def t11159 : Card gy true := ⟨Group144.side11159,Group144.side11159_sound⟩
def t11160 : Card gy true := ⟨Group144.side11160,Group144.side11160_sound⟩
def t11161 : Card gx false := ⟨Group144.side11161,Group144.side11161_sound⟩
def t11162 : Card gx false := ⟨Group144.side11162,Group144.side11162_sound⟩
def t11163 : Card gx false := ⟨Group144.side11163,Group144.side11163_sound⟩
def t11164 : Card gx false := ⟨Group144.side11164,Group144.side11164_sound⟩
def t11165 : Card gx false := ⟨Group144.side11165,Group144.side11165_sound⟩
def t11166 : Card gx false := ⟨Group144.side11166,Group144.side11166_sound⟩
def t11167 : Card gx false := ⟨Group144.side11167,Group144.side11167_sound⟩
def t11168 : Card gy true := ⟨Group144.side11168,Group144.side11168_sound⟩
def t11169 : Card gy true := ⟨Group144.side11169,Group144.side11169_sound⟩
def t11170 : Card gx false := ⟨Group144.side11170,Group144.side11170_sound⟩
def t11171 : Card gx false := ⟨Group144.side11171,Group144.side11171_sound⟩
def t11172 : Card gy true := ⟨Group144.side11172,Group144.side11172_sound⟩
def t11173 : Card gy true := ⟨Group144.side11173,Group144.side11173_sound⟩
def t11174 : Card gy true := ⟨Group144.side11174,Group144.side11174_sound⟩
def t11175 : Card gy true := ⟨Group144.side11175,Group144.side11175_sound⟩
def t11176 : Card gx false := ⟨Group144.side11176,Group144.side11176_sound⟩
def t11177 : Card gx false := ⟨Group144.side11177,Group144.side11177_sound⟩
def t11178 : Card gx false := ⟨Group144.side11178,Group144.side11178_sound⟩
def t11179 : Card gy true := ⟨Group144.side11179,Group144.side11179_sound⟩
def t11180 : Card gy true := ⟨Group144.side11180,Group144.side11180_sound⟩
def t11181 : Card gy true := ⟨Group144.side11181,Group144.side11181_sound⟩
def t11182 : Card gy true := ⟨Group144.side11182,Group144.side11182_sound⟩
def t11183 : Card gx false := ⟨Group144.side11183,Group144.side11183_sound⟩
def t11184 : Card gx false := ⟨Group144.side11184,Group144.side11184_sound⟩
def t11185 : Card gx false := ⟨Group144.side11185,Group144.side11185_sound⟩
def t11186 : Card gx false := ⟨Group144.side11186,Group144.side11186_sound⟩
def t11187 : Card gx false := ⟨Group144.side11187,Group144.side11187_sound⟩
def t11188 : Card gx false := ⟨Group144.side11188,Group144.side11188_sound⟩
def t11189 : Card gx false := ⟨Group144.side11189,Group144.side11189_sound⟩
def t11190 : Card gx false := ⟨Group144.side11190,Group144.side11190_sound⟩
def t11191 : Card gx false := ⟨Group144.side11191,Group144.side11191_sound⟩
def t11192 : Card gx false := ⟨Group144.side11192,Group144.side11192_sound⟩
def t11193 : Card gx false := ⟨Group144.side11193,Group144.side11193_sound⟩
def t11194 : Card gx false := ⟨Group144.side11194,Group144.side11194_sound⟩
def t11195 : Card gx false := ⟨Group144.side11195,Group144.side11195_sound⟩
def t11196 : Card gx false := ⟨Group144.side11196,Group144.side11196_sound⟩
def t11197 : Card gx false := ⟨Group144.side11197,Group144.side11197_sound⟩
def t11198 : Card gx false := ⟨Group144.side11198,Group144.side11198_sound⟩
def t11199 : Card gx false := ⟨Group144.side11199,Group144.side11199_sound⟩
def t11200 : Card gx false := ⟨Group144.side11200,Group144.side11200_sound⟩

def tree11 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 265000000000000000000000000
(.left false 250000000000000000000000000
(.stop 47 t10691 t10692)
(.stop 47 t10693 t10692))
(.left false 250000000000000000000000000
(.stop 63 t10691 t10694)
(.right false 397500000000000000000000000
(.stop 47 t10693 t10695)
(.stop 63 t10693 t10696))))
(.right false 265000000000000000000000000
(.right false 132500000000000000000000000
(.stop 63 t10697 t10698)
(.stop 63 t10697 t10699))
(.right false 397500000000000000000000000
(.left false 750000000000000000000000000
(.stop 63 t10700 t10695)
(.stop 63 t10701 t10695))
(.right true 41250000000000000000000000
(.stop 63 t10697 t10703)
(.stop 63 t10697 t10702)))))

theorem tree11_ok : Route.test 92 359 59665593629575 tree11 x1 y1 = true := by
  decide +kernel

def tree10 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 265000000000000000000000000
(.right false 132500000000000000000000000
(.left false 250000000000000000000000000
(.stop 63 t10691 t10704)
(.stop 63 t10693 t10704))
(.left false 250000000000000000000000000
(.right false 198750000000000000000000000
(.stop 63 t10691 t10705)
(.stop 63 t10691 t10706))
(.right false 198750000000000000000000000
(.stop 63 t10693 t10705)
(.right true 76250000000000000000000000
(.stop 63 t10693 t10707)
(.stop 63 t10693 t10708)))))
(.right false 397500000000000000000000000
(.left false 250000000000000000000000000
(.left false 125000000000000000000000000
(.stop 63 t10709 t10710)
(.stop 95 t10711 t10710))
(.right false 331250000000000000000000000
(.left false 375000000000000000000000000
(.stop 63 t10712 t10713)
(.stop 95 t10714 t10713))
(.left false 375000000000000000000000000
(.stop 63 t10712 t10715)
(.stop 95 t10714 t10715))))
(.left false 250000000000000000000000000
(.left false 125000000000000000000000000
(.stop 63 t10709 t10716)
(.stop 95 t10711 t10716))
(.left false 375000000000000000000000000
(.stop 95 t10712 t10716)
(.left true 41250000000000000000000000
(.stop 95 t10718 t10716)
(.stop 95 t10717 t10716))))))
(.right false 265000000000000000000000000
(.right false 132500000000000000000000000
(.left false 750000000000000000000000000
(.stop 63 t10700 t10704)
(.stop 63 t10701 t10704))
(.right false 198750000000000000000000000
(.left false 750000000000000000000000000
(.stop 63 t10700 t10705)
(.stop 63 t10701 t10705))
(.left false 750000000000000000000000000
(.stop 95 t10700 t10706)
(.stop 95 t10701 t10706))))
(.right false 397500000000000000000000000
(.right false 331250000000000000000000000
(.left false 750000000000000000000000000
(.right true 76250000000000000000000000
(.stop 63 t10700 t10719)
(.stop 63 t10700 t10720))
(.right true 76250000000000000000000000
(.stop 63 t10701 t10719)
(.stop 63 t10701 t10720)))
(.left false 750000000000000000000000000
(.right true 76250000000000000000000000
(.stop 63 t10700 t10721)
(.stop 95 t10700 t10722))
(.right true 76250000000000000000000000
(.stop 63 t10701 t10721)
(.stop 95 t10701 t10722))))
(.left false 750000000000000000000000000
(.left true 41250000000000000000000000
(.stop 95 t10726 t10716)
(.right true 76250000000000000000000000
(.stop 63 t10723 t10724)
(.stop 95 t10723 t10725)))
(.left true 41250000000000000000000000
(.stop 95 t10728 t10716)
(.right true 76250000000000000000000000
(.stop 63 t10727 t10724)
(.stop 95 t10727 t10725)))))))

theorem tree10_ok : Route.test 92 359 59665593629575 tree10 x1 y0 = true := by
  decide +kernel

def tree01 : Route gx gy :=
(.left false 500000000000000000000000000
(.left true 1291250000000000000000000000
(.left false 250000000000000000000000000
(.left true 364062500000000000000000000
(.right false 265000000000000000000000000
(.left false 125000000000000000000000000
(.left true 132265625000000000000000000
(.stop 63 t10729 t10692)
(.stop 63 t10730 t10692))
(.left true 132265625000000000000000000
(.stop 63 t10731 t10692)
(.left true 228847656250000000000000000
(.stop 47 t10732 t10692)
(.stop 47 t10733 t10692))))
(.left false 125000000000000000000000000
(.left true 132265625000000000000000000
(.stop 63 t10729 t10694)
(.stop 95 t10730 t10694))
(.left true 132265625000000000000000000
(.right false 397500000000000000000000000
(.stop 63 t10731 t10695)
(.stop 63 t10731 t10696))
(.left true 228847656250000000000000000
(.stop 63 t10732 t10694)
(.stop 63 t10733 t10694)))))
(.left true 750390625000000000000000000
(.left false 125000000000000000000000000
(.right false 265000000000000000000000000
(.stop 63 t10734 t10692)
(.left true 537910156250000000000000000
(.stop 47 t10735 t10694)
(.stop 47 t10736 t10694)))
(.left true 537910156250000000000000000
(.right false 265000000000000000000000000
(.stop 47 t10737 t10692)
(.stop 63 t10737 t10694))
(.right false 265000000000000000000000000
(.stop 47 t10738 t10692)
(.stop 47 t10738 t10694))))
(.left false 125000000000000000000000000
(.left true 1001503906250000000000000000
(.stop 47 t10739 t10740)
(.stop 47 t10741 t10740))
(.left true 1001503906250000000000000000
(.stop 47 t10742 t10740)
(.stop 47 t10743 t10740)))))
(.left true 364062500000000000000000000
(.left false 375000000000000000000000000
(.right false 265000000000000000000000000
(.left true 132265625000000000000000000
(.stop 63 t10744 t10692)
(.left true 228847656250000000000000000
(.stop 63 t10745 t10692)
(.stop 63 t10746 t10692)))
(.left true 132265625000000000000000000
(.right false 397500000000000000000000000
(.stop 63 t10744 t10695)
(.stop 63 t10744 t10696))
(.left true 228847656250000000000000000
(.stop 63 t10745 t10694)
(.stop 63 t10746 t10694))))
(.right false 265000000000000000000000000
(.left true 132265625000000000000000000
(.stop 63 t10747 t10692)
(.right false 132500000000000000000000000
(.stop 63 t10748 t10698)
(.left true 228847656250000000000000000
(.stop 63 t10749 t10699)
(.stop 63 t10750 t10699))))
(.left true 132265625000000000000000000
(.right false 397500000000000000000000000
(.stop 63 t10747 t10695)
(.stop 63 t10747 t10696))
(.left true 228847656250000000000000000
(.stop 63 t10749 t10694)
(.right false 397500000000000000000000000
(.stop 63 t10750 t10695)
(.stop 63 t10750 t10696))))))
(.left true 750390625000000000000000000
(.left false 375000000000000000000000000
(.right false 265000000000000000000000000
(.left true 537910156250000000000000000
(.stop 63 t10751 t10692)
(.stop 63 t10752 t10692))
(.left true 537910156250000000000000000
(.stop 63 t10751 t10694)
(.stop 95 t10752 t10694)))
(.right false 265000000000000000000000000
(.left true 537910156250000000000000000
(.stop 63 t10753 t10692)
(.left false 437500000000000000000000000
(.stop 63 t10754 t10692)
(.stop 63 t10755 t10692)))
(.left true 537910156250000000000000000
(.left false 437500000000000000000000000
(.stop 63 t10756 t10694)
(.stop 63 t10757 t10694))
(.left false 437500000000000000000000000
(.stop 63 t10754 t10694)
(.stop 95 t10755 t10694)))))
(.left false 375000000000000000000000000
(.left true 1001503906250000000000000000
(.right false 265000000000000000000000000
(.stop 47 t10758 t10692)
(.stop 63 t10758 t10694))
(.right false 265000000000000000000000000
(.stop 47 t10759 t10692)
(.stop 47 t10759 t10694)))
(.left true 1001503906250000000000000000
(.right false 265000000000000000000000000
(.left false 437500000000000000000000000
(.stop 47 t10760 t10692)
(.stop 63 t10761 t10692))
(.left false 437500000000000000000000000
(.stop 63 t10760 t10694)
(.stop 95 t10761 t10694)))
(.right false 265000000000000000000000000
(.left false 437500000000000000000000000
(.stop 47 t10762 t10692)
(.stop 47 t10763 t10692))
(.left false 437500000000000000000000000
(.stop 47 t10762 t10694)
(.stop 63 t10763 t10694))))))))
(.left true 2836562500000000000000000000
(.left false 250000000000000000000000000
(.left true 1986640625000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t10764 t10740)
(.left true 1619628906250000000000000000
(.stop 31 t10765 t10740)
(.stop 31 t10766 t10740)))
(.left false 125000000000000000000000000
(.stop 31 t10767 t10740)
(.stop 31 t10768 t10740)))
(.left true 1986640625000000000000000000
(.left false 375000000000000000000000000
(.left true 1619628906250000000000000000
(.stop 47 t10769 t10740)
(.stop 31 t10770 t10740))
(.left true 1619628906250000000000000000
(.left false 437500000000000000000000000
(.stop 47 t10771 t10740)
(.stop 47 t10772 t10740))
(.stop 31 t10773 t10740)))
(.left false 375000000000000000000000000
(.stop 31 t10774 t10740)
(.stop 47 t10775 t10740))))
(.left false 250000000000000000000000000
(.left true 3841015625000000000000000000
(.stop 23 t10776 t10740)
(.stop 23 t10777 t10740))
(.left true 3841015625000000000000000000
(.left false 375000000000000000000000000
(.stop 23 t10778 t10740)
(.stop 23 t10779 t10740))
(.left false 375000000000000000000000000
(.stop 15 t10780 t10740)
(.stop 15 t10781 t10740))))))
(.left true 1291250000000000000000000000
(.left false 750000000000000000000000000
(.left true 364062500000000000000000000
(.right false 265000000000000000000000000
(.left true 132265625000000000000000000
(.stop 63 t10782 t10692)
(.left false 625000000000000000000000000
(.right false 132500000000000000000000000
(.stop 63 t10783 t10698)
(.left true 228847656250000000000000000
(.stop 63 t10784 t10699)
(.stop 63 t10785 t10699)))
(.right false 132500000000000000000000000
(.stop 63 t10786 t10698)
(.left true 228847656250000000000000000
(.stop 63 t10787 t10699)
(.stop 63 t10788 t10699)))))
(.left true 132265625000000000000000000
(.right false 397500000000000000000000000
(.stop 63 t10782 t10695)
(.stop 63 t10782 t10696))
(.left false 625000000000000000000000000
(.left true 228847656250000000000000000
(.right false 397500000000000000000000000
(.stop 63 t10784 t10695)
(.stop 63 t10784 t10696))
(.right false 397500000000000000000000000
(.stop 63 t10785 t10695)
(.stop 63 t10785 t10696)))
(.right false 397500000000000000000000000
(.left true 228847656250000000000000000
(.stop 63 t10787 t10695)
(.stop 63 t10788 t10695))
(.left true 228847656250000000000000000
(.stop 63 t10787 t10696)
(.stop 63 t10788 t10696))))))
(.left true 750390625000000000000000000
(.left false 625000000000000000000000000
(.right false 265000000000000000000000000
(.left true 537910156250000000000000000
(.right false 132500000000000000000000000
(.stop 63 t10789 t10698)
(.stop 63 t10789 t10699))
(.right false 132500000000000000000000000
(.stop 95 t10790 t10698)
(.left false 562500000000000000000000000
(.stop 63 t10791 t10699)
(.stop 95 t10792 t10699))))
(.left true 537910156250000000000000000
(.right false 397500000000000000000000000
(.stop 95 t10789 t10695)
(.stop 95 t10789 t10696))
(.right false 397500000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t10791 t10695)
(.stop 95 t10792 t10695))
(.left true 639321289062500000000000000
(.stop 63 t10793 t10696)
(.stop 95 t10794 t10696)))))
(.right false 265000000000000000000000000
(.left true 537910156250000000000000000
(.right false 132500000000000000000000000
(.stop 63 t10795 t10698)
(.stop 95 t10795 t10699))
(.right false 132500000000000000000000000
(.stop 127 t10796 t10698)
(.left true 639321289062500000000000000
(.stop 63 t10797 t10699)
(.stop 95 t10798 t10699))))
(.left true 537910156250000000000000000
(.right false 397500000000000000000000000
(.stop 95 t10795 t10695)
(.right true 41250000000000000000000000
(.stop 95 t10795 t10703)
(.stop 95 t10795 t10702)))
(.right false 397500000000000000000000000
(.left true 639321289062500000000000000
(.stop 95 t10797 t10695)
(.stop 95 t10798 t10695))
(.left true 639321289062500000000000000
(.stop 95 t10797 t10696)
(.left false 687500000000000000000000000
(.stop 95 t10799 t10696)
(.stop 95 t10800 t10696)))))))
(.left false 625000000000000000000000000
(.left true 1001503906250000000000000000
(.right false 265000000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t10801 t10692)
(.left true 871118164062500000000000000
(.stop 63 t10802 t10692)
(.stop 63 t10803 t10692)))
(.left false 562500000000000000000000000
(.left true 871118164062500000000000000
(.stop 63 t10804 t10694)
(.stop 63 t10805 t10694))
(.left true 871118164062500000000000000
(.stop 127 t10802 t10694)
(.right false 397500000000000000000000000
(.stop 63 t10803 t10695)
(.stop 95 t10803 t10696)))))
(.right false 265000000000000000000000000
(.left false 562500000000000000000000000
(.stop 63 t10806 t10692)
(.left true 1141547851562500000000000000
(.stop 63 t10807 t10692)
(.stop 47 t10808 t10692)))
(.left false 562500000000000000000000000
(.left true 1141547851562500000000000000
(.stop 63 t10809 t10694)
(.stop 47 t10810 t10694))
(.left true 1141547851562500000000000000
(.stop 95 t10807 t10694)
(.stop 63 t10808 t10694)))))
(.left true 1001503906250000000000000000
(.right false 265000000000000000000000000
(.left true 871118164062500000000000000
(.right false 132500000000000000000000000
(.stop 127 t10811 t10698)
(.left false 687500000000000000000000000
(.stop 63 t10812 t10699)
(.stop 95 t10813 t10699)))
(.left false 687500000000000000000000000
(.right false 132500000000000000000000000
(.stop 63 t10814 t10698)
(.stop 95 t10814 t10699))
(.right false 132500000000000000000000000
(.stop 95 t10815 t10698)
(.right false 198750000000000000000000000
(.stop 95 t10815 t10816)
(.stop 95 t10815 t10817)))))
(.left true 871118164062500000000000000
(.right false 397500000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t10812 t10695)
(.stop 95 t10813 t10695))
(.left false 687500000000000000000000000
(.stop 95 t10812 t10696)
(.stop 127 t10813 t10696)))
(.left false 687500000000000000000000000
(.right false 397500000000000000000000000
(.stop 95 t10814 t10695)
(.stop 127 t10814 t10696))
(.right false 397500000000000000000000000
(.left true 935103759765625000000000000
(.stop 95 t10818 t10695)
(.stop 95 t10819 t10695))
(.right true 41250000000000000000000000
(.stop 127 t10815 t10703)
(.stop 159 t10815 t10702))))))
(.right false 265000000000000000000000000
(.left false 687500000000000000000000000
(.left true 1141547851562500000000000000
(.stop 95 t10820 t10692)
(.stop 63 t10821 t10692))
(.left true 1141547851562500000000000000
(.right false 132500000000000000000000000
(.stop 95 t10822 t10698)
(.left true 1070318603515625000000000000
(.stop 95 t10823 t10699)
(.stop 95 t10824 t10699)))
(.right false 132500000000000000000000000
(.stop 95 t10825 t10698)
(.stop 95 t10825 t10699))))
(.left false 687500000000000000000000000
(.left true 1141547851562500000000000000
(.right false 397500000000000000000000000
(.stop 95 t10820 t10695)
(.stop 95 t10820 t10696))
(.right false 397500000000000000000000000
(.stop 63 t10821 t10695)
(.stop 95 t10821 t10696)))
(.left true 1141547851562500000000000000
(.right false 397500000000000000000000000
(.left true 1070318603515625000000000000
(.stop 127 t10823 t10695)
(.stop 95 t10824 t10695))
(.left true 1070318603515625000000000000
(.stop 127 t10823 t10696)
(.stop 127 t10824 t10696)))
(.right false 397500000000000000000000000
(.left true 1215191650390625000000000000
(.stop 95 t10826 t10695)
(.stop 95 t10827 t10695))
(.left true 1215191650390625000000000000
(.stop 127 t10826 t10696)
(.stop 95 t10827 t10696))))))))))
(.left true 364062500000000000000000000
(.right false 265000000000000000000000000
(.right false 132500000000000000000000000
(.left true 132265625000000000000000000
(.stop 63 t10828 t10698)
(.stop 95 t10829 t10698))
(.left true 132265625000000000000000000
(.stop 63 t10828 t10699)
(.right false 198750000000000000000000000
(.stop 95 t10829 t10816)
(.left true 228847656250000000000000000
(.stop 63 t10830 t10817)
(.stop 95 t10831 t10817)))))
(.left true 132265625000000000000000000
(.right false 397500000000000000000000000
(.stop 63 t10828 t10695)
(.stop 63 t10828 t10696))
(.right false 397500000000000000000000000
(.left true 228847656250000000000000000
(.stop 63 t10830 t10695)
(.left false 875000000000000000000000000
(.stop 63 t10832 t10695)
(.stop 63 t10833 t10695)))
(.left true 228847656250000000000000000
(.stop 63 t10830 t10696)
(.right true 41250000000000000000000000
(.stop 95 t10831 t10703)
(.stop 95 t10831 t10702))))))
(.left true 750390625000000000000000000
(.right false 265000000000000000000000000
(.left false 875000000000000000000000000
(.left true 537910156250000000000000000
(.right false 132500000000000000000000000
(.stop 63 t10834 t10698)
(.stop 95 t10834 t10699))
(.right false 132500000000000000000000000
(.left true 639321289062500000000000000
(.stop 63 t10835 t10698)
(.stop 95 t10836 t10698))
(.left true 639321289062500000000000000
(.stop 95 t10835 t10699)
(.right false 198750000000000000000000000
(.stop 95 t10836 t10816)
(.stop 95 t10836 t10817)))))
(.left true 537910156250000000000000000
(.right false 132500000000000000000000000
(.stop 63 t10837 t10698)
(.stop 95 t10837 t10699))
(.right false 132500000000000000000000000
(.left true 639321289062500000000000000
(.stop 63 t10838 t10698)
(.stop 95 t10839 t10698))
(.right false 198750000000000000000000000
(.left true 639321289062500000000000000
(.stop 95 t10838 t10816)
(.stop 95 t10839 t10816))
(.left true 639321289062500000000000000
(.stop 95 t10838 t10817)
(.stop 127 t10839 t10817))))))
(.left false 875000000000000000000000000
(.left true 537910156250000000000000000
(.right false 397500000000000000000000000
(.right true 41250000000000000000000000
(.stop 95 t10834 t10841)
(.stop 95 t10834 t10840))
(.right true 41250000000000000000000000
(.stop 95 t10834 t10703)
(.stop 95 t10834 t10702)))
(.right false 397500000000000000000000000
(.left true 639321289062500000000000000
(.stop 95 t10835 t10695)
(.right true 41250000000000000000000000
(.stop 95 t10836 t10841)
(.stop 127 t10836 t10840)))
(.left true 639321289062500000000000000
(.stop 95 t10835 t10696)
(.right true 41250000000000000000000000
(.stop 95 t10836 t10703)
(.stop 127 t10836 t10702)))))
(.left true 537910156250000000000000000
(.right false 397500000000000000000000000
(.right true 41250000000000000000000000
(.stop 95 t10837 t10841)
(.stop 95 t10837 t10840))
(.right true 41250000000000000000000000
(.stop 95 t10837 t10703)
(.stop 95 t10837 t10702)))
(.right false 397500000000000000000000000
(.right true 41250000000000000000000000
(.left true 639321289062500000000000000
(.stop 95 t10838 t10841)
(.stop 127 t10839 t10841))
(.left true 639321289062500000000000000
(.stop 95 t10838 t10840)
(.stop 127 t10839 t10840)))
(.right true 41250000000000000000000000
(.left true 639321289062500000000000000
(.stop 95 t10838 t10703)
(.stop 127 t10839 t10703))
(.left true 639321289062500000000000000
(.stop 95 t10838 t10702)
(.stop 159 t10839 t10702)))))))
(.left false 875000000000000000000000000
(.left true 1001503906250000000000000000
(.right false 265000000000000000000000000
(.right false 132500000000000000000000000
(.left false 812500000000000000000000000
(.left true 871118164062500000000000000
(.stop 95 t10842 t10698)
(.stop 127 t10843 t10698))
(.left true 871118164062500000000000000
(.stop 95 t10844 t10698)
(.left true 935103759765625000000000000
(.stop 95 t10845 t10698)
(.stop 95 t10846 t10698))))
(.left true 871118164062500000000000000
(.left false 812500000000000000000000000
(.stop 95 t10842 t10699)
(.right false 198750000000000000000000000
(.stop 95 t10844 t10816)
(.stop 95 t10844 t10817)))
(.left false 812500000000000000000000000
(.right false 198750000000000000000000000
(.stop 127 t10843 t10816)
(.left true 935103759765625000000000000
(.stop 95 t10847 t10817)
(.stop 95 t10848 t10817)))
(.right false 198750000000000000000000000
(.left true 935103759765625000000000000
(.stop 95 t10845 t10816)
(.stop 127 t10846 t10816))
(.left true 935103759765625000000000000
(.stop 95 t10845 t10817)
(.stop 127 t10846 t10817))))))
(.right false 397500000000000000000000000
(.left true 871118164062500000000000000
(.left false 812500000000000000000000000
(.stop 127 t10842 t10695)
(.right true 41250000000000000000000000
(.stop 95 t10844 t10841)
(.stop 127 t10844 t10840)))
(.left false 812500000000000000000000000
(.right true 41250000000000000000000000
(.stop 191 t10843 t10841)
(.left true 935103759765625000000000000
(.stop 127 t10847 t10840)
(.stop 127 t10848 t10840)))
(.right true 41250000000000000000000000
(.left true 935103759765625000000000000
(.stop 95 t10845 t10841)
(.stop 127 t10846 t10841))
(.left true 935103759765625000000000000
(.stop 127 t10845 t10840)
(.stop 255 t10846 t10840)))))
(.left true 871118164062500000000000000
(.left false 812500000000000000000000000
(.right true 41250000000000000000000000
(.stop 95 t10842 t10703)
(.stop 127 t10842 t10702))
(.right true 41250000000000000000000000
(.stop 127 t10844 t10703)
(.stop 127 t10844 t10702)))
(.left false 812500000000000000000000000
(.right true 41250000000000000000000000
(.left true 935103759765625000000000000
(.stop 95 t10847 t10703)
(.stop 127 t10848 t10703))
(.left true 935103759765625000000000000
(.stop 127 t10847 t10702)
(.stop 127 t10848 t10702)))
(.right true 41250000000000000000000000
(.left true 935103759765625000000000000
(.stop 127 t10845 t10703)
(.stop 127 t10846 t10703))
(.left true 935103759765625000000000000
(.stop 127 t10845 t10702)
(.stop 191 t10846 t10702)))))))
(.right false 265000000000000000000000000
(.left false 812500000000000000000000000
(.left true 1141547851562500000000000000
(.right false 132500000000000000000000000
(.left true 1070318603515625000000000000
(.stop 95 t10849 t10698)
(.stop 95 t10850 t10698))
(.right false 198750000000000000000000000
(.left true 1070318603515625000000000000
(.stop 95 t10849 t10816)
(.stop 95 t10850 t10816))
(.left true 1070318603515625000000000000
(.stop 127 t10849 t10817)
(.stop 127 t10850 t10817))))
(.right false 132500000000000000000000000
(.left true 1215191650390625000000000000
(.stop 95 t10851 t10698)
(.stop 95 t10852 t10698))
(.left true 1215191650390625000000000000
(.left false 781250000000000000000000000
(.stop 95 t10853 t10699)
(.stop 95 t10854 t10699))
(.stop 127 t10852 t10699))))
(.left true 1141547851562500000000000000
(.right false 132500000000000000000000000
(.left true 1070318603515625000000000000
(.left false 843750000000000000000000000
(.stop 95 t10855 t10698)
(.stop 95 t10856 t10698))
(.left false 843750000000000000000000000
(.stop 95 t10857 t10698)
(.stop 127 t10858 t10698)))
(.right false 198750000000000000000000000
(.left true 1070318603515625000000000000
(.left false 843750000000000000000000000
(.stop 95 t10855 t10816)
(.stop 127 t10856 t10816))
(.left false 843750000000000000000000000
(.stop 95 t10857 t10816)
(.stop 127 t10858 t10816)))
(.left true 1070318603515625000000000000
(.left false 843750000000000000000000000
(.stop 127 t10855 t10817)
(.stop 127 t10856 t10817))
(.left false 843750000000000000000000000
(.stop 127 t10857 t10817)
(.stop 159 t10858 t10817)))))
(.right false 132500000000000000000000000
(.left true 1215191650390625000000000000
(.left false 843750000000000000000000000
(.stop 95 t10859 t10698)
(.stop 95 t10860 t10698))
(.left false 843750000000000000000000000
(.stop 95 t10861 t10698)
(.stop 95 t10862 t10698)))
(.left true 1215191650390625000000000000
(.left false 843750000000000000000000000
(.right false 198750000000000000000000000
(.stop 95 t10859 t10816)
(.stop 95 t10859 t10817))
(.right false 198750000000000000000000000
(.stop 127 t10860 t10816)
(.stop 127 t10860 t10817)))
(.left false 843750000000000000000000000
(.stop 95 t10861 t10699)
(.right false 198750000000000000000000000
(.stop 95 t10862 t10816)
(.stop 127 t10862 t10817)))))))
(.left false 812500000000000000000000000
(.left true 1141547851562500000000000000
(.right false 397500000000000000000000000
(.left true 1070318603515625000000000000
(.right true 41250000000000000000000000
(.stop 127 t10849 t10841)
(.stop 255 t10849 t10840))
(.left false 781250000000000000000000000
(.stop 95 t10863 t10695)
(.stop 319 t10864 t10695)))
(.left true 1070318603515625000000000000
(.right true 41250000000000000000000000
(.stop 127 t10849 t10703)
(.left false 781250000000000000000000000
(.stop 127 t10865 t10702)
(.stop 127 t10866 t10702)))
(.left false 781250000000000000000000000
(.stop 127 t10863 t10696)
(.right true 41250000000000000000000000
(.stop 95 t10864 t10703)
(.stop 127 t10864 t10702)))))
(.right false 397500000000000000000000000
(.left true 1215191650390625000000000000
(.left false 781250000000000000000000000
(.stop 95 t10853 t10695)
(.stop 127 t10854 t10695))
(.left false 781250000000000000000000000
(.stop 95 t10867 t10695)
(.stop 95 t10868 t10695)))
(.left true 1215191650390625000000000000
(.left false 781250000000000000000000000
(.stop 127 t10853 t10696)
(.right true 41250000000000000000000000
(.stop 95 t10854 t10703)
(.stop 127 t10854 t10702)))
(.left false 781250000000000000000000000
(.stop 95 t10867 t10696)
(.stop 127 t10868 t10696)))))
(.left true 1141547851562500000000000000
(.right false 397500000000000000000000000
(.right true 41250000000000000000000000
(.left true 1070318603515625000000000000
(.left false 843750000000000000000000000
(.stop 127 t10855 t10841)
(.stop 127 t10856 t10841))
(.left false 843750000000000000000000000
(.stop 127 t10857 t10841)
(.stop 159 t10858 t10841)))
(.left true 1070318603515625000000000000
(.left false 843750000000000000000000000
(.stop 159 t10855 t10840)
(.stop 255 t10856 t10840))
(.left false 843750000000000000000000000
(.stop 159 t10857 t10840)
(.right false 331250000000000000000000000
(.stop 127 t10858 t10869)
(.stop 159 t10858 t10870)))))
(.right true 41250000000000000000000000
(.left true 1070318603515625000000000000
(.left false 843750000000000000000000000
(.stop 127 t10855 t10703)
(.stop 127 t10856 t10703))
(.left false 843750000000000000000000000
(.stop 127 t10857 t10703)
(.stop 191 t10858 t10703)))
(.left true 1070318603515625000000000000
(.left false 843750000000000000000000000
(.stop 159 t10855 t10702)
(.stop 255 t10856 t10702))
(.left false 843750000000000000000000000
(.stop 191 t10857 t10702)
(.left true 1105631408691406250000000000
(.stop 191 t10871 t10702)
(.stop 191 t10872 t10702))))))
(.right false 397500000000000000000000000
(.left true 1215191650390625000000000000
(.left false 843750000000000000000000000
(.right true 41250000000000000000000000
(.stop 127 t10859 t10841)
(.stop 127 t10859 t10840))
(.right true 41250000000000000000000000
(.stop 127 t10860 t10841)
(.right false 331250000000000000000000000
(.stop 127 t10860 t10869)
(.stop 159 t10860 t10870))))
(.left false 843750000000000000000000000
(.stop 127 t10861 t10695)
(.right true 41250000000000000000000000
(.stop 127 t10862 t10841)
(.stop 191 t10862 t10840))))
(.left true 1215191650390625000000000000
(.left false 843750000000000000000000000
(.right true 41250000000000000000000000
(.stop 127 t10859 t10703)
(.stop 159 t10859 t10702))
(.right true 41250000000000000000000000
(.stop 159 t10860 t10703)
(.left true 1178067932128906250000000000
(.stop 191 t10873 t10702)
(.stop 191 t10874 t10702))))
(.left false 843750000000000000000000000
(.right true 41250000000000000000000000
(.stop 95 t10861 t10703)
(.stop 127 t10861 t10702))
(.right true 41250000000000000000000000
(.stop 127 t10862 t10703)
(.stop 191 t10862 t10702)))))))))
(.right false 265000000000000000000000000
(.left true 1001503906250000000000000000
(.right false 132500000000000000000000000
(.left false 937500000000000000000000000
(.left true 871118164062500000000000000
(.stop 95 t10875 t10698)
(.right false 66250000000000000000000000
(.stop 127 t10876 t10877)
(.stop 319 t10876 t10878)))
(.left true 871118164062500000000000000
(.stop 95 t10879 t10698)
(.right false 66250000000000000000000000
(.stop 127 t10880 t10877)
(.left true 935103759765625000000000000
(.stop 95 t10881 t10878)
(.stop 127 t10882 t10878)))))
(.left true 871118164062500000000000000
(.left false 937500000000000000000000000
(.right false 198750000000000000000000000
(.stop 95 t10875 t10816)
(.stop 127 t10875 t10817))
(.right false 198750000000000000000000000
(.stop 95 t10879 t10816)
(.stop 127 t10879 t10817)))
(.left false 937500000000000000000000000
(.right false 198750000000000000000000000
(.left true 935103759765625000000000000
(.stop 95 t10883 t10816)
(.stop 127 t10884 t10816))
(.right true 41250000000000000000000000
(.stop 255 t10876 t10886)
(.left true 935103759765625000000000000
(.stop 95 t10883 t10885)
(.stop 127 t10884 t10885))))
(.right false 198750000000000000000000000
(.right true 41250000000000000000000000
(.left true 935103759765625000000000000
(.stop 95 t10881 t10888)
(.stop 127 t10882 t10888))
(.left true 935103759765625000000000000
(.stop 95 t10881 t10887)
(.stop 127 t10882 t10887)))
(.right true 41250000000000000000000000
(.left true 935103759765625000000000000
(.stop 95 t10881 t10886)
(.stop 127 t10882 t10886))
(.left true 935103759765625000000000000
(.stop 127 t10881 t10885)
(.stop 159 t10882 t10885)))))))
(.left false 937500000000000000000000000
(.left true 1141547851562500000000000000
(.right false 132500000000000000000000000
(.left true 1070318603515625000000000000
(.left false 906250000000000000000000000
(.stop 127 t10889 t10698)
(.stop 191 t10890 t10698))
(.left false 906250000000000000000000000
(.right false 66250000000000000000000000
(.stop 95 t10891 t10877)
(.stop 127 t10891 t10878))
(.right false 66250000000000000000000000
(.stop 127 t10892 t10877)
(.stop 159 t10892 t10878))))
(.right false 198750000000000000000000000
(.left true 1070318603515625000000000000
(.left false 906250000000000000000000000
(.stop 127 t10889 t10816)
(.stop 159 t10890 t10816))
(.left false 906250000000000000000000000
(.right true 41250000000000000000000000
(.stop 127 t10891 t10888)
(.stop 127 t10891 t10887))
(.right true 41250000000000000000000000
(.stop 159 t10892 t10888)
(.stop 159 t10892 t10887))))
(.left true 1070318603515625000000000000
(.left false 906250000000000000000000000
(.stop 255 t10889 t10817)
(.right true 41250000000000000000000000
(.stop 127 t10890 t10886)
(.stop 159 t10890 t10885)))
(.left false 906250000000000000000000000
(.right true 41250000000000000000000000
(.stop 127 t10891 t10886)
(.stop 159 t10891 t10885))
(.right true 41250000000000000000000000
(.stop 159 t10892 t10886)
(.stop 255 t10892 t10885))))))
(.right false 132500000000000000000000000
(.left false 906250000000000000000000000
(.left true 1215191650390625000000000000
(.stop 159 t10893 t10698)
(.stop 127 t10894 t10698))
(.left true 1215191650390625000000000000
(.right false 66250000000000000000000000
(.stop 127 t10895 t10877)
(.stop 159 t10895 t10878))
(.right false 66250000000000000000000000
(.stop 127 t10896 t10877)
(.stop 127 t10896 t10878))))
(.right false 198750000000000000000000000
(.left true 1215191650390625000000000000
(.left false 906250000000000000000000000
(.stop 159 t10893 t10816)
(.right true 41250000000000000000000000
(.stop 159 t10895 t10888)
(.stop 191 t10895 t10887)))
(.left false 906250000000000000000000000
(.stop 127 t10894 t10816)
(.right true 41250000000000000000000000
(.stop 127 t10896 t10888)
(.stop 159 t10896 t10887))))
(.left true 1215191650390625000000000000
(.left false 906250000000000000000000000
(.right true 41250000000000000000000000
(.stop 127 t10893 t10886)
(.stop 159 t10893 t10885))
(.right true 41250000000000000000000000
(.stop 191 t10895 t10886)
(.left true 1178067932128906250000000000
(.stop 159 t10897 t10885)
(.stop 159 t10898 t10885))))
(.left false 906250000000000000000000000
(.right true 41250000000000000000000000
(.stop 127 t10894 t10886)
(.stop 127 t10894 t10885))
(.right true 41250000000000000000000000
(.stop 159 t10896 t10886)
(.stop 255 t10896 t10885)))))))
(.left true 1141547851562500000000000000
(.right false 132500000000000000000000000
(.left false 968750000000000000000000000
(.left true 1070318603515625000000000000
(.right false 66250000000000000000000000
(.stop 95 t10899 t10877)
(.stop 127 t10899 t10878))
(.right false 66250000000000000000000000
(.stop 127 t10900 t10877)
(.right false 99375000000000000000000000
(.stop 127 t10900 t10901)
(.stop 159 t10900 t10902))))
(.left true 1070318603515625000000000000
(.right false 66250000000000000000000000
(.stop 127 t10903 t10877)
(.stop 127 t10903 t10878))
(.right false 66250000000000000000000000
(.stop 159 t10904 t10877)
(.right true 41250000000000000000000000
(.stop 191 t10904 t10907)
(.right false 99375000000000000000000000
(.stop 127 t10904 t10905)
(.stop 159 t10904 t10906))))))
(.right false 198750000000000000000000000
(.left true 1070318603515625000000000000
(.left false 968750000000000000000000000
(.stop 359 t10899 t10816)
(.right true 41250000000000000000000000
(.stop 127 t10903 t10888)
(.stop 159 t10903 t10887)))
(.left false 968750000000000000000000000
(.right true 41250000000000000000000000
(.left true 1105631408691406250000000000
(.stop 127 t10910 t10888)
(.stop 127 t10911 t10888))
(.right false 165625000000000000000000000
(.stop 159 t10900 t10908)
(.stop 159 t10900 t10909)))
(.right true 41250000000000000000000000
(.left true 1105631408691406250000000000
(.stop 127 t10912 t10888)
(.stop 159 t10913 t10888))
(.right false 165625000000000000000000000
(.stop 159 t10904 t10908)
(.stop 191 t10904 t10909)))))
(.left true 1070318603515625000000000000
(.right true 41250000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t10899 t10886)
(.stop 127 t10903 t10886))
(.left false 968750000000000000000000000
(.stop 159 t10899 t10885)
(.stop 159 t10903 t10885)))
(.left false 968750000000000000000000000
(.right true 41250000000000000000000000
(.right true 24062500000000000000000000
(.stop 127 t10900 t10915)
(.stop 159 t10900 t10914))
(.left true 1105631408691406250000000000
(.stop 159 t10910 t10885)
(.stop 191 t10911 t10885)))
(.right true 41250000000000000000000000
(.right true 24062500000000000000000000
(.stop 159 t10904 t10915)
(.stop 191 t10904 t10914))
(.left true 1105631408691406250000000000
(.stop 159 t10912 t10885)
(.stop 255 t10913 t10885)))))))
(.right false 132500000000000000000000000
(.left false 968750000000000000000000000
(.left true 1215191650390625000000000000
(.right false 66250000000000000000000000
(.stop 159 t10916 t10877)
(.left true 1178067932128906250000000000
(.stop 255 t10917 t10878)
(.stop 255 t10918 t10878)))
(.right false 66250000000000000000000000
(.stop 127 t10919 t10877)
(.left true 1252919006347656250000000000
(.stop 159 t10920 t10878)
(.stop 127 t10921 t10878))))
(.left true 1215191650390625000000000000
(.right false 66250000000000000000000000
(.left true 1178067932128906250000000000
(.stop 127 t10922 t10877)
(.stop 159 t10923 t10877))
(.left true 1178067932128906250000000000
(.right false 99375000000000000000000000
(.stop 127 t10922 t10901)
(.stop 191 t10922 t10902))
(.left false 984375000000000000000000000
(.stop 159 t10924 t10878)
(.right false 99375000000000000000000000
(.stop 127 t10925 t10901)
(.stop 127 t10925 t10902)))))
(.right false 66250000000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t10926 t10877)
(.stop 159 t10927 t10877))
(.left true 1252919006347656250000000000
(.left false 984375000000000000000000000
(.stop 127 t10928 t10878)
(.stop 191 t10929 t10878))
(.left false 984375000000000000000000000
(.stop 127 t10930 t10878)
(.stop 127 t10931 t10878))))))
(.right false 198750000000000000000000000
(.left false 968750000000000000000000000
(.left true 1215191650390625000000000000
(.right true 41250000000000000000000000
(.left true 1178067932128906250000000000
(.stop 159 t10917 t10888)
(.stop 159 t10918 t10888))
(.left true 1178067932128906250000000000
(.stop 255 t10917 t10887)
(.stop 255 t10918 t10887)))
(.right true 41250000000000000000000000
(.left true 1252919006347656250000000000
(.stop 159 t10920 t10888)
(.stop 127 t10921 t10888))
(.left true 1252919006347656250000000000
(.stop 191 t10920 t10887)
(.stop 159 t10921 t10887))))
(.left true 1215191650390625000000000000
(.right true 41250000000000000000000000
(.left true 1178067932128906250000000000
(.left false 984375000000000000000000000
(.stop 159 t10932 t10888)
(.stop 159 t10933 t10888))
(.left false 984375000000000000000000000
(.stop 127 t10924 t10888)
(.stop 159 t10925 t10888)))
(.right false 165625000000000000000000000
(.left true 1178067932128906250000000000
(.stop 159 t10922 t10908)
(.stop 159 t10923 t10908))
(.left true 1178067932128906250000000000
(.stop 191 t10922 t10909)
(.stop 255 t10923 t10909))))
(.right true 41250000000000000000000000
(.left true 1252919006347656250000000000
(.left false 984375000000000000000000000
(.stop 127 t10928 t10888)
(.stop 159 t10929 t10888))
(.left false 984375000000000000000000000
(.stop 127 t10930 t10888)
(.stop 127 t10931 t10888)))
(.left true 1252919006347656250000000000
(.left false 984375000000000000000000000
(.stop 159 t10928 t10887)
(.stop 191 t10929 t10887))
(.left false 984375000000000000000000000
(.stop 127 t10930 t10887)
(.stop 159 t10931 t10887))))))
(.left false 968750000000000000000000000
(.left true 1215191650390625000000000000
(.right true 41250000000000000000000000
(.left true 1178067932128906250000000000
(.stop 255 t10917 t10886)
(.stop 255 t10918 t10886))
(.left true 1178067932128906250000000000
(.stop 255 t10917 t10885)
(.stop 319 t10918 t10885)))
(.right true 41250000000000000000000000
(.left true 1252919006347656250000000000
(.stop 191 t10920 t10886)
(.stop 159 t10921 t10886))
(.left true 1252919006347656250000000000
(.stop 255 t10920 t10885)
(.stop 159 t10921 t10885))))
(.left true 1215191650390625000000000000
(.right true 41250000000000000000000000
(.right true 24062500000000000000000000
(.left true 1178067932128906250000000000
(.stop 127 t10922 t10915)
(.stop 159 t10923 t10915))
(.left true 1178067932128906250000000000
(.stop 159 t10922 t10914)
(.stop 191 t10923 t10914)))
(.left true 1178067932128906250000000000
(.left false 984375000000000000000000000
(.stop 191 t10932 t10885)
(.stop 255 t10933 t10885))
(.left false 984375000000000000000000000
(.stop 191 t10924 t10885)
(.stop 255 t10925 t10885))))
(.right true 41250000000000000000000000
(.left true 1252919006347656250000000000
(.left false 984375000000000000000000000
(.stop 159 t10928 t10886)
(.stop 191 t10929 t10886))
(.left false 984375000000000000000000000
(.stop 127 t10930 t10886)
(.stop 159 t10931 t10886)))
(.left true 1252919006347656250000000000
(.left false 984375000000000000000000000
(.stop 191 t10928 t10885)
(.stop 255 t10929 t10885))
(.left false 984375000000000000000000000
(.stop 159 t10930 t10885)
(.stop 159 t10931 t10885)))))))))))
(.left true 1001503906250000000000000000
(.right false 397500000000000000000000000
(.left true 871118164062500000000000000
(.left false 937500000000000000000000000
(.right true 41250000000000000000000000
(.stop 127 t10875 t10841)
(.stop 159 t10875 t10840))
(.right true 41250000000000000000000000
(.stop 127 t10879 t10841)
(.stop 159 t10879 t10840)))
(.left false 937500000000000000000000000
(.right true 41250000000000000000000000
(.left true 935103759765625000000000000
(.stop 127 t10883 t10841)
(.stop 159 t10884 t10841))
(.left true 935103759765625000000000000
(.stop 159 t10883 t10840)
(.right false 331250000000000000000000000
(.stop 159 t10884 t10869)
(.stop 159 t10884 t10870))))
(.right true 41250000000000000000000000
(.left true 935103759765625000000000000
(.stop 127 t10881 t10841)
(.left false 968750000000000000000000000
(.stop 127 t10934 t10841)
(.stop 127 t10935 t10841)))
(.left true 935103759765625000000000000
(.stop 159 t10881 t10840)
(.right false 331250000000000000000000000
(.stop 159 t10882 t10869)
(.stop 191 t10882 t10870))))))
(.left true 871118164062500000000000000
(.right true 41250000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t10875 t10703)
(.stop 127 t10879 t10703))
(.left false 937500000000000000000000000
(.stop 159 t10875 t10702)
(.stop 159 t10879 t10702)))
(.left false 937500000000000000000000000
(.right true 41250000000000000000000000
(.left true 935103759765625000000000000
(.stop 127 t10883 t10703)
(.stop 159 t10884 t10703))
(.left true 935103759765625000000000000
(.stop 159 t10883 t10702)
(.left false 906250000000000000000000000
(.stop 159 t10936 t10702)
(.stop 159 t10937 t10702))))
(.right true 41250000000000000000000000
(.left true 935103759765625000000000000
(.stop 127 t10881 t10703)
(.left false 968750000000000000000000000
(.stop 127 t10934 t10703)
(.stop 127 t10935 t10703)))
(.left true 935103759765625000000000000
(.stop 159 t10881 t10702)
(.left false 968750000000000000000000000
(.stop 159 t10934 t10702)
(.stop 159 t10935 t10702)))))))
(.left false 937500000000000000000000000
(.left true 1141547851562500000000000000
(.right false 397500000000000000000000000
(.right true 41250000000000000000000000
(.left true 1070318603515625000000000000
(.left false 906250000000000000000000000
(.stop 159 t10889 t10841)
(.right true 24062500000000000000000000
(.stop 127 t10890 t10941)
(.stop 159 t10890 t10940)))
(.left false 906250000000000000000000000
(.right true 24062500000000000000000000
(.stop 127 t10891 t10941)
(.stop 191 t10891 t10940))
(.right true 24062500000000000000000000
(.stop 127 t10892 t10941)
(.right false 331250000000000000000000000
(.stop 159 t10892 t10942)
(.stop 159 t10892 t10943)))))
(.left true 1070318603515625000000000000
(.left false 906250000000000000000000000
(.right false 331250000000000000000000000
(.stop 159 t10889 t10869)
(.stop 159 t10889 t10870))
(.right false 331250000000000000000000000
(.stop 159 t10890 t10869)
(.stop 159 t10890 t10870)))
(.left false 906250000000000000000000000
(.right false 331250000000000000000000000
(.stop 191 t10891 t10869)
(.stop 255 t10891 t10870))
(.right false 331250000000000000000000000
(.left true 1105631408691406250000000000
(.stop 159 t10938 t10869)
(.stop 191 t10939 t10869))
(.left true 1105631408691406250000000000
(.stop 159 t10938 t10870)
(.stop 255 t10939 t10870))))))
(.right true 41250000000000000000000000
(.left true 1070318603515625000000000000
(.left false 906250000000000000000000000
(.stop 159 t10889 t10703)
(.stop 255 t10890 t10703))
(.left false 906250000000000000000000000
(.right true 24062500000000000000000000
(.stop 127 t10891 t10951)
(.stop 191 t10891 t10950))
(.right true 24062500000000000000000000
(.stop 127 t10892 t10951)
(.left true 1105631408691406250000000000
(.stop 159 t10938 t10950)
(.stop 159 t10939 t10950)))))
(.left true 1070318603515625000000000000
(.left false 906250000000000000000000000
(.right false 463750000000000000000000000
(.stop 159 t10889 t10944)
(.stop 191 t10889 t10945))
(.right false 463750000000000000000000000
(.stop 191 t10890 t10944)
(.stop 255 t10890 t10945)))
(.left false 906250000000000000000000000
(.right false 463750000000000000000000000
(.left true 1105631408691406250000000000
(.stop 159 t10946 t10944)
(.stop 191 t10947 t10944))
(.left true 1105631408691406250000000000
(.stop 191 t10946 t10945)
(.stop 255 t10947 t10945)))
(.right false 463750000000000000000000000
(.left true 1105631408691406250000000000
(.stop 191 t10938 t10944)
(.stop 255 t10939 t10944))
(.left true 1105631408691406250000000000
(.stop 255 t10938 t10945)
(.left false 921875000000000000000000000
(.stop 191 t10948 t10945)
(.stop 255 t10949 t10945))))))))
(.right false 397500000000000000000000000
(.left true 1215191650390625000000000000
(.right true 41250000000000000000000000
(.left false 906250000000000000000000000
(.right true 24062500000000000000000000
(.stop 127 t10893 t10941)
(.stop 159 t10893 t10940))
(.right true 24062500000000000000000000
(.stop 127 t10895 t10941)
(.right false 331250000000000000000000000
(.stop 159 t10895 t10942)
(.stop 159 t10895 t10943))))
(.left false 906250000000000000000000000
(.right false 331250000000000000000000000
(.stop 159 t10893 t10869)
(.stop 191 t10893 t10870))
(.right false 331250000000000000000000000
(.left true 1178067932128906250000000000
(.stop 191 t10897 t10869)
(.stop 191 t10898 t10869))
(.left true 1178067932128906250000000000
(.stop 255 t10897 t10870)
(.stop 255 t10898 t10870)))))
(.left false 906250000000000000000000000
(.right true 41250000000000000000000000
(.right true 24062500000000000000000000
(.stop 127 t10894 t10941)
(.stop 159 t10894 t10940))
(.right false 331250000000000000000000000
(.stop 159 t10894 t10869)
(.stop 191 t10894 t10870)))
(.right true 41250000000000000000000000
(.right true 24062500000000000000000000
(.stop 127 t10896 t10941)
(.right false 331250000000000000000000000
(.stop 159 t10896 t10942)
(.stop 159 t10896 t10943)))
(.right false 331250000000000000000000000
(.left true 1252919006347656250000000000
(.stop 159 t10952 t10869)
(.stop 127 t10953 t10869))
(.left true 1252919006347656250000000000
(.stop 191 t10952 t10870)
(.stop 159 t10953 t10870))))))
(.left true 1215191650390625000000000000
(.right true 41250000000000000000000000
(.left false 906250000000000000000000000
(.right true 24062500000000000000000000
(.stop 127 t10893 t10951)
(.stop 159 t10893 t10950))
(.right true 24062500000000000000000000
(.stop 159 t10895 t10951)
(.left true 1178067932128906250000000000
(.stop 191 t10897 t10950)
(.stop 191 t10898 t10950))))
(.left false 906250000000000000000000000
(.left true 1178067932128906250000000000
(.right false 463750000000000000000000000
(.stop 191 t10954 t10944)
(.stop 255 t10954 t10945))
(.right false 463750000000000000000000000
(.stop 191 t10955 t10944)
(.stop 191 t10955 t10945)))
(.left true 1178067932128906250000000000
(.right false 463750000000000000000000000
(.left false 921875000000000000000000000
(.stop 191 t10956 t10944)
(.stop 191 t10957 t10944))
(.left false 921875000000000000000000000
(.stop 191 t10956 t10945)
(.stop 255 t10957 t10945)))
(.right false 463750000000000000000000000
(.left false 921875000000000000000000000
(.stop 159 t10958 t10944)
(.stop 191 t10959 t10944))
(.left false 921875000000000000000000000
(.stop 191 t10958 t10945)
(.stop 255 t10959 t10945))))))
(.left false 906250000000000000000000000
(.right true 41250000000000000000000000
(.right true 24062500000000000000000000
(.stop 127 t10894 t10951)
(.stop 159 t10894 t10950))
(.left true 1252919006347656250000000000
(.right false 463750000000000000000000000
(.stop 159 t10960 t10944)
(.stop 191 t10960 t10945))
(.stop 159 t10961 t10702)))
(.right true 41250000000000000000000000
(.right true 24062500000000000000000000
(.stop 127 t10896 t10951)
(.left true 1252919006347656250000000000
(.stop 159 t10952 t10950)
(.stop 127 t10953 t10950)))
(.left true 1252919006347656250000000000
(.right false 463750000000000000000000000
(.stop 255 t10952 t10944)
(.left false 921875000000000000000000000
(.stop 159 t10962 t10945)
(.stop 191 t10963 t10945)))
(.left false 921875000000000000000000000
(.stop 159 t10964 t10702)
(.stop 191 t10965 t10702))))))))
(.left true 1141547851562500000000000000
(.right false 397500000000000000000000000
(.right true 41250000000000000000000000
(.left true 1070318603515625000000000000
(.left false 968750000000000000000000000
(.right true 24062500000000000000000000
(.stop 127 t10899 t10941)
(.stop 159 t10899 t10940))
(.right true 24062500000000000000000000
(.stop 127 t10903 t10941)
(.stop 159 t10903 t10940)))
(.left false 968750000000000000000000000
(.right true 24062500000000000000000000
(.stop 159 t10900 t10941)
(.right false 331250000000000000000000000
(.stop 191 t10900 t10942)
(.stop 191 t10900 t10943)))
(.right true 24062500000000000000000000
(.left true 1105631408691406250000000000
(.stop 127 t10912 t10941)
(.stop 159 t10913 t10941))
(.right false 331250000000000000000000000
(.stop 191 t10904 t10942)
(.stop 255 t10904 t10943)))))
(.left true 1070318603515625000000000000
(.left false 968750000000000000000000000
(.right false 331250000000000000000000000
(.stop 159 t10899 t10869)
(.stop 191 t10899 t10870))
(.right false 331250000000000000000000000
(.stop 191 t10903 t10869)
(.stop 191 t10903 t10870)))
(.left false 968750000000000000000000000
(.right false 331250000000000000000000000
(.left true 1105631408691406250000000000
(.stop 159 t10910 t10869)
(.stop 255 t10911 t10869))
(.left true 1105631408691406250000000000
(.stop 191 t10910 t10870)
(.stop 319 t10911 t10870)))
(.right false 331250000000000000000000000
(.left true 1105631408691406250000000000
(.stop 191 t10912 t10869)
(.stop 319 t10913 t10869))
(.left true 1105631408691406250000000000
(.stop 255 t10912 t10870)
(.left false 984375000000000000000000000
(.stop 255 t10966 t10870)
(.stop 255 t10967 t10870)))))))
(.right true 41250000000000000000000000
(.left true 1070318603515625000000000000
(.left false 968750000000000000000000000
(.right true 24062500000000000000000000
(.stop 127 t10899 t10951)
(.stop 159 t10899 t10950))
(.right true 24062500000000000000000000
(.stop 127 t10903 t10951)
(.stop 159 t10903 t10950)))
(.left false 968750000000000000000000000
(.right true 24062500000000000000000000
(.stop 159 t10900 t10951)
(.left true 1105631408691406250000000000
(.stop 159 t10910 t10950)
(.stop 191 t10911 t10950)))
(.right true 24062500000000000000000000
(.stop 191 t10904 t10951)
(.left true 1105631408691406250000000000
(.stop 159 t10912 t10950)
(.stop 255 t10913 t10950)))))
(.left true 1070318603515625000000000000
(.left false 968750000000000000000000000
(.right false 463750000000000000000000000
(.stop 255 t10899 t10944)
(.stop 255 t10899 t10945))
(.right true 51562500000000000000000000
(.stop 255 t10903 t10969)
(.stop 319 t10903 t10968)))
(.left false 968750000000000000000000000
(.right false 463750000000000000000000000
(.left true 1105631408691406250000000000
(.stop 255 t10910 t10944)
(.right true 51562500000000000000000000
(.stop 255 t10911 t10971)
(.stop 255 t10911 t10970)))
(.left true 1105631408691406250000000000
(.stop 255 t10910 t10945)
(.right true 51562500000000000000000000
(.stop 255 t10911 t10973)
(.stop 255 t10911 t10972))))
(.right false 463750000000000000000000000
(.left true 1105631408691406250000000000
(.stop 255 t10912 t10944)
(.right true 51562500000000000000000000
(.stop 255 t10913 t10971)
(.stop 255 t10913 t10970)))
(.right true 51562500000000000000000000
(.left true 1105631408691406250000000000
(.stop 191 t10912 t10973)
(.stop 255 t10913 t10973))
(.left true 1105631408691406250000000000
(.stop 255 t10912 t10972)
(.stop 319 t10913 t10972))))))))
(.right false 397500000000000000000000000
(.right true 41250000000000000000000000
(.left false 968750000000000000000000000
(.left true 1215191650390625000000000000
(.right true 24062500000000000000000000
(.left true 1178067932128906250000000000
(.stop 159 t10917 t10941)
(.stop 159 t10918 t10941))
(.right false 331250000000000000000000000
(.left true 1178067932128906250000000000
(.stop 159 t10917 t10942)
(.stop 159 t10918 t10942))
(.left true 1178067932128906250000000000
(.stop 159 t10917 t10943)
(.stop 159 t10918 t10943))))
(.right true 24062500000000000000000000
(.left true 1252919006347656250000000000
(.stop 159 t10920 t10941)
(.stop 127 t10921 t10941))
(.right false 331250000000000000000000000
(.left true 1252919006347656250000000000
(.stop 159 t10920 t10942)
(.stop 127 t10921 t10942))
(.left true 1252919006347656250000000000
(.stop 159 t10920 t10943)
(.stop 159 t10921 t10943)))))
(.left true 1215191650390625000000000000
(.right true 24062500000000000000000000
(.left true 1178067932128906250000000000
(.left false 984375000000000000000000000
(.stop 127 t10932 t10941)
(.stop 159 t10933 t10941))
(.left false 984375000000000000000000000
(.stop 127 t10924 t10941)
(.stop 159 t10925 t10941)))
(.right false 331250000000000000000000000
(.left true 1178067932128906250000000000
(.stop 191 t10922 t10942)
(.stop 255 t10923 t10942))
(.left true 1178067932128906250000000000
(.stop 191 t10922 t10943)
(.stop 255 t10923 t10943))))
(.right true 24062500000000000000000000
(.left true 1252919006347656250000000000
(.left false 984375000000000000000000000
(.stop 127 t10928 t10941)
(.stop 159 t10929 t10941))
(.stop 191 t10983 t10941))
(.right false 331250000000000000000000000
(.left true 1252919006347656250000000000
(.stop 255 t10982 t10942)
(.stop 191 t10983 t10942))
(.left true 1252919006347656250000000000
(.stop 255 t10982 t10943)
(.stop 191 t10983 t10943))))))
(.left true 1215191650390625000000000000
(.left false 968750000000000000000000000
(.right false 331250000000000000000000000
(.left true 1178067932128906250000000000
(.left false 953125000000000000000000000
(.stop 191 t10974 t10869)
(.stop 191 t10975 t10869))
(.left false 953125000000000000000000000
(.stop 159 t10976 t10869)
(.stop 191 t10977 t10869)))
(.left true 1178067932128906250000000000
(.left false 953125000000000000000000000
(.stop 191 t10974 t10870)
(.stop 255 t10975 t10870))
(.left false 953125000000000000000000000
(.stop 191 t10976 t10870)
(.stop 255 t10977 t10870))))
(.right false 331250000000000000000000000
(.left true 1178067932128906250000000000
(.left false 984375000000000000000000000
(.stop 255 t10932 t10869)
(.stop 255 t10933 t10869))
(.left false 984375000000000000000000000
(.stop 255 t10924 t10869)
(.stop 319 t10925 t10869)))
(.left true 1178067932128906250000000000
(.left false 984375000000000000000000000
(.stop 255 t10932 t10870)
(.right true 51562500000000000000000000
(.stop 191 t10933 t10979)
(.stop 255 t10933 t10978)))
(.left false 984375000000000000000000000
(.stop 319 t10924 t10870)
(.right true 51562500000000000000000000
(.stop 255 t10925 t10979)
(.stop 255 t10925 t10978))))))
(.left false 968750000000000000000000000
(.right false 331250000000000000000000000
(.left true 1252919006347656250000000000
(.left false 953125000000000000000000000
(.stop 159 t10980 t10869)
(.stop 191 t10981 t10869))
(.stop 191 t10921 t10869))
(.left true 1252919006347656250000000000
(.left false 953125000000000000000000000
(.stop 191 t10980 t10870)
(.stop 255 t10981 t10870))
(.stop 255 t10921 t10870)))
(.right false 331250000000000000000000000
(.left true 1252919006347656250000000000
(.left false 984375000000000000000000000
(.stop 255 t10928 t10869)
(.stop 255 t10929 t10869))
(.left false 984375000000000000000000000
(.stop 159 t10930 t10869)
(.stop 191 t10931 t10869)))
(.left true 1252919006347656250000000000
(.left false 984375000000000000000000000
(.stop 255 t10928 t10870)
(.right true 51562500000000000000000000
(.stop 191 t10929 t10979)
(.stop 255 t10929 t10978)))
(.left false 984375000000000000000000000
(.stop 191 t10930 t10870)
(.stop 255 t10931 t10870)))))))
(.right true 41250000000000000000000000
(.left false 968750000000000000000000000
(.left true 1215191650390625000000000000
(.right true 24062500000000000000000000
(.left true 1178067932128906250000000000
(.stop 159 t10917 t10951)
(.stop 159 t10918 t10951))
(.left true 1178067932128906250000000000
(.left false 953125000000000000000000000
(.stop 159 t10974 t10950)
(.stop 191 t10975 t10950))
(.left false 953125000000000000000000000
(.stop 159 t10976 t10950)
(.stop 191 t10977 t10950))))
(.right true 24062500000000000000000000
(.left true 1252919006347656250000000000
(.stop 127 t10920 t10951)
(.stop 127 t10921 t10951))
(.left true 1252919006347656250000000000
(.left false 953125000000000000000000000
(.stop 159 t10980 t10950)
(.stop 159 t10981 t10950))
(.stop 191 t10921 t10950))))
(.left true 1215191650390625000000000000
(.right true 24062500000000000000000000
(.left true 1178067932128906250000000000
(.stop 159 t10922 t10951)
(.left false 984375000000000000000000000
(.stop 127 t10924 t10951)
(.stop 159 t10925 t10951)))
(.left true 1178067932128906250000000000
(.left false 984375000000000000000000000
(.stop 191 t10932 t10950)
(.stop 191 t10933 t10950))
(.left false 984375000000000000000000000
(.stop 191 t10924 t10950)
(.stop 255 t10925 t10950))))
(.right true 24062500000000000000000000
(.left true 1252919006347656250000000000
(.left false 984375000000000000000000000
(.stop 127 t10928 t10951)
(.stop 127 t10929 t10951))
(.stop 159 t10983 t10951))
(.left true 1252919006347656250000000000
(.left false 984375000000000000000000000
(.stop 191 t10928 t10950)
(.stop 255 t10929 t10950))
(.left false 984375000000000000000000000
(.stop 159 t10930 t10950)
(.stop 191 t10931 t10950))))))
(.left true 1215191650390625000000000000
(.left false 968750000000000000000000000
(.left true 1178067932128906250000000000
(.right false 463750000000000000000000000
(.left false 953125000000000000000000000
(.stop 255 t10974 t10944)
(.stop 319 t10975 t10944))
(.left false 953125000000000000000000000
(.stop 319 t10974 t10945)
(.right true 51562500000000000000000000
(.stop 191 t10975 t10973)
(.stop 255 t10975 t10972))))
(.right false 463750000000000000000000000
(.left false 953125000000000000000000000
(.stop 255 t10976 t10944)
(.stop 255 t10977 t10944))
(.left false 953125000000000000000000000
(.stop 255 t10976 t10945)
(.right true 51562500000000000000000000
(.stop 191 t10977 t10973)
(.stop 255 t10977 t10972)))))
(.left true 1178067932128906250000000000
(.right false 463750000000000000000000000
(.left false 984375000000000000000000000
(.right true 51562500000000000000000000
(.stop 191 t10932 t10971)
(.stop 255 t10932 t10970))
(.right true 51562500000000000000000000
(.stop 255 t10933 t10971)
(.stop 255 t10933 t10970)))
(.right true 51562500000000000000000000
(.left false 984375000000000000000000000
(.stop 255 t10932 t10973)
(.stop 255 t10933 t10973))
(.left false 984375000000000000000000000
(.stop 255 t10932 t10972)
(.stop 255 t10933 t10972))))
(.right false 463750000000000000000000000
(.left false 984375000000000000000000000
(.right true 51562500000000000000000000
(.stop 191 t10924 t10971)
(.stop 255 t10924 t10970))
(.right true 51562500000000000000000000
(.stop 255 t10925 t10971)
(.stop 255 t10925 t10970)))
(.left false 984375000000000000000000000
(.right true 51562500000000000000000000
(.stop 255 t10924 t10973)
(.stop 255 t10924 t10972))
(.right true 51562500000000000000000000
(.stop 255 t10925 t10973)
(.stop 255 t10925 t10972))))))
(.left false 968750000000000000000000000
(.left true 1252919006347656250000000000
(.right false 463750000000000000000000000
(.left false 953125000000000000000000000
(.stop 191 t10980 t10944)
(.stop 255 t10981 t10944))
(.left false 953125000000000000000000000
(.stop 255 t10980 t10945)
(.stop 319 t10981 t10945)))
(.left false 953125000000000000000000000
(.stop 319 t10984 t10702)
(.right false 463750000000000000000000000
(.stop 191 t10985 t10944)
(.stop 191 t10985 t10945))))
(.left true 1252919006347656250000000000
(.right false 463750000000000000000000000
(.left false 984375000000000000000000000
(.right true 51562500000000000000000000
(.stop 191 t10928 t10971)
(.stop 255 t10928 t10970))
(.right true 51562500000000000000000000
(.stop 255 t10929 t10971)
(.stop 255 t10929 t10970)))
(.left false 984375000000000000000000000
(.right true 51562500000000000000000000
(.stop 191 t10928 t10973)
(.stop 255 t10928 t10972))
(.right true 51562500000000000000000000
(.stop 255 t10929 t10973)
(.stop 255 t10929 t10972))))
(.left false 984375000000000000000000000
(.right false 463750000000000000000000000
(.stop 255 t10930 t10944)
(.stop 255 t10930 t10945))
(.right false 463750000000000000000000000
(.stop 255 t10931 t10944)
(.stop 319 t10931 t10945))))))))))))))))
(.left false 750000000000000000000000000
(.left true 2836562500000000000000000000
(.left true 1986640625000000000000000000
(.left false 625000000000000000000000000
(.left true 1619628906250000000000000000
(.left false 562500000000000000000000000
(.left true 1450610351562500000000000000
(.stop 47 t10986 t10740)
(.stop 47 t10987 t10740))
(.right false 265000000000000000000000000
(.stop 47 t10988 t10692)
(.stop 95 t10988 t10694)))
(.stop 47 t10989 t10740))
(.left true 1619628906250000000000000000
(.right false 265000000000000000000000000
(.left false 687500000000000000000000000
(.left true 1450610351562500000000000000
(.stop 47 t10990 t10692)
(.stop 47 t10991 t10692))
(.left true 1450610351562500000000000000
(.stop 63 t10992 t10692)
(.stop 47 t10993 t10692)))
(.left false 687500000000000000000000000
(.left true 1450610351562500000000000000
(.stop 63 t10990 t10694)
(.stop 47 t10991 t10694))
(.left true 1450610351562500000000000000
(.right false 397500000000000000000000000
(.stop 63 t10992 t10695)
(.stop 95 t10992 t10696))
(.stop 47 t10993 t10694))))
(.left false 687500000000000000000000000
(.stop 47 t10994 t10740)
(.stop 47 t10995 t10740))))
(.left false 625000000000000000000000000
(.left true 2392285156250000000000000000
(.stop 31 t10996 t10740)
(.stop 23 t10997 t10740))
(.left true 2392285156250000000000000000
(.stop 31 t10998 t10740)
(.stop 23 t10999 t10740))))
(.left true 3841015625000000000000000000
(.left false 625000000000000000000000000
(.stop 23 t11000 t10740)
(.stop 31 t11001 t10740))
(.left false 625000000000000000000000000
(.stop 15 t11002 t10740)
(.stop 23 t11003 t10740))))
(.left true 2836562500000000000000000000
(.left true 1986640625000000000000000000
(.left false 875000000000000000000000000
(.left true 1619628906250000000000000000
(.right false 265000000000000000000000000
(.left false 812500000000000000000000000
(.left true 1450610351562500000000000000
(.right false 132500000000000000000000000
(.stop 95 t11004 t10698)
(.stop 127 t11004 t10699))
(.stop 47 t11005 t10692))
(.left true 1450610351562500000000000000
(.right false 132500000000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t11006 t10698)
(.stop 95 t11007 t10698))
(.left false 843750000000000000000000000
(.stop 95 t11006 t10699)
(.left true 1369722900390625000000000000
(.stop 95 t11008 t10699)
(.stop 63 t11009 t10699))))
(.stop 95 t11010 t10692)))
(.left false 812500000000000000000000000
(.left true 1450610351562500000000000000
(.right false 397500000000000000000000000
(.left true 1369722900390625000000000000
(.stop 95 t11011 t10695)
(.stop 63 t11012 t10695))
(.left true 1369722900390625000000000000
(.stop 95 t11011 t10696)
(.stop 63 t11012 t10696)))
(.stop 63 t11005 t10694))
(.left true 1450610351562500000000000000
(.right false 397500000000000000000000000
(.left true 1369722900390625000000000000
(.left false 843750000000000000000000000
(.stop 95 t11013 t10695)
(.stop 127 t11008 t10695))
(.stop 95 t11014 t10695))
(.left true 1369722900390625000000000000
(.left false 843750000000000000000000000
(.stop 95 t11013 t10696)
(.stop 127 t11008 t10696))
(.stop 95 t11014 t10696)))
(.right false 397500000000000000000000000
(.stop 95 t11010 t10695)
(.stop 95 t11010 t10696)))))
(.left false 812500000000000000000000000
(.left true 1798305664062500000000000000
(.stop 47 t11015 t10740)
(.stop 31 t11016 t10740))
(.left true 1798305664062500000000000000
(.stop 95 t11017 t10740)
(.stop 31 t11018 t10740))))
(.left true 1619628906250000000000000000
(.right false 265000000000000000000000000
(.left false 937500000000000000000000000
(.left true 1450610351562500000000000000
(.right false 132500000000000000000000000
(.left false 906250000000000000000000000
(.left true 1369722900390625000000000000
(.stop 95 t11019 t10698)
(.stop 63 t11020 t10698))
(.left true 1369722900390625000000000000
(.stop 127 t11021 t10698)
(.stop 95 t11022 t10698)))
(.left false 906250000000000000000000000
(.left true 1369722900390625000000000000
(.right false 198750000000000000000000000
(.stop 95 t11019 t10816)
(.stop 95 t11019 t10817))
(.stop 95 t11020 t10699))
(.left true 1369722900390625000000000000
(.right false 198750000000000000000000000
(.stop 127 t11021 t10816)
(.stop 127 t11021 t10817))
(.stop 95 t11022 t10699))))
(.right false 132500000000000000000000000
(.stop 95 t11023 t10698)
(.left false 906250000000000000000000000
(.stop 63 t11024 t10699)
(.stop 95 t11025 t10699))))
(.left true 1450610351562500000000000000
(.right false 132500000000000000000000000
(.left false 968750000000000000000000000
(.left true 1369722900390625000000000000
(.right false 66250000000000000000000000
(.stop 127 t11026 t10877)
(.stop 127 t11026 t10878))
(.stop 95 t11027 t10698))
(.left true 1369722900390625000000000000
(.right false 66250000000000000000000000
(.stop 127 t11028 t10877)
(.left false 984375000000000000000000000
(.stop 127 t11029 t10878)
(.stop 127 t11030 t10878)))
(.stop 127 t11031 t10698)))
(.left false 968750000000000000000000000
(.left true 1369722900390625000000000000
(.right false 198750000000000000000000000
(.right true 41250000000000000000000000
(.stop 127 t11026 t10888)
(.stop 159 t11026 t10887))
(.right true 41250000000000000000000000
(.stop 127 t11026 t10886)
(.stop 159 t11026 t10885)))
(.right false 198750000000000000000000000
(.stop 95 t11027 t10816)
(.stop 95 t11027 t10817)))
(.left true 1369722900390625000000000000
(.right false 198750000000000000000000000
(.right true 41250000000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t11029 t10888)
(.stop 127 t11030 t10888))
(.left false 984375000000000000000000000
(.stop 127 t11029 t10887)
(.stop 159 t11030 t10887)))
(.right true 41250000000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t11029 t10886)
(.stop 159 t11030 t10886))
(.left true 1330184631347656250000000000
(.stop 191 t11032 t10885)
(.stop 127 t11033 t10885))))
(.right false 198750000000000000000000000
(.stop 127 t11031 t10816)
(.stop 127 t11031 t10817)))))
(.right false 132500000000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t11034 t10698)
(.stop 95 t11035 t10698))
(.left false 968750000000000000000000000
(.stop 95 t11034 t10699)
(.left true 1533912353515625000000000000
(.stop 95 t11036 t10699)
(.stop 63 t11037 t10699))))))
(.left false 937500000000000000000000000
(.left true 1450610351562500000000000000
(.right false 397500000000000000000000000
(.left false 906250000000000000000000000
(.left true 1369722900390625000000000000
(.right true 41250000000000000000000000
(.stop 127 t11019 t10841)
(.stop 127 t11019 t10840))
(.stop 95 t11020 t10695))
(.left true 1369722900390625000000000000
(.right true 41250000000000000000000000
(.stop 159 t11021 t10841)
(.right false 331250000000000000000000000
(.stop 127 t11021 t10869)
(.stop 159 t11021 t10870)))
(.stop 127 t11022 t10695)))
(.left true 1369722900390625000000000000
(.left false 906250000000000000000000000
(.right true 41250000000000000000000000
(.stop 127 t11019 t10703)
(.stop 159 t11019 t10702))
(.right true 41250000000000000000000000
(.stop 159 t11021 t10703)
(.left true 1330184631347656250000000000
(.stop 159 t11038 t10702)
(.stop 127 t11039 t10702))))
(.left false 906250000000000000000000000
(.stop 95 t11020 t10696)
(.stop 127 t11022 t10696))))
(.right false 397500000000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t11024 t10695)
(.stop 95 t11025 t10695))
(.left false 906250000000000000000000000
(.stop 95 t11024 t10696)
(.stop 95 t11025 t10696))))
(.left true 1450610351562500000000000000
(.right false 397500000000000000000000000
(.left false 968750000000000000000000000
(.left true 1369722900390625000000000000
(.right true 41250000000000000000000000
(.right true 24062500000000000000000000
(.stop 127 t11026 t10941)
(.left true 1330184631347656250000000000
(.stop 159 t11040 t10940)
(.stop 127 t11041 t10940)))
(.right false 331250000000000000000000000
(.stop 191 t11026 t10869)
(.stop 255 t11026 t10870)))
(.right true 41250000000000000000000000
(.stop 127 t11027 t10841)
(.stop 127 t11027 t10840)))
(.left true 1369722900390625000000000000
(.right true 41250000000000000000000000
(.right true 24062500000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t11029 t10941)
(.stop 127 t11030 t10941))
(.left false 984375000000000000000000000
(.stop 191 t11029 t10940)
(.left true 1330184631347656250000000000
(.stop 159 t11042 t10940)
(.stop 127 t11043 t10940))))
(.right false 331250000000000000000000000
(.left true 1330184631347656250000000000
(.stop 191 t11032 t10869)
(.stop 127 t11033 t10869))
(.left true 1330184631347656250000000000
(.stop 255 t11032 t10870)
(.stop 159 t11033 t10870))))
(.right true 41250000000000000000000000
(.stop 127 t11031 t10841)
(.stop 191 t11031 t10840))))
(.left false 968750000000000000000000000
(.left true 1369722900390625000000000000
(.right true 41250000000000000000000000
(.right true 24062500000000000000000000
(.stop 127 t11026 t10951)
(.stop 191 t11026 t10950))
(.left true 1330184631347656250000000000
(.left false 953125000000000000000000000
(.stop 159 t11044 t10702)
(.stop 191 t11045 t10702))
(.stop 159 t11041 t10702)))
(.right true 41250000000000000000000000
(.stop 127 t11027 t10703)
(.stop 127 t11027 t10702)))
(.left true 1369722900390625000000000000
(.right true 41250000000000000000000000
(.right true 24062500000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t11029 t10951)
(.stop 127 t11030 t10951))
(.left true 1330184631347656250000000000
(.stop 191 t11032 t10950)
(.stop 127 t11033 t10950)))
(.left true 1330184631347656250000000000
(.left false 984375000000000000000000000
(.stop 255 t11046 t10702)
(.right false 463750000000000000000000000
(.stop 191 t11042 t10944)
(.stop 191 t11042 t10945)))
(.stop 191 t11033 t10702)))
(.right true 41250000000000000000000000
(.stop 127 t11031 t10703)
(.stop 159 t11031 t10702)))))
(.right false 397500000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t11034 t10695)
(.left true 1533912353515625000000000000
(.stop 95 t11036 t10695)
(.stop 63 t11037 t10695)))
(.left false 968750000000000000000000000
(.stop 127 t11034 t10696)
(.left true 1533912353515625000000000000
(.stop 95 t11036 t10696)
(.stop 63 t11037 t10696)))))))
(.left false 937500000000000000000000000
(.left true 1798305664062500000000000000
(.right false 265000000000000000000000000
(.stop 47 t11047 t10692)
(.stop 63 t11047 t10694))
(.stop 47 t11048 t10740))
(.right false 265000000000000000000000000
(.left true 1798305664062500000000000000
(.stop 63 t11049 t10692)
(.stop 47 t11050 t10692))
(.left true 1798305664062500000000000000
(.stop 95 t11049 t10694)
(.stop 47 t11050 t10694))))))
(.left false 875000000000000000000000000
(.left true 2392285156250000000000000000
(.stop 63 t11051 t10740)
(.stop 23 t11052 t10740))
(.left true 2392285156250000000000000000
(.left false 937500000000000000000000000
(.stop 31 t11053 t10740)
(.stop 47 t11054 t10740))
(.stop 47 t11055 t10740))))
(.left false 875000000000000000000000000
(.left true 3841015625000000000000000000
(.left true 3319472656250000000000000000
(.stop 23 t11056 t10740)
(.stop 15 t11057 t10740))
(.left true 4401191406250000000000000000
(.stop 15 t11058 t10740)
(.stop 15 t11059 t10740)))
(.left true 3841015625000000000000000000
(.left true 3319472656250000000000000000
(.stop 23 t11060 t10740)
(.stop 23 t11061 t10740))
(.left true 4401191406250000000000000000
(.stop 15 t11062 t10740)
(.stop 15 t11063 t10740))))))))

theorem tree01_ok : Route.test 92 359 59665593629575 tree01 x0 y1 = true := by
  decide +kernel

def tree00 : Route gx gy :=
(.left false 500000000000000000000000000
(.left true 1291250000000000000000000000
(.left false 250000000000000000000000000
(.left true 364062500000000000000000000
(.right false 265000000000000000000000000
(.left false 125000000000000000000000000
(.left true 132265625000000000000000000
(.right false 132500000000000000000000000
(.stop 63 t10729 t10704)
(.stop 95 t10729 t11064))
(.right false 132500000000000000000000000
(.stop 95 t10730 t10704)
(.left true 228847656250000000000000000
(.stop 63 t11065 t11064)
(.stop 63 t11066 t11064))))
(.left true 132265625000000000000000000
(.right false 132500000000000000000000000
(.stop 63 t10731 t10704)
(.right false 198750000000000000000000000
(.stop 63 t10731 t10705)
(.stop 95 t10731 t10706)))
(.right false 132500000000000000000000000
(.left true 228847656250000000000000000
(.stop 63 t10732 t10704)
(.stop 63 t10733 t10704))
(.left true 228847656250000000000000000
(.stop 95 t10732 t11064)
(.stop 63 t10733 t11064)))))
(.left false 125000000000000000000000000
(.right false 397500000000000000000000000
(.left true 132265625000000000000000000
(.stop 95 t10729 t10710)
(.left true 228847656250000000000000000
(.stop 63 t11065 t10710)
(.stop 63 t11066 t10710)))
(.left true 132265625000000000000000000
(.stop 95 t10729 t10716)
(.left true 228847656250000000000000000
(.stop 63 t11065 t10716)
(.stop 63 t11066 t10716))))
(.left true 132265625000000000000000000
(.right false 397500000000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t11067 t10710)
(.right false 331250000000000000000000000
(.stop 95 t11068 t10713)
(.stop 95 t11068 t10715)))
(.left false 187500000000000000000000000
(.stop 95 t11067 t10716)
(.stop 95 t11068 t10716)))
(.right false 397500000000000000000000000
(.left true 228847656250000000000000000
(.stop 95 t10732 t10710)
(.stop 95 t10733 t10710))
(.left true 228847656250000000000000000
(.stop 95 t10732 t10716)
(.stop 95 t10733 t10716))))))
(.left true 750390625000000000000000000
(.right false 265000000000000000000000000
(.left false 125000000000000000000000000
(.left true 537910156250000000000000000
(.stop 63 t10735 t11069)
(.stop 47 t10736 t11069))
(.left true 537910156250000000000000000
(.stop 63 t10737 t11069)
(.stop 47 t10738 t11069)))
(.left false 125000000000000000000000000
(.left true 537910156250000000000000000
(.right false 397500000000000000000000000
(.stop 63 t10735 t10710)
(.stop 63 t10735 t10716))
(.stop 63 t10736 t11070))
(.left true 537910156250000000000000000
(.right false 397500000000000000000000000
(.stop 63 t10737 t10710)
(.stop 63 t10737 t10716))
(.right false 397500000000000000000000000
(.stop 47 t10738 t10710)
(.stop 63 t10738 t10716)))))
(.left false 125000000000000000000000000
(.right false 265000000000000000000000000
(.stop 47 t11071 t11069)
(.left true 1001503906250000000000000000
(.stop 47 t10739 t11070)
(.stop 47 t10741 t11070)))
(.right false 265000000000000000000000000
(.left true 1001503906250000000000000000
(.stop 47 t10742 t11069)
(.stop 47 t10743 t11069))
(.left true 1001503906250000000000000000
(.stop 47 t10742 t11070)
(.stop 47 t10743 t11070))))))
(.left true 364062500000000000000000000
(.right false 265000000000000000000000000
(.left false 375000000000000000000000000
(.right false 132500000000000000000000000
(.left true 132265625000000000000000000
(.stop 95 t10744 t10704)
(.left true 228847656250000000000000000
(.stop 63 t10745 t10704)
(.stop 63 t10746 t10704)))
(.left true 132265625000000000000000000
(.right false 198750000000000000000000000
(.stop 95 t10744 t10705)
(.stop 95 t10744 t10706))
(.left true 228847656250000000000000000
(.right false 198750000000000000000000000
(.stop 63 t10745 t10705)
(.stop 95 t10745 t10706))
(.left false 312500000000000000000000000
(.stop 63 t11072 t11064)
(.stop 95 t11073 t11064)))))
(.right false 132500000000000000000000000
(.left true 132265625000000000000000000
(.stop 95 t10747 t10704)
(.left true 228847656250000000000000000
(.stop 95 t10749 t10704)
(.stop 95 t10750 t10704)))
(.left true 132265625000000000000000000
(.right false 198750000000000000000000000
(.stop 95 t10747 t10705)
(.stop 95 t10747 t10706))
(.right false 198750000000000000000000000
(.left true 228847656250000000000000000
(.stop 95 t10749 t10705)
(.stop 95 t10750 t10705))
(.left true 228847656250000000000000000
(.stop 95 t10749 t10706)
(.stop 95 t10750 t10706))))))
(.left false 375000000000000000000000000
(.right false 397500000000000000000000000
(.left true 132265625000000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 63 t10744 t10719)
(.stop 95 t10744 t10720))
(.left false 312500000000000000000000000
(.stop 95 t11074 t10715)
(.stop 95 t11075 t10715)))
(.left true 228847656250000000000000000
(.left false 312500000000000000000000000
(.stop 95 t11076 t10710)
(.stop 95 t11077 t10710))
(.left false 312500000000000000000000000
(.stop 95 t11072 t10710)
(.stop 95 t11073 t10710))))
(.left true 132265625000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t11074 t10716)
(.stop 95 t11075 t10716))
(.left true 228847656250000000000000000
(.left false 312500000000000000000000000
(.stop 95 t11076 t10716)
(.stop 95 t11077 t10716))
(.left false 312500000000000000000000000
(.stop 95 t11072 t10716)
(.stop 95 t11073 t10716)))))
(.right false 397500000000000000000000000
(.left true 132265625000000000000000000
(.right false 331250000000000000000000000
(.stop 95 t10747 t10713)
(.stop 95 t10747 t10715))
(.left true 228847656250000000000000000
(.right false 331250000000000000000000000
(.stop 95 t10749 t10713)
(.stop 95 t10749 t10715))
(.right false 331250000000000000000000000
(.stop 95 t10750 t10713)
(.left false 437500000000000000000000000
(.stop 95 t11078 t10715)
(.stop 95 t11079 t10715)))))
(.left true 132265625000000000000000000
(.right true 76250000000000000000000000
(.stop 63 t10747 t10724)
(.stop 95 t10747 t10725))
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 63 t10749 t10724)
(.stop 95 t10749 t10725))
(.left false 437500000000000000000000000
(.stop 95 t11078 t10716)
(.stop 95 t11079 t10716)))))))
(.left true 750390625000000000000000000
(.left false 375000000000000000000000000
(.right false 265000000000000000000000000
(.left true 537910156250000000000000000
(.right false 132500000000000000000000000
(.stop 63 t10751 t10704)
(.left false 312500000000000000000000000
(.stop 63 t11080 t11064)
(.stop 63 t11081 t11064)))
(.left false 312500000000000000000000000
(.stop 47 t11082 t11069)
(.stop 63 t11083 t11069)))
(.left true 537910156250000000000000000
(.right false 397500000000000000000000000
(.left false 312500000000000000000000000
(.stop 63 t11080 t10710)
(.stop 95 t11081 t10710))
(.left false 312500000000000000000000000
(.stop 63 t11080 t10716)
(.stop 95 t11081 t10716)))
(.right false 397500000000000000000000000
(.stop 95 t10752 t10710)
(.left false 312500000000000000000000000
(.stop 63 t11082 t10716)
(.stop 63 t11083 t10716)))))
(.right false 265000000000000000000000000
(.left true 537910156250000000000000000
(.right false 132500000000000000000000000
(.stop 95 t10753 t10704)
(.right false 198750000000000000000000000
(.stop 95 t10753 t10705)
(.left false 437500000000000000000000000
(.stop 63 t10756 t10706)
(.stop 95 t10757 t10706))))
(.right false 132500000000000000000000000
(.stop 95 t11084 t10704)
(.left false 437500000000000000000000000
(.stop 63 t10754 t11064)
(.stop 63 t10755 t11064))))
(.left true 537910156250000000000000000
(.right false 397500000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t10756 t10710)
(.left true 446157226562500000000000000
(.stop 95 t11085 t10710)
(.stop 63 t11086 t10710)))
(.left false 437500000000000000000000000
(.stop 95 t10756 t10716)
(.stop 95 t10757 t10716)))
(.right false 397500000000000000000000000
(.left false 437500000000000000000000000
(.stop 63 t10754 t10710)
(.stop 95 t10755 t10710))
(.left false 437500000000000000000000000
(.stop 95 t10754 t10716)
(.stop 95 t10755 t10716))))))
(.left false 375000000000000000000000000
(.right false 265000000000000000000000000
(.left true 1001503906250000000000000000
(.stop 63 t10758 t11069)
(.stop 47 t10759 t11069))
(.left true 1001503906250000000000000000
(.left false 312500000000000000000000000
(.stop 47 t11087 t11070)
(.stop 63 t11088 t11070))
(.left false 312500000000000000000000000
(.stop 47 t11089 t11070)
(.stop 47 t11090 t11070))))
(.right false 265000000000000000000000000
(.left true 1001503906250000000000000000
(.left false 437500000000000000000000000
(.stop 63 t10760 t11069)
(.right false 132500000000000000000000000
(.stop 63 t10761 t10704)
(.stop 63 t10761 t11064)))
(.left false 437500000000000000000000000
(.stop 47 t10762 t11069)
(.stop 47 t10763 t11069)))
(.left true 1001503906250000000000000000
(.right false 397500000000000000000000000
(.left false 437500000000000000000000000
(.stop 63 t10760 t10710)
(.stop 63 t10761 t10710))
(.left false 437500000000000000000000000
(.stop 63 t10760 t10716)
(.stop 95 t10761 t10716)))
(.left false 437500000000000000000000000
(.stop 63 t10762 t11070)
(.right false 397500000000000000000000000
(.stop 47 t10763 t10710)
(.stop 63 t10763 t10716)))))))))
(.left true 2836562500000000000000000000
(.left false 250000000000000000000000000
(.left true 1986640625000000000000000000
(.left false 125000000000000000000000000
(.left true 1619628906250000000000000000
(.stop 47 t11091 t11092)
(.stop 31 t11093 t11092))
(.left true 1619628906250000000000000000
(.stop 47 t10765 t11092)
(.stop 31 t10766 t11092)))
(.left false 125000000000000000000000000
(.stop 31 t10767 t11092)
(.stop 31 t10768 t11092)))
(.left true 1986640625000000000000000000
(.left false 375000000000000000000000000
(.left true 1619628906250000000000000000
(.right false 265000000000000000000000000
(.stop 31 t10769 t11069)
(.stop 47 t10769 t11070))
(.stop 31 t10770 t11092))
(.left true 1619628906250000000000000000
(.right false 265000000000000000000000000
(.stop 47 t11094 t11069)
(.left false 437500000000000000000000000
(.stop 47 t10771 t11070)
(.stop 47 t10772 t11070)))
(.stop 47 t10773 t11092)))
(.left false 375000000000000000000000000
(.stop 31 t10774 t11092)
(.left true 2392285156250000000000000000
(.stop 23 t11095 t11092)
(.stop 23 t11096 t11092)))))
(.left false 250000000000000000000000000
(.left true 3841015625000000000000000000
(.stop 23 t10776 t11092)
(.stop 23 t10777 t11092))
(.left true 3841015625000000000000000000
(.left false 375000000000000000000000000
(.stop 23 t10778 t11092)
(.stop 23 t10779 t11092))
(.left false 375000000000000000000000000
(.stop 15 t10780 t11092)
(.stop 15 t10781 t11092))))))
(.left true 1291250000000000000000000000
(.left false 750000000000000000000000000
(.left true 364062500000000000000000000
(.right false 265000000000000000000000000
(.right false 132500000000000000000000000
(.left true 132265625000000000000000000
(.stop 95 t10782 t10704)
(.left false 625000000000000000000000000
(.right false 66250000000000000000000000
(.stop 127 t10783 t11097)
(.left true 228847656250000000000000000
(.stop 95 t10784 t11098)
(.stop 95 t10785 t11098)))
(.right false 66250000000000000000000000
(.stop 127 t10786 t11097)
(.right true 76250000000000000000000000
(.stop 95 t10786 t11099)
(.stop 95 t10786 t11100)))))
(.left true 132265625000000000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 63 t10782 t11101)
(.stop 95 t10782 t11102))
(.right true 76250000000000000000000000
(.stop 63 t10782 t10707)
(.stop 95 t10782 t10708)))
(.left false 625000000000000000000000000
(.right false 198750000000000000000000000
(.left true 228847656250000000000000000
(.stop 95 t10784 t10705)
(.stop 95 t10785 t10705))
(.left true 228847656250000000000000000
(.stop 95 t10784 t10706)
(.stop 95 t10785 t10706)))
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t10786 t11101)
(.left true 228847656250000000000000000
(.stop 63 t10787 t11102)
(.stop 95 t10788 t11102)))
(.left true 228847656250000000000000000
(.stop 95 t10787 t10706)
(.stop 95 t10788 t10706))))))
(.right false 397500000000000000000000000
(.left true 132265625000000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 63 t10782 t10719)
(.stop 95 t10782 t10720))
(.right true 76250000000000000000000000
(.stop 63 t10782 t10721)
(.stop 95 t10782 t10722)))
(.left false 625000000000000000000000000
(.left true 228847656250000000000000000
(.right false 331250000000000000000000000
(.stop 95 t10784 t10713)
(.stop 95 t10784 t10715))
(.right false 331250000000000000000000000
(.stop 95 t10785 t10713)
(.right true 76250000000000000000000000
(.stop 63 t10785 t10721)
(.stop 95 t10785 t10722))))
(.left true 228847656250000000000000000
(.right false 331250000000000000000000000
(.stop 95 t10787 t10713)
(.stop 95 t10787 t10715))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 63 t10788 t10719)
(.stop 95 t10788 t10720))
(.right true 76250000000000000000000000
(.stop 63 t10788 t10721)
(.stop 95 t10788 t10722))))))
(.left true 132265625000000000000000000
(.right true 76250000000000000000000000
(.stop 63 t10782 t10724)
(.left false 625000000000000000000000000
(.stop 95 t11103 t10725)
(.stop 95 t11104 t10725)))
(.left false 625000000000000000000000000
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 63 t10784 t10724)
(.stop 95 t10784 t10725))
(.left true 291625976562500000000000000
(.stop 95 t11105 t10716)
(.stop 95 t11106 t10716)))
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 63 t10787 t10724)
(.stop 95 t10787 t10725))
(.right true 76250000000000000000000000
(.stop 95 t10788 t10724)
(.stop 127 t10788 t10725)))))))
(.left true 750390625000000000000000000
(.right false 265000000000000000000000000
(.left false 625000000000000000000000000
(.left true 537910156250000000000000000
(.right false 132500000000000000000000000
(.right false 66250000000000000000000000
(.stop 95 t10789 t11097)
(.stop 95 t10789 t11098))
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 63 t10789 t11101)
(.stop 95 t10789 t11102))
(.left true 446157226562500000000000000
(.stop 95 t11107 t10706)
(.stop 95 t11108 t10706))))
(.right false 132500000000000000000000000
(.left false 562500000000000000000000000
(.stop 63 t10791 t10704)
(.stop 95 t10792 t10704))
(.right false 198750000000000000000000000
(.left false 562500000000000000000000000
(.stop 63 t10791 t10705)
(.stop 95 t10792 t10705))
(.left false 562500000000000000000000000
(.stop 95 t10791 t10706)
(.stop 95 t10792 t10706)))))
(.right false 132500000000000000000000000
(.left true 537910156250000000000000000
(.right false 66250000000000000000000000
(.stop 95 t10795 t11097)
(.stop 127 t10795 t11098))
(.right false 66250000000000000000000000
(.left true 639321289062500000000000000
(.stop 95 t10797 t11097)
(.stop 95 t10798 t11097))
(.left true 639321289062500000000000000
(.stop 95 t10797 t11098)
(.stop 95 t10798 t11098))))
(.left true 537910156250000000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t10795 t11101)
(.stop 95 t10795 t11102))
(.right true 76250000000000000000000000
(.stop 95 t10795 t10707)
(.stop 95 t10795 t10708)))
(.right false 198750000000000000000000000
(.left true 639321289062500000000000000
(.stop 95 t10797 t10705)
(.stop 95 t10798 t10705))
(.left true 639321289062500000000000000
(.stop 95 t10797 t10706)
(.stop 127 t10798 t10706))))))
(.left false 625000000000000000000000000
(.right false 397500000000000000000000000
(.left true 537910156250000000000000000
(.right false 331250000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t11107 t10713)
(.stop 95 t11108 t10713))
(.left true 446157226562500000000000000
(.stop 95 t11107 t10715)
(.stop 95 t11108 t10715)))
(.left false 562500000000000000000000000
(.left true 639321289062500000000000000
(.stop 95 t11109 t10710)
(.stop 63 t11110 t10710))
(.left true 639321289062500000000000000
(.stop 95 t11111 t10710)
(.stop 95 t11112 t10710))))
(.left true 537910156250000000000000000
(.left true 446157226562500000000000000
(.stop 95 t11107 t10716)
(.stop 127 t11108 t10716))
(.left true 639321289062500000000000000
(.left false 562500000000000000000000000
(.stop 95 t11109 t10716)
(.stop 95 t11111 t10716))
(.left false 562500000000000000000000000
(.stop 95 t11110 t10716)
(.stop 95 t11112 t10716)))))
(.right false 397500000000000000000000000
(.left true 537910156250000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t10795 t10719)
(.stop 127 t10795 t10720))
(.left true 446157226562500000000000000
(.stop 95 t11113 t10715)
(.stop 95 t11114 t10715)))
(.left true 639321289062500000000000000
(.right false 331250000000000000000000000
(.stop 127 t10797 t10713)
(.stop 127 t10797 t10715))
(.left false 687500000000000000000000000
(.stop 95 t10799 t10710)
(.right false 331250000000000000000000000
(.stop 95 t10800 t10713)
(.stop 95 t10800 t10715)))))
(.left true 537910156250000000000000000
(.left true 446157226562500000000000000
(.stop 95 t11113 t10716)
(.right true 76250000000000000000000000
(.stop 95 t11114 t10724)
(.stop 95 t11114 t10725)))
(.left true 639321289062500000000000000
(.left false 687500000000000000000000000
(.stop 95 t11115 t10716)
(.stop 95 t11116 t10716))
(.left false 687500000000000000000000000
(.stop 95 t10799 t10716)
(.stop 127 t10800 t10716)))))))
(.left false 625000000000000000000000000
(.right false 265000000000000000000000000
(.left true 1001503906250000000000000000
(.right false 132500000000000000000000000
(.left false 562500000000000000000000000
(.stop 63 t10801 t10704)
(.left true 871118164062500000000000000
(.stop 63 t10802 t10704)
(.stop 63 t10803 t10704)))
(.left false 562500000000000000000000000
(.left true 871118164062500000000000000
(.stop 63 t10804 t11064)
(.stop 63 t10805 t11064))
(.left true 871118164062500000000000000
(.stop 63 t10802 t11064)
(.stop 63 t10803 t11064))))
(.left false 562500000000000000000000000
(.left true 1141547851562500000000000000
(.stop 47 t10809 t11069)
(.stop 47 t10810 t11069))
(.left true 1141547851562500000000000000
(.right false 132500000000000000000000000
(.stop 47 t10807 t10704)
(.stop 63 t10807 t11064))
(.stop 63 t10808 t11069))))
(.left true 1001503906250000000000000000
(.right false 397500000000000000000000000
(.left false 562500000000000000000000000
(.left true 871118164062500000000000000
(.stop 63 t10804 t10710)
(.stop 63 t10805 t10710))
(.left true 871118164062500000000000000
(.stop 95 t10802 t10710)
(.stop 95 t10803 t10710)))
(.left false 562500000000000000000000000
(.left true 871118164062500000000000000
(.stop 63 t10804 t10716)
(.stop 63 t10805 t10716))
(.left true 871118164062500000000000000
(.stop 95 t10802 t10716)
(.stop 95 t10803 t10716))))
(.left false 562500000000000000000000000
(.right false 397500000000000000000000000
(.stop 95 t10806 t10710)
(.stop 95 t10806 t10716))
(.right false 397500000000000000000000000
(.left true 1141547851562500000000000000
(.stop 63 t10807 t10710)
(.stop 63 t10808 t10710))
(.left true 1141547851562500000000000000
(.stop 63 t10807 t10716)
(.stop 63 t10808 t10716))))))
(.right false 265000000000000000000000000
(.left true 1001503906250000000000000000
(.right false 132500000000000000000000000
(.left false 687500000000000000000000000
(.left true 871118164062500000000000000
(.stop 63 t10812 t10704)
(.stop 95 t10814 t10704))
(.left true 871118164062500000000000000
(.stop 95 t10813 t10704)
(.right false 66250000000000000000000000
(.stop 95 t10815 t11097)
(.stop 95 t10815 t11098))))
(.left true 871118164062500000000000000
(.right false 198750000000000000000000000
(.left false 687500000000000000000000000
(.stop 63 t10812 t10705)
(.stop 95 t10813 t10705))
(.left false 687500000000000000000000000
(.stop 95 t10812 t10706)
(.stop 95 t10813 t10706)))
(.left false 687500000000000000000000000
(.right false 198750000000000000000000000
(.stop 95 t10814 t10705)
(.stop 95 t10814 t10706))
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t10815 t11101)
(.stop 63 t10815 t11102))
(.right true 76250000000000000000000000
(.stop 95 t10815 t10707)
(.stop 95 t10815 t10708))))))
(.left false 687500000000000000000000000
(.right false 132500000000000000000000000
(.left true 1141547851562500000000000000
(.stop 63 t10820 t10704)
(.stop 63 t10821 t10704))
(.left true 1141547851562500000000000000
(.stop 127 t10820 t11064)
(.stop 63 t10821 t11064)))
(.right false 132500000000000000000000000
(.left true 1141547851562500000000000000
(.right false 66250000000000000000000000
(.stop 95 t10822 t11097)
(.stop 95 t10822 t11098))
(.left true 1215191650390625000000000000
(.stop 95 t10826 t10704)
(.stop 63 t10827 t10704)))
(.left true 1141547851562500000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t10822 t11101)
(.stop 63 t10822 t11102))
(.right true 76250000000000000000000000
(.stop 95 t10822 t10707)
(.stop 63 t10822 t10708)))
(.right false 198750000000000000000000000
(.stop 95 t10825 t10705)
(.stop 127 t10825 t10706))))))
(.left true 1001503906250000000000000000
(.right false 397500000000000000000000000
(.left true 871118164062500000000000000
(.left false 687500000000000000000000000
(.stop 127 t10812 t10710)
(.right false 331250000000000000000000000
(.stop 95 t10813 t10713)
(.stop 95 t10813 t10715)))
(.left false 687500000000000000000000000
(.right false 331250000000000000000000000
(.stop 95 t10814 t10713)
(.stop 95 t10814 t10715))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t10815 t10719)
(.stop 95 t10815 t10720))
(.right true 76250000000000000000000000
(.stop 127 t10815 t10721)
(.stop 95 t10815 t10722)))))
(.left true 871118164062500000000000000
(.left false 687500000000000000000000000
(.stop 95 t10812 t10716)
(.stop 159 t10813 t10716))
(.left false 687500000000000000000000000
(.left true 935103759765625000000000000
(.stop 95 t11117 t10716)
(.stop 95 t11118 t10716))
(.right true 76250000000000000000000000
(.stop 191 t10815 t10724)
(.stop 127 t10815 t10725)))))
(.right false 397500000000000000000000000
(.left false 687500000000000000000000000
(.left true 1141547851562500000000000000
(.right false 331250000000000000000000000
(.stop 95 t10820 t10713)
(.stop 95 t10820 t10715))
(.stop 95 t10821 t10710))
(.left true 1141547851562500000000000000
(.right false 331250000000000000000000000
(.left true 1070318603515625000000000000
(.stop 127 t10823 t10713)
(.stop 95 t10824 t10713))
(.left true 1070318603515625000000000000
(.stop 127 t10823 t10715)
(.stop 95 t10824 t10715)))
(.left true 1215191650390625000000000000
(.right false 331250000000000000000000000
(.stop 95 t10826 t10713)
(.stop 95 t10826 t10715))
(.stop 95 t10827 t10710))))
(.left false 687500000000000000000000000
(.left true 1141547851562500000000000000
(.stop 191 t10820 t10716)
(.stop 95 t10821 t10716))
(.left true 1141547851562500000000000000
(.left true 1070318603515625000000000000
(.right true 76250000000000000000000000
(.stop 127 t10823 t10724)
(.stop 95 t10823 t10725))
(.left false 718750000000000000000000000
(.stop 95 t11119 t10716)
(.stop 127 t11120 t10716)))
(.left true 1215191650390625000000000000
(.left false 718750000000000000000000000
(.stop 95 t11121 t10716)
(.stop 95 t11122 t10716))
(.stop 127 t10827 t10716))))))))))
(.left true 364062500000000000000000000
(.right false 265000000000000000000000000
(.right false 132500000000000000000000000
(.left true 132265625000000000000000000
(.stop 95 t10828 t10704)
(.right false 66250000000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t11123 t11097)
(.stop 95 t11124 t11097))
(.left false 875000000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t11123 t11099)
(.stop 95 t11123 t11100))
(.right true 76250000000000000000000000
(.stop 63 t11124 t11099)
(.stop 95 t11124 t11100)))))
(.right false 198750000000000000000000000
(.left true 132265625000000000000000000
(.stop 95 t10828 t10705)
(.right true 76250000000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t11123 t11101)
(.stop 95 t11124 t11101))
(.left false 875000000000000000000000000
(.stop 95 t11123 t11102)
(.stop 95 t11124 t11102))))
(.left true 132265625000000000000000000
(.stop 95 t10828 t10706)
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 63 t10830 t10707)
(.stop 95 t10830 t10708))
(.left false 875000000000000000000000000
(.right true 76250000000000000000000000
(.stop 63 t10832 t10707)
(.stop 95 t10832 t10708))
(.stop 127 t10833 t10706))))))
(.right false 397500000000000000000000000
(.left true 132265625000000000000000000
(.right false 331250000000000000000000000
(.stop 95 t10828 t10713)
(.stop 95 t10828 t10715))
(.right false 331250000000000000000000000
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 63 t10830 t10719)
(.stop 95 t10830 t10720))
(.left false 875000000000000000000000000
(.right true 76250000000000000000000000
(.stop 63 t10832 t10719)
(.stop 95 t10832 t10720))
(.stop 127 t10833 t10713)))
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 63 t10830 t10721)
(.stop 95 t10830 t10722))
(.left false 875000000000000000000000000
(.stop 127 t10832 t10715)
(.stop 127 t10833 t10715)))))
(.left true 132265625000000000000000000
(.right true 76250000000000000000000000
(.stop 63 t10828 t10724)
(.stop 95 t10828 t10725))
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 95 t10830 t10724)
(.left false 875000000000000000000000000
(.stop 95 t11125 t10725)
(.stop 95 t11126 t10725)))
(.left false 875000000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t10832 t10724)
(.stop 95 t10832 t10725))
(.right true 76250000000000000000000000
(.stop 95 t10833 t10724)
(.stop 95 t10833 t10725)))))))
(.left true 750390625000000000000000000
(.right false 265000000000000000000000000
(.right false 132500000000000000000000000
(.left false 875000000000000000000000000
(.left true 537910156250000000000000000
(.right false 66250000000000000000000000
(.stop 95 t10834 t11097)
(.right true 76250000000000000000000000
(.stop 95 t10834 t11099)
(.stop 95 t10834 t11100)))
(.right false 66250000000000000000000000
(.left true 639321289062500000000000000
(.stop 95 t10835 t11097)
(.stop 95 t10836 t11097))
(.right true 76250000000000000000000000
(.stop 127 t11127 t11099)
(.left true 639321289062500000000000000
(.stop 95 t10835 t11100)
(.stop 95 t10836 t11100)))))
(.left true 537910156250000000000000000
(.right false 66250000000000000000000000
(.stop 95 t10837 t11097)
(.right true 76250000000000000000000000
(.stop 95 t10837 t11099)
(.stop 95 t10837 t11100)))
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t11128 t11129)
(.left false 937500000000000000000000000
(.stop 95 t11130 t11131)
(.stop 95 t11132 t11131)))
(.right true 76250000000000000000000000
(.stop 159 t11128 t11099)
(.left false 937500000000000000000000000
(.stop 95 t11130 t11100)
(.stop 95 t11132 t11100))))))
(.left false 875000000000000000000000000
(.left true 537910156250000000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t10834 t11101)
(.stop 95 t10834 t11102))
(.right true 76250000000000000000000000
(.stop 95 t10834 t10707)
(.stop 127 t10834 t10708)))
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.left true 639321289062500000000000000
(.stop 95 t10835 t11101)
(.stop 95 t10836 t11101))
(.left true 639321289062500000000000000
(.stop 95 t10835 t11102)
(.stop 95 t10836 t11102)))
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.stop 95 t10835 t10707)
(.stop 95 t10835 t10708))
(.right true 76250000000000000000000000
(.stop 95 t10836 t10707)
(.stop 127 t10836 t10708)))))
(.left true 537910156250000000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t10837 t11101)
(.stop 95 t10837 t11102))
(.right true 76250000000000000000000000
(.stop 95 t10837 t10707)
(.stop 127 t10837 t10708)))
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.left true 639321289062500000000000000
(.stop 95 t10838 t11101)
(.stop 95 t10839 t11101))
(.left true 639321289062500000000000000
(.stop 95 t10838 t11102)
(.stop 127 t10839 t11102)))
(.right true 76250000000000000000000000
(.left true 639321289062500000000000000
(.stop 95 t10838 t10707)
(.stop 95 t10839 t10707))
(.left true 639321289062500000000000000
(.stop 95 t10838 t10708)
(.stop 159 t10839 t10708)))))))
(.right false 397500000000000000000000000
(.left false 875000000000000000000000000
(.left true 537910156250000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t10834 t10719)
(.stop 127 t10834 t10720))
(.right true 76250000000000000000000000
(.stop 95 t10834 t10721)
(.left true 446157226562500000000000000
(.stop 95 t11133 t10722)
(.stop 95 t11134 t10722))))
(.right false 331250000000000000000000000
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.stop 95 t10835 t10719)
(.stop 95 t10835 t10720))
(.left false 812500000000000000000000000
(.stop 95 t11135 t10713)
(.stop 95 t11136 t10713)))
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.stop 95 t10835 t10721)
(.stop 95 t10835 t10722))
(.left false 812500000000000000000000000
(.stop 95 t11135 t10715)
(.stop 127 t11136 t10715)))))
(.left true 537910156250000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t10837 t10719)
(.stop 127 t10837 t10720))
(.right true 76250000000000000000000000
(.stop 95 t10837 t10721)
(.stop 127 t10837 t10722)))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 639321289062500000000000000
(.stop 95 t10838 t10719)
(.stop 127 t10839 t10719))
(.left true 639321289062500000000000000
(.stop 127 t10838 t10720)
(.left false 937500000000000000000000000
(.stop 95 t11137 t10720)
(.stop 95 t11138 t10720))))
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.stop 95 t10838 t10721)
(.stop 127 t10838 t10722))
(.right true 76250000000000000000000000
(.stop 127 t10839 t10721)
(.left false 937500000000000000000000000
(.stop 95 t11137 t10722)
(.stop 95 t11138 t10722)))))))
(.left false 875000000000000000000000000
(.left true 537910156250000000000000000
(.left true 446157226562500000000000000
(.stop 127 t11133 t10716)
(.right true 76250000000000000000000000
(.stop 95 t11134 t10724)
(.stop 127 t11134 t10725)))
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.stop 95 t10835 t10724)
(.left false 812500000000000000000000000
(.stop 95 t11139 t10725)
(.stop 95 t11140 t10725)))
(.left false 812500000000000000000000000
(.stop 159 t11135 t10716)
(.right true 76250000000000000000000000
(.stop 95 t11136 t10724)
(.stop 127 t11136 t10725)))))
(.left true 537910156250000000000000000
(.right true 76250000000000000000000000
(.stop 95 t10837 t10724)
(.left true 446157226562500000000000000
(.stop 95 t11141 t10725)
(.stop 127 t11142 t10725)))
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.stop 95 t10838 t10724)
(.left false 937500000000000000000000000
(.stop 95 t11143 t10725)
(.stop 95 t11144 t10725)))
(.right true 76250000000000000000000000
(.stop 159 t10839 t10724)
(.left false 937500000000000000000000000
(.stop 127 t11137 t10725)
(.stop 127 t11138 t10725))))))))
(.left false 875000000000000000000000000
(.right false 265000000000000000000000000
(.left true 1001503906250000000000000000
(.right false 132500000000000000000000000
(.left false 812500000000000000000000000
(.left true 871118164062500000000000000
(.right false 66250000000000000000000000
(.stop 95 t10842 t11097)
(.stop 95 t10842 t11098))
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t10843 t11129)
(.stop 95 t10843 t11131))
(.right true 76250000000000000000000000
(.stop 95 t10843 t11099)
(.stop 95 t10843 t11100))))
(.left true 871118164062500000000000000
(.right false 66250000000000000000000000
(.stop 95 t10844 t11097)
(.stop 127 t10844 t11098))
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t11145 t11129)
(.stop 95 t11145 t11131))
(.right true 76250000000000000000000000
(.stop 127 t11145 t11099)
(.stop 95 t11145 t11100)))))
(.right false 198750000000000000000000000
(.left true 871118164062500000000000000
(.left false 812500000000000000000000000
(.stop 127 t10842 t10705)
(.right true 76250000000000000000000000
(.stop 95 t10844 t11101)
(.stop 95 t10844 t11102)))
(.left false 812500000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t10843 t11101)
(.stop 95 t10843 t11102))
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.stop 95 t10845 t11101)
(.stop 127 t10846 t11101))
(.stop 127 t11145 t11102))))
(.left true 871118164062500000000000000
(.left false 812500000000000000000000000
(.stop 127 t10842 t10706)
(.right true 76250000000000000000000000
(.stop 95 t10844 t10707)
(.stop 95 t10844 t10708)))
(.left false 812500000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t10843 t10707)
(.stop 95 t10843 t10708))
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.stop 95 t10845 t10707)
(.stop 127 t10846 t10707))
(.stop 127 t11145 t10708))))))
(.right false 132500000000000000000000000
(.left false 812500000000000000000000000
(.left true 1141547851562500000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t11146 t11129)
(.stop 63 t11146 t11131))
(.right true 76250000000000000000000000
(.stop 127 t11146 t11099)
(.stop 63 t11146 t11100)))
(.right false 66250000000000000000000000
(.left true 1215191650390625000000000000
(.stop 95 t10851 t11097)
(.stop 95 t10852 t11097))
(.left true 1215191650390625000000000000
(.right true 76250000000000000000000000
(.stop 95 t10851 t11099)
(.stop 63 t10851 t11100))
(.stop 95 t10852 t11098))))
(.left true 1141547851562500000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.left true 1070318603515625000000000000
(.stop 95 t11147 t11129)
(.stop 127 t11148 t11129))
(.stop 95 t11149 t11131))
(.right true 76250000000000000000000000
(.left true 1070318603515625000000000000
(.stop 127 t11147 t11099)
(.left false 843750000000000000000000000
(.stop 95 t10857 t11099)
(.stop 95 t10858 t11099)))
(.stop 95 t11149 t11100)))
(.right false 66250000000000000000000000
(.left true 1215191650390625000000000000
(.left false 843750000000000000000000000
(.stop 95 t10859 t11097)
(.right true 76250000000000000000000000
(.stop 95 t10860 t11129)
(.stop 63 t10860 t11131)))
(.left false 843750000000000000000000000
(.stop 95 t10861 t11097)
(.stop 127 t10862 t11097)))
(.right true 76250000000000000000000000
(.left true 1215191650390625000000000000
(.left false 843750000000000000000000000
(.stop 95 t10859 t11099)
(.stop 95 t10860 t11099))
(.stop 159 t11150 t11099))
(.stop 95 t11151 t11100)))))
(.left false 812500000000000000000000000
(.left true 1141547851562500000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.left true 1070318603515625000000000000
(.stop 95 t10849 t11101)
(.stop 95 t10850 t11101))
(.stop 95 t11146 t11102))
(.right true 76250000000000000000000000
(.left true 1070318603515625000000000000
(.stop 127 t10849 t10707)
(.stop 127 t10850 t10707))
(.stop 95 t11146 t10708)))
(.right false 198750000000000000000000000
(.left true 1215191650390625000000000000
(.right true 76250000000000000000000000
(.stop 95 t10851 t11101)
(.stop 63 t10851 t11102))
(.stop 127 t10852 t10705))
(.left true 1215191650390625000000000000
(.right true 76250000000000000000000000
(.stop 127 t10851 t10707)
(.stop 63 t10851 t10708))
(.left false 781250000000000000000000000
(.stop 95 t10867 t10706)
(.stop 95 t10868 t10706)))))
(.left true 1141547851562500000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.left true 1070318603515625000000000000
(.stop 159 t11147 t11101)
(.left false 843750000000000000000000000
(.stop 95 t10857 t11101)
(.stop 127 t10858 t11101)))
(.stop 127 t11149 t11102))
(.right true 76250000000000000000000000
(.left true 1070318603515625000000000000
(.stop 191 t11147 t10707)
(.left false 843750000000000000000000000
(.stop 127 t10857 t10707)
(.stop 127 t10858 t10707)))
(.stop 159 t11149 t10708)))
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.left true 1215191650390625000000000000
(.left false 843750000000000000000000000
(.stop 95 t10859 t11101)
(.stop 127 t10860 t11101))
(.left false 843750000000000000000000000
(.stop 95 t10861 t11101)
(.stop 95 t10862 t11101)))
(.stop 95 t11151 t11102))
(.right true 76250000000000000000000000
(.left true 1215191650390625000000000000
(.left false 843750000000000000000000000
(.stop 95 t10859 t10707)
(.stop 127 t10860 t10707))
(.left false 843750000000000000000000000
(.stop 95 t10861 t10707)
(.stop 127 t10862 t10707)))
(.stop 127 t11151 t10708)))))))
(.left true 1001503906250000000000000000
(.right false 397500000000000000000000000
(.left true 871118164062500000000000000
(.left false 812500000000000000000000000
(.right false 331250000000000000000000000
(.stop 127 t10842 t10713)
(.stop 127 t10842 t10715))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t10844 t10719)
(.stop 95 t10844 t10720))
(.right true 76250000000000000000000000
(.stop 127 t10844 t10721)
(.stop 127 t10844 t10722))))
(.left false 812500000000000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 159 t10843 t10719)
(.stop 127 t10843 t10720))
(.right true 76250000000000000000000000
(.stop 191 t10843 t10721)
(.stop 127 t10843 t10722)))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.stop 95 t10845 t10719)
(.stop 127 t10846 t10719))
(.stop 159 t11145 t10720))
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.stop 127 t10845 t10721)
(.stop 159 t10846 t10721))
(.stop 159 t11145 t10722)))))
(.left true 871118164062500000000000000
(.left false 812500000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t10842 t10724)
(.stop 127 t10842 t10725))
(.right true 76250000000000000000000000
(.stop 127 t10844 t10724)
(.stop 159 t10844 t10725)))
(.left false 812500000000000000000000000
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.stop 127 t10847 t10724)
(.stop 159 t10848 t10724))
(.left true 935103759765625000000000000
(.stop 127 t10847 t10725)
(.stop 127 t10848 t10725)))
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.stop 127 t10845 t10724)
(.stop 255 t10846 t10724))
(.left true 935103759765625000000000000
(.stop 127 t10845 t10725)
(.stop 191 t10846 t10725))))))
(.right false 397500000000000000000000000
(.left false 812500000000000000000000000
(.left true 1141547851562500000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 1070318603515625000000000000
(.stop 127 t10849 t10719)
(.stop 127 t10850 t10719))
(.stop 95 t11146 t10720))
(.left true 1070318603515625000000000000
(.right true 76250000000000000000000000
(.stop 127 t10849 t10721)
(.stop 95 t10849 t10722))
(.right true 76250000000000000000000000
(.stop 159 t10850 t10721)
(.stop 95 t10850 t10722))))
(.right false 331250000000000000000000000
(.left true 1215191650390625000000000000
(.left false 781250000000000000000000000
(.stop 95 t10853 t10713)
(.stop 127 t10854 t10713))
(.left false 781250000000000000000000000
(.stop 95 t10867 t10713)
(.stop 95 t10868 t10713)))
(.left true 1215191650390625000000000000
(.left false 781250000000000000000000000
(.stop 95 t10853 t10715)
(.stop 127 t10854 t10715))
(.left false 781250000000000000000000000
(.stop 95 t10867 t10715)
(.stop 95 t10868 t10715)))))
(.left true 1141547851562500000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 1070318603515625000000000000
(.stop 255 t11147 t10719)
(.left false 843750000000000000000000000
(.stop 127 t10857 t10719)
(.stop 159 t10858 t10719)))
(.left true 1070318603515625000000000000
(.stop 127 t11147 t10720)
(.stop 95 t11148 t10720)))
(.right true 76250000000000000000000000
(.left true 1070318603515625000000000000
(.left false 843750000000000000000000000
(.stop 127 t10855 t10721)
(.stop 159 t10856 t10721))
(.left false 843750000000000000000000000
(.stop 127 t10857 t10721)
(.stop 159 t10858 t10721)))
(.left true 1070318603515625000000000000
(.stop 127 t11147 t10722)
(.stop 127 t11148 t10722))))
(.right false 331250000000000000000000000
(.left true 1215191650390625000000000000
(.right true 76250000000000000000000000
(.left false 843750000000000000000000000
(.stop 127 t10859 t10719)
(.stop 127 t10860 t10719))
(.stop 95 t11152 t10720))
(.left false 843750000000000000000000000
(.stop 127 t10861 t10713)
(.right true 76250000000000000000000000
(.stop 127 t10862 t10719)
(.stop 63 t10862 t10720))))
(.left true 1215191650390625000000000000
(.left false 843750000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t10859 t10721)
(.stop 95 t10859 t10722))
(.right true 76250000000000000000000000
(.stop 159 t10860 t10721)
(.stop 95 t10860 t10722)))
(.left false 843750000000000000000000000
(.stop 159 t10861 t10715)
(.right true 76250000000000000000000000
(.stop 127 t10862 t10721)
(.stop 63 t10862 t10722)))))))
(.left false 812500000000000000000000000
(.left true 1141547851562500000000000000
(.left true 1070318603515625000000000000
(.right true 76250000000000000000000000
(.left false 781250000000000000000000000
(.stop 127 t10865 t10724)
(.stop 127 t10866 t10724))
(.stop 127 t10849 t10725))
(.right true 76250000000000000000000000
(.left false 781250000000000000000000000
(.stop 127 t10863 t10724)
(.stop 127 t10864 t10724))
(.stop 127 t10850 t10725)))
(.left true 1215191650390625000000000000
(.left false 781250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t10853 t10724)
(.stop 63 t10853 t10725))
(.right true 76250000000000000000000000
(.stop 127 t10854 t10724)
(.stop 95 t10854 t10725)))
(.left false 781250000000000000000000000
(.stop 127 t10867 t10716)
(.right true 76250000000000000000000000
(.stop 95 t10868 t10724)
(.stop 63 t10868 t10725)))))
(.left true 1141547851562500000000000000
(.right true 76250000000000000000000000
(.left true 1070318603515625000000000000
(.left false 843750000000000000000000000
(.stop 191 t10855 t10724)
(.stop 255 t10856 t10724))
(.left false 843750000000000000000000000
(.stop 255 t10857 t10724)
(.right false 463750000000000000000000000
(.stop 191 t10858 t11153)
(.stop 255 t10858 t11154))))
(.left true 1070318603515625000000000000
(.right false 463750000000000000000000000
(.stop 127 t11147 t11155)
(.stop 127 t11147 t11156))
(.left false 843750000000000000000000000
(.stop 127 t10857 t10725)
(.stop 127 t10858 t10725))))
(.left true 1215191650390625000000000000
(.left false 843750000000000000000000000
(.right true 76250000000000000000000000
(.stop 191 t10859 t10724)
(.stop 95 t10859 t10725))
(.right true 76250000000000000000000000
(.right false 463750000000000000000000000
(.stop 159 t10860 t11153)
(.stop 191 t10860 t11154))
(.stop 127 t10860 t10725)))
(.left false 843750000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t10861 t10724)
(.stop 95 t10861 t10725))
(.right true 76250000000000000000000000
(.stop 359 t10862 t10724)
(.stop 95 t10862 t10725)))))))))
(.right false 265000000000000000000000000
(.left true 1001503906250000000000000000
(.right false 132500000000000000000000000
(.left false 937500000000000000000000000
(.left true 871118164062500000000000000
(.right false 66250000000000000000000000
(.stop 95 t10875 t11097)
(.stop 159 t10875 t11098))
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t10876 t11129)
(.stop 95 t10876 t11131))
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.stop 95 t10883 t11099)
(.stop 127 t10884 t11099))
(.stop 127 t10876 t11100))))
(.right false 66250000000000000000000000
(.left true 871118164062500000000000000
(.stop 95 t10879 t11097)
(.right true 76250000000000000000000000
(.stop 159 t10880 t11129)
(.stop 95 t10880 t11131)))
(.left true 871118164062500000000000000
(.right true 76250000000000000000000000
(.stop 95 t10879 t11099)
(.stop 95 t10879 t11100))
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.stop 95 t10881 t11099)
(.stop 127 t10882 t11099))
(.stop 191 t10880 t11100)))))
(.right false 198750000000000000000000000
(.left false 937500000000000000000000000
(.left true 871118164062500000000000000
(.right true 76250000000000000000000000
(.stop 95 t10875 t11101)
(.stop 95 t10875 t11102))
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.stop 95 t10883 t11101)
(.stop 127 t10884 t11101))
(.right true 102812500000000000000000000
(.stop 95 t10876 t11157)
(.stop 95 t10876 t11158))))
(.left true 871118164062500000000000000
(.right true 76250000000000000000000000
(.stop 95 t10879 t11101)
(.stop 95 t10879 t11102))
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.stop 95 t10881 t11101)
(.stop 159 t10882 t11101))
(.right true 102812500000000000000000000
(.stop 127 t10880 t11157)
(.stop 95 t10880 t11158)))))
(.left true 871118164062500000000000000
(.left false 937500000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t10875 t10707)
(.stop 95 t10875 t10708))
(.right true 76250000000000000000000000
(.stop 127 t10879 t10707)
(.stop 95 t10879 t10708)))
(.left false 937500000000000000000000000
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.stop 127 t10883 t10707)
(.stop 159 t10884 t10707))
(.right true 102812500000000000000000000
(.stop 127 t10876 t11159)
(.stop 95 t10876 t11160)))
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.stop 127 t10881 t10707)
(.stop 159 t10882 t10707))
(.right true 102812500000000000000000000
(.stop 159 t10880 t11159)
(.stop 95 t10880 t11160)))))))
(.right false 132500000000000000000000000
(.left false 937500000000000000000000000
(.left true 1141547851562500000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.left true 1070318603515625000000000000
(.stop 127 t11161 t11129)
(.left false 906250000000000000000000000
(.stop 95 t10891 t11129)
(.stop 127 t10892 t11129)))
(.stop 127 t11162 t11131))
(.right true 76250000000000000000000000
(.left true 1070318603515625000000000000
(.left false 906250000000000000000000000
(.stop 127 t10889 t11099)
(.stop 127 t10890 t11099))
(.left false 906250000000000000000000000
(.stop 127 t10891 t11099)
(.stop 159 t10892 t11099)))
(.left true 1070318603515625000000000000
(.stop 95 t11161 t11100)
(.stop 95 t11163 t11100))))
(.right false 66250000000000000000000000
(.left false 906250000000000000000000000
(.left true 1215191650390625000000000000
(.right true 76250000000000000000000000
(.stop 95 t10893 t11129)
(.stop 63 t10893 t11131))
(.right true 76250000000000000000000000
(.stop 95 t10894 t11129)
(.stop 63 t10894 t11131)))
(.left true 1215191650390625000000000000
(.right true 76250000000000000000000000
(.stop 127 t10895 t11129)
(.stop 63 t10895 t11131))
(.right true 76250000000000000000000000
(.stop 127 t10896 t11129)
(.stop 63 t10896 t11131))))
(.right true 76250000000000000000000000
(.left false 906250000000000000000000000
(.left true 1215191650390625000000000000
(.stop 127 t10893 t11099)
(.stop 127 t10894 t11099))
(.left true 1215191650390625000000000000
(.stop 191 t10895 t11099)
(.stop 159 t10896 t11099)))
(.left false 906250000000000000000000000
(.stop 95 t11164 t11100)
(.stop 95 t11165 t11100)))))
(.left true 1141547851562500000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.left false 968750000000000000000000000
(.left true 1070318603515625000000000000
(.stop 127 t10899 t11129)
(.stop 127 t10900 t11129))
(.left true 1070318603515625000000000000
(.stop 127 t10903 t11129)
(.left true 1105631408691406250000000000
(.stop 127 t10912 t11129)
(.stop 127 t10913 t11129))))
(.left false 968750000000000000000000000
(.stop 95 t11166 t11131)
(.stop 95 t11167 t11131)))
(.right true 76250000000000000000000000
(.left false 968750000000000000000000000
(.left true 1070318603515625000000000000
(.stop 127 t10899 t11099)
(.right false 99375000000000000000000000
(.stop 127 t10900 t11168)
(.stop 159 t10900 t11169)))
(.left true 1070318603515625000000000000
(.stop 127 t10903 t11099)
(.right false 99375000000000000000000000
(.stop 159 t10904 t11168)
(.stop 191 t10904 t11169))))
(.left false 968750000000000000000000000
(.stop 127 t11166 t11100)
(.left true 1070318603515625000000000000
(.stop 95 t10903 t11100)
(.stop 95 t10904 t11100)))))
(.right false 66250000000000000000000000
(.left false 968750000000000000000000000
(.right true 76250000000000000000000000
(.left true 1215191650390625000000000000
(.left true 1178067932128906250000000000
(.stop 127 t10917 t11129)
(.stop 127 t10918 t11129))
(.left true 1252919006347656250000000000
(.stop 127 t10920 t11129)
(.stop 127 t10921 t11129)))
(.stop 95 t11170 t11131))
(.right true 76250000000000000000000000
(.left true 1215191650390625000000000000
(.left true 1178067932128906250000000000
(.stop 159 t10922 t11129)
(.left false 984375000000000000000000000
(.stop 127 t10924 t11129)
(.stop 127 t10925 t11129)))
(.left false 984375000000000000000000000
(.stop 127 t10926 t11129)
(.left true 1252919006347656250000000000
(.stop 127 t10929 t11129)
(.stop 127 t10931 t11129))))
(.stop 95 t11171 t11131)))
(.right true 76250000000000000000000000
(.left false 968750000000000000000000000
(.left true 1215191650390625000000000000
(.right false 99375000000000000000000000
(.stop 159 t10916 t11168)
(.stop 319 t10916 t11169))
(.left true 1252919006347656250000000000
(.right false 99375000000000000000000000
(.stop 127 t10920 t11168)
(.stop 127 t10920 t11169))
(.stop 127 t10921 t11099)))
(.left true 1215191650390625000000000000
(.right false 99375000000000000000000000
(.left true 1178067932128906250000000000
(.stop 159 t10922 t11168)
(.stop 159 t10923 t11168))
(.left true 1178067932128906250000000000
(.stop 159 t10922 t11169)
(.stop 191 t10923 t11169)))
(.right false 99375000000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t10926 t11168)
(.stop 159 t10927 t11168))
(.left true 1252919006347656250000000000
(.stop 191 t10982 t11169)
(.stop 159 t10983 t11169)))))
(.left false 968750000000000000000000000
(.stop 95 t11170 t11100)
(.stop 127 t11171 t11100))))))
(.left false 937500000000000000000000000
(.left true 1141547851562500000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.left true 1070318603515625000000000000
(.left false 906250000000000000000000000
(.stop 127 t10889 t11101)
(.stop 127 t10890 t11101))
(.left false 906250000000000000000000000
(.stop 159 t10891 t11101)
(.right false 165625000000000000000000000
(.stop 159 t10892 t11172)
(.stop 159 t10892 t11173))))
(.left true 1070318603515625000000000000
(.stop 127 t11161 t11102)
(.stop 127 t11163 t11102)))
(.right true 76250000000000000000000000
(.left true 1070318603515625000000000000
(.left false 906250000000000000000000000
(.stop 127 t10889 t10707)
(.stop 159 t10890 t10707))
(.left false 906250000000000000000000000
(.stop 191 t10891 t10707)
(.left true 1105631408691406250000000000
(.stop 159 t10938 t10707)
(.stop 159 t10939 t10707))))
(.left true 1070318603515625000000000000
(.stop 127 t11161 t10708)
(.stop 127 t11163 t10708))))
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.left true 1215191650390625000000000000
(.left false 906250000000000000000000000
(.stop 127 t10893 t11101)
(.right false 165625000000000000000000000
(.stop 159 t10895 t11172)
(.stop 159 t10895 t11173)))
(.left false 906250000000000000000000000
(.stop 127 t10894 t11101)
(.right false 165625000000000000000000000
(.stop 127 t10896 t11172)
(.stop 159 t10896 t11173))))
(.left false 906250000000000000000000000
(.stop 95 t11164 t11102)
(.stop 95 t11165 t11102)))
(.right true 76250000000000000000000000
(.left true 1215191650390625000000000000
(.left false 906250000000000000000000000
(.stop 159 t10893 t10707)
(.left true 1178067932128906250000000000
(.stop 191 t10897 t10707)
(.stop 191 t10898 t10707)))
(.left false 906250000000000000000000000
(.stop 127 t10894 t10707)
(.left true 1252919006347656250000000000
(.stop 159 t10952 t10707)
(.stop 127 t10953 t10707))))
(.left false 906250000000000000000000000
(.stop 95 t11164 t10708)
(.stop 127 t11165 t10708)))))
(.left true 1141547851562500000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.left true 1070318603515625000000000000
(.left false 968750000000000000000000000
(.stop 159 t10899 t11101)
(.stop 159 t10903 t11101))
(.left false 968750000000000000000000000
(.right false 165625000000000000000000000
(.stop 159 t10900 t11172)
(.stop 191 t10900 t11173))
(.right false 165625000000000000000000000
(.stop 255 t10904 t11172)
(.stop 319 t10904 t11173))))
(.left false 968750000000000000000000000
(.left true 1070318603515625000000000000
(.stop 95 t10899 t11102)
(.stop 95 t10900 t11102))
(.right true 102812500000000000000000000
(.stop 127 t11167 t11157)
(.stop 63 t11167 t11158))))
(.right true 76250000000000000000000000
(.left true 1070318603515625000000000000
(.left false 968750000000000000000000000
(.stop 159 t10899 t10707)
(.stop 159 t10903 t10707))
(.left false 968750000000000000000000000
(.left true 1105631408691406250000000000
(.stop 159 t10910 t10707)
(.stop 255 t10911 t10707))
(.right false 231875000000000000000000000
(.left true 1105631408691406250000000000
(.stop 159 t10912 t11174)
(.stop 159 t10913 t11174))
(.left true 1105631408691406250000000000
(.stop 159 t10912 t11175)
(.stop 191 t10913 t11175)))))
(.left true 1070318603515625000000000000
(.right true 102812500000000000000000000
(.stop 127 t11176 t11159)
(.stop 95 t11176 t11160))
(.left false 968750000000000000000000000
(.stop 127 t10900 t10708)
(.stop 127 t10904 t10708)))))
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.left false 968750000000000000000000000
(.left true 1215191650390625000000000000
(.right false 165625000000000000000000000
(.left true 1178067932128906250000000000
(.stop 159 t10917 t11172)
(.stop 159 t10918 t11172))
(.left true 1178067932128906250000000000
(.stop 159 t10917 t11173)
(.stop 159 t10918 t11173)))
(.right false 165625000000000000000000000
(.left true 1252919006347656250000000000
(.stop 159 t10920 t11172)
(.stop 127 t10921 t11172))
(.left true 1252919006347656250000000000
(.stop 159 t10920 t11173)
(.stop 127 t10921 t11173))))
(.left true 1215191650390625000000000000
(.right false 165625000000000000000000000
(.left true 1178067932128906250000000000
(.stop 191 t10922 t11172)
(.stop 255 t10923 t11172))
(.left true 1178067932128906250000000000
(.stop 255 t10922 t11173)
(.left false 984375000000000000000000000
(.stop 159 t10924 t11173)
(.stop 159 t10925 t11173))))
(.right false 165625000000000000000000000
(.left true 1252919006347656250000000000
(.stop 255 t10982 t11172)
(.stop 191 t10983 t11172))
(.left true 1252919006347656250000000000
(.stop 359 t10982 t11173)
(.stop 255 t10983 t11173)))))
(.left false 968750000000000000000000000
(.stop 127 t11170 t11102)
(.left true 1215191650390625000000000000
(.stop 95 t11177 t11102)
(.stop 95 t11178 t11102))))
(.right true 76250000000000000000000000
(.left false 968750000000000000000000000
(.left true 1215191650390625000000000000
(.left true 1178067932128906250000000000
(.left false 953125000000000000000000000
(.stop 159 t10974 t10707)
(.stop 255 t10975 t10707))
(.left false 953125000000000000000000000
(.stop 159 t10976 t10707)
(.stop 191 t10977 t10707)))
(.left true 1252919006347656250000000000
(.left false 953125000000000000000000000
(.stop 159 t10980 t10707)
(.stop 191 t10981 t10707))
(.stop 255 t10921 t10707)))
(.left true 1215191650390625000000000000
(.left true 1178067932128906250000000000
(.right false 231875000000000000000000000
(.stop 255 t10922 t11174)
(.stop 319 t10922 t11175))
(.left false 984375000000000000000000000
(.stop 319 t10924 t10707)
(.right false 231875000000000000000000000
(.stop 191 t10925 t11174)
(.stop 191 t10925 t11175))))
(.left true 1252919006347656250000000000
(.left false 984375000000000000000000000
(.stop 255 t10928 t10707)
(.right false 231875000000000000000000000
(.stop 159 t10929 t11174)
(.stop 191 t10929 t11175)))
(.left false 984375000000000000000000000
(.stop 191 t10930 t10707)
(.stop 255 t10931 t10707)))))
(.left false 968750000000000000000000000
(.stop 159 t11170 t10708)
(.left true 1215191650390625000000000000
(.stop 127 t11177 t10708)
(.stop 95 t11178 t10708)))))))))
(.left true 1001503906250000000000000000
(.right false 397500000000000000000000000
(.left true 871118164062500000000000000
(.right false 331250000000000000000000000
(.left false 937500000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t10875 t10719)
(.stop 127 t10875 t10720))
(.right true 76250000000000000000000000
(.stop 127 t10879 t10719)
(.stop 127 t10879 t10720)))
(.left false 937500000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t10875 t10721)
(.stop 127 t10875 t10722))
(.right true 76250000000000000000000000
(.stop 127 t10879 t10721)
(.stop 127 t10879 t10722))))
(.left false 937500000000000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.stop 127 t10883 t10719)
(.stop 159 t10884 t10719))
(.right true 102812500000000000000000000
(.stop 127 t10876 t11179)
(.stop 95 t10876 t11180)))
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.stop 127 t10883 t10721)
(.stop 159 t10884 t10721))
(.left true 935103759765625000000000000
(.stop 127 t10883 t10722)
(.stop 127 t10884 t10722))))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.stop 127 t10881 t10719)
(.stop 191 t10882 t10719))
(.right true 102812500000000000000000000
(.stop 159 t10880 t11179)
(.stop 95 t10880 t11180)))
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.stop 127 t10881 t10721)
(.stop 191 t10882 t10721))
(.right true 102812500000000000000000000
(.stop 191 t10880 t11181)
(.stop 127 t10880 t11182))))))
(.left true 871118164062500000000000000
(.left false 937500000000000000000000000
(.right true 76250000000000000000000000
(.stop 159 t10875 t10724)
(.right false 463750000000000000000000000
(.stop 127 t10875 t11155)
(.stop 127 t10875 t11156)))
(.right true 76250000000000000000000000
(.stop 159 t10879 t10724)
(.right false 463750000000000000000000000
(.stop 127 t10879 t11155)
(.stop 127 t10879 t11156))))
(.left false 937500000000000000000000000
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.stop 159 t10883 t10724)
(.left false 906250000000000000000000000
(.stop 159 t10936 t10724)
(.stop 159 t10937 t10724)))
(.right false 463750000000000000000000000
(.left true 935103759765625000000000000
(.stop 127 t10883 t11155)
(.stop 127 t10884 t11155))
(.left true 935103759765625000000000000
(.stop 127 t10883 t11156)
(.stop 159 t10884 t11156))))
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.stop 159 t10881 t10724)
(.left false 968750000000000000000000000
(.stop 159 t10934 t10724)
(.stop 159 t10935 t10724)))
(.right false 463750000000000000000000000
(.left true 935103759765625000000000000
(.stop 127 t10881 t11155)
(.stop 159 t10882 t11155))
(.left true 935103759765625000000000000
(.stop 127 t10881 t11156)
(.stop 159 t10882 t11156)))))))
(.right false 397500000000000000000000000
(.left false 937500000000000000000000000
(.left true 1141547851562500000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 1070318603515625000000000000
(.left false 906250000000000000000000000
(.stop 159 t10889 t10719)
(.stop 159 t10890 t10719))
(.left false 906250000000000000000000000
(.stop 255 t10891 t10719)
(.left true 1105631408691406250000000000
(.stop 159 t10938 t10719)
(.stop 191 t10939 t10719))))
(.left true 1070318603515625000000000000
(.stop 159 t11161 t10720)
(.stop 159 t11163 t10720)))
(.right true 76250000000000000000000000
(.left true 1070318603515625000000000000
(.left false 906250000000000000000000000
(.stop 159 t10889 t10721)
(.stop 159 t10890 t10721))
(.left false 906250000000000000000000000
(.stop 255 t10891 t10721)
(.left true 1105631408691406250000000000
(.stop 159 t10938 t10721)
(.stop 255 t10939 t10721))))
(.left true 1070318603515625000000000000
(.stop 159 t11161 t10722)
(.stop 159 t11163 t10722))))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 1215191650390625000000000000
(.left false 906250000000000000000000000
(.stop 191 t10893 t10719)
(.left true 1178067932128906250000000000
(.stop 255 t10897 t10719)
(.stop 255 t10898 t10719)))
(.left false 906250000000000000000000000
(.stop 159 t10894 t10719)
(.left true 1252919006347656250000000000
(.stop 191 t10952 t10719)
(.stop 159 t10953 t10719))))
(.left true 1215191650390625000000000000
(.stop 127 t11183 t10720)
(.stop 127 t11184 t10720)))
(.left true 1215191650390625000000000000
(.right true 76250000000000000000000000
(.left false 906250000000000000000000000
(.stop 255 t10893 t10721)
(.left true 1178067932128906250000000000
(.stop 255 t10897 t10721)
(.stop 255 t10898 t10721)))
(.stop 127 t11183 t10722))
(.left false 906250000000000000000000000
(.right true 76250000000000000000000000
(.stop 191 t10894 t10721)
(.stop 95 t10894 t10722))
(.right true 76250000000000000000000000
(.left true 1252919006347656250000000000
(.stop 255 t10952 t10721)
(.stop 159 t10953 t10721))
(.stop 95 t10896 t10722))))))
(.left true 1141547851562500000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 1070318603515625000000000000
(.left false 968750000000000000000000000
(.stop 191 t10899 t10719)
(.stop 191 t10903 t10719))
(.left false 968750000000000000000000000
(.left true 1105631408691406250000000000
(.stop 191 t10910 t10719)
(.stop 255 t10911 t10719))
(.left true 1105631408691406250000000000
(.stop 191 t10912 t10719)
(.stop 359 t10913 t10719))))
(.left true 1070318603515625000000000000
(.right true 102812500000000000000000000
(.stop 127 t11176 t11179)
(.stop 95 t11176 t11180))
(.left false 968750000000000000000000000
(.stop 127 t10900 t10720)
(.stop 127 t10904 t10720))))
(.right true 76250000000000000000000000
(.left true 1070318603515625000000000000
(.left false 968750000000000000000000000
(.stop 191 t10899 t10721)
(.stop 255 t10903 t10721))
(.left false 968750000000000000000000000
(.left true 1105631408691406250000000000
(.stop 191 t10910 t10721)
(.stop 255 t10911 t10721))
(.left true 1105631408691406250000000000
(.stop 255 t10912 t10721)
(.stop 319 t10913 t10721))))
(.left true 1070318603515625000000000000
(.left false 968750000000000000000000000
(.stop 127 t10899 t10722)
(.stop 127 t10903 t10722))
(.left false 968750000000000000000000000
(.stop 127 t10900 t10722)
(.stop 127 t10904 t10722)))))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 1215191650390625000000000000
(.left false 968750000000000000000000000
(.left true 1178067932128906250000000000
(.left false 953125000000000000000000000
(.stop 191 t10974 t10719)
(.stop 255 t10975 t10719))
(.left false 953125000000000000000000000
(.stop 191 t10976 t10719)
(.stop 255 t10977 t10719)))
(.left true 1178067932128906250000000000
(.left false 984375000000000000000000000
(.stop 255 t10932 t10719)
(.stop 319 t10933 t10719))
(.left false 984375000000000000000000000
(.stop 255 t10924 t10719)
(.stop 359 t10925 t10719))))
(.left false 968750000000000000000000000
(.left true 1252919006347656250000000000
(.left false 953125000000000000000000000
(.stop 159 t10980 t10719)
(.stop 191 t10981 t10719))
(.stop 255 t10921 t10719))
(.left true 1252919006347656250000000000
(.left false 984375000000000000000000000
(.stop 255 t10928 t10719)
(.stop 319 t10929 t10719))
(.left false 984375000000000000000000000
(.stop 191 t10930 t10719)
(.stop 255 t10931 t10719)))))
(.left false 968750000000000000000000000
(.stop 159 t11170 t10720)
(.left true 1215191650390625000000000000
(.stop 127 t11177 t10720)
(.stop 95 t11178 t10720))))
(.right true 76250000000000000000000000
(.left true 1215191650390625000000000000
(.left false 968750000000000000000000000
(.left true 1178067932128906250000000000
(.left false 953125000000000000000000000
(.stop 255 t10974 t10721)
(.stop 255 t10975 t10721))
(.left false 953125000000000000000000000
(.stop 191 t10976 t10721)
(.stop 255 t10977 t10721)))
(.left true 1178067932128906250000000000
(.left false 984375000000000000000000000
(.stop 255 t10932 t10721)
(.stop 319 t10933 t10721))
(.left false 984375000000000000000000000
(.stop 255 t10924 t10721)
(.stop 319 t10925 t10721))))
(.left false 968750000000000000000000000
(.left true 1252919006347656250000000000
(.left false 953125000000000000000000000
(.stop 191 t10980 t10721)
(.stop 255 t10981 t10721))
(.stop 255 t10921 t10721))
(.left true 1252919006347656250000000000
(.left false 984375000000000000000000000
(.stop 255 t10928 t10721)
(.stop 319 t10929 t10721))
(.left false 984375000000000000000000000
(.stop 191 t10930 t10721)
(.stop 255 t10931 t10721)))))
(.left false 968750000000000000000000000
(.stop 159 t11170 t10722)
(.left true 1215191650390625000000000000
(.stop 127 t11177 t10722)
(.stop 127 t11178 t10722)))))))
(.left false 937500000000000000000000000
(.left true 1141547851562500000000000000
(.right true 76250000000000000000000000
(.left true 1070318603515625000000000000
(.left false 906250000000000000000000000
(.right false 463750000000000000000000000
(.stop 159 t10889 t11153)
(.stop 191 t10889 t11154))
(.right false 463750000000000000000000000
(.stop 191 t10890 t11153)
(.stop 255 t10890 t11154)))
(.left false 906250000000000000000000000
(.right false 463750000000000000000000000
(.stop 319 t10891 t11153)
(.left true 1105631408691406250000000000
(.stop 191 t10946 t11154)
(.stop 191 t10947 t11154)))
(.right false 463750000000000000000000000
(.left true 1105631408691406250000000000
(.stop 191 t10938 t11153)
(.stop 255 t10939 t11153))
(.left true 1105631408691406250000000000
(.stop 191 t10938 t11154)
(.stop 255 t10939 t11154)))))
(.left true 1070318603515625000000000000
(.right false 463750000000000000000000000
(.stop 159 t11161 t11155)
(.stop 159 t11161 t11156))
(.left false 906250000000000000000000000
(.stop 127 t10891 t10725)
(.stop 191 t10892 t10725))))
(.left true 1215191650390625000000000000
(.right true 76250000000000000000000000
(.left false 906250000000000000000000000
(.right false 463750000000000000000000000
(.stop 255 t10893 t11153)
(.left true 1178067932128906250000000000
(.stop 255 t10954 t11154)
(.stop 191 t10955 t11154)))
(.right false 463750000000000000000000000
(.left true 1178067932128906250000000000
(.stop 319 t10897 t11153)
(.stop 255 t10898 t11153))
(.left true 1178067932128906250000000000
(.stop 319 t10897 t11154)
(.stop 319 t10898 t11154))))
(.left false 906250000000000000000000000
(.stop 127 t10893 t10725)
(.stop 127 t10895 t10725)))
(.left false 906250000000000000000000000
(.right true 76250000000000000000000000
(.right false 463750000000000000000000000
(.stop 255 t10894 t11153)
(.stop 319 t10894 t11154))
(.stop 95 t10894 t10725))
(.right true 76250000000000000000000000
(.right false 463750000000000000000000000
(.left true 1252919006347656250000000000
(.stop 255 t10952 t11153)
(.stop 191 t10953 t11153))
(.left true 1252919006347656250000000000
(.stop 319 t10952 t11154)
(.stop 191 t10953 t11154)))
(.stop 127 t10896 t10725)))))
(.left true 1141547851562500000000000000
(.right true 76250000000000000000000000
(.left true 1070318603515625000000000000
(.left false 968750000000000000000000000
(.right false 463750000000000000000000000
(.stop 255 t10899 t11153)
(.stop 255 t10899 t11154))
(.right false 463750000000000000000000000
(.stop 255 t10903 t11153)
(.stop 255 t10903 t11154)))
(.left false 968750000000000000000000000
(.right false 463750000000000000000000000
(.left true 1105631408691406250000000000
(.stop 255 t10910 t11153)
(.stop 319 t10911 t11153))
(.left true 1105631408691406250000000000
(.stop 255 t10910 t11154)
(.stop 319 t10911 t11154)))
(.right false 463750000000000000000000000
(.left true 1105631408691406250000000000
(.stop 255 t10912 t11153)
(.stop 359 t10913 t11153))
(.left true 1105631408691406250000000000
(.stop 255 t10912 t11154)
(.left false 984375000000000000000000000
(.stop 255 t10966 t11154)
(.stop 255 t10967 t11154))))))
(.left true 1070318603515625000000000000
(.right false 463750000000000000000000000
(.stop 255 t11176 t11155)
(.stop 255 t11176 t11156))
(.left false 968750000000000000000000000
(.right false 463750000000000000000000000
(.stop 127 t10900 t11155)
(.stop 127 t10900 t11156))
(.right false 463750000000000000000000000
(.stop 127 t10904 t11155)
(.stop 127 t10904 t11156)))))
(.right true 76250000000000000000000000
(.left true 1215191650390625000000000000
(.left false 968750000000000000000000000
(.right false 463750000000000000000000000
(.left true 1178067932128906250000000000
(.left false 953125000000000000000000000
(.stop 255 t10974 t11153)
(.stop 255 t10975 t11153))
(.left false 953125000000000000000000000
(.stop 255 t10976 t11153)
(.stop 255 t10977 t11153)))
(.left true 1178067932128906250000000000
(.left false 953125000000000000000000000
(.stop 255 t10974 t11154)
(.stop 255 t10975 t11154))
(.left false 953125000000000000000000000
(.stop 255 t10976 t11154)
(.stop 255 t10977 t11154))))
(.right false 463750000000000000000000000
(.left true 1178067932128906250000000000
(.left false 984375000000000000000000000
(.stop 255 t10932 t11153)
(.stop 319 t10933 t11153))
(.left false 984375000000000000000000000
(.stop 319 t10924 t11153)
(.stop 319 t10925 t11153)))
(.left true 1178067932128906250000000000
(.left false 984375000000000000000000000
(.stop 319 t10932 t11154)
(.stop 319 t10933 t11154))
(.left false 984375000000000000000000000
(.stop 319 t10924 t11154)
(.stop 319 t10925 t11154)))))
(.left false 968750000000000000000000000
(.right false 463750000000000000000000000
(.left true 1252919006347656250000000000
(.left false 953125000000000000000000000
(.stop 191 t10980 t11153)
(.stop 255 t10981 t11153))
(.stop 319 t10921 t11153))
(.left true 1252919006347656250000000000
(.left false 953125000000000000000000000
(.stop 255 t10980 t11154)
(.stop 255 t10981 t11154))
(.stop 319 t10921 t11154)))
(.right false 463750000000000000000000000
(.left true 1252919006347656250000000000
(.left false 984375000000000000000000000
(.stop 255 t10928 t11153)
(.stop 319 t10929 t11153))
(.left false 984375000000000000000000000
(.stop 255 t10930 t11153)
(.stop 255 t10931 t11153)))
(.left true 1252919006347656250000000000
(.left false 984375000000000000000000000
(.stop 319 t10928 t11154)
(.stop 319 t10929 t11154))
(.left false 984375000000000000000000000
(.stop 255 t10930 t11154)
(.stop 255 t10931 t11154))))))
(.left true 1215191650390625000000000000
(.left false 968750000000000000000000000
(.stop 159 t10916 t10725)
(.right false 463750000000000000000000000
(.stop 127 t11177 t11155)
(.stop 127 t11177 t11156)))
(.left false 968750000000000000000000000
(.stop 127 t10919 t10725)
(.stop 127 t11178 t10725)))))))))))))
(.left false 750000000000000000000000000
(.left true 2836562500000000000000000000
(.left true 1986640625000000000000000000
(.left false 625000000000000000000000000
(.left true 1619628906250000000000000000
(.right false 265000000000000000000000000
(.left false 562500000000000000000000000
(.stop 47 t11185 t11069)
(.stop 95 t10988 t11069))
(.left false 562500000000000000000000000
(.stop 63 t11185 t11070)
(.left true 1450610351562500000000000000
(.stop 63 t11186 t11070)
(.stop 47 t11187 t11070))))
(.right false 265000000000000000000000000
(.stop 47 t10989 t11069)
(.stop 47 t10989 t11070)))
(.left true 1619628906250000000000000000
(.right false 265000000000000000000000000
(.left false 687500000000000000000000000
(.left true 1450610351562500000000000000
(.stop 63 t10990 t11069)
(.stop 47 t10991 t11069))
(.left true 1450610351562500000000000000
(.right false 132500000000000000000000000
(.stop 63 t10992 t10704)
(.stop 95 t10992 t11064))
(.stop 47 t10993 t11069)))
(.left false 687500000000000000000000000
(.left true 1450610351562500000000000000
(.right false 397500000000000000000000000
(.stop 47 t10990 t10710)
(.stop 63 t10990 t10716))
(.stop 47 t10991 t11070))
(.left true 1450610351562500000000000000
(.right false 397500000000000000000000000
(.stop 95 t10992 t10710)
(.stop 95 t10992 t10716))
(.stop 63 t10993 t11070))))
(.right false 265000000000000000000000000
(.left false 687500000000000000000000000
(.stop 47 t10994 t11069)
(.stop 47 t10995 t11069))
(.left false 687500000000000000000000000
(.stop 47 t10994 t11070)
(.stop 47 t10995 t11070)))))
(.left false 625000000000000000000000000
(.left true 2392285156250000000000000000
(.stop 31 t10996 t11092)
(.stop 23 t10997 t11092))
(.left true 2392285156250000000000000000
(.stop 31 t10998 t11092)
(.stop 23 t10999 t11092))))
(.left true 3841015625000000000000000000
(.left false 625000000000000000000000000
(.stop 23 t11000 t11092)
(.stop 47 t11001 t11092))
(.left false 625000000000000000000000000
(.stop 15 t11002 t11092)
(.stop 23 t11003 t11092))))
(.left true 2836562500000000000000000000
(.left true 1986640625000000000000000000
(.left false 875000000000000000000000000
(.left true 1619628906250000000000000000
(.right false 265000000000000000000000000
(.left false 812500000000000000000000000
(.left true 1450610351562500000000000000
(.right false 132500000000000000000000000
(.left true 1369722900390625000000000000
(.stop 95 t11011 t10704)
(.stop 63 t11012 t10704))
(.right false 198750000000000000000000000
(.left true 1369722900390625000000000000
(.stop 95 t11011 t10705)
(.stop 63 t11012 t10705))
(.left true 1369722900390625000000000000
(.stop 95 t11011 t10706)
(.stop 63 t11012 t10706))))
(.stop 95 t11005 t11069))
(.left true 1450610351562500000000000000
(.right false 132500000000000000000000000
(.left false 843750000000000000000000000
(.left true 1369722900390625000000000000
(.stop 95 t11013 t10704)
(.stop 63 t11188 t10704))
(.left true 1369722900390625000000000000
(.right false 66250000000000000000000000
(.stop 95 t11008 t11097)
(.stop 95 t11008 t11098))
(.stop 63 t11009 t10704)))
(.right false 198750000000000000000000000
(.left false 843750000000000000000000000
(.stop 127 t11006 t10705)
(.left true 1369722900390625000000000000
(.stop 95 t11008 t10705)
(.stop 63 t11009 t10705)))
(.left false 843750000000000000000000000
(.stop 127 t11006 t10706)
(.left true 1369722900390625000000000000
(.stop 127 t11008 t10706)
(.stop 95 t11009 t10706)))))
(.right false 132500000000000000000000000
(.stop 95 t11010 t10704)
(.stop 127 t11010 t11064))))
(.left false 812500000000000000000000000
(.right false 397500000000000000000000000
(.left true 1450610351562500000000000000
(.left true 1369722900390625000000000000
(.left false 781250000000000000000000000
(.stop 63 t11189 t10710)
(.stop 95 t11190 t10710))
(.stop 95 t11012 t10710))
(.stop 63 t11005 t10710))
(.left true 1450610351562500000000000000
(.left true 1369722900390625000000000000
(.left false 781250000000000000000000000
(.stop 95 t11189 t10716)
(.stop 95 t11190 t10716))
(.stop 95 t11012 t10716))
(.stop 63 t11005 t10716)))
(.right false 397500000000000000000000000
(.left true 1450610351562500000000000000
(.left true 1369722900390625000000000000
(.right false 331250000000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t11013 t10713)
(.stop 127 t11008 t10713))
(.left false 843750000000000000000000000
(.stop 95 t11013 t10715)
(.stop 127 t11008 t10715)))
(.left false 843750000000000000000000000
(.stop 95 t11188 t10710)
(.stop 95 t11009 t10710)))
(.stop 127 t11010 t10710))
(.left true 1450610351562500000000000000
(.left true 1369722900390625000000000000
(.left false 843750000000000000000000000
(.stop 127 t11013 t10716)
(.right true 76250000000000000000000000
(.stop 127 t11008 t10724)
(.stop 63 t11008 t10725)))
(.left false 843750000000000000000000000
(.stop 95 t11188 t10716)
(.stop 95 t11009 t10716)))
(.stop 95 t11010 t10716)))))
(.right false 265000000000000000000000000
(.left false 812500000000000000000000000
(.stop 63 t11191 t11069)
(.left true 1798305664062500000000000000
(.stop 47 t11017 t11069)
(.stop 31 t11018 t11069)))
(.left false 812500000000000000000000000
(.left true 1798305664062500000000000000
(.stop 47 t11015 t11070)
(.stop 31 t11016 t11070))
(.left true 1798305664062500000000000000
(.stop 63 t11017 t11070)
(.stop 31 t11018 t11070)))))
(.left true 1619628906250000000000000000
(.right false 265000000000000000000000000
(.left false 937500000000000000000000000
(.left true 1450610351562500000000000000
(.right false 132500000000000000000000000
(.left false 906250000000000000000000000
(.left true 1369722900390625000000000000
(.right false 66250000000000000000000000
(.stop 95 t11019 t11097)
(.right true 76250000000000000000000000
(.stop 95 t11019 t11099)
(.stop 63 t11019 t11100)))
(.stop 95 t11020 t10704))
(.right false 66250000000000000000000000
(.left true 1369722900390625000000000000
(.right true 76250000000000000000000000
(.stop 95 t11021 t11129)
(.stop 63 t11021 t11131))
(.stop 95 t11022 t11097))
(.left true 1369722900390625000000000000
(.right true 76250000000000000000000000
(.stop 95 t11021 t11099)
(.stop 63 t11021 t11100))
(.stop 95 t11022 t11098))))
(.right false 198750000000000000000000000
(.left false 906250000000000000000000000
(.left true 1369722900390625000000000000
(.right true 76250000000000000000000000
(.stop 95 t11019 t11101)
(.stop 63 t11019 t11102))
(.stop 95 t11020 t10705))
(.left true 1369722900390625000000000000
(.right true 76250000000000000000000000
(.stop 127 t11021 t11101)
(.stop 63 t11021 t11102))
(.stop 95 t11022 t10705)))
(.left false 906250000000000000000000000
(.left true 1369722900390625000000000000
(.right true 76250000000000000000000000
(.stop 95 t11019 t10707)
(.stop 63 t11019 t10708))
(.stop 95 t11020 t10706))
(.left true 1369722900390625000000000000
(.right true 76250000000000000000000000
(.stop 127 t11021 t10707)
(.stop 63 t11021 t10708))
(.stop 127 t11022 t10706)))))
(.right false 132500000000000000000000000
(.left false 906250000000000000000000000
(.stop 63 t11024 t10704)
(.stop 95 t11025 t10704))
(.left false 906250000000000000000000000
(.stop 95 t11024 t11064)
(.right false 198750000000000000000000000
(.stop 95 t11025 t10705)
(.stop 95 t11025 t10706)))))
(.right false 132500000000000000000000000
(.left true 1450610351562500000000000000
(.left false 968750000000000000000000000
(.right false 66250000000000000000000000
(.left true 1369722900390625000000000000
(.right true 76250000000000000000000000
(.stop 127 t11026 t11129)
(.stop 63 t11026 t11131))
(.stop 95 t11027 t11097))
(.left true 1369722900390625000000000000
(.right true 76250000000000000000000000
(.stop 127 t11026 t11099)
(.stop 63 t11026 t11100))
(.right true 76250000000000000000000000
(.stop 95 t11027 t11099)
(.stop 63 t11027 t11100))))
(.right false 66250000000000000000000000
(.left true 1369722900390625000000000000
(.right true 76250000000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t11029 t11129)
(.stop 127 t11030 t11129))
(.stop 63 t11028 t11131))
(.right true 76250000000000000000000000
(.stop 95 t11031 t11129)
(.stop 63 t11031 t11131)))
(.left true 1369722900390625000000000000
(.right true 76250000000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t11029 t11099)
(.stop 159 t11030 t11099))
(.stop 63 t11028 t11100))
(.right true 76250000000000000000000000
(.stop 95 t11031 t11099)
(.stop 63 t11031 t11100)))))
(.left false 968750000000000000000000000
(.left true 1533912353515625000000000000
(.stop 95 t11192 t10704)
(.stop 63 t11193 t10704))
(.left true 1533912353515625000000000000
(.stop 127 t11036 t10704)
(.stop 63 t11037 t10704))))
(.left true 1450610351562500000000000000
(.right false 198750000000000000000000000
(.left false 968750000000000000000000000
(.left true 1369722900390625000000000000
(.right true 76250000000000000000000000
(.stop 255 t11026 t11101)
(.stop 63 t11026 t11102))
(.right true 76250000000000000000000000
(.stop 95 t11027 t11101)
(.stop 63 t11027 t11102)))
(.right true 76250000000000000000000000
(.left true 1369722900390625000000000000
(.left false 984375000000000000000000000
(.stop 159 t11029 t11101)
(.right false 165625000000000000000000000
(.stop 127 t11030 t11172)
(.stop 159 t11030 t11173)))
(.stop 127 t11031 t11101))
(.stop 95 t11194 t11102)))
(.left false 968750000000000000000000000
(.left true 1369722900390625000000000000
(.right true 76250000000000000000000000
(.stop 255 t11026 t10707)
(.stop 63 t11026 t10708))
(.right true 76250000000000000000000000
(.stop 95 t11027 t10707)
(.stop 63 t11027 t10708)))
(.left true 1369722900390625000000000000
(.right true 76250000000000000000000000
(.left true 1330184631347656250000000000
(.stop 255 t11032 t10707)
(.stop 127 t11033 t10707))
(.stop 95 t11028 t10708))
(.right true 76250000000000000000000000
(.stop 127 t11031 t10707)
(.stop 63 t11031 t10708)))))
(.right false 198750000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t11034 t10705)
(.left true 1533912353515625000000000000
(.stop 95 t11036 t10705)
(.stop 63 t11037 t10705)))
(.left false 968750000000000000000000000
(.stop 127 t11034 t10706)
(.left true 1533912353515625000000000000
(.stop 95 t11036 t10706)
(.stop 63 t11037 t10706)))))))
(.left false 937500000000000000000000000
(.right false 397500000000000000000000000
(.left true 1450610351562500000000000000
(.right false 331250000000000000000000000
(.left false 906250000000000000000000000
(.left true 1369722900390625000000000000
(.right true 76250000000000000000000000
(.stop 127 t11019 t10719)
(.stop 63 t11019 t10720))
(.stop 95 t11020 t10713))
(.left true 1369722900390625000000000000
(.right true 76250000000000000000000000
(.stop 127 t11021 t10719)
(.stop 63 t11021 t10720))
(.stop 127 t11022 t10713)))
(.left false 906250000000000000000000000
(.left true 1369722900390625000000000000
(.right true 76250000000000000000000000
(.stop 127 t11019 t10721)
(.stop 63 t11019 t10722))
(.stop 95 t11020 t10715))
(.left true 1369722900390625000000000000
(.right true 76250000000000000000000000
(.stop 159 t11021 t10721)
(.stop 63 t11021 t10722))
(.stop 127 t11022 t10715))))
(.left false 906250000000000000000000000
(.stop 95 t11024 t10710)
(.left true 1533912353515625000000000000
(.stop 95 t11195 t10710)
(.stop 63 t11196 t10710))))
(.left true 1450610351562500000000000000
(.left true 1369722900390625000000000000
(.left false 906250000000000000000000000
(.right true 76250000000000000000000000
(.stop 159 t11019 t10724)
(.stop 95 t11019 t10725))
(.right true 76250000000000000000000000
(.right false 463750000000000000000000000
(.stop 159 t11021 t11153)
(.stop 191 t11021 t11154))
(.stop 95 t11021 t10725)))
(.left false 906250000000000000000000000
(.stop 127 t11020 t10716)
(.right true 76250000000000000000000000
(.stop 127 t11022 t10724)
(.stop 63 t11022 t10725))))
(.left false 906250000000000000000000000
(.stop 95 t11024 t10716)
(.stop 127 t11025 t10716))))
(.right false 397500000000000000000000000
(.left true 1450610351562500000000000000
(.right false 331250000000000000000000000
(.left false 968750000000000000000000000
(.left true 1369722900390625000000000000
(.right true 76250000000000000000000000
(.stop 255 t11026 t10719)
(.stop 95 t11026 t10720))
(.right true 76250000000000000000000000
(.stop 127 t11027 t10719)
(.stop 63 t11027 t10720)))
(.left true 1369722900390625000000000000
(.right true 76250000000000000000000000
(.left true 1330184631347656250000000000
(.stop 255 t11032 t10719)
(.stop 159 t11033 t10719))
(.stop 95 t11028 t10720))
(.right true 76250000000000000000000000
(.stop 127 t11031 t10719)
(.stop 63 t11031 t10720))))
(.left false 968750000000000000000000000
(.left true 1369722900390625000000000000
(.right true 76250000000000000000000000
(.stop 319 t11026 t10721)
(.stop 95 t11026 t10722))
(.right true 76250000000000000000000000
(.stop 127 t11027 t10721)
(.stop 63 t11027 t10722)))
(.left true 1369722900390625000000000000
(.right true 76250000000000000000000000
(.left true 1330184631347656250000000000
(.stop 255 t11032 t10721)
(.stop 159 t11033 t10721))
(.stop 95 t11028 t10722))
(.right true 76250000000000000000000000
(.stop 127 t11031 t10721)
(.stop 63 t11031 t10722)))))
(.left false 968750000000000000000000000
(.left true 1533912353515625000000000000
(.stop 127 t11192 t10710)
(.stop 63 t11193 t10710))
(.left true 1533912353515625000000000000
(.right false 331250000000000000000000000
(.stop 95 t11036 t10713)
(.stop 95 t11036 t10715))
(.stop 95 t11037 t10710))))
(.left true 1450610351562500000000000000
(.left false 968750000000000000000000000
(.left true 1369722900390625000000000000
(.right true 76250000000000000000000000
(.right false 463750000000000000000000000
(.stop 319 t11026 t11153)
(.left true 1330184631347656250000000000
(.stop 191 t11040 t11154)
(.stop 127 t11041 t11154)))
(.stop 95 t11026 t10725))
(.right true 76250000000000000000000000
(.stop 127 t11027 t10724)
(.stop 63 t11027 t10725)))
(.left true 1369722900390625000000000000
(.right true 76250000000000000000000000
(.right false 463750000000000000000000000
(.left true 1330184631347656250000000000
(.stop 255 t11032 t11153)
(.stop 159 t11033 t11153))
(.left true 1330184631347656250000000000
(.stop 255 t11032 t11154)
(.stop 159 t11033 t11154)))
(.stop 127 t11028 t10725))
(.right true 76250000000000000000000000
(.stop 191 t11031 t10724)
(.stop 95 t11031 t10725))))
(.left false 968750000000000000000000000
(.left true 1533912353515625000000000000
(.stop 95 t11192 t10716)
(.stop 63 t11193 t10716))
(.left true 1533912353515625000000000000
(.stop 127 t11036 t10716)
(.stop 95 t11037 t10716)))))))
(.right false 265000000000000000000000000
(.left false 937500000000000000000000000
(.left true 1798305664062500000000000000
(.stop 63 t11047 t11069)
(.stop 47 t11048 t11069))
(.left true 1798305664062500000000000000
(.right false 132500000000000000000000000
(.stop 63 t11049 t10704)
(.stop 95 t11049 t11064))
(.stop 47 t11050 t11069)))
(.left false 937500000000000000000000000
(.left true 1798305664062500000000000000
(.right false 397500000000000000000000000
(.stop 47 t11047 t10710)
(.stop 63 t11047 t10716))
(.stop 47 t11048 t11070))
(.left true 1798305664062500000000000000
(.right false 397500000000000000000000000
(.stop 95 t11049 t10710)
(.stop 95 t11049 t10716))
(.stop 47 t11050 t11070))))))
(.left false 875000000000000000000000000
(.left true 2392285156250000000000000000
(.left false 812500000000000000000000000
(.stop 31 t11197 t11092)
(.stop 31 t11198 t11092))
(.stop 23 t11052 t11092))
(.left true 2392285156250000000000000000
(.left false 937500000000000000000000000
(.stop 47 t11053 t11092)
(.right false 265000000000000000000000000
(.stop 47 t11054 t11069)
(.stop 47 t11054 t11070)))
(.left false 937500000000000000000000000
(.stop 23 t11199 t11092)
(.stop 23 t11200 t11092)))))
(.left false 875000000000000000000000000
(.left true 3841015625000000000000000000
(.left true 3319472656250000000000000000
(.stop 23 t11056 t11092)
(.stop 15 t11057 t11092))
(.left true 4401191406250000000000000000
(.stop 15 t11058 t11092)
(.stop 15 t11059 t11092)))
(.left true 3841015625000000000000000000
(.left true 3319472656250000000000000000
(.stop 23 t11060 t11092)
(.stop 23 t11061 t11092))
(.left true 4401191406250000000000000000
(.stop 15 t11062 t11092)
(.stop 15 t11063 t11092))))))))

theorem tree00_ok : Route.test 92 359 59665593629575 tree00 x0 y0 = true := by
  decide +kernel

theorem proved (h : row ∈ pairs) : Packed.Proved (valid_wide row.band) (valid_narrow row.band)
    (pairForm row h) 92 359 row.intermediate := by
  intro i j hi hj
  cases i <;> cases j
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y0_ok tree00_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y1_ok tree01_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y0_ok tree10_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y1_ok tree11_ok

end Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R025
