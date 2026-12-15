import Subthree.CheckedTree
import Subthree.Sides.Part002
import Subthree.Sides.Part023
import Subthree.Sides.Part024
import Subthree.Sides.Part025
import Subthree.Sides.Part026
import Subthree.Sides.Part027
import Subthree.Sides.Part028
import Subthree.Sides.Part029

/-! All 163 leaves for one intermediate bound. -/
noncomputable section
namespace Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R002
open Curve Tables Kernel

set_option maxHeartbeats 1500000000
set_option maxRecDepth 100000

def row : SoloRow := ⟨610,45,99573048,68509394614294⟩
theorem member : row ∈ solo := by decide +kernel
def gx : Grid := ⟨610,145,45,0⟩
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

def t00678 : Card gx false := ⟨Group023.side00678,Group023.side00678_sound⟩
def t00197 : Card gy true := ⟨Group002.side00197,Group002.side00197_sound⟩
def t00679 : Card gx false := ⟨Group023.side00679,Group023.side00679_sound⟩
def t00680 : Card gx false := ⟨Group023.side00680,Group023.side00680_sound⟩
def t00681 : Card gx false := ⟨Group023.side00681,Group023.side00681_sound⟩
def t00682 : Card gx false := ⟨Group023.side00682,Group023.side00682_sound⟩
def t00683 : Card gx false := ⟨Group023.side00683,Group023.side00683_sound⟩
def t00684 : Card gx false := ⟨Group023.side00684,Group023.side00684_sound⟩
def t00685 : Card gx false := ⟨Group023.side00685,Group023.side00685_sound⟩
def t00686 : Card gx false := ⟨Group023.side00686,Group023.side00686_sound⟩
def t00687 : Card gx false := ⟨Group023.side00687,Group023.side00687_sound⟩
def t00688 : Card gx false := ⟨Group023.side00688,Group023.side00688_sound⟩
def t00689 : Card gx false := ⟨Group023.side00689,Group023.side00689_sound⟩
def t00690 : Card gx false := ⟨Group023.side00690,Group023.side00690_sound⟩
def t00691 : Card gx false := ⟨Group023.side00691,Group023.side00691_sound⟩
def t00692 : Card gx false := ⟨Group023.side00692,Group023.side00692_sound⟩
def t00693 : Card gx false := ⟨Group023.side00693,Group023.side00693_sound⟩
def t00694 : Card gx false := ⟨Group023.side00694,Group023.side00694_sound⟩
def t00695 : Card gx false := ⟨Group023.side00695,Group023.side00695_sound⟩
def t00696 : Card gx false := ⟨Group023.side00696,Group023.side00696_sound⟩
def t00697 : Card gx false := ⟨Group023.side00697,Group023.side00697_sound⟩
def t00698 : Card gx false := ⟨Group023.side00698,Group023.side00698_sound⟩
def t00699 : Card gx false := ⟨Group023.side00699,Group023.side00699_sound⟩
def t00700 : Card gx false := ⟨Group023.side00700,Group023.side00700_sound⟩
def t00701 : Card gx false := ⟨Group023.side00701,Group023.side00701_sound⟩
def t00702 : Card gx false := ⟨Group023.side00702,Group023.side00702_sound⟩
def t00703 : Card gx false := ⟨Group023.side00703,Group023.side00703_sound⟩
def t00704 : Card gx false := ⟨Group023.side00704,Group023.side00704_sound⟩
def t00705 : Card gx false := ⟨Group023.side00705,Group023.side00705_sound⟩
def t00706 : Card gx false := ⟨Group023.side00706,Group023.side00706_sound⟩
def t00707 : Card gx false := ⟨Group023.side00707,Group023.side00707_sound⟩
def t00708 : Card gx false := ⟨Group024.side00708,Group024.side00708_sound⟩
def t00709 : Card gx false := ⟨Group024.side00709,Group024.side00709_sound⟩
def t00710 : Card gx false := ⟨Group024.side00710,Group024.side00710_sound⟩
def t00711 : Card gx false := ⟨Group024.side00711,Group024.side00711_sound⟩
def t00712 : Card gx false := ⟨Group024.side00712,Group024.side00712_sound⟩
def t00713 : Card gx false := ⟨Group024.side00713,Group024.side00713_sound⟩
def t00714 : Card gx false := ⟨Group024.side00714,Group024.side00714_sound⟩
def t00715 : Card gx false := ⟨Group024.side00715,Group024.side00715_sound⟩
def t00716 : Card gx false := ⟨Group024.side00716,Group024.side00716_sound⟩
def t00717 : Card gx false := ⟨Group024.side00717,Group024.side00717_sound⟩
def t00718 : Card gx false := ⟨Group024.side00718,Group024.side00718_sound⟩
def t00719 : Card gx false := ⟨Group024.side00719,Group024.side00719_sound⟩
def t00720 : Card gx false := ⟨Group024.side00720,Group024.side00720_sound⟩
def t00721 : Card gx false := ⟨Group024.side00721,Group024.side00721_sound⟩
def t00722 : Card gx false := ⟨Group024.side00722,Group024.side00722_sound⟩
def t00723 : Card gx false := ⟨Group024.side00723,Group024.side00723_sound⟩
def t00724 : Card gx false := ⟨Group024.side00724,Group024.side00724_sound⟩
def t00725 : Card gx false := ⟨Group024.side00725,Group024.side00725_sound⟩
def t00726 : Card gx false := ⟨Group025.side00726,Group025.side00726_sound⟩
def t00727 : Card gx false := ⟨Group025.side00727,Group025.side00727_sound⟩
def t00728 : Card gx false := ⟨Group025.side00728,Group025.side00728_sound⟩
def t00729 : Card gx false := ⟨Group025.side00729,Group025.side00729_sound⟩
def t00730 : Card gx false := ⟨Group025.side00730,Group025.side00730_sound⟩
def t00731 : Card gx false := ⟨Group025.side00731,Group025.side00731_sound⟩
def t00732 : Card gx false := ⟨Group025.side00732,Group025.side00732_sound⟩
def t00733 : Card gx false := ⟨Group025.side00733,Group025.side00733_sound⟩
def t00734 : Card gx false := ⟨Group025.side00734,Group025.side00734_sound⟩
def t00735 : Card gx false := ⟨Group025.side00735,Group025.side00735_sound⟩
def t00736 : Card gx false := ⟨Group025.side00736,Group025.side00736_sound⟩
def t00737 : Card gx false := ⟨Group025.side00737,Group025.side00737_sound⟩
def t00738 : Card gx false := ⟨Group025.side00738,Group025.side00738_sound⟩
def t00739 : Card gx false := ⟨Group025.side00739,Group025.side00739_sound⟩
def t00740 : Card gx false := ⟨Group025.side00740,Group025.side00740_sound⟩
def t00741 : Card gx false := ⟨Group025.side00741,Group025.side00741_sound⟩
def t00742 : Card gx false := ⟨Group025.side00742,Group025.side00742_sound⟩
def t00743 : Card gx false := ⟨Group025.side00743,Group025.side00743_sound⟩
def t00744 : Card gx false := ⟨Group025.side00744,Group025.side00744_sound⟩
def t00745 : Card gx false := ⟨Group025.side00745,Group025.side00745_sound⟩
def t00746 : Card gx false := ⟨Group025.side00746,Group025.side00746_sound⟩
def t00747 : Card gx false := ⟨Group025.side00747,Group025.side00747_sound⟩
def t00748 : Card gx false := ⟨Group025.side00748,Group025.side00748_sound⟩
def t00749 : Card gx false := ⟨Group025.side00749,Group025.side00749_sound⟩
def t00750 : Card gx false := ⟨Group025.side00750,Group025.side00750_sound⟩
def t00751 : Card gx false := ⟨Group025.side00751,Group025.side00751_sound⟩
def t00752 : Card gx false := ⟨Group025.side00752,Group025.side00752_sound⟩
def t00753 : Card gx false := ⟨Group026.side00753,Group026.side00753_sound⟩
def t00754 : Card gx false := ⟨Group026.side00754,Group026.side00754_sound⟩
def t00755 : Card gx false := ⟨Group026.side00755,Group026.side00755_sound⟩
def t00756 : Card gx false := ⟨Group026.side00756,Group026.side00756_sound⟩
def t00757 : Card gx false := ⟨Group026.side00757,Group026.side00757_sound⟩
def t00758 : Card gx false := ⟨Group026.side00758,Group026.side00758_sound⟩
def t00759 : Card gx false := ⟨Group026.side00759,Group026.side00759_sound⟩
def t00760 : Card gx false := ⟨Group026.side00760,Group026.side00760_sound⟩
def t00761 : Card gx false := ⟨Group026.side00761,Group026.side00761_sound⟩
def t00762 : Card gx false := ⟨Group026.side00762,Group026.side00762_sound⟩
def t00763 : Card gx false := ⟨Group026.side00763,Group026.side00763_sound⟩
def t00764 : Card gx false := ⟨Group026.side00764,Group026.side00764_sound⟩
def t00765 : Card gx false := ⟨Group027.side00765,Group027.side00765_sound⟩
def t00766 : Card gx false := ⟨Group027.side00766,Group027.side00766_sound⟩
def t00767 : Card gx false := ⟨Group027.side00767,Group027.side00767_sound⟩
def t00768 : Card gx false := ⟨Group027.side00768,Group027.side00768_sound⟩
def t00769 : Card gx false := ⟨Group027.side00769,Group027.side00769_sound⟩
def t00770 : Card gx false := ⟨Group027.side00770,Group027.side00770_sound⟩
def t00771 : Card gx false := ⟨Group027.side00771,Group027.side00771_sound⟩
def t00772 : Card gx false := ⟨Group027.side00772,Group027.side00772_sound⟩
def t00773 : Card gx false := ⟨Group027.side00773,Group027.side00773_sound⟩
def t00774 : Card gx false := ⟨Group027.side00774,Group027.side00774_sound⟩
def t00775 : Card gx false := ⟨Group027.side00775,Group027.side00775_sound⟩
def t00776 : Card gx false := ⟨Group027.side00776,Group027.side00776_sound⟩
def t00777 : Card gx false := ⟨Group027.side00777,Group027.side00777_sound⟩
def t00778 : Card gx false := ⟨Group027.side00778,Group027.side00778_sound⟩
def t00779 : Card gx false := ⟨Group027.side00779,Group027.side00779_sound⟩
def t00780 : Card gx false := ⟨Group027.side00780,Group027.side00780_sound⟩
def t00781 : Card gx false := ⟨Group027.side00781,Group027.side00781_sound⟩
def t00782 : Card gx false := ⟨Group027.side00782,Group027.side00782_sound⟩
def t00783 : Card gx false := ⟨Group028.side00783,Group028.side00783_sound⟩
def t00784 : Card gx false := ⟨Group028.side00784,Group028.side00784_sound⟩
def t00785 : Card gx false := ⟨Group028.side00785,Group028.side00785_sound⟩
def t00786 : Card gx false := ⟨Group028.side00786,Group028.side00786_sound⟩
def t00787 : Card gx false := ⟨Group028.side00787,Group028.side00787_sound⟩
def t00788 : Card gx false := ⟨Group028.side00788,Group028.side00788_sound⟩
def t00789 : Card gx false := ⟨Group028.side00789,Group028.side00789_sound⟩
def t00790 : Card gx false := ⟨Group028.side00790,Group028.side00790_sound⟩
def t00791 : Card gx false := ⟨Group028.side00791,Group028.side00791_sound⟩
def t00792 : Card gx false := ⟨Group028.side00792,Group028.side00792_sound⟩
def t00793 : Card gx false := ⟨Group028.side00793,Group028.side00793_sound⟩
def t00794 : Card gx false := ⟨Group028.side00794,Group028.side00794_sound⟩
def t00795 : Card gx false := ⟨Group028.side00795,Group028.side00795_sound⟩
def t00796 : Card gx false := ⟨Group028.side00796,Group028.side00796_sound⟩
def t00797 : Card gx false := ⟨Group028.side00797,Group028.side00797_sound⟩
def t00798 : Card gx false := ⟨Group028.side00798,Group028.side00798_sound⟩
def t00799 : Card gx false := ⟨Group028.side00799,Group028.side00799_sound⟩
def t00800 : Card gx false := ⟨Group028.side00800,Group028.side00800_sound⟩
def t00801 : Card gx false := ⟨Group028.side00801,Group028.side00801_sound⟩
def t00802 : Card gx false := ⟨Group028.side00802,Group028.side00802_sound⟩
def t00803 : Card gx false := ⟨Group028.side00803,Group028.side00803_sound⟩
def t00804 : Card gx false := ⟨Group028.side00804,Group028.side00804_sound⟩
def t00805 : Card gx false := ⟨Group028.side00805,Group028.side00805_sound⟩
def t00806 : Card gx false := ⟨Group029.side00806,Group029.side00806_sound⟩
def t00807 : Card gx false := ⟨Group029.side00807,Group029.side00807_sound⟩
def t00808 : Card gx false := ⟨Group029.side00808,Group029.side00808_sound⟩
def t00809 : Card gx false := ⟨Group029.side00809,Group029.side00809_sound⟩
def t00810 : Card gx false := ⟨Group029.side00810,Group029.side00810_sound⟩
def t00811 : Card gx false := ⟨Group029.side00811,Group029.side00811_sound⟩
def t00812 : Card gx false := ⟨Group029.side00812,Group029.side00812_sound⟩
def t00813 : Card gx false := ⟨Group029.side00813,Group029.side00813_sound⟩
def t00814 : Card gx false := ⟨Group029.side00814,Group029.side00814_sound⟩
def t00815 : Card gx false := ⟨Group029.side00815,Group029.side00815_sound⟩
def t00816 : Card gx false := ⟨Group029.side00816,Group029.side00816_sound⟩
def t00817 : Card gx false := ⟨Group029.side00817,Group029.side00817_sound⟩
def t00818 : Card gx false := ⟨Group029.side00818,Group029.side00818_sound⟩
def t00819 : Card gx false := ⟨Group029.side00819,Group029.side00819_sound⟩
def t00820 : Card gx false := ⟨Group029.side00820,Group029.side00820_sound⟩
def t00821 : Card gx false := ⟨Group029.side00821,Group029.side00821_sound⟩
def t00822 : Card gx false := ⟨Group029.side00822,Group029.side00822_sound⟩
def t00823 : Card gx false := ⟨Group029.side00823,Group029.side00823_sound⟩
def t00824 : Card gx false := ⟨Group029.side00824,Group029.side00824_sound⟩
def t00825 : Card gx false := ⟨Group029.side00825,Group029.side00825_sound⟩
def t00826 : Card gx false := ⟨Group029.side00826,Group029.side00826_sound⟩
def t00827 : Card gx false := ⟨Group029.side00827,Group029.side00827_sound⟩
def t00828 : Card gx false := ⟨Group029.side00828,Group029.side00828_sound⟩
def t00829 : Card gx false := ⟨Group029.side00829,Group029.side00829_sound⟩
def t00830 : Card gx false := ⟨Group029.side00830,Group029.side00830_sound⟩
def t00831 : Card gx false := ⟨Group029.side00831,Group029.side00831_sound⟩
def t00832 : Card gx false := ⟨Group029.side00832,Group029.side00832_sound⟩
def t00833 : Card gx false := ⟨Group029.side00833,Group029.side00833_sound⟩
def t00834 : Card gx false := ⟨Group029.side00834,Group029.side00834_sound⟩
def t00835 : Card gx false := ⟨Group029.side00835,Group029.side00835_sound⟩
def t00836 : Card gx false := ⟨Group029.side00836,Group029.side00836_sound⟩
def t00837 : Card gx false := ⟨Group029.side00837,Group029.side00837_sound⟩
def t00838 : Card gx false := ⟨Group029.side00838,Group029.side00838_sound⟩
def t00839 : Card gx false := ⟨Group029.side00839,Group029.side00839_sound⟩
def t00840 : Card gx false := ⟨Group029.side00840,Group029.side00840_sound⟩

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
(.stop 479 t00678 t00197)
(.stop 359 t00679 t00197))
(.left true 244140625000000000000000
(.stop 479 t00680 t00197)
(.stop 479 t00681 t00197)))
(.left true 6591796875000000000000000
(.stop 319 t00682 t00197)
(.stop 255 t00683 t00197)))
(.left true 1953125000000000000000000
(.left false 46875000000000000000000000
(.stop 639 t00684 t00197)
(.stop 639 t00685 t00197))
(.left true 6591796875000000000000000
(.left false 46875000000000000000000000
(.stop 359 t00686 t00197)
(.stop 479 t00687 t00197))
(.stop 319 t00688 t00197))))
(.left false 93750000000000000000000000
(.left true 1953125000000000000000000
(.stop 799 t00689 t00197)
(.left true 6591796875000000000000000
(.left true 3814697265625000000000000
(.stop 479 t00690 t00197)
(.stop 479 t00691 t00197))
(.left true 10467529296875000000000000
(.stop 359 t00692 t00197)
(.stop 319 t00693 t00197))))
(.left true 1953125000000000000000000
(.stop 799 t00694 t00197)
(.left true 6591796875000000000000000
(.stop 799 t00695 t00197)
(.left true 10467529296875000000000000
(.stop 639 t00696 t00197)
(.stop 479 t00697 t00197))))))
(.left true 52734375000000000000000000
(.left false 62500000000000000000000000
(.left true 30517578125000000000000000
(.stop 255 t00698 t00197)
(.stop 191 t00699 t00197))
(.left true 30517578125000000000000000
(.left false 93750000000000000000000000
(.stop 319 t00700 t00197)
(.left true 22247314453125000000000000
(.stop 359 t00701 t00197)
(.stop 319 t00702 t00197)))
(.left false 93750000000000000000000000
(.stop 191 t00703 t00197)
(.stop 255 t00704 t00197))))
(.left false 62500000000000000000000000
(.stop 159 t00705 t00197)
(.left true 83740234375000000000000000
(.stop 191 t00706 t00197)
(.stop 127 t00707 t00197)))))
(.left true 15625000000000000000000000
(.left false 187500000000000000000000000
(.left true 1953125000000000000000000
(.stop 799 t00708 t00197)
(.left true 6591796875000000000000000
(.left false 156250000000000000000000000
(.stop 799 t00709 t00197)
(.stop 799 t00710 t00197))
(.left false 156250000000000000000000000
(.left true 10467529296875000000000000
(.stop 639 t00711 t00197)
(.stop 639 t00712 t00197))
(.left true 10467529296875000000000000
(.stop 799 t00713 t00197)
(.stop 639 t00714 t00197)))))
(.left true 1953125000000000000000000
(.stop 799 t00715 t00197)
(.left true 6591796875000000000000000
(.stop 999 t00716 t00197)
(.left true 10467529296875000000000000
(.stop 999 t00717 t00197)
(.left false 218750000000000000000000000
(.stop 799 t00718 t00197)
(.stop 799 t00719 t00197))))))
(.left true 52734375000000000000000000
(.left false 187500000000000000000000000
(.left true 30517578125000000000000000
(.left false 156250000000000000000000000
(.left true 22247314453125000000000000
(.stop 479 t00720 t00197)
(.stop 479 t00721 t00197))
(.left true 22247314453125000000000000
(.stop 639 t00722 t00197)
(.stop 639 t00723 t00197)))
(.left false 156250000000000000000000000
(.stop 479 t00724 t00197)
(.left true 40618896484375000000000000
(.stop 479 t00725 t00197)
(.stop 319 t00726 t00197))))
(.left true 30517578125000000000000000
(.left true 22247314453125000000000000
(.left false 218750000000000000000000000
(.stop 799 t00727 t00197)
(.stop 799 t00728 t00197))
(.left false 218750000000000000000000000
(.stop 639 t00729 t00197)
(.stop 999 t00730 t00197)))
(.left true 40618896484375000000000000
(.left false 218750000000000000000000000
(.stop 639 t00731 t00197)
(.stop 639 t00732 t00197))
(.left false 218750000000000000000000000
(.stop 479 t00733 t00197)
(.stop 479 t00734 t00197)))))
(.left false 187500000000000000000000000
(.left true 83740234375000000000000000
(.left false 156250000000000000000000000
(.stop 191 t00735 t00197)
(.stop 255 t00736 t00197))
(.stop 127 t00737 t00197))
(.left true 83740234375000000000000000
(.left false 218750000000000000000000000
(.stop 359 t00738 t00197)
(.left true 67047119140625000000000000
(.stop 359 t00739 t00197)
(.stop 191 t00740 t00197)))
(.stop 159 t00741 t00197))))))
(.left true 421875000000000000000000000
(.left false 125000000000000000000000000
(.left true 244140625000000000000000000
(.stop 95 t00742 t00197)
(.stop 47 t00743 t00197))
(.left true 244140625000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t00744 t00197)
(.stop 95 t00745 t00197))
(.stop 47 t00746 t00197)))
(.stop 47 t00747 t00197)))
(.left true 125000000000000000000000000
(.left false 375000000000000000000000000
(.left true 15625000000000000000000000
(.left true 1953125000000000000000000
(.stop 799 t00748 t00197)
(.left true 6591796875000000000000000
(.stop 999 t00749 t00197)
(.left false 312500000000000000000000000
(.left true 10467529296875000000000000
(.stop 799 t00750 t00197)
(.stop 1199 t00751 t00197))
(.left true 10467529296875000000000000
(.stop 799 t00752 t00197)
(.stop 999 t00753 t00197)))))
(.left true 52734375000000000000000000
(.left false 312500000000000000000000000
(.left true 30517578125000000000000000
(.left true 22247314453125000000000000
(.left false 281250000000000000000000000
(.stop 999 t00754 t00197)
(.stop 1199 t00755 t00197))
(.left false 281250000000000000000000000
(.stop 999 t00756 t00197)
(.stop 1199 t00757 t00197)))
(.left true 40618896484375000000000000
(.left false 281250000000000000000000000
(.stop 799 t00758 t00197)
(.stop 999 t00759 t00197))
(.left false 281250000000000000000000000
(.stop 639 t00760 t00197)
(.stop 639 t00761 t00197))))
(.left true 30517578125000000000000000
(.left true 22247314453125000000000000
(.stop 1399 t00762 t00197)
(.left true 26165008544921875000000000
(.stop 1199 t00763 t00197)
(.stop 1199 t00764 t00197)))
(.left true 40618896484375000000000000
(.left false 343750000000000000000000000
(.stop 999 t00765 t00197)
(.stop 999 t00766 t00197))
(.left false 343750000000000000000000000
(.stop 639 t00767 t00197)
(.stop 639 t00768 t00197)))))
(.left false 312500000000000000000000000
(.left true 83740234375000000000000000
(.left true 67047119140625000000000000
(.left false 281250000000000000000000000
(.stop 479 t00769 t00197)
(.stop 479 t00770 t00197))
(.stop 319 t00771 t00197))
(.stop 191 t00772 t00197))
(.left true 83740234375000000000000000
(.left true 67047119140625000000000000
(.stop 639 t00773 t00197)
(.stop 359 t00774 t00197))
(.stop 255 t00775 t00197)))))
(.left true 15625000000000000000000000
(.left true 1953125000000000000000000
(.stop 799 t00776 t00197)
(.left true 6591796875000000000000000
(.stop 799 t00777 t00197)
(.left false 437500000000000000000000000
(.stop 999 t00778 t00197)
(.stop 999 t00779 t00197))))
(.left true 52734375000000000000000000
(.left true 30517578125000000000000000
(.left false 437500000000000000000000000
(.left true 22247314453125000000000000
(.stop 999 t00780 t00197)
(.stop 1199 t00781 t00197))
(.left true 22247314453125000000000000
(.stop 799 t00782 t00197)
(.stop 799 t00783 t00197)))
(.left false 437500000000000000000000000
(.left true 40618896484375000000000000
(.stop 1199 t00784 t00197)
(.stop 999 t00785 t00197))
(.left true 40618896484375000000000000
(.stop 799 t00786 t00197)
(.stop 799 t00787 t00197))))
(.left true 83740234375000000000000000
(.left false 437500000000000000000000000
(.left true 67047119140625000000000000
(.stop 639 t00788 t00197)
(.stop 479 t00789 t00197))
(.left true 67047119140625000000000000
(.stop 639 t00790 t00197)
(.stop 479 t00791 t00197)))
(.left false 437500000000000000000000000
(.stop 255 t00792 t00197)
(.stop 255 t00793 t00197))))))
(.left true 421875000000000000000000000
(.left false 375000000000000000000000000
(.left true 244140625000000000000000000
(.left false 312500000000000000000000000
(.stop 127 t00794 t00197)
(.stop 127 t00795 t00197))
(.stop 47 t00796 t00197))
(.left true 244140625000000000000000000
(.left true 177978515625000000000000000
(.stop 127 t00797 t00197)
(.stop 95 t00798 t00197))
(.stop 47 t00799 t00197)))
(.left false 375000000000000000000000000
(.stop 31 t00800 t00197)
(.stop 31 t00801 t00197)))))
(.left false 750000000000000000000000000
(.left true 125000000000000000000000000
(.left true 15625000000000000000000000
(.left false 625000000000000000000000000
(.stop 1599 t00802 t00197)
(.stop 799 t00803 t00197))
(.left false 625000000000000000000000000
(.left true 52734375000000000000000000
(.left true 30517578125000000000000000
(.left true 22247314453125000000000000
(.stop 799 t00804 t00197)
(.stop 799 t00805 t00197))
(.left true 40618896484375000000000000
(.stop 999 t00806 t00197)
(.stop 1199 t00807 t00197)))
(.left true 83740234375000000000000000
(.left true 67047119140625000000000000
(.stop 639 t00808 t00197)
(.stop 479 t00809 t00197))
(.left false 562500000000000000000000000
(.stop 191 t00810 t00197)
(.stop 191 t00811 t00197))))
(.left true 52734375000000000000000000
(.left true 30517578125000000000000000
(.stop 799 t00812 t00197)
(.stop 799 t00813 t00197))
(.left true 83740234375000000000000000
(.stop 639 t00814 t00197)
(.stop 191 t00815 t00197)))))
(.left true 421875000000000000000000000
(.left false 625000000000000000000000000
(.left true 244140625000000000000000000
(.left true 177978515625000000000000000
(.stop 127 t00816 t00197)
(.stop 95 t00817 t00197))
(.stop 63 t00818 t00197))
(.left true 244140625000000000000000000
(.stop 127 t00819 t00197)
(.stop 63 t00820 t00197)))
(.left false 625000000000000000000000000
(.stop 31 t00821 t00197)
(.stop 47 t00822 t00197))))
(.left false 875000000000000000000000000
(.left true 125000000000000000000000000
(.left true 15625000000000000000000000
(.stop 799 t00823 t00197)
(.left true 52734375000000000000000000
(.left true 30517578125000000000000000
(.stop 639 t00824 t00197)
(.stop 639 t00825 t00197))
(.left true 83740234375000000000000000
(.stop 255 t00826 t00197)
(.stop 159 t00827 t00197))))
(.left true 421875000000000000000000000
(.left true 244140625000000000000000000
(.stop 127 t00828 t00197)
(.stop 63 t00829 t00197))
(.stop 47 t00830 t00197)))
(.left true 125000000000000000000000000
(.left true 15625000000000000000000000
(.stop 799 t00831 t00197)
(.left true 52734375000000000000000000
(.left true 30517578125000000000000000
(.stop 639 t00832 t00197)
(.stop 639 t00833 t00197))
(.left true 83740234375000000000000000
(.stop 255 t00834 t00197)
(.stop 159 t00835 t00197))))
(.left true 421875000000000000000000000
(.left true 244140625000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t00836 t00197)
(.stop 95 t00837 t00197))
(.stop 63 t00838 t00197))
(.left false 937500000000000000000000000
(.stop 31 t00839 t00197)
(.stop 47 t00840 t00197)))))))

theorem tree00_ok : Route.test 145 1599 68509394614294 tree00 x0 y0 = true := by
  decide +kernel

theorem proved (h : row ∈ solo) : Packed.Proved valid_unit valid_null
    (soloForm row h) 145 1599 row.intermediate := by
  intro i j hi hj
  have ha : i = false := hi.resolve_right (by norm_num [unitRange])
  have hb : j = false := hj.resolve_right (by norm_num [nullRange])
  subst i j
  exact Route.sound (gx_ok h) (gy_ok h) x0_ok y0_ok tree00_ok

end Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R002
