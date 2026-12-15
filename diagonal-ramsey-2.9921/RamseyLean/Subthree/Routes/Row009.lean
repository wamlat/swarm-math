import Subthree.CheckedTree
import Subthree.Sides.Part054
import Subthree.Sides.Part055
import Subthree.Sides.Part057
import Subthree.Sides.Part058
import Subthree.Sides.Part059
import Subthree.Sides.Part060
import Subthree.Sides.Part061

/-! All 1423 leaves for one intermediate bound. -/
noncomputable section
namespace Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R009
open Curve Tables Kernel

set_option maxHeartbeats 1500000000
set_option maxRecDepth 100000

def row : PairRow := ⟨.b0,13,0,-23,83192433,58541474503404⟩
theorem member : row ∈ pairs := by decide +kernel
def gx : Grid := ⟨260,92,0,230⟩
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

def t02535 : Card gx false := ⟨Group057.side02535,Group057.side02535_sound⟩
def t01957 : Card gy true := ⟨Group054.side01957,Group054.side01957_sound⟩
def t02536 : Card gx false := ⟨Group057.side02536,Group057.side02536_sound⟩
def t02537 : Card gx false := ⟨Group057.side02537,Group057.side02537_sound⟩
def t01962 : Card gy true := ⟨Group054.side01962,Group054.side01962_sound⟩
def t02538 : Card gx false := ⟨Group057.side02538,Group057.side02538_sound⟩
def t02539 : Card gx false := ⟨Group057.side02539,Group057.side02539_sound⟩
def t01963 : Card gy true := ⟨Group054.side01963,Group054.side01963_sound⟩
def t01964 : Card gy true := ⟨Group054.side01964,Group054.side01964_sound⟩
def t01965 : Card gy true := ⟨Group054.side01965,Group054.side01965_sound⟩
def t01966 : Card gy true := ⟨Group054.side01966,Group054.side01966_sound⟩
def t02540 : Card gx false := ⟨Group057.side02540,Group057.side02540_sound⟩
def t02541 : Card gx false := ⟨Group057.side02541,Group057.side02541_sound⟩
def t02542 : Card gx false := ⟨Group057.side02542,Group057.side02542_sound⟩
def t01960 : Card gy true := ⟨Group054.side01960,Group054.side01960_sound⟩
def t02543 : Card gx false := ⟨Group057.side02543,Group057.side02543_sound⟩
def t02544 : Card gx false := ⟨Group057.side02544,Group057.side02544_sound⟩
def t02545 : Card gx false := ⟨Group057.side02545,Group057.side02545_sound⟩
def t01972 : Card gy true := ⟨Group054.side01972,Group054.side01972_sound⟩
def t01973 : Card gy true := ⟨Group055.side01973,Group055.side01973_sound⟩
def t01974 : Card gy true := ⟨Group055.side01974,Group055.side01974_sound⟩
def t02546 : Card gx false := ⟨Group057.side02546,Group057.side02546_sound⟩
def t01979 : Card gy true := ⟨Group055.side01979,Group055.side01979_sound⟩
def t02547 : Card gx false := ⟨Group057.side02547,Group057.side02547_sound⟩
def t02548 : Card gx false := ⟨Group057.side02548,Group057.side02548_sound⟩
def t02549 : Card gx false := ⟨Group057.side02549,Group057.side02549_sound⟩
def t01981 : Card gy true := ⟨Group055.side01981,Group055.side01981_sound⟩
def t01982 : Card gy true := ⟨Group055.side01982,Group055.side01982_sound⟩
def t01983 : Card gy true := ⟨Group055.side01983,Group055.side01983_sound⟩
def t01984 : Card gy true := ⟨Group055.side01984,Group055.side01984_sound⟩
def t01985 : Card gy true := ⟨Group055.side01985,Group055.side01985_sound⟩
def t02550 : Card gx false := ⟨Group058.side02550,Group058.side02550_sound⟩
def t02551 : Card gx false := ⟨Group058.side02551,Group058.side02551_sound⟩
def t02552 : Card gx false := ⟨Group058.side02552,Group058.side02552_sound⟩
def t01989 : Card gy true := ⟨Group055.side01989,Group055.side01989_sound⟩
def t02553 : Card gx false := ⟨Group058.side02553,Group058.side02553_sound⟩
def t01991 : Card gy true := ⟨Group055.side01991,Group055.side01991_sound⟩
def t02554 : Card gx false := ⟨Group058.side02554,Group058.side02554_sound⟩
def t02011 : Card gy true := ⟨Group055.side02011,Group055.side02011_sound⟩
def t02555 : Card gx false := ⟨Group058.side02555,Group058.side02555_sound⟩
def t02016 : Card gy true := ⟨Group055.side02016,Group055.side02016_sound⟩
def t02556 : Card gx false := ⟨Group058.side02556,Group058.side02556_sound⟩
def t02557 : Card gx false := ⟨Group058.side02557,Group058.side02557_sound⟩
def t01976 : Card gy true := ⟨Group055.side01976,Group055.side01976_sound⟩
def t02558 : Card gx false := ⟨Group058.side02558,Group058.side02558_sound⟩
def t02559 : Card gx false := ⟨Group058.side02559,Group058.side02559_sound⟩
def t02560 : Card gx false := ⟨Group058.side02560,Group058.side02560_sound⟩
def t02561 : Card gx false := ⟨Group058.side02561,Group058.side02561_sound⟩
def t02562 : Card gx false := ⟨Group058.side02562,Group058.side02562_sound⟩
def t02563 : Card gx false := ⟨Group058.side02563,Group058.side02563_sound⟩
def t01998 : Card gy true := ⟨Group055.side01998,Group055.side01998_sound⟩
def t02564 : Card gx false := ⟨Group058.side02564,Group058.side02564_sound⟩
def t02565 : Card gx false := ⟨Group058.side02565,Group058.side02565_sound⟩
def t02566 : Card gx false := ⟨Group058.side02566,Group058.side02566_sound⟩
def t02567 : Card gx false := ⟨Group058.side02567,Group058.side02567_sound⟩
def t02568 : Card gx false := ⟨Group058.side02568,Group058.side02568_sound⟩
def t02008 : Card gy true := ⟨Group055.side02008,Group055.side02008_sound⟩
def t02009 : Card gy true := ⟨Group055.side02009,Group055.side02009_sound⟩
def t02569 : Card gy true := ⟨Group058.side02569,Group058.side02569_sound⟩
def t02570 : Card gy true := ⟨Group058.side02570,Group058.side02570_sound⟩
def t02571 : Card gx false := ⟨Group058.side02571,Group058.side02571_sound⟩
def t02572 : Card gx false := ⟨Group058.side02572,Group058.side02572_sound⟩
def t02573 : Card gy true := ⟨Group058.side02573,Group058.side02573_sound⟩
def t02574 : Card gy true := ⟨Group058.side02574,Group058.side02574_sound⟩
def t02575 : Card gx false := ⟨Group058.side02575,Group058.side02575_sound⟩
def t02576 : Card gx false := ⟨Group058.side02576,Group058.side02576_sound⟩
def t02577 : Card gx false := ⟨Group058.side02577,Group058.side02577_sound⟩
def t02578 : Card gx false := ⟨Group058.side02578,Group058.side02578_sound⟩
def t02579 : Card gx false := ⟨Group058.side02579,Group058.side02579_sound⟩
def t02580 : Card gx false := ⟨Group058.side02580,Group058.side02580_sound⟩
def t02581 : Card gx false := ⟨Group058.side02581,Group058.side02581_sound⟩
def t02582 : Card gx false := ⟨Group058.side02582,Group058.side02582_sound⟩
def t02583 : Card gx false := ⟨Group058.side02583,Group058.side02583_sound⟩
def t02584 : Card gx false := ⟨Group058.side02584,Group058.side02584_sound⟩
def t02585 : Card gx false := ⟨Group058.side02585,Group058.side02585_sound⟩
def t02586 : Card gx false := ⟨Group058.side02586,Group058.side02586_sound⟩
def t02587 : Card gx false := ⟨Group058.side02587,Group058.side02587_sound⟩
def t02588 : Card gx false := ⟨Group058.side02588,Group058.side02588_sound⟩
def t02589 : Card gx false := ⟨Group058.side02589,Group058.side02589_sound⟩
def t02590 : Card gx false := ⟨Group058.side02590,Group058.side02590_sound⟩
def t02012 : Card gy true := ⟨Group055.side02012,Group055.side02012_sound⟩
def t02591 : Card gx false := ⟨Group058.side02591,Group058.side02591_sound⟩
def t02592 : Card gx false := ⟨Group058.side02592,Group058.side02592_sound⟩
def t02593 : Card gx false := ⟨Group058.side02593,Group058.side02593_sound⟩
def t02594 : Card gx false := ⟨Group058.side02594,Group058.side02594_sound⟩
def t02595 : Card gx false := ⟨Group058.side02595,Group058.side02595_sound⟩
def t02596 : Card gx false := ⟨Group058.side02596,Group058.side02596_sound⟩
def t02597 : Card gx false := ⟨Group058.side02597,Group058.side02597_sound⟩
def t02598 : Card gx false := ⟨Group058.side02598,Group058.side02598_sound⟩
def t02599 : Card gx false := ⟨Group058.side02599,Group058.side02599_sound⟩
def t02600 : Card gx false := ⟨Group058.side02600,Group058.side02600_sound⟩
def t02601 : Card gx false := ⟨Group058.side02601,Group058.side02601_sound⟩
def t02602 : Card gx false := ⟨Group058.side02602,Group058.side02602_sound⟩
def t02603 : Card gx false := ⟨Group058.side02603,Group058.side02603_sound⟩
def t02604 : Card gx false := ⟨Group058.side02604,Group058.side02604_sound⟩
def t02605 : Card gx false := ⟨Group058.side02605,Group058.side02605_sound⟩
def t02606 : Card gx false := ⟨Group058.side02606,Group058.side02606_sound⟩
def t02607 : Card gx false := ⟨Group058.side02607,Group058.side02607_sound⟩
def t02608 : Card gx false := ⟨Group058.side02608,Group058.side02608_sound⟩
def t02609 : Card gx false := ⟨Group058.side02609,Group058.side02609_sound⟩
def t02610 : Card gx false := ⟨Group058.side02610,Group058.side02610_sound⟩
def t02611 : Card gx false := ⟨Group058.side02611,Group058.side02611_sound⟩
def t02612 : Card gx false := ⟨Group058.side02612,Group058.side02612_sound⟩
def t02613 : Card gx false := ⟨Group058.side02613,Group058.side02613_sound⟩
def t02614 : Card gx false := ⟨Group058.side02614,Group058.side02614_sound⟩
def t02615 : Card gx false := ⟨Group058.side02615,Group058.side02615_sound⟩
def t02616 : Card gx false := ⟨Group058.side02616,Group058.side02616_sound⟩
def t02617 : Card gx false := ⟨Group058.side02617,Group058.side02617_sound⟩
def t02618 : Card gx false := ⟨Group058.side02618,Group058.side02618_sound⟩
def t02619 : Card gx false := ⟨Group058.side02619,Group058.side02619_sound⟩
def t02620 : Card gx false := ⟨Group058.side02620,Group058.side02620_sound⟩
def t02621 : Card gx false := ⟨Group058.side02621,Group058.side02621_sound⟩
def t02622 : Card gx false := ⟨Group058.side02622,Group058.side02622_sound⟩
def t02623 : Card gx false := ⟨Group058.side02623,Group058.side02623_sound⟩
def t02624 : Card gx false := ⟨Group058.side02624,Group058.side02624_sound⟩
def t02625 : Card gx false := ⟨Group058.side02625,Group058.side02625_sound⟩
def t02626 : Card gx false := ⟨Group058.side02626,Group058.side02626_sound⟩
def t02627 : Card gx false := ⟨Group058.side02627,Group058.side02627_sound⟩
def t02628 : Card gx false := ⟨Group058.side02628,Group058.side02628_sound⟩
def t02629 : Card gx false := ⟨Group058.side02629,Group058.side02629_sound⟩
def t02630 : Card gx false := ⟨Group058.side02630,Group058.side02630_sound⟩
def t02631 : Card gx false := ⟨Group058.side02631,Group058.side02631_sound⟩
def t02632 : Card gx false := ⟨Group058.side02632,Group058.side02632_sound⟩
def t02633 : Card gx false := ⟨Group058.side02633,Group058.side02633_sound⟩
def t02634 : Card gx false := ⟨Group058.side02634,Group058.side02634_sound⟩
def t02635 : Card gx false := ⟨Group058.side02635,Group058.side02635_sound⟩
def t02636 : Card gx false := ⟨Group058.side02636,Group058.side02636_sound⟩
def t02637 : Card gx false := ⟨Group058.side02637,Group058.side02637_sound⟩
def t02638 : Card gx false := ⟨Group058.side02638,Group058.side02638_sound⟩
def t02639 : Card gx false := ⟨Group058.side02639,Group058.side02639_sound⟩
def t02640 : Card gx false := ⟨Group058.side02640,Group058.side02640_sound⟩
def t02641 : Card gx false := ⟨Group058.side02641,Group058.side02641_sound⟩
def t02642 : Card gx false := ⟨Group058.side02642,Group058.side02642_sound⟩
def t02643 : Card gx false := ⟨Group058.side02643,Group058.side02643_sound⟩
def t02644 : Card gx false := ⟨Group058.side02644,Group058.side02644_sound⟩
def t02645 : Card gx false := ⟨Group058.side02645,Group058.side02645_sound⟩
def t02646 : Card gx false := ⟨Group058.side02646,Group058.side02646_sound⟩
def t02647 : Card gx false := ⟨Group058.side02647,Group058.side02647_sound⟩
def t02648 : Card gx false := ⟨Group058.side02648,Group058.side02648_sound⟩
def t02649 : Card gx false := ⟨Group058.side02649,Group058.side02649_sound⟩
def t02650 : Card gx false := ⟨Group058.side02650,Group058.side02650_sound⟩
def t02651 : Card gx false := ⟨Group058.side02651,Group058.side02651_sound⟩
def t02652 : Card gx false := ⟨Group058.side02652,Group058.side02652_sound⟩
def t02653 : Card gx false := ⟨Group058.side02653,Group058.side02653_sound⟩
def t02654 : Card gx false := ⟨Group058.side02654,Group058.side02654_sound⟩
def t02655 : Card gx false := ⟨Group058.side02655,Group058.side02655_sound⟩
def t02656 : Card gx false := ⟨Group058.side02656,Group058.side02656_sound⟩
def t02657 : Card gx false := ⟨Group058.side02657,Group058.side02657_sound⟩
def t02658 : Card gx false := ⟨Group058.side02658,Group058.side02658_sound⟩
def t02659 : Card gx false := ⟨Group058.side02659,Group058.side02659_sound⟩
def t02660 : Card gx false := ⟨Group058.side02660,Group058.side02660_sound⟩
def t02661 : Card gx false := ⟨Group058.side02661,Group058.side02661_sound⟩
def t02662 : Card gx false := ⟨Group058.side02662,Group058.side02662_sound⟩
def t02663 : Card gx false := ⟨Group058.side02663,Group058.side02663_sound⟩
def t02664 : Card gx false := ⟨Group058.side02664,Group058.side02664_sound⟩
def t02665 : Card gx false := ⟨Group058.side02665,Group058.side02665_sound⟩
def t02666 : Card gx false := ⟨Group058.side02666,Group058.side02666_sound⟩
def t02667 : Card gx false := ⟨Group058.side02667,Group058.side02667_sound⟩
def t02668 : Card gx false := ⟨Group058.side02668,Group058.side02668_sound⟩
def t02669 : Card gx false := ⟨Group058.side02669,Group058.side02669_sound⟩
def t02670 : Card gx false := ⟨Group058.side02670,Group058.side02670_sound⟩
def t02671 : Card gx false := ⟨Group058.side02671,Group058.side02671_sound⟩
def t02672 : Card gx false := ⟨Group058.side02672,Group058.side02672_sound⟩
def t02673 : Card gx false := ⟨Group058.side02673,Group058.side02673_sound⟩
def t02674 : Card gx false := ⟨Group058.side02674,Group058.side02674_sound⟩
def t02675 : Card gx false := ⟨Group058.side02675,Group058.side02675_sound⟩
def t02676 : Card gx false := ⟨Group058.side02676,Group058.side02676_sound⟩
def t02677 : Card gx false := ⟨Group058.side02677,Group058.side02677_sound⟩
def t02678 : Card gx false := ⟨Group058.side02678,Group058.side02678_sound⟩
def t02679 : Card gx false := ⟨Group058.side02679,Group058.side02679_sound⟩
def t02680 : Card gx false := ⟨Group058.side02680,Group058.side02680_sound⟩
def t02681 : Card gx false := ⟨Group058.side02681,Group058.side02681_sound⟩
def t02682 : Card gx false := ⟨Group058.side02682,Group058.side02682_sound⟩
def t02683 : Card gx false := ⟨Group058.side02683,Group058.side02683_sound⟩
def t02684 : Card gx false := ⟨Group058.side02684,Group058.side02684_sound⟩
def t02685 : Card gx false := ⟨Group058.side02685,Group058.side02685_sound⟩
def t02686 : Card gx false := ⟨Group058.side02686,Group058.side02686_sound⟩
def t02687 : Card gx false := ⟨Group058.side02687,Group058.side02687_sound⟩
def t02688 : Card gx false := ⟨Group058.side02688,Group058.side02688_sound⟩
def t02689 : Card gx false := ⟨Group058.side02689,Group058.side02689_sound⟩
def t02690 : Card gx false := ⟨Group058.side02690,Group058.side02690_sound⟩
def t02691 : Card gx false := ⟨Group058.side02691,Group058.side02691_sound⟩
def t02692 : Card gx false := ⟨Group058.side02692,Group058.side02692_sound⟩
def t02693 : Card gx false := ⟨Group058.side02693,Group058.side02693_sound⟩
def t02694 : Card gx false := ⟨Group058.side02694,Group058.side02694_sound⟩
def t02695 : Card gx false := ⟨Group058.side02695,Group058.side02695_sound⟩
def t02696 : Card gx false := ⟨Group058.side02696,Group058.side02696_sound⟩
def t02697 : Card gx false := ⟨Group058.side02697,Group058.side02697_sound⟩
def t02698 : Card gx false := ⟨Group058.side02698,Group058.side02698_sound⟩
def t02699 : Card gx false := ⟨Group058.side02699,Group058.side02699_sound⟩
def t02700 : Card gx false := ⟨Group058.side02700,Group058.side02700_sound⟩
def t02701 : Card gx false := ⟨Group058.side02701,Group058.side02701_sound⟩
def t02702 : Card gx false := ⟨Group058.side02702,Group058.side02702_sound⟩
def t02703 : Card gx false := ⟨Group058.side02703,Group058.side02703_sound⟩
def t02704 : Card gx false := ⟨Group058.side02704,Group058.side02704_sound⟩
def t02705 : Card gx false := ⟨Group058.side02705,Group058.side02705_sound⟩
def t02706 : Card gx false := ⟨Group058.side02706,Group058.side02706_sound⟩
def t02707 : Card gx false := ⟨Group059.side02707,Group059.side02707_sound⟩
def t02708 : Card gx false := ⟨Group059.side02708,Group059.side02708_sound⟩
def t02709 : Card gx false := ⟨Group059.side02709,Group059.side02709_sound⟩
def t02710 : Card gx false := ⟨Group059.side02710,Group059.side02710_sound⟩
def t02711 : Card gx false := ⟨Group059.side02711,Group059.side02711_sound⟩
def t02712 : Card gx false := ⟨Group059.side02712,Group059.side02712_sound⟩
def t02713 : Card gx false := ⟨Group059.side02713,Group059.side02713_sound⟩
def t02714 : Card gx false := ⟨Group059.side02714,Group059.side02714_sound⟩
def t02715 : Card gx false := ⟨Group059.side02715,Group059.side02715_sound⟩
def t02716 : Card gx false := ⟨Group059.side02716,Group059.side02716_sound⟩
def t02717 : Card gx false := ⟨Group059.side02717,Group059.side02717_sound⟩
def t02718 : Card gx false := ⟨Group059.side02718,Group059.side02718_sound⟩
def t02719 : Card gx false := ⟨Group059.side02719,Group059.side02719_sound⟩
def t02720 : Card gx false := ⟨Group059.side02720,Group059.side02720_sound⟩
def t02721 : Card gx false := ⟨Group059.side02721,Group059.side02721_sound⟩
def t02722 : Card gx false := ⟨Group059.side02722,Group059.side02722_sound⟩
def t02723 : Card gx false := ⟨Group059.side02723,Group059.side02723_sound⟩
def t02724 : Card gx false := ⟨Group059.side02724,Group059.side02724_sound⟩
def t02725 : Card gx false := ⟨Group059.side02725,Group059.side02725_sound⟩
def t02726 : Card gx false := ⟨Group059.side02726,Group059.side02726_sound⟩
def t02727 : Card gx false := ⟨Group059.side02727,Group059.side02727_sound⟩
def t02728 : Card gx false := ⟨Group059.side02728,Group059.side02728_sound⟩
def t02729 : Card gx false := ⟨Group059.side02729,Group059.side02729_sound⟩
def t02730 : Card gx false := ⟨Group059.side02730,Group059.side02730_sound⟩
def t02731 : Card gx false := ⟨Group059.side02731,Group059.side02731_sound⟩
def t02732 : Card gx false := ⟨Group059.side02732,Group059.side02732_sound⟩
def t02733 : Card gx false := ⟨Group059.side02733,Group059.side02733_sound⟩
def t02734 : Card gx false := ⟨Group059.side02734,Group059.side02734_sound⟩
def t02735 : Card gx false := ⟨Group059.side02735,Group059.side02735_sound⟩
def t02736 : Card gx false := ⟨Group059.side02736,Group059.side02736_sound⟩
def t02737 : Card gx false := ⟨Group059.side02737,Group059.side02737_sound⟩
def t02738 : Card gx false := ⟨Group059.side02738,Group059.side02738_sound⟩
def t02739 : Card gx false := ⟨Group059.side02739,Group059.side02739_sound⟩
def t02740 : Card gx false := ⟨Group059.side02740,Group059.side02740_sound⟩
def t02741 : Card gx false := ⟨Group059.side02741,Group059.side02741_sound⟩
def t02742 : Card gx false := ⟨Group059.side02742,Group059.side02742_sound⟩
def t02743 : Card gx false := ⟨Group059.side02743,Group059.side02743_sound⟩
def t02744 : Card gx false := ⟨Group059.side02744,Group059.side02744_sound⟩
def t02745 : Card gx false := ⟨Group059.side02745,Group059.side02745_sound⟩
def t02746 : Card gx false := ⟨Group059.side02746,Group059.side02746_sound⟩
def t02747 : Card gx false := ⟨Group059.side02747,Group059.side02747_sound⟩
def t02748 : Card gx false := ⟨Group059.side02748,Group059.side02748_sound⟩
def t02749 : Card gx false := ⟨Group059.side02749,Group059.side02749_sound⟩
def t02750 : Card gx false := ⟨Group059.side02750,Group059.side02750_sound⟩
def t02751 : Card gx false := ⟨Group059.side02751,Group059.side02751_sound⟩
def t02752 : Card gx false := ⟨Group059.side02752,Group059.side02752_sound⟩
def t02753 : Card gx false := ⟨Group059.side02753,Group059.side02753_sound⟩
def t02754 : Card gx false := ⟨Group059.side02754,Group059.side02754_sound⟩
def t02755 : Card gx false := ⟨Group059.side02755,Group059.side02755_sound⟩
def t02756 : Card gx false := ⟨Group059.side02756,Group059.side02756_sound⟩
def t02757 : Card gx false := ⟨Group059.side02757,Group059.side02757_sound⟩
def t02758 : Card gx false := ⟨Group059.side02758,Group059.side02758_sound⟩
def t02759 : Card gx false := ⟨Group059.side02759,Group059.side02759_sound⟩
def t02760 : Card gx false := ⟨Group059.side02760,Group059.side02760_sound⟩
def t02761 : Card gx false := ⟨Group059.side02761,Group059.side02761_sound⟩
def t02762 : Card gx false := ⟨Group059.side02762,Group059.side02762_sound⟩
def t02763 : Card gx false := ⟨Group059.side02763,Group059.side02763_sound⟩
def t02764 : Card gx false := ⟨Group059.side02764,Group059.side02764_sound⟩
def t02765 : Card gx false := ⟨Group059.side02765,Group059.side02765_sound⟩
def t02766 : Card gx false := ⟨Group059.side02766,Group059.side02766_sound⟩
def t02767 : Card gx false := ⟨Group059.side02767,Group059.side02767_sound⟩
def t02768 : Card gx false := ⟨Group059.side02768,Group059.side02768_sound⟩
def t02769 : Card gx false := ⟨Group059.side02769,Group059.side02769_sound⟩
def t02770 : Card gx false := ⟨Group059.side02770,Group059.side02770_sound⟩
def t02771 : Card gx false := ⟨Group059.side02771,Group059.side02771_sound⟩
def t02772 : Card gx false := ⟨Group059.side02772,Group059.side02772_sound⟩
def t02773 : Card gx false := ⟨Group059.side02773,Group059.side02773_sound⟩
def t02774 : Card gx false := ⟨Group059.side02774,Group059.side02774_sound⟩
def t02775 : Card gx false := ⟨Group059.side02775,Group059.side02775_sound⟩
def t02776 : Card gx false := ⟨Group059.side02776,Group059.side02776_sound⟩
def t02777 : Card gx false := ⟨Group059.side02777,Group059.side02777_sound⟩
def t02778 : Card gx false := ⟨Group059.side02778,Group059.side02778_sound⟩
def t02779 : Card gx false := ⟨Group059.side02779,Group059.side02779_sound⟩
def t02780 : Card gx false := ⟨Group059.side02780,Group059.side02780_sound⟩
def t02781 : Card gx false := ⟨Group059.side02781,Group059.side02781_sound⟩
def t02782 : Card gx false := ⟨Group059.side02782,Group059.side02782_sound⟩
def t02783 : Card gx false := ⟨Group059.side02783,Group059.side02783_sound⟩
def t02784 : Card gx false := ⟨Group059.side02784,Group059.side02784_sound⟩
def t02785 : Card gx false := ⟨Group059.side02785,Group059.side02785_sound⟩
def t02786 : Card gx false := ⟨Group059.side02786,Group059.side02786_sound⟩
def t02787 : Card gx false := ⟨Group059.side02787,Group059.side02787_sound⟩
def t02788 : Card gx false := ⟨Group059.side02788,Group059.side02788_sound⟩
def t02789 : Card gx false := ⟨Group059.side02789,Group059.side02789_sound⟩
def t02790 : Card gx false := ⟨Group059.side02790,Group059.side02790_sound⟩
def t02791 : Card gx false := ⟨Group059.side02791,Group059.side02791_sound⟩
def t02792 : Card gx false := ⟨Group059.side02792,Group059.side02792_sound⟩
def t02793 : Card gx false := ⟨Group059.side02793,Group059.side02793_sound⟩
def t02794 : Card gx false := ⟨Group059.side02794,Group059.side02794_sound⟩
def t02795 : Card gx false := ⟨Group059.side02795,Group059.side02795_sound⟩
def t02796 : Card gx false := ⟨Group059.side02796,Group059.side02796_sound⟩
def t02797 : Card gx false := ⟨Group059.side02797,Group059.side02797_sound⟩
def t02798 : Card gx false := ⟨Group059.side02798,Group059.side02798_sound⟩
def t02799 : Card gx false := ⟨Group059.side02799,Group059.side02799_sound⟩
def t02800 : Card gx false := ⟨Group059.side02800,Group059.side02800_sound⟩
def t02801 : Card gx false := ⟨Group059.side02801,Group059.side02801_sound⟩
def t02802 : Card gx false := ⟨Group059.side02802,Group059.side02802_sound⟩
def t02803 : Card gx false := ⟨Group059.side02803,Group059.side02803_sound⟩
def t02804 : Card gx false := ⟨Group059.side02804,Group059.side02804_sound⟩
def t02805 : Card gx false := ⟨Group059.side02805,Group059.side02805_sound⟩
def t02806 : Card gx false := ⟨Group059.side02806,Group059.side02806_sound⟩
def t02807 : Card gx false := ⟨Group059.side02807,Group059.side02807_sound⟩
def t02808 : Card gx false := ⟨Group059.side02808,Group059.side02808_sound⟩
def t02809 : Card gx false := ⟨Group059.side02809,Group059.side02809_sound⟩
def t02810 : Card gx false := ⟨Group059.side02810,Group059.side02810_sound⟩
def t02811 : Card gx false := ⟨Group059.side02811,Group059.side02811_sound⟩
def t02812 : Card gx false := ⟨Group059.side02812,Group059.side02812_sound⟩
def t02813 : Card gx false := ⟨Group059.side02813,Group059.side02813_sound⟩
def t02814 : Card gx false := ⟨Group059.side02814,Group059.side02814_sound⟩
def t02815 : Card gx false := ⟨Group059.side02815,Group059.side02815_sound⟩
def t02816 : Card gx false := ⟨Group059.side02816,Group059.side02816_sound⟩
def t02817 : Card gx false := ⟨Group059.side02817,Group059.side02817_sound⟩
def t02818 : Card gx false := ⟨Group059.side02818,Group059.side02818_sound⟩
def t02819 : Card gx false := ⟨Group059.side02819,Group059.side02819_sound⟩
def t02820 : Card gx false := ⟨Group059.side02820,Group059.side02820_sound⟩
def t02821 : Card gx false := ⟨Group059.side02821,Group059.side02821_sound⟩
def t02822 : Card gx false := ⟨Group059.side02822,Group059.side02822_sound⟩
def t02823 : Card gx false := ⟨Group059.side02823,Group059.side02823_sound⟩
def t02824 : Card gx false := ⟨Group059.side02824,Group059.side02824_sound⟩
def t02825 : Card gx false := ⟨Group059.side02825,Group059.side02825_sound⟩
def t02826 : Card gx false := ⟨Group059.side02826,Group059.side02826_sound⟩
def t02827 : Card gx false := ⟨Group059.side02827,Group059.side02827_sound⟩
def t02828 : Card gx false := ⟨Group059.side02828,Group059.side02828_sound⟩
def t02829 : Card gx false := ⟨Group059.side02829,Group059.side02829_sound⟩
def t02830 : Card gx false := ⟨Group059.side02830,Group059.side02830_sound⟩
def t02831 : Card gx false := ⟨Group059.side02831,Group059.side02831_sound⟩
def t02832 : Card gx false := ⟨Group059.side02832,Group059.side02832_sound⟩
def t02833 : Card gx false := ⟨Group059.side02833,Group059.side02833_sound⟩
def t02834 : Card gx false := ⟨Group059.side02834,Group059.side02834_sound⟩
def t02835 : Card gx false := ⟨Group059.side02835,Group059.side02835_sound⟩
def t02836 : Card gx false := ⟨Group059.side02836,Group059.side02836_sound⟩
def t02837 : Card gx false := ⟨Group059.side02837,Group059.side02837_sound⟩
def t02838 : Card gx false := ⟨Group059.side02838,Group059.side02838_sound⟩
def t02839 : Card gx false := ⟨Group059.side02839,Group059.side02839_sound⟩
def t02840 : Card gx false := ⟨Group059.side02840,Group059.side02840_sound⟩
def t02841 : Card gx false := ⟨Group059.side02841,Group059.side02841_sound⟩
def t02842 : Card gx false := ⟨Group060.side02842,Group060.side02842_sound⟩
def t02843 : Card gx false := ⟨Group060.side02843,Group060.side02843_sound⟩
def t02844 : Card gx false := ⟨Group060.side02844,Group060.side02844_sound⟩
def t02845 : Card gx false := ⟨Group060.side02845,Group060.side02845_sound⟩
def t02846 : Card gx false := ⟨Group060.side02846,Group060.side02846_sound⟩
def t02847 : Card gx false := ⟨Group060.side02847,Group060.side02847_sound⟩
def t02848 : Card gx false := ⟨Group060.side02848,Group060.side02848_sound⟩
def t02849 : Card gx false := ⟨Group060.side02849,Group060.side02849_sound⟩
def t02850 : Card gx false := ⟨Group060.side02850,Group060.side02850_sound⟩
def t02851 : Card gx false := ⟨Group060.side02851,Group060.side02851_sound⟩
def t02852 : Card gx false := ⟨Group060.side02852,Group060.side02852_sound⟩
def t02853 : Card gx false := ⟨Group060.side02853,Group060.side02853_sound⟩
def t02854 : Card gx false := ⟨Group060.side02854,Group060.side02854_sound⟩
def t02855 : Card gx false := ⟨Group060.side02855,Group060.side02855_sound⟩
def t02856 : Card gx false := ⟨Group060.side02856,Group060.side02856_sound⟩
def t02857 : Card gx false := ⟨Group060.side02857,Group060.side02857_sound⟩
def t02858 : Card gx false := ⟨Group060.side02858,Group060.side02858_sound⟩
def t02859 : Card gx false := ⟨Group060.side02859,Group060.side02859_sound⟩
def t02860 : Card gx false := ⟨Group060.side02860,Group060.side02860_sound⟩
def t02861 : Card gx false := ⟨Group060.side02861,Group060.side02861_sound⟩
def t02862 : Card gx false := ⟨Group060.side02862,Group060.side02862_sound⟩
def t02863 : Card gx false := ⟨Group060.side02863,Group060.side02863_sound⟩
def t02864 : Card gx false := ⟨Group060.side02864,Group060.side02864_sound⟩
def t02865 : Card gx false := ⟨Group060.side02865,Group060.side02865_sound⟩
def t02866 : Card gx false := ⟨Group060.side02866,Group060.side02866_sound⟩
def t02867 : Card gx false := ⟨Group060.side02867,Group060.side02867_sound⟩
def t02868 : Card gx false := ⟨Group060.side02868,Group060.side02868_sound⟩
def t02869 : Card gx false := ⟨Group060.side02869,Group060.side02869_sound⟩
def t02870 : Card gx false := ⟨Group060.side02870,Group060.side02870_sound⟩
def t02871 : Card gx false := ⟨Group060.side02871,Group060.side02871_sound⟩
def t02872 : Card gx false := ⟨Group060.side02872,Group060.side02872_sound⟩
def t02873 : Card gx false := ⟨Group060.side02873,Group060.side02873_sound⟩
def t02874 : Card gx false := ⟨Group060.side02874,Group060.side02874_sound⟩
def t02875 : Card gx false := ⟨Group060.side02875,Group060.side02875_sound⟩
def t02876 : Card gx false := ⟨Group060.side02876,Group060.side02876_sound⟩
def t02877 : Card gx false := ⟨Group060.side02877,Group060.side02877_sound⟩
def t02878 : Card gx false := ⟨Group060.side02878,Group060.side02878_sound⟩
def t02879 : Card gx false := ⟨Group060.side02879,Group060.side02879_sound⟩
def t02880 : Card gx false := ⟨Group060.side02880,Group060.side02880_sound⟩
def t02881 : Card gx false := ⟨Group060.side02881,Group060.side02881_sound⟩
def t02882 : Card gx false := ⟨Group060.side02882,Group060.side02882_sound⟩
def t02883 : Card gx false := ⟨Group060.side02883,Group060.side02883_sound⟩
def t02884 : Card gx false := ⟨Group060.side02884,Group060.side02884_sound⟩
def t02885 : Card gx false := ⟨Group060.side02885,Group060.side02885_sound⟩
def t02886 : Card gx false := ⟨Group060.side02886,Group060.side02886_sound⟩
def t02887 : Card gx false := ⟨Group060.side02887,Group060.side02887_sound⟩
def t02888 : Card gx false := ⟨Group060.side02888,Group060.side02888_sound⟩
def t02889 : Card gx false := ⟨Group060.side02889,Group060.side02889_sound⟩
def t02890 : Card gx false := ⟨Group060.side02890,Group060.side02890_sound⟩
def t02891 : Card gx false := ⟨Group060.side02891,Group060.side02891_sound⟩
def t02892 : Card gx false := ⟨Group060.side02892,Group060.side02892_sound⟩
def t02893 : Card gx false := ⟨Group060.side02893,Group060.side02893_sound⟩
def t02894 : Card gx false := ⟨Group060.side02894,Group060.side02894_sound⟩
def t02895 : Card gx false := ⟨Group060.side02895,Group060.side02895_sound⟩
def t02896 : Card gx false := ⟨Group060.side02896,Group060.side02896_sound⟩
def t02897 : Card gx false := ⟨Group060.side02897,Group060.side02897_sound⟩
def t02898 : Card gx false := ⟨Group060.side02898,Group060.side02898_sound⟩
def t02899 : Card gx false := ⟨Group060.side02899,Group060.side02899_sound⟩
def t02900 : Card gx false := ⟨Group060.side02900,Group060.side02900_sound⟩
def t02901 : Card gx false := ⟨Group060.side02901,Group060.side02901_sound⟩
def t02902 : Card gx false := ⟨Group060.side02902,Group060.side02902_sound⟩
def t02903 : Card gx false := ⟨Group060.side02903,Group060.side02903_sound⟩
def t02904 : Card gx false := ⟨Group060.side02904,Group060.side02904_sound⟩
def t02905 : Card gx false := ⟨Group060.side02905,Group060.side02905_sound⟩
def t02906 : Card gx false := ⟨Group060.side02906,Group060.side02906_sound⟩
def t02907 : Card gx false := ⟨Group060.side02907,Group060.side02907_sound⟩
def t02908 : Card gx false := ⟨Group060.side02908,Group060.side02908_sound⟩
def t02909 : Card gx false := ⟨Group060.side02909,Group060.side02909_sound⟩
def t02910 : Card gx false := ⟨Group060.side02910,Group060.side02910_sound⟩
def t02911 : Card gx false := ⟨Group060.side02911,Group060.side02911_sound⟩
def t02912 : Card gx false := ⟨Group060.side02912,Group060.side02912_sound⟩
def t02913 : Card gx false := ⟨Group060.side02913,Group060.side02913_sound⟩
def t02914 : Card gx false := ⟨Group060.side02914,Group060.side02914_sound⟩
def t02915 : Card gx false := ⟨Group060.side02915,Group060.side02915_sound⟩
def t02916 : Card gx false := ⟨Group060.side02916,Group060.side02916_sound⟩
def t02917 : Card gx false := ⟨Group060.side02917,Group060.side02917_sound⟩
def t02918 : Card gx false := ⟨Group060.side02918,Group060.side02918_sound⟩
def t02919 : Card gx false := ⟨Group060.side02919,Group060.side02919_sound⟩
def t02920 : Card gx false := ⟨Group060.side02920,Group060.side02920_sound⟩
def t02921 : Card gx false := ⟨Group060.side02921,Group060.side02921_sound⟩
def t02922 : Card gx false := ⟨Group060.side02922,Group060.side02922_sound⟩
def t02923 : Card gx false := ⟨Group060.side02923,Group060.side02923_sound⟩
def t02924 : Card gx false := ⟨Group060.side02924,Group060.side02924_sound⟩
def t02925 : Card gx false := ⟨Group060.side02925,Group060.side02925_sound⟩
def t02926 : Card gx false := ⟨Group060.side02926,Group060.side02926_sound⟩
def t02927 : Card gx false := ⟨Group060.side02927,Group060.side02927_sound⟩
def t02928 : Card gx false := ⟨Group060.side02928,Group060.side02928_sound⟩
def t02929 : Card gx false := ⟨Group060.side02929,Group060.side02929_sound⟩
def t02930 : Card gx false := ⟨Group060.side02930,Group060.side02930_sound⟩
def t02931 : Card gx false := ⟨Group060.side02931,Group060.side02931_sound⟩
def t02932 : Card gx false := ⟨Group060.side02932,Group060.side02932_sound⟩
def t02933 : Card gx false := ⟨Group060.side02933,Group060.side02933_sound⟩
def t02934 : Card gx false := ⟨Group060.side02934,Group060.side02934_sound⟩
def t02935 : Card gx false := ⟨Group060.side02935,Group060.side02935_sound⟩
def t02936 : Card gx false := ⟨Group060.side02936,Group060.side02936_sound⟩
def t02937 : Card gx false := ⟨Group060.side02937,Group060.side02937_sound⟩
def t02938 : Card gx false := ⟨Group060.side02938,Group060.side02938_sound⟩
def t02939 : Card gx false := ⟨Group060.side02939,Group060.side02939_sound⟩
def t02940 : Card gx false := ⟨Group060.side02940,Group060.side02940_sound⟩
def t02941 : Card gx false := ⟨Group060.side02941,Group060.side02941_sound⟩
def t02942 : Card gx false := ⟨Group060.side02942,Group060.side02942_sound⟩
def t02943 : Card gx false := ⟨Group060.side02943,Group060.side02943_sound⟩
def t02944 : Card gx false := ⟨Group060.side02944,Group060.side02944_sound⟩
def t02945 : Card gx false := ⟨Group060.side02945,Group060.side02945_sound⟩
def t02946 : Card gx false := ⟨Group060.side02946,Group060.side02946_sound⟩
def t02947 : Card gx false := ⟨Group060.side02947,Group060.side02947_sound⟩
def t02948 : Card gx false := ⟨Group060.side02948,Group060.side02948_sound⟩
def t02949 : Card gx false := ⟨Group060.side02949,Group060.side02949_sound⟩
def t02950 : Card gx false := ⟨Group060.side02950,Group060.side02950_sound⟩
def t02951 : Card gx false := ⟨Group060.side02951,Group060.side02951_sound⟩
def t02952 : Card gx false := ⟨Group060.side02952,Group060.side02952_sound⟩
def t02953 : Card gx false := ⟨Group060.side02953,Group060.side02953_sound⟩
def t02954 : Card gx false := ⟨Group060.side02954,Group060.side02954_sound⟩
def t02955 : Card gx false := ⟨Group060.side02955,Group060.side02955_sound⟩
def t02956 : Card gx false := ⟨Group060.side02956,Group060.side02956_sound⟩
def t02957 : Card gx false := ⟨Group060.side02957,Group060.side02957_sound⟩
def t02958 : Card gx false := ⟨Group060.side02958,Group060.side02958_sound⟩
def t02959 : Card gx false := ⟨Group060.side02959,Group060.side02959_sound⟩
def t02960 : Card gx false := ⟨Group060.side02960,Group060.side02960_sound⟩
def t02961 : Card gx false := ⟨Group060.side02961,Group060.side02961_sound⟩
def t02962 : Card gx false := ⟨Group060.side02962,Group060.side02962_sound⟩
def t02963 : Card gx false := ⟨Group060.side02963,Group060.side02963_sound⟩
def t02964 : Card gx false := ⟨Group060.side02964,Group060.side02964_sound⟩
def t02965 : Card gx false := ⟨Group060.side02965,Group060.side02965_sound⟩
def t02966 : Card gx false := ⟨Group060.side02966,Group060.side02966_sound⟩
def t02967 : Card gx false := ⟨Group060.side02967,Group060.side02967_sound⟩
def t02968 : Card gx false := ⟨Group061.side02968,Group061.side02968_sound⟩
def t02969 : Card gx false := ⟨Group061.side02969,Group061.side02969_sound⟩
def t02970 : Card gx false := ⟨Group061.side02970,Group061.side02970_sound⟩
def t02971 : Card gx false := ⟨Group061.side02971,Group061.side02971_sound⟩
def t02972 : Card gx false := ⟨Group061.side02972,Group061.side02972_sound⟩
def t02973 : Card gx false := ⟨Group061.side02973,Group061.side02973_sound⟩
def t02974 : Card gx false := ⟨Group061.side02974,Group061.side02974_sound⟩
def t02975 : Card gx false := ⟨Group061.side02975,Group061.side02975_sound⟩
def t02976 : Card gx false := ⟨Group061.side02976,Group061.side02976_sound⟩
def t02977 : Card gx false := ⟨Group061.side02977,Group061.side02977_sound⟩
def t02978 : Card gx false := ⟨Group061.side02978,Group061.side02978_sound⟩
def t02979 : Card gx false := ⟨Group061.side02979,Group061.side02979_sound⟩
def t02980 : Card gx false := ⟨Group061.side02980,Group061.side02980_sound⟩
def t02981 : Card gx false := ⟨Group061.side02981,Group061.side02981_sound⟩
def t02982 : Card gx false := ⟨Group061.side02982,Group061.side02982_sound⟩
def t02983 : Card gx false := ⟨Group061.side02983,Group061.side02983_sound⟩
def t02984 : Card gx false := ⟨Group061.side02984,Group061.side02984_sound⟩
def t02985 : Card gx false := ⟨Group061.side02985,Group061.side02985_sound⟩
def t02986 : Card gx false := ⟨Group061.side02986,Group061.side02986_sound⟩
def t02987 : Card gx false := ⟨Group061.side02987,Group061.side02987_sound⟩
def t02988 : Card gx false := ⟨Group061.side02988,Group061.side02988_sound⟩
def t02989 : Card gx false := ⟨Group061.side02989,Group061.side02989_sound⟩
def t02990 : Card gx false := ⟨Group061.side02990,Group061.side02990_sound⟩
def t02991 : Card gx false := ⟨Group061.side02991,Group061.side02991_sound⟩
def t02992 : Card gx false := ⟨Group061.side02992,Group061.side02992_sound⟩
def t02993 : Card gx false := ⟨Group061.side02993,Group061.side02993_sound⟩
def t02994 : Card gx false := ⟨Group061.side02994,Group061.side02994_sound⟩
def t02995 : Card gx false := ⟨Group061.side02995,Group061.side02995_sound⟩
def t02996 : Card gx false := ⟨Group061.side02996,Group061.side02996_sound⟩
def t02997 : Card gx false := ⟨Group061.side02997,Group061.side02997_sound⟩
def t02998 : Card gx false := ⟨Group061.side02998,Group061.side02998_sound⟩
def t02999 : Card gx false := ⟨Group061.side02999,Group061.side02999_sound⟩
def t03000 : Card gx false := ⟨Group061.side03000,Group061.side03000_sound⟩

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
(.stop 63 t02535 t01957)
(.left false 62500000000000000000000000
(.stop 63 t02536 t01957)
(.stop 63 t02537 t01957)))
(.right true 23203125000000000000000000
(.left true 9765625000000000000000000
(.stop 63 t02535 t01962)
(.stop 63 t02538 t01962))
(.stop 63 t02539 t01963)))
(.right true 6875000000000000000000000
(.left true 9765625000000000000000000
(.stop 63 t02535 t01964)
(.left false 62500000000000000000000000
(.stop 63 t02536 t01964)
(.stop 63 t02537 t01964)))
(.right true 23203125000000000000000000
(.left true 9765625000000000000000000
(.stop 63 t02535 t01965)
(.left false 62500000000000000000000000
(.stop 95 t02536 t01965)
(.stop 63 t02537 t01965)))
(.left true 9765625000000000000000000
(.stop 63 t02535 t01966)
(.stop 95 t02538 t01966)))))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 9765625000000000000000000
(.stop 63 t02540 t01957)
(.left false 187500000000000000000000000
(.stop 63 t02541 t01957)
(.stop 63 t02542 t01957)))
(.left true 9765625000000000000000000
(.stop 63 t02540 t01960)
(.right true 23203125000000000000000000
(.stop 63 t02543 t01962)
(.stop 63 t02543 t01963))))
(.right true 6875000000000000000000000
(.left true 9765625000000000000000000
(.stop 63 t02540 t01964)
(.left false 187500000000000000000000000
(.stop 63 t02541 t01964)
(.stop 63 t02542 t01964)))
(.right true 23203125000000000000000000
(.left true 9765625000000000000000000
(.stop 63 t02540 t01965)
(.left false 187500000000000000000000000
(.left true 32958984375000000000000000
(.stop 63 t02544 t01965)
(.stop 63 t02545 t01965))
(.stop 63 t02542 t01965)))
(.left true 9765625000000000000000000
(.stop 63 t02540 t01966)
(.left false 187500000000000000000000000
(.stop 63 t02541 t01966)
(.stop 63 t02542 t01966)))))))
(.left false 125000000000000000000000000
(.right false 249000000000000000000000000
(.left true 9765625000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t02535 t01972)
(.right true 23203125000000000000000000
(.stop 63 t02535 t01973)
(.stop 63 t02535 t01974)))
(.left false 62500000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t02536 t01972)
(.left true 32958984375000000000000000
(.stop 95 t02546 t01979)
(.stop 95 t02547 t01979)))
(.right true 6875000000000000000000000
(.stop 63 t02537 t01972)
(.left true 32958984375000000000000000
(.right true 23203125000000000000000000
(.stop 63 t02548 t01973)
(.stop 63 t02548 t01974))
(.stop 95 t02549 t01979)))))
(.left true 9765625000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t02535 t01981)
(.right true 23203125000000000000000000
(.stop 63 t02535 t01982)
(.stop 95 t02535 t01983)))
(.left false 62500000000000000000000000
(.left true 32958984375000000000000000
(.stop 95 t02546 t01984)
(.stop 95 t02547 t01984))
(.left true 32958984375000000000000000
(.right true 6875000000000000000000000
(.stop 63 t02548 t01981)
(.stop 95 t02548 t01985))
(.stop 95 t02549 t01984)))))
(.right false 249000000000000000000000000
(.left true 9765625000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t02540 t01972)
(.right true 23203125000000000000000000
(.stop 63 t02540 t01973)
(.stop 63 t02540 t01974)))
(.left false 187500000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t02541 t01972)
(.right true 23203125000000000000000000
(.stop 95 t02541 t01973)
(.left true 32958984375000000000000000
(.stop 63 t02544 t01974)
(.stop 63 t02545 t01974))))
(.right true 6875000000000000000000000
(.stop 63 t02542 t01972)
(.right true 23203125000000000000000000
(.stop 95 t02542 t01973)
(.stop 95 t02542 t01974)))))
(.left true 9765625000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t02540 t01981)
(.right true 23203125000000000000000000
(.stop 63 t02540 t01982)
(.stop 95 t02540 t01983)))
(.left false 187500000000000000000000000
(.left true 32958984375000000000000000
(.right true 6875000000000000000000000
(.stop 63 t02544 t01981)
(.stop 95 t02544 t01985))
(.stop 95 t02545 t01984))
(.right true 6875000000000000000000000
(.stop 63 t02542 t01981)
(.left true 32958984375000000000000000
(.stop 95 t02550 t01985)
(.stop 95 t02551 t01985))))))))
(.left true 263671875000000000000000000
(.left false 125000000000000000000000000
(.right false 166000000000000000000000000
(.left true 152587890625000000000000000
(.stop 95 t02552 t01989)
(.stop 63 t02553 t01989))
(.left true 152587890625000000000000000
(.stop 95 t02552 t01991)
(.stop 95 t02553 t01991)))
(.right false 166000000000000000000000000
(.left true 152587890625000000000000000
(.right false 83000000000000000000000000
(.left false 187500000000000000000000000
(.stop 63 t02554 t02011)
(.stop 63 t02555 t02011))
(.left false 187500000000000000000000000
(.stop 95 t02554 t02016)
(.stop 95 t02555 t02016)))
(.left false 187500000000000000000000000
(.stop 63 t02556 t01989)
(.stop 63 t02557 t01989)))
(.left true 152587890625000000000000000
(.right false 249000000000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t02554 t01976)
(.stop 95 t02555 t01976))
(.left false 187500000000000000000000000
(.stop 95 t02554 t01984)
(.stop 95 t02555 t01984)))
(.left false 187500000000000000000000000
(.stop 63 t02556 t01991)
(.stop 95 t02557 t01991)))))
(.left false 125000000000000000000000000
(.left true 418701171875000000000000000
(.right false 166000000000000000000000000
(.stop 63 t02558 t01989)
(.stop 63 t02558 t01991))
(.right false 166000000000000000000000000
(.stop 63 t02559 t01989)
(.stop 63 t02559 t01991)))
(.left true 418701171875000000000000000
(.right false 166000000000000000000000000
(.stop 63 t02560 t01989)
(.left false 187500000000000000000000000
(.stop 63 t02561 t01991)
(.stop 63 t02562 t01991)))
(.left false 187500000000000000000000000
(.stop 95 t02563 t01998)
(.right false 166000000000000000000000000
(.stop 63 t02564 t01989)
(.stop 63 t02564 t01991)))))))
(.left true 78125000000000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.left false 375000000000000000000000000
(.right true 6875000000000000000000000
(.left true 9765625000000000000000000
(.stop 63 t02565 t01957)
(.stop 63 t02566 t01957))
(.right true 23203125000000000000000000
(.stop 95 t02567 t01962)
(.stop 63 t02567 t01963)))
(.right true 6875000000000000000000000
(.stop 63 t02568 t01957)
(.right true 23203125000000000000000000
(.stop 63 t02568 t01962)
(.stop 63 t02568 t01963))))
(.left false 375000000000000000000000000
(.right true 6875000000000000000000000
(.left true 9765625000000000000000000
(.stop 63 t02565 t01964)
(.stop 63 t02566 t01964))
(.right true 23203125000000000000000000
(.left true 9765625000000000000000000
(.stop 63 t02565 t01965)
(.right false 124500000000000000000000000
(.stop 63 t02566 t02008)
(.stop 63 t02566 t02009)))
(.right false 124500000000000000000000000
(.stop 63 t02567 t02569)
(.stop 95 t02567 t02570))))
(.right true 6875000000000000000000000
(.stop 63 t02568 t01964)
(.right true 23203125000000000000000000
(.stop 63 t02568 t01965)
(.stop 95 t02568 t01966)))))
(.right false 249000000000000000000000000
(.left false 375000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t02567 t01972)
(.right true 23203125000000000000000000
(.left true 9765625000000000000000000
(.stop 63 t02565 t01973)
(.stop 95 t02566 t01973))
(.left true 9765625000000000000000000
(.stop 63 t02565 t01974)
(.left true 32958984375000000000000000
(.stop 63 t02571 t01974)
(.stop 63 t02572 t01974)))))
(.right true 6875000000000000000000000
(.stop 63 t02568 t01972)
(.right true 23203125000000000000000000
(.stop 95 t02568 t01973)
(.right false 207500000000000000000000000
(.stop 95 t02568 t02573)
(.stop 95 t02568 t02574)))))
(.left false 375000000000000000000000000
(.left true 9765625000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t02565 t01981)
(.stop 95 t02565 t01985))
(.right true 6875000000000000000000000
(.stop 63 t02566 t01981)
(.left true 32958984375000000000000000
(.stop 95 t02571 t01985)
(.right true 23203125000000000000000000
(.stop 63 t02572 t01982)
(.stop 95 t02572 t01983)))))
(.right true 6875000000000000000000000
(.stop 63 t02568 t01981)
(.right true 23203125000000000000000000
(.stop 95 t02568 t01982)
(.stop 95 t02568 t01983))))))
(.left true 263671875000000000000000000
(.left false 375000000000000000000000000
(.right false 166000000000000000000000000
(.left true 152587890625000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t02575 t01957)
(.stop 95 t02575 t01960))
(.right true 6875000000000000000000000
(.stop 63 t02575 t01964)
(.right true 23203125000000000000000000
(.stop 63 t02575 t01965)
(.stop 63 t02575 t01966))))
(.right false 83000000000000000000000000
(.left false 312500000000000000000000000
(.stop 63 t02576 t02011)
(.stop 63 t02577 t02011))
(.left false 312500000000000000000000000
(.stop 63 t02576 t02016)
(.stop 95 t02577 t02016))))
(.left true 152587890625000000000000000
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t02575 t01972)
(.left false 312500000000000000000000000
(.stop 95 t02578 t01979)
(.stop 95 t02579 t01979)))
(.left false 312500000000000000000000000
(.stop 95 t02578 t01984)
(.stop 95 t02579 t01984)))
(.right false 249000000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t02576 t01976)
(.stop 95 t02577 t01976))
(.left false 312500000000000000000000000
(.stop 95 t02576 t01984)
(.stop 95 t02577 t01984)))))
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.left true 152587890625000000000000000
(.right true 6875000000000000000000000
(.stop 63 t02580 t01957)
(.stop 95 t02580 t01960))
(.right true 6875000000000000000000000
(.stop 63 t02581 t01957)
(.stop 95 t02581 t01960)))
(.left true 152587890625000000000000000
(.right true 6875000000000000000000000
(.stop 63 t02580 t01964)
(.right true 23203125000000000000000000
(.stop 63 t02580 t01965)
(.stop 63 t02580 t01966)))
(.right true 6875000000000000000000000
(.stop 63 t02581 t01964)
(.right true 23203125000000000000000000
(.stop 63 t02581 t01965)
(.stop 63 t02581 t01966)))))
(.right false 249000000000000000000000000
(.left true 152587890625000000000000000
(.right true 6875000000000000000000000
(.stop 63 t02580 t01972)
(.right true 23203125000000000000000000
(.stop 63 t02580 t01973)
(.stop 63 t02580 t01974)))
(.right true 6875000000000000000000000
(.stop 63 t02581 t01972)
(.right true 23203125000000000000000000
(.stop 63 t02581 t01973)
(.stop 95 t02581 t01974))))
(.left true 152587890625000000000000000
(.right true 6875000000000000000000000
(.stop 63 t02580 t01981)
(.stop 95 t02580 t01985))
(.left true 203094482421875000000000000
(.stop 95 t02582 t01984)
(.stop 95 t02583 t01984))))))
(.left false 375000000000000000000000000
(.left true 418701171875000000000000000
(.right false 166000000000000000000000000
(.left false 312500000000000000000000000
(.stop 63 t02584 t01989)
(.stop 95 t02585 t01989))
(.left false 312500000000000000000000000
(.stop 95 t02584 t01991)
(.stop 95 t02585 t01991)))
(.right false 166000000000000000000000000
(.left false 312500000000000000000000000
(.stop 63 t02586 t01989)
(.stop 63 t02587 t01989))
(.left false 312500000000000000000000000
(.stop 95 t02586 t01991)
(.stop 95 t02587 t01991))))
(.left true 418701171875000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.left false 437500000000000000000000000
(.stop 63 t02588 t02011)
(.stop 95 t02589 t02011))
(.right true 6875000000000000000000000
(.stop 63 t02590 t01964)
(.left false 437500000000000000000000000
(.stop 63 t02588 t02012)
(.stop 95 t02589 t02012))))
(.right false 249000000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t02588 t01976)
(.stop 95 t02589 t01976))
(.left false 437500000000000000000000000
(.stop 95 t02588 t01984)
(.stop 95 t02589 t01984))))
(.right false 166000000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t02591 t01989)
(.left true 514984130859375000000000000
(.stop 63 t02592 t01989)
(.stop 63 t02593 t01989)))
(.left false 437500000000000000000000000
(.left true 514984130859375000000000000
(.stop 63 t02594 t01991)
(.stop 63 t02595 t01991))
(.left true 514984130859375000000000000
(.stop 63 t02592 t01991)
(.stop 63 t02593 t01991)))))))))
(.left true 2109375000000000000000000000
(.left false 250000000000000000000000000
(.left true 1220703125000000000000000000
(.left false 125000000000000000000000000
(.left true 889892578125000000000000000
(.left true 749664306640625000000000000
(.stop 63 t02596 t01998)
(.left false 62500000000000000000000000
(.stop 63 t02597 t01998)
(.stop 63 t02598 t01998)))
(.left true 1046600341796875000000000000
(.left false 62500000000000000000000000
(.stop 63 t02599 t01998)
(.stop 63 t02600 t01998))
(.left false 62500000000000000000000000
(.stop 47 t02601 t01998)
(.stop 63 t02602 t01998))))
(.left true 889892578125000000000000000
(.left true 749664306640625000000000000
(.stop 95 t02603 t01998)
(.left false 187500000000000000000000000
(.stop 63 t02604 t01998)
(.stop 63 t02605 t01998)))
(.left true 1046600341796875000000000000
(.left false 187500000000000000000000000
(.right false 166000000000000000000000000
(.stop 63 t02606 t01989)
(.stop 63 t02606 t01991))
(.right false 166000000000000000000000000
(.stop 63 t02607 t01989)
(.stop 63 t02607 t01991)))
(.left false 187500000000000000000000000
(.right false 166000000000000000000000000
(.stop 63 t02608 t01989)
(.stop 63 t02608 t01991))
(.right false 166000000000000000000000000
(.left true 1131420135498046875000000000
(.stop 63 t02609 t01989)
(.stop 47 t02610 t01989))
(.left true 1131420135498046875000000000
(.stop 63 t02609 t01991)
(.stop 47 t02610 t01991)))))))
(.left true 1624755859375000000000000000
(.left false 125000000000000000000000000
(.left true 1413116455078125000000000000
(.left false 62500000000000000000000000
(.stop 47 t02611 t01998)
(.stop 47 t02612 t01998))
(.left false 62500000000000000000000000
(.stop 47 t02613 t01998)
(.stop 47 t02614 t01998)))
(.left true 1413116455078125000000000000
(.left false 187500000000000000000000000
(.left true 1314563751220703125000000000
(.stop 47 t02615 t01998)
(.stop 47 t02616 t01998))
(.left true 1314563751220703125000000000
(.right false 166000000000000000000000000
(.stop 47 t02617 t01989)
(.stop 47 t02617 t01991))
(.stop 47 t02618 t01998)))
(.left false 187500000000000000000000000
(.stop 47 t02619 t01998)
(.stop 63 t02620 t01998))))
(.left false 125000000000000000000000000
(.left true 1856536865234375000000000000
(.stop 47 t02621 t01998)
(.stop 31 t02622 t01998))
(.left true 1856536865234375000000000000
(.stop 47 t02623 t01998)
(.stop 31 t02624 t01998)))))
(.left true 1220703125000000000000000000
(.left false 375000000000000000000000000
(.left true 889892578125000000000000000
(.left false 312500000000000000000000000
(.left true 749664306640625000000000000
(.stop 63 t02625 t01998)
(.stop 63 t02626 t01998))
(.left true 749664306640625000000000000
(.stop 63 t02627 t01998)
(.stop 95 t02628 t01998)))
(.left true 1046600341796875000000000000
(.left false 312500000000000000000000000
(.right false 166000000000000000000000000
(.left true 966129302978515625000000000
(.stop 63 t02629 t01989)
(.stop 63 t02630 t01989))
(.left true 966129302978515625000000000
(.stop 63 t02629 t01991)
(.stop 63 t02630 t01991)))
(.right false 166000000000000000000000000
(.left true 966129302978515625000000000
(.stop 63 t02631 t01989)
(.stop 63 t02632 t01989))
(.left true 966129302978515625000000000
(.stop 63 t02631 t01991)
(.stop 63 t02632 t01991))))
(.left false 312500000000000000000000000
(.right false 166000000000000000000000000
(.left true 1131420135498046875000000000
(.stop 95 t02633 t01989)
(.left false 281250000000000000000000000
(.stop 47 t02634 t01989)
(.stop 63 t02635 t01989)))
(.left true 1131420135498046875000000000
(.left false 281250000000000000000000000
(.stop 63 t02636 t01991)
(.stop 63 t02637 t01991))
(.left false 281250000000000000000000000
(.stop 47 t02634 t01991)
(.stop 63 t02635 t01991))))
(.right false 166000000000000000000000000
(.left true 1131420135498046875000000000
(.left false 343750000000000000000000000
(.stop 63 t02638 t01989)
(.stop 95 t02639 t01989))
(.left false 343750000000000000000000000
(.stop 63 t02640 t01989)
(.left true 1175496578216552734375000000
(.stop 63 t02641 t01989)
(.stop 95 t02642 t01989))))
(.left true 1131420135498046875000000000
(.left false 343750000000000000000000000
(.stop 63 t02638 t01991)
(.stop 95 t02639 t01991))
(.left false 343750000000000000000000000
(.right false 249000000000000000000000000
(.stop 63 t02640 t01976)
(.stop 63 t02640 t01984))
(.right false 249000000000000000000000000
(.stop 95 t02643 t01976)
(.stop 95 t02643 t01984))))))))
(.left true 889892578125000000000000000
(.left false 437500000000000000000000000
(.right false 166000000000000000000000000
(.left true 749664306640625000000000000
(.stop 63 t02644 t01989)
(.stop 63 t02645 t01989))
(.left true 749664306640625000000000000
(.stop 63 t02644 t01991)
(.stop 63 t02645 t01991)))
(.right false 166000000000000000000000000
(.left true 749664306640625000000000000
(.stop 63 t02646 t01989)
(.stop 95 t02647 t01989))
(.left true 749664306640625000000000000
(.stop 63 t02646 t01991)
(.stop 95 t02647 t01991))))
(.left true 1046600341796875000000000000
(.left false 437500000000000000000000000
(.right false 166000000000000000000000000
(.left true 966129302978515625000000000
(.stop 63 t02648 t01989)
(.stop 95 t02649 t01989))
(.left true 966129302978515625000000000
(.stop 63 t02648 t01991)
(.stop 95 t02649 t01991)))
(.right false 166000000000000000000000000
(.left true 966129302978515625000000000
(.stop 63 t02650 t01989)
(.left false 468750000000000000000000000
(.stop 95 t02651 t01989)
(.stop 95 t02652 t01989)))
(.left true 966129302978515625000000000
(.stop 95 t02650 t01991)
(.left false 468750000000000000000000000
(.stop 95 t02651 t01991)
(.stop 95 t02652 t01991)))))
(.left false 437500000000000000000000000
(.right false 166000000000000000000000000
(.left true 1131420135498046875000000000
(.left false 406250000000000000000000000
(.right false 83000000000000000000000000
(.stop 95 t02653 t02011)
(.stop 95 t02653 t02016))
(.right false 83000000000000000000000000
(.stop 95 t02654 t02011)
(.stop 95 t02654 t02016)))
(.left false 406250000000000000000000000
(.left true 1175496578216552734375000000
(.right false 83000000000000000000000000
(.stop 63 t02655 t02011)
(.stop 95 t02655 t02016))
(.right false 83000000000000000000000000
(.stop 95 t02656 t02011)
(.stop 95 t02656 t02016)))
(.left true 1175496578216552734375000000
(.right false 83000000000000000000000000
(.stop 95 t02657 t02011)
(.stop 95 t02657 t02016))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t02658 t01957)
(.stop 63 t02658 t01960))
(.right true 6875000000000000000000000
(.stop 95 t02658 t01964)
(.stop 63 t02658 t02012))))))
(.left true 1131420135498046875000000000
(.left false 406250000000000000000000000
(.right false 249000000000000000000000000
(.stop 95 t02653 t01976)
(.stop 95 t02653 t01984))
(.right false 249000000000000000000000000
(.stop 95 t02654 t01976)
(.stop 95 t02654 t01984)))
(.left false 406250000000000000000000000
(.right false 249000000000000000000000000
(.left true 1175496578216552734375000000
(.stop 95 t02655 t01976)
(.stop 95 t02656 t01976))
(.left true 1175496578216552734375000000
(.stop 95 t02655 t01984)
(.stop 95 t02656 t01984)))
(.right false 249000000000000000000000000
(.left true 1175496578216552734375000000
(.stop 95 t02657 t01976)
(.right true 6875000000000000000000000
(.stop 95 t02658 t01972)
(.stop 63 t02658 t01979)))
(.left true 1175496578216552734375000000
(.stop 95 t02657 t01984)
(.right true 6875000000000000000000000
(.stop 95 t02658 t01981)
(.stop 63 t02658 t01985)))))))
(.right false 166000000000000000000000000
(.left true 1131420135498046875000000000
(.left false 468750000000000000000000000
(.right false 83000000000000000000000000
(.stop 95 t02659 t02011)
(.stop 127 t02659 t02016))
(.right false 83000000000000000000000000
(.stop 127 t02660 t02011)
(.right true 6875000000000000000000000
(.stop 95 t02660 t01964)
(.stop 63 t02660 t02012))))
(.left false 468750000000000000000000000
(.left true 1175496578216552734375000000
(.right false 83000000000000000000000000
(.stop 159 t02661 t02011)
(.right true 6875000000000000000000000
(.stop 95 t02661 t01964)
(.stop 63 t02661 t02012)))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t02662 t01957)
(.stop 63 t02662 t01960))
(.right true 6875000000000000000000000
(.stop 95 t02662 t01964)
(.stop 63 t02662 t02012))))
(.right false 83000000000000000000000000
(.left true 1175496578216552734375000000
(.right true 6875000000000000000000000
(.stop 95 t02663 t01957)
(.stop 63 t02663 t01960))
(.right true 6875000000000000000000000
(.stop 127 t02664 t01957)
(.stop 63 t02664 t01960)))
(.left true 1175496578216552734375000000
(.right true 6875000000000000000000000
(.stop 95 t02663 t01964)
(.stop 63 t02663 t02012))
(.right true 6875000000000000000000000
(.stop 127 t02664 t01964)
(.stop 63 t02664 t02012))))))
(.left true 1131420135498046875000000000
(.left false 468750000000000000000000000
(.right false 249000000000000000000000000
(.stop 95 t02659 t01976)
(.stop 95 t02659 t01984))
(.right false 249000000000000000000000000
(.stop 159 t02660 t01976)
(.stop 127 t02660 t01984)))
(.left false 468750000000000000000000000
(.right false 249000000000000000000000000
(.left true 1175496578216552734375000000
(.right true 6875000000000000000000000
(.stop 95 t02661 t01972)
(.stop 63 t02661 t01979))
(.right true 6875000000000000000000000
(.stop 95 t02662 t01972)
(.stop 63 t02662 t01979)))
(.left true 1175496578216552734375000000
(.stop 127 t02661 t01984)
(.right true 6875000000000000000000000
(.stop 95 t02662 t01981)
(.stop 63 t02662 t01985))))
(.right false 249000000000000000000000000
(.left true 1175496578216552734375000000
(.right true 6875000000000000000000000
(.stop 95 t02663 t01972)
(.stop 63 t02663 t01979))
(.right true 6875000000000000000000000
(.stop 127 t02664 t01972)
(.stop 63 t02664 t01979)))
(.left true 1175496578216552734375000000
(.right true 6875000000000000000000000
(.stop 95 t02663 t01981)
(.stop 63 t02663 t01985))
(.right true 6875000000000000000000000
(.stop 127 t02664 t01981)
(.stop 63 t02664 t01985)))))))))))
(.left false 375000000000000000000000000
(.left true 1624755859375000000000000000
(.left true 1413116455078125000000000000
(.left false 312500000000000000000000000
(.left true 1314563751220703125000000000
(.right false 166000000000000000000000000
(.left false 281250000000000000000000000
(.stop 47 t02665 t01989)
(.stop 63 t02666 t01989))
(.left false 281250000000000000000000000
(.stop 47 t02665 t01991)
(.stop 63 t02666 t01991)))
(.right false 166000000000000000000000000
(.stop 63 t02667 t01989)
(.stop 63 t02667 t01991)))
(.left true 1314563751220703125000000000
(.right false 166000000000000000000000000
(.left false 343750000000000000000000000
(.stop 63 t02668 t01989)
(.left true 1267054080963134765625000000
(.stop 63 t02669 t01989)
(.stop 63 t02670 t01989)))
(.left false 343750000000000000000000000
(.stop 95 t02668 t01991)
(.left true 1267054080963134765625000000
(.stop 95 t02669 t01991)
(.stop 63 t02670 t01991))))
(.right false 166000000000000000000000000
(.left false 343750000000000000000000000
(.stop 47 t02671 t01989)
(.stop 63 t02672 t01989))
(.left false 343750000000000000000000000
(.stop 63 t02671 t01991)
(.stop 63 t02672 t01991)))))
(.left false 312500000000000000000000000
(.left true 1516475677490234375000000000
(.stop 47 t02673 t01998)
(.stop 47 t02674 t01998))
(.left true 1516475677490234375000000000
(.right false 166000000000000000000000000
(.stop 47 t02675 t01989)
(.stop 63 t02675 t01991))
(.stop 47 t02676 t01998))))
(.left true 1856536865234375000000000000
(.left false 312500000000000000000000000
(.stop 47 t02677 t01998)
(.stop 47 t02678 t01998))
(.stop 31 t02679 t01998)))
(.left true 1624755859375000000000000000
(.left true 1413116455078125000000000000
(.left false 437500000000000000000000000
(.left true 1314563751220703125000000000
(.right false 166000000000000000000000000
(.left false 406250000000000000000000000
(.left true 1267054080963134765625000000
(.right false 83000000000000000000000000
(.stop 95 t02680 t02011)
(.stop 95 t02680 t02016))
(.right false 83000000000000000000000000
(.stop 63 t02681 t02011)
(.stop 63 t02681 t02016)))
(.left true 1267054080963134765625000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t02682 t01957)
(.stop 63 t02682 t01960))
(.right true 6875000000000000000000000
(.stop 95 t02682 t01964)
(.stop 63 t02682 t02012)))
(.right false 83000000000000000000000000
(.left false 421875000000000000000000000
(.stop 63 t02683 t02011)
(.stop 95 t02684 t02011))
(.right true 6875000000000000000000000
(.stop 95 t02685 t01964)
(.stop 47 t02685 t02012)))))
(.left false 406250000000000000000000000
(.left true 1267054080963134765625000000
(.right false 249000000000000000000000000
(.stop 95 t02680 t01976)
(.stop 95 t02680 t01984))
(.right false 249000000000000000000000000
(.stop 63 t02681 t01976)
(.stop 63 t02681 t01984)))
(.left true 1267054080963134765625000000
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t02682 t01972)
(.stop 63 t02682 t01979))
(.right true 6875000000000000000000000
(.stop 95 t02682 t01981)
(.stop 63 t02682 t01985)))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t02685 t01972)
(.stop 63 t02685 t01979))
(.right true 6875000000000000000000000
(.stop 95 t02685 t01981)
(.stop 63 t02685 t01985))))))
(.right false 166000000000000000000000000
(.left false 406250000000000000000000000
(.left true 1363246440887451171875000000
(.stop 63 t02686 t01989)
(.stop 63 t02687 t01989))
(.left true 1363246440887451171875000000
(.right false 83000000000000000000000000
(.stop 95 t02688 t02011)
(.stop 95 t02688 t02016))
(.stop 63 t02689 t01989)))
(.left false 406250000000000000000000000
(.left true 1363246440887451171875000000
(.stop 95 t02686 t01991)
(.stop 63 t02687 t01991))
(.left true 1363246440887451171875000000
(.right false 249000000000000000000000000
(.stop 95 t02688 t01976)
(.stop 95 t02688 t01984))
(.stop 63 t02689 t01991)))))
(.left true 1314563751220703125000000000
(.right false 166000000000000000000000000
(.left false 468750000000000000000000000
(.left true 1267054080963134765625000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t02690 t01957)
(.stop 63 t02690 t01960))
(.right true 6875000000000000000000000
(.stop 127 t02690 t01964)
(.stop 63 t02690 t02012)))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t02691 t01957)
(.stop 63 t02691 t01960))
(.right true 6875000000000000000000000
(.stop 127 t02691 t01964)
(.stop 63 t02691 t02012))))
(.left true 1267054080963134765625000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left false 484375000000000000000000000
(.stop 95 t02692 t01957)
(.stop 95 t02693 t01957))
(.stop 63 t02694 t01960))
(.right true 6875000000000000000000000
(.left false 484375000000000000000000000
(.stop 95 t02692 t01964)
(.stop 95 t02693 t01964))
(.stop 63 t02694 t02012)))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left false 484375000000000000000000000
(.stop 95 t02695 t01957)
(.stop 95 t02696 t01957))
(.stop 63 t02697 t01960))
(.right true 6875000000000000000000000
(.left false 484375000000000000000000000
(.stop 95 t02695 t01964)
(.stop 95 t02696 t01964))
(.stop 63 t02697 t02012)))))
(.left false 468750000000000000000000000
(.right false 249000000000000000000000000
(.left true 1267054080963134765625000000
(.right true 6875000000000000000000000
(.stop 127 t02690 t01972)
(.stop 63 t02690 t01979))
(.right true 6875000000000000000000000
(.stop 127 t02691 t01972)
(.stop 63 t02691 t01979)))
(.left true 1267054080963134765625000000
(.right true 6875000000000000000000000
(.stop 127 t02690 t01981)
(.stop 63 t02690 t01985))
(.right true 6875000000000000000000000
(.stop 127 t02691 t01981)
(.stop 63 t02691 t01985))))
(.right false 249000000000000000000000000
(.left true 1267054080963134765625000000
(.right true 6875000000000000000000000
(.left false 484375000000000000000000000
(.stop 95 t02692 t01972)
(.stop 95 t02693 t01972))
(.stop 63 t02694 t01979))
(.right true 6875000000000000000000000
(.left false 484375000000000000000000000
(.stop 95 t02695 t01972)
(.stop 95 t02696 t01972))
(.stop 63 t02697 t01979)))
(.left true 1267054080963134765625000000
(.right true 6875000000000000000000000
(.left false 484375000000000000000000000
(.stop 95 t02692 t01981)
(.stop 95 t02693 t01981))
(.stop 63 t02694 t01985))
(.right true 6875000000000000000000000
(.left false 484375000000000000000000000
(.stop 95 t02695 t01981)
(.stop 95 t02696 t01981))
(.stop 63 t02697 t01985))))))
(.right false 166000000000000000000000000
(.left false 468750000000000000000000000
(.left true 1363246440887451171875000000
(.right false 83000000000000000000000000
(.left false 453125000000000000000000000
(.stop 95 t02698 t02011)
(.stop 95 t02699 t02011))
(.right true 6875000000000000000000000
(.stop 95 t02700 t01964)
(.stop 47 t02700 t02012)))
(.stop 95 t02701 t01989))
(.left true 1363246440887451171875000000
(.right false 83000000000000000000000000
(.left false 484375000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t02702 t01957)
(.stop 47 t02702 t01960))
(.right true 6875000000000000000000000
(.stop 95 t02703 t01957)
(.stop 63 t02703 t01960)))
(.right true 6875000000000000000000000
(.stop 159 t02704 t01964)
(.stop 63 t02704 t02012)))
(.right false 83000000000000000000000000
(.stop 95 t02705 t02011)
(.stop 127 t02705 t02016))))
(.left false 468750000000000000000000000
(.left true 1363246440887451171875000000
(.right false 249000000000000000000000000
(.left false 453125000000000000000000000
(.stop 95 t02698 t01976)
(.stop 95 t02699 t01976))
(.left false 453125000000000000000000000
(.stop 95 t02698 t01984)
(.stop 95 t02699 t01984)))
(.right false 249000000000000000000000000
(.stop 63 t02701 t01976)
(.stop 63 t02701 t01984)))
(.left true 1363246440887451171875000000
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 191 t02704 t01972)
(.stop 63 t02704 t01979))
(.left false 484375000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t02702 t01981)
(.stop 63 t02702 t01985))
(.right true 6875000000000000000000000
(.stop 95 t02703 t01981)
(.stop 63 t02703 t01985))))
(.right false 249000000000000000000000000
(.stop 127 t02705 t01976)
(.stop 95 t02705 t01984)))))))
(.left false 437500000000000000000000000
(.left true 1516475677490234375000000000
(.right false 166000000000000000000000000
(.left false 406250000000000000000000000
(.stop 47 t02706 t01989)
(.stop 63 t02707 t01989))
(.left false 406250000000000000000000000
(.stop 47 t02706 t01991)
(.stop 63 t02707 t01991)))
(.stop 47 t02708 t01998))
(.left true 1516475677490234375000000000
(.right false 166000000000000000000000000
(.left false 468750000000000000000000000
(.stop 63 t02709 t01989)
(.left true 1464188098907470703125000000
(.stop 63 t02710 t01989)
(.stop 47 t02711 t01989)))
(.left false 468750000000000000000000000
(.stop 95 t02709 t01991)
(.left true 1464188098907470703125000000
(.stop 63 t02710 t01991)
(.stop 47 t02711 t01991))))
(.right false 166000000000000000000000000
(.stop 63 t02712 t01989)
(.stop 63 t02712 t01991)))))
(.left true 1856536865234375000000000000
(.left false 437500000000000000000000000
(.stop 47 t02713 t01998)
(.stop 63 t02714 t01998))
(.stop 47 t02715 t01998))))))
(.left true 3349609375000000000000000000
(.left false 250000000000000000000000000
(.left true 2681884765625000000000000000
(.left false 125000000000000000000000000
(.stop 31 t02716 t01998)
(.stop 31 t02717 t01998))
(.left false 125000000000000000000000000
(.stop 23 t02718 t01998)
(.stop 23 t02719 t01998)))
(.left true 2681884765625000000000000000
(.left false 375000000000000000000000000
(.stop 31 t02720 t01998)
(.left true 2384185791015625000000000000
(.stop 31 t02721 t01998)
(.stop 23 t02722 t01998)))
(.left false 375000000000000000000000000
(.stop 23 t02723 t01998)
(.stop 23 t02724 t01998))))
(.left false 250000000000000000000000000
(.left true 4119873046875000000000000000
(.stop 23 t02725 t01998)
(.stop 23 t02726 t01998))
(.left true 4119873046875000000000000000
(.left false 375000000000000000000000000
(.stop 23 t02727 t01998)
(.stop 23 t02728 t01998))
(.left false 375000000000000000000000000
(.stop 15 t02729 t01998)
(.stop 15 t02730 t01998)))))))
(.left true 625000000000000000000000000
(.left false 750000000000000000000000000
(.left true 78125000000000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t02731 t01957)
(.right true 23203125000000000000000000
(.stop 63 t02731 t01962)
(.stop 63 t02731 t01963)))
(.right true 6875000000000000000000000
(.stop 63 t02731 t01964)
(.right true 23203125000000000000000000
(.stop 95 t02731 t01965)
(.stop 95 t02731 t01966))))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t02731 t01972)
(.right true 23203125000000000000000000
(.stop 95 t02731 t01973)
(.right false 207500000000000000000000000
(.stop 95 t02731 t02573)
(.stop 95 t02731 t02574))))
(.right true 6875000000000000000000000
(.stop 63 t02731 t01981)
(.right true 23203125000000000000000000
(.stop 95 t02731 t01982)
(.stop 95 t02731 t01983)))))
(.left true 263671875000000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.left false 625000000000000000000000000
(.right true 6875000000000000000000000
(.left true 152587890625000000000000000
(.stop 63 t02732 t01957)
(.stop 63 t02733 t01957))
(.right true 23203125000000000000000000
(.stop 95 t02734 t01962)
(.stop 95 t02734 t01963)))
(.right true 6875000000000000000000000
(.stop 95 t02735 t01957)
(.right true 23203125000000000000000000
(.stop 95 t02735 t01962)
(.stop 95 t02735 t01963))))
(.left false 625000000000000000000000000
(.right true 6875000000000000000000000
(.left true 152587890625000000000000000
(.stop 63 t02732 t01964)
(.stop 63 t02733 t01964))
(.right true 23203125000000000000000000
(.left true 152587890625000000000000000
(.stop 63 t02732 t01965)
(.stop 63 t02733 t01965))
(.left true 152587890625000000000000000
(.stop 63 t02732 t01966)
(.stop 63 t02733 t01966))))
(.right true 6875000000000000000000000
(.stop 95 t02735 t01964)
(.right true 23203125000000000000000000
(.left true 152587890625000000000000000
(.stop 63 t02736 t01965)
(.stop 63 t02737 t01965))
(.stop 95 t02735 t01966)))))
(.right false 249000000000000000000000000
(.left false 625000000000000000000000000
(.left true 152587890625000000000000000
(.right true 6875000000000000000000000
(.stop 63 t02732 t01972)
(.right true 23203125000000000000000000
(.stop 63 t02732 t01973)
(.stop 63 t02732 t01974)))
(.right true 6875000000000000000000000
(.stop 63 t02733 t01972)
(.right true 23203125000000000000000000
(.stop 63 t02733 t01973)
(.stop 95 t02733 t01974))))
(.right true 6875000000000000000000000
(.stop 95 t02735 t01972)
(.left true 152587890625000000000000000
(.right true 23203125000000000000000000
(.stop 63 t02736 t01973)
(.stop 63 t02736 t01974))
(.right true 23203125000000000000000000
(.stop 63 t02737 t01973)
(.stop 95 t02737 t01974)))))
(.left false 625000000000000000000000000
(.left true 152587890625000000000000000
(.right true 6875000000000000000000000
(.stop 63 t02732 t01981)
(.stop 95 t02732 t01985))
(.stop 95 t02733 t01984))
(.left true 152587890625000000000000000
(.right true 6875000000000000000000000
(.stop 63 t02736 t01981)
(.stop 95 t02736 t01985))
(.stop 95 t02737 t01984)))))
(.left false 625000000000000000000000000
(.right false 166000000000000000000000000
(.left true 418701171875000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t02738 t01957)
(.stop 95 t02738 t01960))
(.right true 6875000000000000000000000
(.stop 63 t02738 t01964)
(.right true 23203125000000000000000000
(.stop 95 t02738 t01965)
(.stop 95 t02738 t01966))))
(.right false 83000000000000000000000000
(.left true 514984130859375000000000000
(.stop 95 t02739 t02011)
(.stop 95 t02740 t02011))
(.left true 514984130859375000000000000
(.stop 95 t02739 t02016)
(.stop 95 t02740 t02016))))
(.left true 418701171875000000000000000
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t02738 t01972)
(.left true 335235595703125000000000000
(.stop 63 t02741 t01979)
(.stop 95 t02742 t01979)))
(.left true 335235595703125000000000000
(.stop 95 t02741 t01984)
(.stop 95 t02742 t01984)))
(.right false 249000000000000000000000000
(.left true 514984130859375000000000000
(.stop 95 t02739 t01976)
(.stop 95 t02740 t01976))
(.left true 514984130859375000000000000
(.stop 95 t02739 t01984)
(.stop 95 t02740 t01984)))))
(.right false 166000000000000000000000000
(.left true 418701171875000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t02743 t01957)
(.stop 95 t02743 t01960))
(.right true 6875000000000000000000000
(.stop 63 t02743 t01964)
(.right true 23203125000000000000000000
(.stop 95 t02743 t01965)
(.stop 95 t02743 t01966))))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t02744 t01957)
(.left true 514984130859375000000000000
(.stop 63 t02745 t01960)
(.stop 95 t02746 t01960)))
(.right true 6875000000000000000000000
(.stop 95 t02744 t01964)
(.left true 514984130859375000000000000
(.stop 95 t02745 t02012)
(.stop 95 t02746 t02012)))))
(.left true 418701171875000000000000000
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t02743 t01972)
(.right true 23203125000000000000000000
(.stop 95 t02743 t01973)
(.stop 95 t02743 t01974)))
(.left true 335235595703125000000000000
(.stop 95 t02747 t01984)
(.stop 95 t02748 t01984)))
(.right false 249000000000000000000000000
(.left true 514984130859375000000000000
(.stop 95 t02745 t01976)
(.stop 95 t02746 t01976))
(.left true 514984130859375000000000000
(.stop 95 t02745 t01984)
(.stop 95 t02746 t01984))))))))
(.left true 78125000000000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t02749 t01957)
(.stop 95 t02749 t01960))
(.right true 6875000000000000000000000
(.stop 63 t02749 t01964)
(.right true 23203125000000000000000000
(.stop 63 t02749 t01965)
(.stop 63 t02749 t01966))))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t02749 t01972)
(.right true 23203125000000000000000000
(.stop 63 t02749 t01973)
(.stop 95 t02749 t01974)))
(.right true 6875000000000000000000000
(.stop 63 t02749 t01981)
(.right true 23203125000000000000000000
(.stop 63 t02749 t01982)
(.stop 95 t02749 t01983)))))
(.left true 263671875000000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 152587890625000000000000000
(.stop 63 t02750 t01957)
(.stop 95 t02751 t01957))
(.right true 23203125000000000000000000
(.stop 95 t02752 t01962)
(.stop 95 t02752 t01963)))
(.right true 6875000000000000000000000
(.stop 95 t02752 t01964)
(.right true 23203125000000000000000000
(.left true 152587890625000000000000000
(.stop 63 t02750 t01965)
(.stop 95 t02751 t01965))
(.right false 124500000000000000000000000
(.stop 95 t02752 t02569)
(.stop 95 t02752 t02570)))))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t02752 t01972)
(.right true 23203125000000000000000000
(.left true 152587890625000000000000000
(.stop 63 t02750 t01973)
(.stop 95 t02751 t01973))
(.left true 152587890625000000000000000
(.stop 95 t02750 t01974)
(.stop 95 t02751 t01974))))
(.left true 152587890625000000000000000
(.right true 6875000000000000000000000
(.stop 63 t02750 t01981)
(.right true 23203125000000000000000000
(.stop 63 t02750 t01982)
(.stop 95 t02750 t01983)))
(.right true 6875000000000000000000000
(.stop 95 t02751 t01981)
(.right true 23203125000000000000000000
(.stop 95 t02751 t01982)
(.stop 95 t02751 t01983))))))
(.right false 166000000000000000000000000
(.left true 418701171875000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left false 875000000000000000000000000
(.stop 63 t02753 t01957)
(.stop 63 t02754 t01957))
(.left false 875000000000000000000000000
(.stop 95 t02753 t01960)
(.stop 95 t02754 t01960)))
(.right true 6875000000000000000000000
(.stop 95 t02755 t01964)
(.left false 875000000000000000000000000
(.right true 23203125000000000000000000
(.stop 63 t02753 t01965)
(.stop 95 t02753 t01966))
(.right true 23203125000000000000000000
(.stop 63 t02754 t01965)
(.stop 63 t02754 t01966)))))
(.left false 875000000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t02756 t01957)
(.right true 23203125000000000000000000
(.stop 95 t02756 t01962)
(.stop 95 t02756 t01963)))
(.right true 6875000000000000000000000
(.stop 95 t02756 t01964)
(.right true 23203125000000000000000000
(.stop 95 t02756 t01965)
(.stop 95 t02756 t01966))))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t02757 t01957)
(.right true 23203125000000000000000000
(.stop 95 t02757 t01962)
(.stop 95 t02757 t01963)))
(.right true 6875000000000000000000000
(.stop 95 t02757 t01964)
(.right true 23203125000000000000000000
(.stop 95 t02757 t01965)
(.stop 95 t02757 t01966))))))
(.left true 418701171875000000000000000
(.right false 249000000000000000000000000
(.left false 875000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t02753 t01972)
(.right true 23203125000000000000000000
(.stop 63 t02753 t01973)
(.stop 95 t02753 t01974)))
(.right true 6875000000000000000000000
(.stop 63 t02754 t01972)
(.right true 23203125000000000000000000
(.stop 63 t02754 t01973)
(.stop 95 t02754 t01974))))
(.left false 875000000000000000000000000
(.stop 95 t02753 t01984)
(.stop 95 t02754 t01984)))
(.left false 875000000000000000000000000
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t02756 t01972)
(.left true 514984130859375000000000000
(.stop 95 t02758 t01979)
(.stop 95 t02759 t01979)))
(.left true 514984130859375000000000000
(.stop 95 t02758 t01984)
(.stop 95 t02759 t01984)))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t02757 t01972)
(.right true 23203125000000000000000000
(.stop 95 t02757 t01973)
(.stop 95 t02757 t01974)))
(.left true 514984130859375000000000000
(.stop 95 t02760 t01984)
(.stop 95 t02761 t01984)))))))))
(.left false 750000000000000000000000000
(.left true 2109375000000000000000000000
(.left true 1220703125000000000000000000
(.left false 625000000000000000000000000
(.left true 889892578125000000000000000
(.right false 166000000000000000000000000
(.left true 749664306640625000000000000
(.left false 562500000000000000000000000
(.stop 63 t02762 t01989)
(.stop 95 t02763 t01989))
(.left false 562500000000000000000000000
(.stop 95 t02764 t01989)
(.stop 95 t02765 t01989)))
(.left true 749664306640625000000000000
(.left false 562500000000000000000000000
(.stop 95 t02762 t01991)
(.stop 95 t02763 t01991))
(.left false 562500000000000000000000000
(.stop 95 t02764 t01991)
(.stop 95 t02765 t01991))))
(.left true 1046600341796875000000000000
(.right false 166000000000000000000000000
(.left false 562500000000000000000000000
(.left true 966129302978515625000000000
(.stop 95 t02766 t01989)
(.right false 83000000000000000000000000
(.stop 95 t02767 t02011)
(.stop 95 t02767 t02016)))
(.right false 83000000000000000000000000
(.left true 966129302978515625000000000
(.stop 95 t02768 t02011)
(.stop 95 t02769 t02011))
(.left true 966129302978515625000000000
(.stop 95 t02768 t02016)
(.stop 95 t02769 t02016))))
(.left false 562500000000000000000000000
(.left true 966129302978515625000000000
(.stop 95 t02766 t01991)
(.right false 249000000000000000000000000
(.stop 95 t02767 t01976)
(.stop 95 t02767 t01984)))
(.right false 249000000000000000000000000
(.left true 966129302978515625000000000
(.stop 95 t02768 t01976)
(.stop 95 t02769 t01976))
(.left true 966129302978515625000000000
(.stop 95 t02768 t01984)
(.stop 95 t02769 t01984)))))
(.left false 562500000000000000000000000
(.right false 166000000000000000000000000
(.left true 1131420135498046875000000000
(.left false 531250000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t02770 t01957)
(.stop 63 t02770 t01960))
(.right true 6875000000000000000000000
(.stop 95 t02770 t01964)
(.stop 95 t02770 t02012)))
(.right false 83000000000000000000000000
(.stop 159 t02771 t02011)
(.right true 6875000000000000000000000
(.stop 95 t02771 t01964)
(.stop 95 t02771 t02012))))
(.left false 531250000000000000000000000
(.right false 83000000000000000000000000
(.left true 1175496578216552734375000000
(.right true 6875000000000000000000000
(.stop 95 t02772 t01957)
(.stop 63 t02772 t01960))
(.right true 6875000000000000000000000
(.stop 127 t02773 t01957)
(.stop 63 t02773 t01960)))
(.left true 1175496578216552734375000000
(.right true 6875000000000000000000000
(.stop 95 t02772 t01964)
(.stop 63 t02772 t02012))
(.right true 6875000000000000000000000
(.stop 127 t02773 t01964)
(.stop 63 t02773 t02012))))
(.right false 83000000000000000000000000
(.left true 1175496578216552734375000000
(.right true 6875000000000000000000000
(.stop 95 t02774 t01957)
(.stop 63 t02774 t01960))
(.right true 6875000000000000000000000
(.stop 127 t02775 t01957)
(.stop 63 t02775 t01960)))
(.right true 6875000000000000000000000
(.left true 1175496578216552734375000000
(.stop 95 t02774 t01964)
(.stop 127 t02775 t01964))
(.stop 95 t02776 t02012)))))
(.left true 1131420135498046875000000000
(.left false 531250000000000000000000000
(.right false 249000000000000000000000000
(.stop 159 t02770 t01976)
(.stop 127 t02770 t01984))
(.right false 249000000000000000000000000
(.stop 127 t02771 t01976)
(.stop 127 t02771 t01984)))
(.left false 531250000000000000000000000
(.right false 249000000000000000000000000
(.left true 1175496578216552734375000000
(.right true 6875000000000000000000000
(.stop 95 t02772 t01972)
(.stop 63 t02772 t01979))
(.right true 6875000000000000000000000
(.stop 127 t02773 t01972)
(.stop 63 t02773 t01979)))
(.left true 1175496578216552734375000000
(.right true 6875000000000000000000000
(.stop 95 t02772 t01981)
(.stop 63 t02772 t01985))
(.right true 6875000000000000000000000
(.stop 127 t02773 t01981)
(.stop 95 t02773 t01985))))
(.right false 249000000000000000000000000
(.left true 1175496578216552734375000000
(.right true 6875000000000000000000000
(.stop 95 t02774 t01972)
(.stop 95 t02774 t01979))
(.right true 6875000000000000000000000
(.stop 127 t02775 t01972)
(.stop 95 t02775 t01979)))
(.left true 1175496578216552734375000000
(.stop 159 t02774 t01984)
(.right true 6875000000000000000000000
(.stop 127 t02775 t01981)
(.stop 95 t02775 t01985)))))))
(.right false 166000000000000000000000000
(.left true 1131420135498046875000000000
(.right false 83000000000000000000000000
(.left false 593750000000000000000000000
(.stop 127 t02777 t02011)
(.stop 127 t02778 t02011))
(.left false 593750000000000000000000000
(.stop 191 t02777 t02016)
(.stop 127 t02778 t02016)))
(.left false 593750000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 1175496578216552734375000000
(.stop 95 t02779 t01957)
(.stop 127 t02780 t01957))
(.stop 95 t02781 t01960))
(.right true 6875000000000000000000000
(.left true 1175496578216552734375000000
(.stop 95 t02779 t01964)
(.stop 127 t02780 t01964))
(.stop 95 t02781 t02012)))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 1175496578216552734375000000
(.stop 95 t02782 t01957)
(.stop 95 t02783 t01957))
(.stop 95 t02784 t01960))
(.right true 6875000000000000000000000
(.left true 1175496578216552734375000000
(.stop 95 t02782 t01964)
(.stop 95 t02783 t01964))
(.stop 95 t02784 t02012)))))
(.left true 1131420135498046875000000000
(.right false 249000000000000000000000000
(.left false 593750000000000000000000000
(.stop 127 t02777 t01976)
(.stop 127 t02778 t01976))
(.left false 593750000000000000000000000
(.stop 127 t02777 t01984)
(.stop 95 t02778 t01984)))
(.left false 593750000000000000000000000
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.left true 1175496578216552734375000000
(.stop 95 t02779 t01972)
(.stop 127 t02780 t01972))
(.stop 95 t02781 t01979))
(.left true 1175496578216552734375000000
(.stop 127 t02779 t01984)
(.right true 6875000000000000000000000
(.stop 127 t02780 t01981)
(.stop 95 t02780 t01985))))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.left true 1175496578216552734375000000
(.stop 95 t02782 t01972)
(.stop 95 t02783 t01972))
(.stop 95 t02784 t01979))
(.left true 1175496578216552734375000000
(.stop 127 t02782 t01984)
(.right true 6875000000000000000000000
(.stop 95 t02783 t01981)
(.stop 95 t02783 t01985))))))))))
(.left true 889892578125000000000000000
(.right false 166000000000000000000000000
(.left true 749664306640625000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t02785 t01957)
(.stop 95 t02785 t01960))
(.right true 6875000000000000000000000
(.stop 95 t02785 t01964)
(.stop 95 t02785 t02012)))
(.left false 687500000000000000000000000
(.stop 95 t02786 t01989)
(.right false 83000000000000000000000000
(.stop 95 t02787 t02011)
(.stop 95 t02787 t02016))))
(.left true 749664306640625000000000000
(.right false 249000000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t02788 t01976)
(.stop 95 t02789 t01976))
(.stop 95 t02785 t01984))
(.right false 249000000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t02786 t01976)
(.stop 95 t02787 t01976))
(.left false 687500000000000000000000000
(.stop 95 t02786 t01984)
(.stop 95 t02787 t01984)))))
(.left true 1046600341796875000000000000
(.right false 166000000000000000000000000
(.left false 687500000000000000000000000
(.right false 83000000000000000000000000
(.left true 966129302978515625000000000
(.stop 95 t02790 t02011)
(.stop 95 t02791 t02011))
(.left true 966129302978515625000000000
(.stop 95 t02790 t02016)
(.stop 95 t02791 t02016)))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t02792 t01957)
(.stop 127 t02792 t01960))
(.right true 6875000000000000000000000
(.stop 127 t02792 t01964)
(.left true 966129302978515625000000000
(.stop 63 t02793 t02012)
(.stop 95 t02794 t02012)))))
(.left false 687500000000000000000000000
(.right false 249000000000000000000000000
(.left true 966129302978515625000000000
(.stop 95 t02790 t01976)
(.stop 95 t02791 t01976))
(.left true 966129302978515625000000000
(.stop 95 t02790 t01984)
(.stop 95 t02791 t01984)))
(.right false 249000000000000000000000000
(.left true 966129302978515625000000000
(.stop 95 t02793 t01976)
(.stop 95 t02794 t01976))
(.left true 966129302978515625000000000
(.stop 95 t02793 t01984)
(.stop 95 t02794 t01984)))))
(.right false 166000000000000000000000000
(.left false 687500000000000000000000000
(.left true 1131420135498046875000000000
(.right false 83000000000000000000000000
(.left false 656250000000000000000000000
(.stop 127 t02795 t02011)
(.stop 95 t02796 t02011))
(.right true 6875000000000000000000000
(.stop 127 t02797 t01964)
(.stop 127 t02797 t02012)))
(.right false 83000000000000000000000000
(.left false 656250000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t02798 t01957)
(.stop 95 t02798 t01960))
(.right true 6875000000000000000000000
(.stop 127 t02799 t01957)
(.stop 95 t02799 t01960)))
(.left false 656250000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t02798 t01964)
(.stop 95 t02798 t02012))
(.right true 6875000000000000000000000
(.stop 127 t02799 t01964)
(.stop 95 t02799 t02012)))))
(.right false 83000000000000000000000000
(.left true 1131420135498046875000000000
(.right true 6875000000000000000000000
(.stop 127 t02800 t01957)
(.stop 95 t02800 t01960))
(.right true 6875000000000000000000000
(.left false 718750000000000000000000000
(.stop 95 t02801 t01957)
(.stop 95 t02802 t01957))
(.left false 718750000000000000000000000
(.stop 95 t02801 t01960)
(.stop 95 t02802 t01960))))
(.left true 1131420135498046875000000000
(.right true 6875000000000000000000000
(.stop 127 t02800 t01964)
(.stop 95 t02800 t02012))
(.right true 6875000000000000000000000
(.left false 718750000000000000000000000
(.stop 95 t02801 t01964)
(.stop 95 t02802 t01964))
(.left false 718750000000000000000000000
(.stop 95 t02801 t02012)
(.stop 95 t02802 t02012))))))
(.left false 687500000000000000000000000
(.left true 1131420135498046875000000000
(.right false 249000000000000000000000000
(.left false 656250000000000000000000000
(.stop 127 t02795 t01976)
(.stop 95 t02796 t01976))
(.left false 656250000000000000000000000
(.stop 95 t02795 t01984)
(.stop 95 t02796 t01984)))
(.right false 249000000000000000000000000
(.left false 656250000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t02798 t01972)
(.stop 95 t02798 t01979))
(.right true 6875000000000000000000000
(.stop 127 t02799 t01972)
(.stop 95 t02799 t01979)))
(.left false 656250000000000000000000000
(.left true 1175496578216552734375000000
(.stop 95 t02803 t01984)
(.stop 159 t02804 t01984))
(.right true 6875000000000000000000000
(.stop 127 t02799 t01981)
(.stop 95 t02799 t01985)))))
(.right false 249000000000000000000000000
(.left true 1131420135498046875000000000
(.right true 6875000000000000000000000
(.stop 127 t02800 t01972)
(.stop 127 t02800 t01979))
(.left false 718750000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t02801 t01972)
(.stop 95 t02801 t01979))
(.stop 159 t02802 t01976)))
(.left true 1131420135498046875000000000
(.stop 127 t02800 t01984)
(.left false 718750000000000000000000000
(.stop 159 t02801 t01984)
(.stop 127 t02802 t01984)))))))))
(.left false 625000000000000000000000000
(.left true 1624755859375000000000000000
(.left true 1413116455078125000000000000
(.left false 562500000000000000000000000
(.right false 166000000000000000000000000
(.left true 1314563751220703125000000000
(.left false 531250000000000000000000000
(.left true 1267054080963134765625000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left false 515625000000000000000000000
(.stop 95 t02805 t01957)
(.stop 127 t02806 t01957))
(.stop 63 t02807 t01960))
(.right true 6875000000000000000000000
(.left false 515625000000000000000000000
(.stop 95 t02805 t01964)
(.stop 127 t02806 t01964))
(.stop 63 t02807 t02012)))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left false 515625000000000000000000000
(.stop 95 t02808 t01957)
(.stop 95 t02809 t01957))
(.stop 63 t02810 t01960))
(.right true 6875000000000000000000000
(.left false 515625000000000000000000000
(.stop 95 t02808 t01964)
(.stop 95 t02809 t01964))
(.stop 63 t02810 t02012))))
(.right false 83000000000000000000000000
(.left true 1267054080963134765625000000
(.right true 6875000000000000000000000
(.left false 546875000000000000000000000
(.stop 127 t02811 t01957)
(.stop 127 t02812 t01957))
(.stop 63 t02813 t01960))
(.right true 6875000000000000000000000
(.left false 546875000000000000000000000
(.stop 127 t02814 t01957)
(.stop 127 t02815 t01957))
(.stop 63 t02816 t01960)))
(.left true 1267054080963134765625000000
(.right true 6875000000000000000000000
(.left false 546875000000000000000000000
(.stop 127 t02811 t01964)
(.stop 127 t02812 t01964))
(.stop 63 t02813 t02012))
(.right true 6875000000000000000000000
(.left false 546875000000000000000000000
(.stop 127 t02814 t01964)
(.stop 127 t02815 t01964))
(.stop 63 t02816 t02012)))))
(.left false 531250000000000000000000000
(.left true 1363246440887451171875000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left false 515625000000000000000000000
(.stop 95 t02817 t01957)
(.stop 95 t02818 t01957))
(.stop 63 t02819 t01960))
(.right true 6875000000000000000000000
(.left false 515625000000000000000000000
(.stop 95 t02817 t01964)
(.stop 95 t02818 t01964))
(.stop 63 t02819 t02012)))
(.right false 83000000000000000000000000
(.left false 515625000000000000000000000
(.stop 95 t02820 t02011)
(.stop 95 t02821 t02011))
(.right true 6875000000000000000000000
(.stop 95 t02822 t01964)
(.stop 63 t02822 t02012))))
(.left true 1363246440887451171875000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left false 546875000000000000000000000
(.stop 95 t02823 t01957)
(.stop 95 t02824 t01957))
(.stop 63 t02825 t01960))
(.right true 6875000000000000000000000
(.left false 546875000000000000000000000
(.stop 95 t02823 t01964)
(.stop 95 t02824 t01964))
(.stop 63 t02825 t02012)))
(.right false 83000000000000000000000000
(.left false 546875000000000000000000000
(.stop 95 t02826 t02011)
(.stop 127 t02827 t02011))
(.right true 6875000000000000000000000
(.stop 95 t02828 t01964)
(.stop 63 t02828 t02012))))))
(.left true 1314563751220703125000000000
(.left false 531250000000000000000000000
(.right false 249000000000000000000000000
(.left true 1267054080963134765625000000
(.right true 6875000000000000000000000
(.left false 515625000000000000000000000
(.stop 95 t02805 t01972)
(.stop 127 t02806 t01972))
(.stop 63 t02807 t01979))
(.right true 6875000000000000000000000
(.left false 515625000000000000000000000
(.stop 95 t02808 t01972)
(.stop 95 t02809 t01972))
(.stop 63 t02810 t01979)))
(.left true 1267054080963134765625000000
(.right true 6875000000000000000000000
(.left false 515625000000000000000000000
(.stop 95 t02805 t01981)
(.stop 127 t02806 t01981))
(.stop 63 t02807 t01985))
(.right true 6875000000000000000000000
(.left false 515625000000000000000000000
(.stop 95 t02808 t01981)
(.stop 95 t02809 t01981))
(.stop 63 t02810 t01985))))
(.right false 249000000000000000000000000
(.left true 1267054080963134765625000000
(.right true 6875000000000000000000000
(.left false 546875000000000000000000000
(.stop 127 t02811 t01972)
(.stop 127 t02812 t01972))
(.stop 95 t02813 t01979))
(.right true 6875000000000000000000000
(.left false 546875000000000000000000000
(.stop 127 t02814 t01972)
(.stop 127 t02815 t01972))
(.stop 63 t02816 t01979)))
(.left true 1267054080963134765625000000
(.right true 6875000000000000000000000
(.left false 546875000000000000000000000
(.stop 127 t02811 t01981)
(.stop 127 t02812 t01981))
(.stop 95 t02813 t01985))
(.right true 6875000000000000000000000
(.left false 546875000000000000000000000
(.stop 127 t02814 t01981)
(.stop 127 t02815 t01981))
(.stop 63 t02816 t01985)))))
(.left false 531250000000000000000000000
(.left true 1363246440887451171875000000
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.left false 515625000000000000000000000
(.stop 95 t02817 t01972)
(.stop 95 t02818 t01972))
(.stop 63 t02819 t01979))
(.left false 515625000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t02817 t01981)
(.stop 63 t02817 t01985))
(.right true 6875000000000000000000000
(.stop 95 t02818 t01981)
(.stop 63 t02818 t01985))))
(.right false 249000000000000000000000000
(.left false 515625000000000000000000000
(.stop 95 t02820 t01976)
(.stop 95 t02821 t01976))
(.left false 515625000000000000000000000
(.stop 95 t02820 t01984)
(.stop 95 t02821 t01984))))
(.right false 249000000000000000000000000
(.left true 1363246440887451171875000000
(.right true 6875000000000000000000000
(.left false 546875000000000000000000000
(.stop 95 t02823 t01972)
(.stop 95 t02824 t01972))
(.stop 63 t02825 t01979))
(.right true 6875000000000000000000000
(.stop 95 t02828 t01972)
(.stop 63 t02828 t01979)))
(.left true 1363246440887451171875000000
(.left false 546875000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t02823 t01981)
(.stop 63 t02823 t01985))
(.right true 6875000000000000000000000
(.stop 95 t02824 t01981)
(.stop 63 t02824 t01985)))
(.left false 546875000000000000000000000
(.stop 95 t02826 t01984)
(.stop 127 t02827 t01984)))))))
(.right false 166000000000000000000000000
(.left true 1314563751220703125000000000
(.left false 593750000000000000000000000
(.right false 83000000000000000000000000
(.left true 1267054080963134765625000000
(.right true 6875000000000000000000000
(.left false 578125000000000000000000000
(.stop 127 t02829 t01957)
(.stop 127 t02830 t01957))
(.stop 63 t02831 t01960))
(.right true 6875000000000000000000000
(.left false 578125000000000000000000000
(.stop 127 t02832 t01957)
(.stop 95 t02833 t01957))
(.stop 63 t02834 t01960)))
(.left true 1267054080963134765625000000
(.right true 6875000000000000000000000
(.left false 578125000000000000000000000
(.stop 127 t02829 t01964)
(.stop 127 t02830 t01964))
(.stop 95 t02831 t02012))
(.right true 6875000000000000000000000
(.left false 578125000000000000000000000
(.stop 127 t02832 t01964)
(.stop 95 t02833 t01964))
(.stop 63 t02834 t02012))))
(.right false 83000000000000000000000000
(.left true 1267054080963134765625000000
(.right true 6875000000000000000000000
(.stop 159 t02835 t01957)
(.stop 95 t02835 t01960))
(.right true 6875000000000000000000000
(.stop 255 t02836 t01957)
(.stop 63 t02836 t01960)))
(.right true 6875000000000000000000000
(.left true 1267054080963134765625000000
(.stop 159 t02835 t01964)
(.stop 255 t02836 t01964))
(.stop 95 t02837 t02012))))
(.left false 593750000000000000000000000
(.left true 1363246440887451171875000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left false 578125000000000000000000000
(.stop 95 t02838 t01957)
(.stop 95 t02839 t01957))
(.stop 63 t02840 t01960))
(.right true 6875000000000000000000000
(.left false 578125000000000000000000000
(.stop 95 t02838 t01964)
(.stop 95 t02839 t01964))
(.stop 63 t02840 t02012)))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t02841 t01957)
(.stop 63 t02841 t01960))
(.right true 6875000000000000000000000
(.stop 95 t02841 t01964)
(.stop 63 t02841 t02012))))
(.right false 83000000000000000000000000
(.left true 1363246440887451171875000000
(.right true 6875000000000000000000000
(.stop 255 t02842 t01957)
(.stop 63 t02842 t01960))
(.right true 6875000000000000000000000
(.stop 95 t02843 t01957)
(.stop 63 t02843 t01960)))
(.left true 1363246440887451171875000000
(.right true 6875000000000000000000000
(.stop 255 t02842 t01964)
(.stop 63 t02842 t02012))
(.right true 6875000000000000000000000
(.stop 95 t02843 t01964)
(.stop 63 t02843 t02012))))))
(.left true 1314563751220703125000000000
(.left false 593750000000000000000000000
(.right false 249000000000000000000000000
(.left true 1267054080963134765625000000
(.right true 6875000000000000000000000
(.left false 578125000000000000000000000
(.stop 127 t02829 t01972)
(.stop 127 t02830 t01972))
(.stop 95 t02831 t01979))
(.right true 6875000000000000000000000
(.left false 578125000000000000000000000
(.stop 127 t02832 t01972)
(.stop 95 t02833 t01972))
(.stop 95 t02834 t01979)))
(.left true 1267054080963134765625000000
(.right true 6875000000000000000000000
(.left false 578125000000000000000000000
(.stop 127 t02829 t01981)
(.stop 95 t02830 t01981))
(.stop 95 t02831 t01985))
(.right true 6875000000000000000000000
(.left false 578125000000000000000000000
(.stop 95 t02832 t01981)
(.stop 95 t02833 t01981))
(.stop 95 t02834 t01985))))
(.right false 249000000000000000000000000
(.left true 1267054080963134765625000000
(.right true 6875000000000000000000000
(.stop 159 t02835 t01972)
(.stop 95 t02835 t01979))
(.right true 6875000000000000000000000
(.stop 191 t02836 t01972)
(.stop 95 t02836 t01979)))
(.left true 1267054080963134765625000000
(.right true 6875000000000000000000000
(.stop 159 t02835 t01981)
(.stop 95 t02835 t01985))
(.right true 6875000000000000000000000
(.stop 191 t02836 t01981)
(.stop 95 t02836 t01985)))))
(.left false 593750000000000000000000000
(.right false 249000000000000000000000000
(.left true 1363246440887451171875000000
(.right true 6875000000000000000000000
(.left false 578125000000000000000000000
(.stop 95 t02838 t01972)
(.stop 95 t02839 t01972))
(.stop 63 t02840 t01979))
(.right true 6875000000000000000000000
(.stop 95 t02841 t01972)
(.stop 63 t02841 t01979)))
(.left true 1363246440887451171875000000
(.right true 6875000000000000000000000
(.left false 578125000000000000000000000
(.stop 95 t02838 t01981)
(.stop 95 t02839 t01981))
(.stop 63 t02840 t01985))
(.left false 578125000000000000000000000
(.stop 127 t02844 t01984)
(.stop 127 t02845 t01984))))
(.right false 249000000000000000000000000
(.left true 1363246440887451171875000000
(.right true 6875000000000000000000000
(.stop 255 t02842 t01972)
(.stop 95 t02842 t01979))
(.right true 6875000000000000000000000
(.stop 95 t02843 t01972)
(.stop 63 t02843 t01979)))
(.left true 1363246440887451171875000000
(.right true 6875000000000000000000000
(.stop 191 t02842 t01981)
(.stop 95 t02842 t01985))
(.left false 609375000000000000000000000
(.stop 127 t02846 t01984)
(.stop 127 t02847 t01984))))))))
(.left false 562500000000000000000000000
(.left true 1516475677490234375000000000
(.right false 166000000000000000000000000
(.left false 531250000000000000000000000
(.left true 1464188098907470703125000000
(.stop 95 t02848 t01989)
(.stop 63 t02849 t01989))
(.left true 1464188098907470703125000000
(.stop 127 t02850 t01989)
(.stop 63 t02851 t01989)))
(.left false 531250000000000000000000000
(.left true 1464188098907470703125000000
(.stop 95 t02848 t01991)
(.stop 63 t02849 t01991))
(.left true 1464188098907470703125000000
(.right false 249000000000000000000000000
(.stop 95 t02850 t01976)
(.stop 95 t02850 t01984))
(.stop 63 t02851 t01991))))
(.right false 166000000000000000000000000
(.stop 95 t02852 t01989)
(.stop 95 t02852 t01991)))
(.left true 1516475677490234375000000000
(.right false 166000000000000000000000000
(.left false 593750000000000000000000000
(.left true 1464188098907470703125000000
(.right false 83000000000000000000000000
(.stop 95 t02853 t02011)
(.stop 95 t02853 t02016))
(.stop 63 t02854 t01989))
(.left true 1464188098907470703125000000
(.right false 83000000000000000000000000
(.stop 95 t02855 t02011)
(.stop 95 t02855 t02016))
(.stop 95 t02856 t01989)))
(.left false 593750000000000000000000000
(.left true 1464188098907470703125000000
(.right false 249000000000000000000000000
(.stop 95 t02853 t01976)
(.stop 95 t02853 t01984))
(.stop 63 t02854 t01991))
(.left true 1464188098907470703125000000
(.right false 249000000000000000000000000
(.stop 95 t02855 t01976)
(.stop 95 t02855 t01984))
(.stop 95 t02856 t01991))))
(.right false 166000000000000000000000000
(.left false 593750000000000000000000000
(.stop 63 t02857 t01989)
(.stop 63 t02858 t01989))
(.left false 593750000000000000000000000
(.stop 63 t02857 t01991)
(.stop 63 t02858 t01991))))))
(.left true 1856536865234375000000000000
(.left false 562500000000000000000000000
(.left true 1738071441650390625000000000
(.stop 47 t02859 t01998)
(.stop 47 t02860 t01998))
(.left true 1738071441650390625000000000
(.stop 63 t02861 t01998)
(.stop 47 t02862 t01998)))
(.left false 562500000000000000000000000
(.stop 31 t02863 t01998)
(.stop 47 t02864 t01998))))
(.left true 1624755859375000000000000000
(.left true 1413116455078125000000000000
(.left false 687500000000000000000000000
(.right false 166000000000000000000000000
(.left true 1314563751220703125000000000
(.left false 656250000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 1267054080963134765625000000
(.stop 127 t02865 t01957)
(.stop 127 t02866 t01957))
(.stop 95 t02867 t01960))
(.right true 6875000000000000000000000
(.left true 1267054080963134765625000000
(.stop 127 t02865 t01964)
(.stop 127 t02866 t01964))
(.stop 95 t02867 t02012)))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 1267054080963134765625000000
(.stop 95 t02868 t01957)
(.stop 127 t02869 t01957))
(.stop 95 t02870 t01960))
(.right true 6875000000000000000000000
(.left true 1267054080963134765625000000
(.stop 95 t02868 t01964)
(.stop 127 t02869 t01964))
(.stop 95 t02870 t02012))))
(.left false 656250000000000000000000000
(.right false 83000000000000000000000000
(.left true 1363246440887451171875000000
(.right true 6875000000000000000000000
(.stop 127 t02871 t01957)
(.stop 63 t02871 t01960))
(.right true 6875000000000000000000000
(.stop 95 t02872 t01957)
(.stop 63 t02872 t01960)))
(.left true 1363246440887451171875000000
(.right true 6875000000000000000000000
(.stop 127 t02871 t01964)
(.stop 95 t02871 t02012))
(.right true 6875000000000000000000000
(.stop 95 t02872 t01964)
(.stop 63 t02872 t02012))))
(.right false 83000000000000000000000000
(.left true 1363246440887451171875000000
(.right true 6875000000000000000000000
(.stop 95 t02873 t01957)
(.stop 95 t02873 t01960))
(.right true 6875000000000000000000000
(.stop 95 t02874 t01957)
(.stop 63 t02874 t01960)))
(.right true 6875000000000000000000000
(.left true 1363246440887451171875000000
(.stop 95 t02873 t01964)
(.stop 95 t02874 t01964))
(.stop 95 t02875 t02012)))))
(.left true 1314563751220703125000000000
(.left false 656250000000000000000000000
(.right false 249000000000000000000000000
(.left true 1267054080963134765625000000
(.right true 6875000000000000000000000
(.stop 127 t02865 t01972)
(.stop 95 t02865 t01979))
(.right true 6875000000000000000000000
(.stop 127 t02866 t01972)
(.stop 95 t02866 t01979)))
(.left true 1267054080963134765625000000
(.right true 6875000000000000000000000
(.stop 127 t02865 t01981)
(.stop 95 t02865 t01985))
(.right true 6875000000000000000000000
(.stop 127 t02866 t01981)
(.stop 95 t02866 t01985))))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.left true 1267054080963134765625000000
(.stop 95 t02868 t01972)
(.stop 127 t02869 t01972))
(.stop 95 t02870 t01979))
(.left true 1267054080963134765625000000
(.stop 191 t02868 t01984)
(.right true 6875000000000000000000000
(.stop 127 t02869 t01981)
(.stop 95 t02869 t01985)))))
(.left false 656250000000000000000000000
(.right false 249000000000000000000000000
(.left true 1363246440887451171875000000
(.right true 6875000000000000000000000
(.stop 127 t02871 t01972)
(.stop 95 t02871 t01979))
(.right true 6875000000000000000000000
(.stop 95 t02872 t01972)
(.stop 63 t02872 t01979)))
(.left true 1363246440887451171875000000
(.right true 6875000000000000000000000
(.stop 127 t02871 t01981)
(.stop 95 t02871 t01985))
(.right true 6875000000000000000000000
(.stop 95 t02872 t01981)
(.stop 63 t02872 t01985))))
(.right false 249000000000000000000000000
(.left true 1363246440887451171875000000
(.right true 6875000000000000000000000
(.stop 95 t02873 t01972)
(.stop 95 t02873 t01979))
(.right true 6875000000000000000000000
(.stop 95 t02874 t01972)
(.stop 63 t02874 t01979)))
(.left true 1363246440887451171875000000
(.right true 6875000000000000000000000
(.stop 95 t02873 t01981)
(.stop 95 t02873 t01985))
(.stop 159 t02874 t01984))))))
(.right false 166000000000000000000000000
(.left true 1314563751220703125000000000
(.right false 83000000000000000000000000
(.left false 718750000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t02876 t01957)
(.stop 95 t02876 t01960))
(.right true 6875000000000000000000000
(.stop 127 t02877 t01957)
(.stop 95 t02877 t01960)))
(.left false 718750000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t02876 t01964)
(.stop 95 t02876 t02012))
(.right true 6875000000000000000000000
(.stop 127 t02877 t01964)
(.stop 95 t02877 t02012))))
(.left false 718750000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t02878 t01957)
(.stop 95 t02878 t01960))
(.right true 6875000000000000000000000
(.stop 127 t02878 t01964)
(.stop 95 t02878 t02012)))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t02879 t01957)
(.stop 95 t02879 t01960))
(.right true 6875000000000000000000000
(.stop 127 t02879 t01964)
(.stop 95 t02879 t02012)))))
(.left true 1314563751220703125000000000
(.right false 249000000000000000000000000
(.left false 718750000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t02876 t01972)
(.stop 95 t02876 t01979))
(.right true 6875000000000000000000000
(.stop 127 t02877 t01972)
(.stop 95 t02877 t01979)))
(.left false 718750000000000000000000000
(.left true 1267054080963134765625000000
(.stop 127 t02880 t01984)
(.stop 159 t02881 t01984))
(.right true 6875000000000000000000000
(.stop 127 t02877 t01981)
(.stop 95 t02877 t01985))))
(.left false 718750000000000000000000000
(.right false 249000000000000000000000000
(.left true 1363246440887451171875000000
(.right true 6875000000000000000000000
(.stop 95 t02882 t01972)
(.stop 95 t02882 t01979))
(.stop 159 t02883 t01976))
(.left true 1363246440887451171875000000
(.stop 127 t02882 t01984)
(.stop 127 t02883 t01984)))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t02879 t01972)
(.stop 95 t02879 t01979))
(.stop 159 t02879 t01984))))))
(.left false 687500000000000000000000000
(.left true 1516475677490234375000000000
(.right false 166000000000000000000000000
(.left false 656250000000000000000000000
(.left true 1464188098907470703125000000
(.right false 83000000000000000000000000
(.stop 95 t02884 t02011)
(.stop 95 t02884 t02016))
(.stop 95 t02885 t01989))
(.right false 83000000000000000000000000
(.left true 1464188098907470703125000000
(.stop 95 t02886 t02011)
(.stop 95 t02887 t02011))
(.left true 1464188098907470703125000000
(.stop 95 t02886 t02016)
(.stop 95 t02887 t02016))))
(.left false 656250000000000000000000000
(.right false 249000000000000000000000000
(.left true 1464188098907470703125000000
(.stop 95 t02884 t01976)
(.stop 95 t02885 t01976))
(.left true 1464188098907470703125000000
(.stop 95 t02884 t01984)
(.stop 95 t02885 t01984)))
(.right false 249000000000000000000000000
(.left true 1464188098907470703125000000
(.stop 95 t02886 t01976)
(.stop 95 t02887 t01976))
(.left true 1464188098907470703125000000
(.stop 95 t02886 t01984)
(.stop 95 t02887 t01984)))))
(.right false 166000000000000000000000000
(.left false 656250000000000000000000000
(.stop 63 t02888 t01989)
(.stop 63 t02889 t01989))
(.left false 656250000000000000000000000
(.stop 63 t02888 t01991)
(.stop 95 t02889 t01991))))
(.right false 166000000000000000000000000
(.left true 1516475677490234375000000000
(.left false 718750000000000000000000000
(.right false 83000000000000000000000000
(.left true 1464188098907470703125000000
(.stop 95 t02890 t02011)
(.stop 95 t02891 t02011))
(.left true 1464188098907470703125000000
(.stop 95 t02890 t02016)
(.stop 95 t02891 t02016)))
(.right false 83000000000000000000000000
(.left true 1464188098907470703125000000
(.stop 95 t02892 t02011)
(.stop 95 t02893 t02011))
(.right true 6875000000000000000000000
(.stop 95 t02894 t01964)
(.stop 63 t02894 t02012))))
(.left false 718750000000000000000000000
(.stop 95 t02895 t01989)
(.stop 95 t02896 t01989)))
(.left true 1516475677490234375000000000
(.left false 718750000000000000000000000
(.right false 249000000000000000000000000
(.left true 1464188098907470703125000000
(.stop 95 t02890 t01976)
(.stop 95 t02891 t01976))
(.stop 159 t02897 t01984))
(.right false 249000000000000000000000000
(.stop 159 t02894 t01976)
(.stop 127 t02894 t01984)))
(.left false 718750000000000000000000000
(.stop 95 t02895 t01991)
(.stop 95 t02896 t01991))))))
(.left true 1856536865234375000000000000
(.left false 687500000000000000000000000
(.left true 1738071441650390625000000000
(.stop 63 t02898 t01998)
(.stop 47 t02899 t01998))
(.left true 1738071441650390625000000000
(.right false 166000000000000000000000000
(.stop 63 t02900 t01989)
(.stop 63 t02900 t01991))
(.stop 47 t02901 t01998)))
(.left false 687500000000000000000000000
(.stop 47 t02902 t01998)
(.stop 47 t02903 t01998))))))
(.left true 3349609375000000000000000000
(.left false 625000000000000000000000000
(.left true 2681884765625000000000000000
(.left true 2384185791015625000000000000
(.stop 31 t02904 t01998)
(.stop 23 t02905 t01998))
(.stop 23 t02906 t01998))
(.left true 2681884765625000000000000000
(.left true 2384185791015625000000000000
(.stop 47 t02907 t01998)
(.stop 31 t02908 t01998))
(.stop 31 t02909 t01998)))
(.left false 625000000000000000000000000
(.left true 4119873046875000000000000000
(.stop 23 t02910 t01998)
(.stop 15 t02911 t01998))
(.left true 4119873046875000000000000000
(.stop 23 t02912 t01998)
(.stop 15 t02913 t01998)))))
(.left true 2109375000000000000000000000
(.left true 1220703125000000000000000000
(.left false 875000000000000000000000000
(.left true 889892578125000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.left true 749664306640625000000000000
(.right true 6875000000000000000000000
(.stop 95 t02914 t01957)
(.stop 95 t02914 t01960))
(.right true 6875000000000000000000000
(.stop 127 t02915 t01957)
(.left false 812500000000000000000000000
(.stop 95 t02916 t01960)
(.stop 95 t02917 t01960))))
(.left true 749664306640625000000000000
(.right true 6875000000000000000000000
(.stop 95 t02914 t01964)
(.stop 95 t02914 t02012))
(.right true 6875000000000000000000000
(.stop 127 t02915 t01964)
(.left false 812500000000000000000000000
(.stop 95 t02916 t02012)
(.stop 95 t02917 t02012)))))
(.right false 249000000000000000000000000
(.left true 749664306640625000000000000
(.right true 6875000000000000000000000
(.stop 95 t02914 t01972)
(.stop 95 t02914 t01979))
(.left false 812500000000000000000000000
(.stop 95 t02916 t01976)
(.stop 95 t02917 t01976)))
(.left true 749664306640625000000000000
(.stop 95 t02914 t01984)
(.left false 812500000000000000000000000
(.stop 95 t02916 t01984)
(.stop 95 t02917 t01984)))))
(.right false 166000000000000000000000000
(.left true 1046600341796875000000000000
(.left false 812500000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t02918 t01957)
(.stop 95 t02918 t01960))
(.right true 6875000000000000000000000
(.stop 127 t02918 t01964)
(.right true 23203125000000000000000000
(.stop 95 t02918 t01965)
(.stop 95 t02918 t01966))))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t02919 t01957)
(.stop 95 t02919 t01960))
(.right true 6875000000000000000000000
(.stop 95 t02919 t01964)
(.stop 95 t02919 t02012))))
(.left false 812500000000000000000000000
(.right false 83000000000000000000000000
(.left true 1131420135498046875000000000
(.right true 6875000000000000000000000
(.stop 95 t02920 t01957)
(.stop 95 t02920 t01960))
(.right true 6875000000000000000000000
(.stop 127 t02921 t01957)
(.stop 127 t02921 t01960)))
(.left true 1131420135498046875000000000
(.right true 6875000000000000000000000
(.stop 95 t02920 t01964)
(.stop 95 t02920 t02012))
(.right true 6875000000000000000000000
(.stop 127 t02921 t01964)
(.right true 23203125000000000000000000
(.stop 95 t02921 t01965)
(.stop 63 t02921 t01966)))))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 1131420135498046875000000000
(.stop 95 t02922 t01957)
(.stop 127 t02923 t01957))
(.left true 1131420135498046875000000000
(.stop 95 t02922 t01960)
(.stop 95 t02923 t01960)))
(.right true 6875000000000000000000000
(.left true 1131420135498046875000000000
(.stop 95 t02922 t01964)
(.stop 127 t02923 t01964))
(.left true 1131420135498046875000000000
(.stop 95 t02922 t02012)
(.stop 127 t02923 t02012))))))
(.left true 1046600341796875000000000000
(.left false 812500000000000000000000000
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t02918 t01972)
(.stop 127 t02918 t01979))
(.stop 127 t02918 t01984))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t02919 t01972)
(.stop 95 t02919 t01979))
(.stop 127 t02919 t01984)))
(.left false 812500000000000000000000000
(.right false 249000000000000000000000000
(.left true 1131420135498046875000000000
(.stop 127 t02920 t01976)
(.right true 6875000000000000000000000
(.stop 127 t02921 t01972)
(.stop 127 t02921 t01979)))
(.left true 1131420135498046875000000000
(.stop 127 t02920 t01984)
(.left false 781250000000000000000000000
(.stop 127 t02924 t01984)
(.stop 95 t02925 t01984))))
(.right false 249000000000000000000000000
(.left true 1131420135498046875000000000
(.stop 127 t02922 t01976)
(.right true 6875000000000000000000000
(.stop 127 t02923 t01972)
(.stop 127 t02923 t01979)))
(.left true 1131420135498046875000000000
(.stop 95 t02922 t01984)
(.stop 127 t02923 t01984)))))))
(.left true 889892578125000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 749664306640625000000000000
(.stop 95 t02926 t01957)
(.stop 95 t02927 t01957))
(.left true 749664306640625000000000000
(.stop 95 t02926 t01960)
(.left false 937500000000000000000000000
(.stop 95 t02928 t01960)
(.stop 95 t02929 t01960))))
(.right true 6875000000000000000000000
(.left true 749664306640625000000000000
(.stop 95 t02926 t01964)
(.stop 95 t02927 t01964))
(.left true 749664306640625000000000000
(.stop 95 t02926 t02012)
(.right true 23203125000000000000000000
(.stop 95 t02927 t01965)
(.stop 95 t02927 t01966)))))
(.right false 249000000000000000000000000
(.left true 749664306640625000000000000
(.right true 6875000000000000000000000
(.stop 95 t02926 t01972)
(.stop 95 t02926 t01979))
(.right true 6875000000000000000000000
(.stop 95 t02927 t01972)
(.left false 937500000000000000000000000
(.stop 95 t02928 t01979)
(.stop 95 t02929 t01979))))
(.left true 749664306640625000000000000
(.stop 95 t02926 t01984)
(.left false 937500000000000000000000000
(.stop 95 t02928 t01984)
(.stop 95 t02929 t01984)))))
(.right false 166000000000000000000000000
(.left true 1046600341796875000000000000
(.right false 83000000000000000000000000
(.left false 937500000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t02930 t01957)
(.stop 95 t02930 t01960))
(.right true 6875000000000000000000000
(.stop 95 t02931 t01957)
(.stop 95 t02931 t01960)))
(.left false 937500000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t02930 t01964)
(.stop 95 t02930 t02012))
(.right true 6875000000000000000000000
(.stop 95 t02931 t01964)
(.stop 95 t02931 t02012))))
(.left false 937500000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 159 t02932 t01957)
(.left true 1131420135498046875000000000
(.stop 95 t02933 t01960)
(.stop 95 t02934 t01960)))
(.right true 6875000000000000000000000
(.stop 159 t02932 t01964)
(.right true 23203125000000000000000000
(.stop 127 t02932 t01965)
(.stop 95 t02932 t01966))))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t02935 t01957)
(.right true 23203125000000000000000000
(.stop 127 t02935 t01962)
(.stop 95 t02935 t01963)))
(.right true 6875000000000000000000000
(.stop 127 t02935 t01964)
(.right true 23203125000000000000000000
(.stop 127 t02935 t01965)
(.stop 95 t02935 t01966))))))
(.left true 1046600341796875000000000000
(.right false 249000000000000000000000000
(.left false 937500000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t02930 t01972)
(.stop 95 t02930 t01979))
(.stop 95 t02931 t01976))
(.left false 937500000000000000000000000
(.stop 95 t02930 t01984)
(.stop 95 t02931 t01984)))
(.left false 937500000000000000000000000
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 159 t02932 t01972)
(.left true 1131420135498046875000000000
(.stop 95 t02933 t01979)
(.stop 95 t02934 t01979)))
(.left true 1131420135498046875000000000
(.stop 95 t02933 t01984)
(.stop 127 t02934 t01984)))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t02935 t01972)
(.left true 1131420135498046875000000000
(.stop 95 t02936 t01979)
(.stop 95 t02937 t01979)))
(.left true 1131420135498046875000000000
(.stop 95 t02936 t01984)
(.stop 95 t02937 t01984))))))))
(.left false 875000000000000000000000000
(.left true 1624755859375000000000000000
(.left true 1413116455078125000000000000
(.left false 812500000000000000000000000
(.right false 166000000000000000000000000
(.left true 1314563751220703125000000000
(.right false 83000000000000000000000000
(.left false 781250000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t02938 t01957)
(.stop 95 t02938 t01960))
(.right true 6875000000000000000000000
(.stop 95 t02939 t01957)
(.stop 95 t02939 t01960)))
(.right true 6875000000000000000000000
(.left false 781250000000000000000000000
(.stop 127 t02938 t01964)
(.stop 95 t02939 t01964))
(.left false 781250000000000000000000000
(.stop 95 t02938 t02012)
(.stop 95 t02939 t02012))))
(.right false 83000000000000000000000000
(.left false 781250000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t02940 t01957)
(.stop 95 t02940 t01960))
(.stop 159 t02941 t02011))
(.left false 781250000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t02940 t01964)
(.stop 95 t02940 t02012))
(.right true 6875000000000000000000000
(.stop 95 t02941 t01964)
(.stop 95 t02941 t02012)))))
(.left true 1314563751220703125000000000
(.right false 249000000000000000000000000
(.left false 781250000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t02938 t01972)
(.stop 95 t02938 t01979))
(.stop 159 t02939 t01976))
(.left false 781250000000000000000000000
(.stop 127 t02938 t01984)
(.stop 127 t02939 t01984)))
(.right false 249000000000000000000000000
(.left false 781250000000000000000000000
(.stop 159 t02940 t01976)
(.stop 127 t02941 t01976))
(.left false 781250000000000000000000000
(.stop 127 t02940 t01984)
(.stop 127 t02941 t01984)))))
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.left true 1314563751220703125000000000
(.right true 6875000000000000000000000
(.stop 127 t02942 t01957)
(.stop 127 t02942 t01960))
(.left false 843750000000000000000000000
(.stop 127 t02943 t02011)
(.stop 127 t02944 t02011)))
(.left true 1314563751220703125000000000
(.right true 6875000000000000000000000
(.stop 127 t02942 t01964)
(.left false 843750000000000000000000000
(.stop 95 t02945 t02012)
(.stop 95 t02946 t02012)))
(.left false 843750000000000000000000000
(.stop 127 t02943 t02016)
(.stop 127 t02944 t02016))))
(.right false 249000000000000000000000000
(.left true 1314563751220703125000000000
(.left false 843750000000000000000000000
(.stop 127 t02945 t01976)
(.stop 127 t02946 t01976))
(.left false 843750000000000000000000000
(.stop 127 t02943 t01976)
(.stop 95 t02944 t01976)))
(.left true 1314563751220703125000000000
(.left false 843750000000000000000000000
(.stop 127 t02945 t01984)
(.stop 95 t02946 t01984))
(.left false 843750000000000000000000000
(.stop 95 t02943 t01984)
(.stop 95 t02944 t01984))))))
(.left false 812500000000000000000000000
(.right false 166000000000000000000000000
(.left true 1516475677490234375000000000
(.left false 781250000000000000000000000
(.right false 83000000000000000000000000
(.stop 127 t02947 t02011)
(.stop 127 t02947 t02016))
(.right false 83000000000000000000000000
(.stop 95 t02948 t02011)
(.stop 127 t02948 t02016)))
(.left false 781250000000000000000000000
(.stop 95 t02949 t01989)
(.stop 95 t02950 t01989)))
(.left true 1516475677490234375000000000
(.left false 781250000000000000000000000
(.right false 249000000000000000000000000
(.stop 127 t02947 t01976)
(.stop 95 t02947 t01984))
(.right false 249000000000000000000000000
(.stop 95 t02948 t01976)
(.stop 95 t02948 t01984)))
(.left false 781250000000000000000000000
(.stop 95 t02949 t01991)
(.stop 95 t02950 t01991))))
(.right false 166000000000000000000000000
(.left true 1516475677490234375000000000
(.left false 843750000000000000000000000
(.right false 83000000000000000000000000
(.stop 95 t02951 t02011)
(.stop 95 t02951 t02016))
(.stop 255 t02952 t01989))
(.left false 843750000000000000000000000
(.stop 95 t02953 t01989)
(.stop 95 t02954 t01989)))
(.left true 1516475677490234375000000000
(.right false 249000000000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t02951 t01976)
(.stop 95 t02952 t01976))
(.left false 843750000000000000000000000
(.stop 95 t02951 t01984)
(.stop 95 t02952 t01984)))
(.left false 843750000000000000000000000
(.stop 95 t02953 t01991)
(.stop 95 t02954 t01991))))))
(.left true 1856536865234375000000000000
(.left false 812500000000000000000000000
(.left true 1738071441650390625000000000
(.right false 166000000000000000000000000
(.stop 63 t02955 t01989)
(.stop 95 t02955 t01991))
(.stop 47 t02956 t01998))
(.right false 166000000000000000000000000
(.left true 1738071441650390625000000000
(.stop 95 t02957 t01989)
(.stop 47 t02958 t01989))
(.left true 1738071441650390625000000000
(.stop 95 t02957 t01991)
(.stop 47 t02958 t01991))))
(.left false 812500000000000000000000000
(.stop 47 t02959 t01998)
(.stop 47 t02960 t01998))))
(.left true 1624755859375000000000000000
(.left true 1413116455078125000000000000
(.right false 166000000000000000000000000
(.left false 937500000000000000000000000
(.right false 83000000000000000000000000
(.left true 1314563751220703125000000000
(.right true 6875000000000000000000000
(.stop 127 t02961 t01957)
(.stop 95 t02961 t01960))
(.right true 6875000000000000000000000
(.stop 127 t02962 t01957)
(.stop 95 t02962 t01960)))
(.left true 1314563751220703125000000000
(.right true 6875000000000000000000000
(.stop 127 t02961 t01964)
(.stop 127 t02961 t02012))
(.right true 6875000000000000000000000
(.stop 127 t02962 t01964)
(.stop 127 t02962 t02012))))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 1314563751220703125000000000
(.stop 95 t02963 t01957)
(.stop 127 t02964 t01957))
(.left true 1314563751220703125000000000
(.stop 95 t02963 t01960)
(.stop 95 t02964 t01960)))
(.right true 6875000000000000000000000
(.left true 1314563751220703125000000000
(.stop 95 t02963 t01964)
(.stop 127 t02964 t01964))
(.left true 1314563751220703125000000000
(.stop 95 t02963 t02012)
(.stop 95 t02964 t02012)))))
(.left false 937500000000000000000000000
(.right false 249000000000000000000000000
(.left true 1314563751220703125000000000
(.right true 6875000000000000000000000
(.stop 127 t02961 t01972)
(.stop 127 t02961 t01979))
(.left false 906250000000000000000000000
(.stop 95 t02965 t01976)
(.stop 95 t02966 t01976)))
(.left true 1314563751220703125000000000
(.stop 159 t02961 t01984)
(.stop 191 t02962 t01984)))
(.right false 249000000000000000000000000
(.left true 1314563751220703125000000000
(.right true 6875000000000000000000000
(.stop 95 t02963 t01972)
(.stop 95 t02963 t01979))
(.right true 6875000000000000000000000
(.stop 127 t02964 t01972)
(.stop 95 t02964 t01979)))
(.left true 1314563751220703125000000000
(.stop 127 t02963 t01984)
(.stop 127 t02964 t01984)))))
(.left false 937500000000000000000000000
(.right false 166000000000000000000000000
(.left true 1516475677490234375000000000
(.right false 83000000000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t02967 t02011)
(.stop 95 t02968 t02011))
(.left false 906250000000000000000000000
(.stop 95 t02967 t02016)
(.stop 95 t02968 t02016)))
(.left false 906250000000000000000000000
(.stop 95 t02969 t01989)
(.stop 95 t02970 t01989)))
(.left true 1516475677490234375000000000
(.right false 249000000000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t02967 t01976)
(.stop 95 t02968 t01976))
(.stop 159 t02971 t01984))
(.left false 906250000000000000000000000
(.stop 95 t02969 t01991)
(.stop 95 t02970 t01991))))
(.right false 166000000000000000000000000
(.left true 1516475677490234375000000000
(.right false 83000000000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t02972 t02011)
(.stop 95 t02973 t02011))
(.left false 968750000000000000000000000
(.stop 95 t02972 t02016)
(.stop 95 t02973 t02016)))
(.left false 968750000000000000000000000
(.stop 95 t02974 t01989)
(.stop 95 t02975 t01989)))
(.left true 1516475677490234375000000000
(.right false 249000000000000000000000000
(.stop 127 t02976 t01976)
(.stop 127 t02976 t01984))
(.right false 249000000000000000000000000
(.stop 127 t02977 t01976)
(.stop 95 t02977 t01984))))))
(.left false 937500000000000000000000000
(.left true 1856536865234375000000000000
(.right false 166000000000000000000000000
(.left true 1738071441650390625000000000
(.stop 95 t02978 t01989)
(.stop 63 t02979 t01989))
(.left true 1738071441650390625000000000
(.stop 95 t02978 t01991)
(.stop 63 t02979 t01991)))
(.stop 63 t02980 t01998))
(.left true 1856536865234375000000000000
(.right false 166000000000000000000000000
(.left true 1738071441650390625000000000
(.stop 95 t02981 t01989)
(.stop 63 t02982 t01989))
(.left true 1738071441650390625000000000
(.stop 95 t02981 t01991)
(.stop 63 t02982 t01991)))
(.stop 95 t02983 t01998))))))
(.left true 3349609375000000000000000000
(.left false 875000000000000000000000000
(.left true 2681884765625000000000000000
(.left true 2384185791015625000000000000
(.left false 812500000000000000000000000
(.stop 31 t02984 t01998)
(.stop 31 t02985 t01998))
(.stop 31 t02986 t01998))
(.left true 3003387451171875000000000000
(.stop 23 t02987 t01998)
(.stop 23 t02988 t01998)))
(.left true 2681884765625000000000000000
(.left false 937500000000000000000000000
(.left true 2384185791015625000000000000
(.stop 31 t02989 t01998)
(.stop 23 t02990 t01998))
(.left true 2384185791015625000000000000
(.stop 47 t02991 t01998)
(.stop 31 t02992 t01998)))
(.left false 937500000000000000000000000
(.stop 31 t02993 t01998)
(.stop 31 t02994 t01998))))
(.left false 875000000000000000000000000
(.left true 4119873046875000000000000000
(.stop 31 t02995 t01998)
(.stop 23 t02996 t01998))
(.left true 4119873046875000000000000000
(.left false 937500000000000000000000000
(.stop 23 t02997 t01998)
(.stop 23 t02998 t01998))
(.left false 937500000000000000000000000
(.stop 15 t02999 t01998)
(.stop 15 t03000 t01998)))))))))

theorem tree00_ok : Route.test 92 359 58541474503404 tree00 x0 y0 = true := by
  decide +kernel

theorem proved (h : row ∈ pairs) : Packed.Proved (valid_wide row.band) (valid_narrow row.band)
    (pairForm row h) 92 359 row.intermediate := by
  intro i j hi hj
  have ha : i = false := hi.resolve_right (by norm_num [wide,row,Band.L])
  have hb : j = false := hj.resolve_right (by norm_num [narrow,row,Band.L])
  subst i j
  exact Route.sound (gx_ok h) (gy_ok h) x0_ok y0_ok tree00_ok

end Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R009
