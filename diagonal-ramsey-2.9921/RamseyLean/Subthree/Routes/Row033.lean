import Subthree.CheckedTree
import Subthree.Sides.Part202
import Subthree.Sides.Part203
import Subthree.Sides.Part204
import Subthree.Sides.Part205
import Subthree.Sides.Part206
import Subthree.Sides.Part207

/-! All 3064 leaves for one intermediate bound. -/
noncomputable section
namespace Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R033
open Curve Tables Kernel

set_option maxHeartbeats 1500000000
set_option maxRecDepth 100000

def row : PairRow := ⟨.b2,12,16,-28,83960747,59082132112405⟩
theorem member : row ∈ pairs := by decide +kernel
def gx : Grid := ⟨240,92,0,280⟩
def gy : Grid := ⟨320,92,0,0⟩

lemma gx_ok (h : row ∈ pairs) : gx.Matches (pairForm row h) 92 false := by
  norm_num [Grid.Matches,Grid.param,Grid.offset,gx,pairForm,row,PairRow.s,PairRow.t,PairRow.z]

def x0 : Box := ⟨0,140000000000000000000000000,0,5000000000000000000000000000,0,1000000000000000000000000000,false⟩
lemma x0_ok : x0.Matches ((valid_wide row.band).initial false) := by
  constructor <;> norm_num [x0,Cells.Valid.initial,wide,row,Band.L,val,D]

def x1 : Box := ⟨140000000000000000000000000,0,0,140000000000000000000000000,0,1000000000000000000000000000,true⟩
lemma x1_ok : x1.Matches ((valid_wide row.band).initial true) := by
  constructor <;> norm_num [x1,Cells.Valid.initial,wide,row,Band.L,val,D]

lemma gy_ok (h : row ∈ pairs) : gy.Matches (pairForm row h) 92 true := by
  norm_num [Grid.Matches,Grid.param,Grid.offset,gy,pairForm,row,PairRow.s,PairRow.t,PairRow.z]

def y0 : Box := ⟨0,140000000000000000000000000,0,235000000000000000000000000,0,686000000000000000000000000,false⟩
lemma y0_ok : y0.Matches ((valid_narrow row.band).initial false) := by
  constructor <;> norm_num [y0,Cells.Valid.initial,narrow,row,Band.L,Band.U,Band.cap,val,D]

def y1 : Box := ⟨140000000000000000000000000,0,0,140000000000000000000000000,0,686000000000000000000000000,true⟩
lemma y1_ok : y1.Matches ((valid_narrow row.band).initial true) := by
  constructor <;> norm_num [y1,Cells.Valid.initial,narrow,row,Band.L,Band.U,Band.cap,val,D]

def t15497 : Card gx false := ⟨Group202.side15497,Group202.side15497_sound⟩
def t15498 : Card gy true := ⟨Group202.side15498,Group202.side15498_sound⟩
def t15499 : Card gx false := ⟨Group202.side15499,Group202.side15499_sound⟩
def t15500 : Card gy true := ⟨Group202.side15500,Group202.side15500_sound⟩
def t15501 : Card gy true := ⟨Group202.side15501,Group202.side15501_sound⟩
def t15502 : Card gy true := ⟨Group202.side15502,Group202.side15502_sound⟩
def t15503 : Card gy true := ⟨Group202.side15503,Group202.side15503_sound⟩
def t15504 : Card gx false := ⟨Group202.side15504,Group202.side15504_sound⟩
def t15505 : Card gx false := ⟨Group202.side15505,Group202.side15505_sound⟩
def t15506 : Card gx false := ⟨Group202.side15506,Group202.side15506_sound⟩
def t15507 : Card gx false := ⟨Group202.side15507,Group202.side15507_sound⟩
def t15508 : Card gx false := ⟨Group202.side15508,Group202.side15508_sound⟩
def t15509 : Card gx false := ⟨Group202.side15509,Group202.side15509_sound⟩
def t15510 : Card gx false := ⟨Group202.side15510,Group202.side15510_sound⟩
def t15511 : Card gx false := ⟨Group202.side15511,Group202.side15511_sound⟩
def t15512 : Card gy true := ⟨Group202.side15512,Group202.side15512_sound⟩
def t15513 : Card gy true := ⟨Group202.side15513,Group202.side15513_sound⟩
def t15514 : Card gx false := ⟨Group202.side15514,Group202.side15514_sound⟩
def t15515 : Card gx false := ⟨Group202.side15515,Group202.side15515_sound⟩
def t15516 : Card gy true := ⟨Group202.side15516,Group202.side15516_sound⟩
def t15517 : Card gy true := ⟨Group202.side15517,Group202.side15517_sound⟩
def t15518 : Card gy true := ⟨Group202.side15518,Group202.side15518_sound⟩
def t15519 : Card gy true := ⟨Group202.side15519,Group202.side15519_sound⟩
def t15520 : Card gy true := ⟨Group202.side15520,Group202.side15520_sound⟩
def t15521 : Card gy true := ⟨Group202.side15521,Group202.side15521_sound⟩
def t15522 : Card gy true := ⟨Group202.side15522,Group202.side15522_sound⟩
def t15523 : Card gx false := ⟨Group202.side15523,Group202.side15523_sound⟩
def t15524 : Card gx false := ⟨Group202.side15524,Group202.side15524_sound⟩
def t15525 : Card gx false := ⟨Group202.side15525,Group202.side15525_sound⟩
def t15526 : Card gx false := ⟨Group202.side15526,Group202.side15526_sound⟩
def t15527 : Card gy true := ⟨Group202.side15527,Group202.side15527_sound⟩
def t15528 : Card gx false := ⟨Group202.side15528,Group202.side15528_sound⟩
def t15529 : Card gx false := ⟨Group202.side15529,Group202.side15529_sound⟩
def t15530 : Card gx false := ⟨Group202.side15530,Group202.side15530_sound⟩
def t15531 : Card gx false := ⟨Group202.side15531,Group202.side15531_sound⟩
def t15532 : Card gx false := ⟨Group202.side15532,Group202.side15532_sound⟩
def t15533 : Card gx false := ⟨Group202.side15533,Group202.side15533_sound⟩
def t15534 : Card gx false := ⟨Group202.side15534,Group202.side15534_sound⟩
def t15535 : Card gx false := ⟨Group202.side15535,Group202.side15535_sound⟩
def t15536 : Card gx false := ⟨Group202.side15536,Group202.side15536_sound⟩
def t15537 : Card gx false := ⟨Group202.side15537,Group202.side15537_sound⟩
def t15538 : Card gx false := ⟨Group202.side15538,Group202.side15538_sound⟩
def t15539 : Card gx false := ⟨Group202.side15539,Group202.side15539_sound⟩
def t15540 : Card gx false := ⟨Group202.side15540,Group202.side15540_sound⟩
def t15541 : Card gx false := ⟨Group202.side15541,Group202.side15541_sound⟩
def t15542 : Card gx false := ⟨Group202.side15542,Group202.side15542_sound⟩
def t15543 : Card gx false := ⟨Group202.side15543,Group202.side15543_sound⟩
def t15544 : Card gx false := ⟨Group202.side15544,Group202.side15544_sound⟩
def t15545 : Card gx false := ⟨Group202.side15545,Group202.side15545_sound⟩
def t15546 : Card gx false := ⟨Group202.side15546,Group202.side15546_sound⟩
def t15547 : Card gx false := ⟨Group202.side15547,Group202.side15547_sound⟩
def t15548 : Card gx false := ⟨Group202.side15548,Group202.side15548_sound⟩
def t15549 : Card gx false := ⟨Group202.side15549,Group202.side15549_sound⟩
def t15550 : Card gx false := ⟨Group202.side15550,Group202.side15550_sound⟩
def t15551 : Card gx false := ⟨Group202.side15551,Group202.side15551_sound⟩
def t15552 : Card gx false := ⟨Group202.side15552,Group202.side15552_sound⟩
def t15553 : Card gx false := ⟨Group202.side15553,Group202.side15553_sound⟩
def t15554 : Card gx false := ⟨Group202.side15554,Group202.side15554_sound⟩
def t15555 : Card gx false := ⟨Group202.side15555,Group202.side15555_sound⟩
def t15556 : Card gx false := ⟨Group202.side15556,Group202.side15556_sound⟩
def t15557 : Card gx false := ⟨Group202.side15557,Group202.side15557_sound⟩
def t15558 : Card gx false := ⟨Group202.side15558,Group202.side15558_sound⟩
def t15559 : Card gx false := ⟨Group202.side15559,Group202.side15559_sound⟩
def t15560 : Card gx false := ⟨Group202.side15560,Group202.side15560_sound⟩
def t15561 : Card gx false := ⟨Group202.side15561,Group202.side15561_sound⟩
def t15562 : Card gx false := ⟨Group202.side15562,Group202.side15562_sound⟩
def t15563 : Card gx false := ⟨Group202.side15563,Group202.side15563_sound⟩
def t15564 : Card gx false := ⟨Group202.side15564,Group202.side15564_sound⟩
def t15565 : Card gx false := ⟨Group202.side15565,Group202.side15565_sound⟩
def t15566 : Card gx false := ⟨Group202.side15566,Group202.side15566_sound⟩
def t15567 : Card gx false := ⟨Group202.side15567,Group202.side15567_sound⟩
def t15568 : Card gx false := ⟨Group202.side15568,Group202.side15568_sound⟩
def t15569 : Card gx false := ⟨Group202.side15569,Group202.side15569_sound⟩
def t15570 : Card gx false := ⟨Group202.side15570,Group202.side15570_sound⟩
def t15571 : Card gx false := ⟨Group202.side15571,Group202.side15571_sound⟩
def t15572 : Card gx false := ⟨Group202.side15572,Group202.side15572_sound⟩
def t15573 : Card gx false := ⟨Group202.side15573,Group202.side15573_sound⟩
def t15574 : Card gx false := ⟨Group202.side15574,Group202.side15574_sound⟩
def t15575 : Card gx false := ⟨Group202.side15575,Group202.side15575_sound⟩
def t15576 : Card gx false := ⟨Group202.side15576,Group202.side15576_sound⟩
def t15577 : Card gy true := ⟨Group202.side15577,Group202.side15577_sound⟩
def t15578 : Card gy true := ⟨Group202.side15578,Group202.side15578_sound⟩
def t15579 : Card gx false := ⟨Group202.side15579,Group202.side15579_sound⟩
def t15580 : Card gx false := ⟨Group202.side15580,Group202.side15580_sound⟩
def t15581 : Card gx false := ⟨Group202.side15581,Group202.side15581_sound⟩
def t15582 : Card gx false := ⟨Group202.side15582,Group202.side15582_sound⟩
def t15583 : Card gx false := ⟨Group202.side15583,Group202.side15583_sound⟩
def t15584 : Card gx false := ⟨Group203.side15584,Group203.side15584_sound⟩
def t15585 : Card gx false := ⟨Group203.side15585,Group203.side15585_sound⟩
def t15586 : Card gx false := ⟨Group203.side15586,Group203.side15586_sound⟩
def t15587 : Card gx false := ⟨Group203.side15587,Group203.side15587_sound⟩
def t15588 : Card gy true := ⟨Group203.side15588,Group203.side15588_sound⟩
def t15589 : Card gx false := ⟨Group203.side15589,Group203.side15589_sound⟩
def t15590 : Card gx false := ⟨Group203.side15590,Group203.side15590_sound⟩
def t15591 : Card gx false := ⟨Group203.side15591,Group203.side15591_sound⟩
def t15592 : Card gx false := ⟨Group203.side15592,Group203.side15592_sound⟩
def t15593 : Card gx false := ⟨Group203.side15593,Group203.side15593_sound⟩
def t15594 : Card gx false := ⟨Group203.side15594,Group203.side15594_sound⟩
def t15595 : Card gx false := ⟨Group203.side15595,Group203.side15595_sound⟩
def t15596 : Card gx false := ⟨Group203.side15596,Group203.side15596_sound⟩
def t15597 : Card gx false := ⟨Group203.side15597,Group203.side15597_sound⟩
def t15598 : Card gx false := ⟨Group203.side15598,Group203.side15598_sound⟩
def t15599 : Card gx false := ⟨Group203.side15599,Group203.side15599_sound⟩
def t15600 : Card gx false := ⟨Group203.side15600,Group203.side15600_sound⟩
def t15601 : Card gx false := ⟨Group203.side15601,Group203.side15601_sound⟩
def t15602 : Card gx false := ⟨Group203.side15602,Group203.side15602_sound⟩
def t15603 : Card gx false := ⟨Group203.side15603,Group203.side15603_sound⟩
def t15604 : Card gx false := ⟨Group203.side15604,Group203.side15604_sound⟩
def t15605 : Card gx false := ⟨Group203.side15605,Group203.side15605_sound⟩
def t15606 : Card gx false := ⟨Group203.side15606,Group203.side15606_sound⟩
def t15607 : Card gx false := ⟨Group203.side15607,Group203.side15607_sound⟩
def t15608 : Card gx false := ⟨Group203.side15608,Group203.side15608_sound⟩
def t15609 : Card gx false := ⟨Group203.side15609,Group203.side15609_sound⟩
def t15610 : Card gx false := ⟨Group203.side15610,Group203.side15610_sound⟩
def t15611 : Card gx false := ⟨Group203.side15611,Group203.side15611_sound⟩
def t15612 : Card gx false := ⟨Group203.side15612,Group203.side15612_sound⟩
def t15613 : Card gx false := ⟨Group203.side15613,Group203.side15613_sound⟩
def t15614 : Card gx false := ⟨Group203.side15614,Group203.side15614_sound⟩
def t15615 : Card gx false := ⟨Group203.side15615,Group203.side15615_sound⟩
def t15616 : Card gx false := ⟨Group203.side15616,Group203.side15616_sound⟩
def t15617 : Card gx false := ⟨Group203.side15617,Group203.side15617_sound⟩
def t15618 : Card gx false := ⟨Group203.side15618,Group203.side15618_sound⟩
def t15619 : Card gx false := ⟨Group203.side15619,Group203.side15619_sound⟩
def t15620 : Card gx false := ⟨Group203.side15620,Group203.side15620_sound⟩
def t15621 : Card gx false := ⟨Group203.side15621,Group203.side15621_sound⟩
def t15622 : Card gx false := ⟨Group203.side15622,Group203.side15622_sound⟩
def t15623 : Card gx false := ⟨Group203.side15623,Group203.side15623_sound⟩
def t15624 : Card gx false := ⟨Group203.side15624,Group203.side15624_sound⟩
def t15625 : Card gx false := ⟨Group203.side15625,Group203.side15625_sound⟩
def t15626 : Card gx false := ⟨Group203.side15626,Group203.side15626_sound⟩
def t15627 : Card gx false := ⟨Group203.side15627,Group203.side15627_sound⟩
def t15628 : Card gx false := ⟨Group203.side15628,Group203.side15628_sound⟩
def t15629 : Card gx false := ⟨Group203.side15629,Group203.side15629_sound⟩
def t15630 : Card gx false := ⟨Group203.side15630,Group203.side15630_sound⟩
def t15631 : Card gx false := ⟨Group203.side15631,Group203.side15631_sound⟩
def t15632 : Card gx false := ⟨Group203.side15632,Group203.side15632_sound⟩
def t15633 : Card gx false := ⟨Group203.side15633,Group203.side15633_sound⟩
def t15634 : Card gx false := ⟨Group203.side15634,Group203.side15634_sound⟩
def t15635 : Card gx false := ⟨Group203.side15635,Group203.side15635_sound⟩
def t15636 : Card gx false := ⟨Group203.side15636,Group203.side15636_sound⟩
def t15637 : Card gx false := ⟨Group203.side15637,Group203.side15637_sound⟩
def t15638 : Card gx false := ⟨Group203.side15638,Group203.side15638_sound⟩
def t15639 : Card gx false := ⟨Group203.side15639,Group203.side15639_sound⟩
def t15640 : Card gx false := ⟨Group203.side15640,Group203.side15640_sound⟩
def t15641 : Card gx false := ⟨Group203.side15641,Group203.side15641_sound⟩
def t15642 : Card gx false := ⟨Group203.side15642,Group203.side15642_sound⟩
def t15643 : Card gx false := ⟨Group203.side15643,Group203.side15643_sound⟩
def t15644 : Card gx false := ⟨Group203.side15644,Group203.side15644_sound⟩
def t15645 : Card gx false := ⟨Group203.side15645,Group203.side15645_sound⟩
def t15646 : Card gx false := ⟨Group203.side15646,Group203.side15646_sound⟩
def t15647 : Card gx false := ⟨Group203.side15647,Group203.side15647_sound⟩
def t15648 : Card gx false := ⟨Group203.side15648,Group203.side15648_sound⟩
def t15649 : Card gx false := ⟨Group203.side15649,Group203.side15649_sound⟩
def t15650 : Card gx false := ⟨Group203.side15650,Group203.side15650_sound⟩
def t15651 : Card gx false := ⟨Group203.side15651,Group203.side15651_sound⟩
def t15652 : Card gx false := ⟨Group203.side15652,Group203.side15652_sound⟩
def t15653 : Card gx false := ⟨Group203.side15653,Group203.side15653_sound⟩
def t15654 : Card gx false := ⟨Group203.side15654,Group203.side15654_sound⟩
def t15655 : Card gx false := ⟨Group203.side15655,Group203.side15655_sound⟩
def t15656 : Card gx false := ⟨Group203.side15656,Group203.side15656_sound⟩
def t15657 : Card gx false := ⟨Group203.side15657,Group203.side15657_sound⟩
def t15658 : Card gy true := ⟨Group203.side15658,Group203.side15658_sound⟩
def t15659 : Card gy true := ⟨Group203.side15659,Group203.side15659_sound⟩
def t15660 : Card gy true := ⟨Group203.side15660,Group203.side15660_sound⟩
def t15661 : Card gy true := ⟨Group203.side15661,Group203.side15661_sound⟩
def t15662 : Card gx false := ⟨Group203.side15662,Group203.side15662_sound⟩
def t15663 : Card gx false := ⟨Group203.side15663,Group203.side15663_sound⟩
def t15664 : Card gy true := ⟨Group203.side15664,Group203.side15664_sound⟩
def t15665 : Card gy true := ⟨Group203.side15665,Group203.side15665_sound⟩
def t15666 : Card gx false := ⟨Group203.side15666,Group203.side15666_sound⟩
def t15667 : Card gx false := ⟨Group203.side15667,Group203.side15667_sound⟩
def t15668 : Card gy true := ⟨Group203.side15668,Group203.side15668_sound⟩
def t15669 : Card gy true := ⟨Group203.side15669,Group203.side15669_sound⟩
def t15670 : Card gx false := ⟨Group203.side15670,Group203.side15670_sound⟩
def t15671 : Card gx false := ⟨Group203.side15671,Group203.side15671_sound⟩
def t15672 : Card gx false := ⟨Group203.side15672,Group203.side15672_sound⟩
def t15673 : Card gx false := ⟨Group203.side15673,Group203.side15673_sound⟩
def t15674 : Card gx false := ⟨Group203.side15674,Group203.side15674_sound⟩
def t15675 : Card gx false := ⟨Group203.side15675,Group203.side15675_sound⟩
def t15676 : Card gx false := ⟨Group203.side15676,Group203.side15676_sound⟩
def t15677 : Card gx false := ⟨Group203.side15677,Group203.side15677_sound⟩
def t15678 : Card gx false := ⟨Group203.side15678,Group203.side15678_sound⟩
def t15679 : Card gx false := ⟨Group203.side15679,Group203.side15679_sound⟩
def t15680 : Card gx false := ⟨Group203.side15680,Group203.side15680_sound⟩
def t15681 : Card gx false := ⟨Group203.side15681,Group203.side15681_sound⟩
def t15682 : Card gx false := ⟨Group203.side15682,Group203.side15682_sound⟩
def t15683 : Card gx false := ⟨Group203.side15683,Group203.side15683_sound⟩
def t15684 : Card gx false := ⟨Group203.side15684,Group203.side15684_sound⟩
def t15685 : Card gx false := ⟨Group203.side15685,Group203.side15685_sound⟩
def t15686 : Card gx false := ⟨Group203.side15686,Group203.side15686_sound⟩
def t15687 : Card gx false := ⟨Group203.side15687,Group203.side15687_sound⟩
def t15688 : Card gx false := ⟨Group203.side15688,Group203.side15688_sound⟩
def t15689 : Card gx false := ⟨Group203.side15689,Group203.side15689_sound⟩
def t15690 : Card gx false := ⟨Group203.side15690,Group203.side15690_sound⟩
def t15691 : Card gx false := ⟨Group203.side15691,Group203.side15691_sound⟩
def t15692 : Card gx false := ⟨Group203.side15692,Group203.side15692_sound⟩
def t15693 : Card gx false := ⟨Group203.side15693,Group203.side15693_sound⟩
def t15694 : Card gx false := ⟨Group203.side15694,Group203.side15694_sound⟩
def t15695 : Card gx false := ⟨Group203.side15695,Group203.side15695_sound⟩
def t15696 : Card gx false := ⟨Group203.side15696,Group203.side15696_sound⟩
def t15697 : Card gx false := ⟨Group203.side15697,Group203.side15697_sound⟩
def t15698 : Card gx false := ⟨Group203.side15698,Group203.side15698_sound⟩
def t15699 : Card gx false := ⟨Group203.side15699,Group203.side15699_sound⟩
def t15700 : Card gx false := ⟨Group203.side15700,Group203.side15700_sound⟩
def t15701 : Card gx false := ⟨Group203.side15701,Group203.side15701_sound⟩
def t15702 : Card gx false := ⟨Group203.side15702,Group203.side15702_sound⟩
def t15703 : Card gy true := ⟨Group203.side15703,Group203.side15703_sound⟩
def t15704 : Card gy true := ⟨Group203.side15704,Group203.side15704_sound⟩
def t15705 : Card gx false := ⟨Group203.side15705,Group203.side15705_sound⟩
def t15706 : Card gx false := ⟨Group203.side15706,Group203.side15706_sound⟩
def t15707 : Card gx false := ⟨Group203.side15707,Group203.side15707_sound⟩
def t15708 : Card gx false := ⟨Group203.side15708,Group203.side15708_sound⟩
def t15709 : Card gy true := ⟨Group203.side15709,Group203.side15709_sound⟩
def t15710 : Card gy true := ⟨Group203.side15710,Group203.side15710_sound⟩
def t15711 : Card gx false := ⟨Group203.side15711,Group203.side15711_sound⟩
def t15712 : Card gx false := ⟨Group203.side15712,Group203.side15712_sound⟩
def t15713 : Card gx false := ⟨Group203.side15713,Group203.side15713_sound⟩
def t15714 : Card gx false := ⟨Group203.side15714,Group203.side15714_sound⟩
def t15715 : Card gx false := ⟨Group203.side15715,Group203.side15715_sound⟩
def t15716 : Card gx false := ⟨Group203.side15716,Group203.side15716_sound⟩
def t15717 : Card gy true := ⟨Group203.side15717,Group203.side15717_sound⟩
def t15718 : Card gy true := ⟨Group204.side15718,Group204.side15718_sound⟩
def t15719 : Card gx false := ⟨Group204.side15719,Group204.side15719_sound⟩
def t15720 : Card gx false := ⟨Group204.side15720,Group204.side15720_sound⟩
def t15721 : Card gx false := ⟨Group204.side15721,Group204.side15721_sound⟩
def t15722 : Card gy true := ⟨Group204.side15722,Group204.side15722_sound⟩
def t15723 : Card gy true := ⟨Group204.side15723,Group204.side15723_sound⟩
def t15724 : Card gy true := ⟨Group204.side15724,Group204.side15724_sound⟩
def t15725 : Card gy true := ⟨Group204.side15725,Group204.side15725_sound⟩
def t15726 : Card gy true := ⟨Group204.side15726,Group204.side15726_sound⟩
def t15727 : Card gy true := ⟨Group204.side15727,Group204.side15727_sound⟩
def t15728 : Card gy true := ⟨Group204.side15728,Group204.side15728_sound⟩
def t15729 : Card gy true := ⟨Group204.side15729,Group204.side15729_sound⟩
def t15730 : Card gx false := ⟨Group204.side15730,Group204.side15730_sound⟩
def t15731 : Card gx false := ⟨Group204.side15731,Group204.side15731_sound⟩
def t15732 : Card gx false := ⟨Group204.side15732,Group204.side15732_sound⟩
def t15733 : Card gx false := ⟨Group204.side15733,Group204.side15733_sound⟩
def t15734 : Card gx false := ⟨Group204.side15734,Group204.side15734_sound⟩
def t15735 : Card gx false := ⟨Group204.side15735,Group204.side15735_sound⟩
def t15736 : Card gx false := ⟨Group204.side15736,Group204.side15736_sound⟩
def t15737 : Card gx false := ⟨Group204.side15737,Group204.side15737_sound⟩
def t15738 : Card gy true := ⟨Group204.side15738,Group204.side15738_sound⟩
def t15739 : Card gy true := ⟨Group204.side15739,Group204.side15739_sound⟩
def t15740 : Card gx false := ⟨Group204.side15740,Group204.side15740_sound⟩
def t15741 : Card gx false := ⟨Group204.side15741,Group204.side15741_sound⟩
def t15742 : Card gx false := ⟨Group204.side15742,Group204.side15742_sound⟩
def t15743 : Card gx false := ⟨Group204.side15743,Group204.side15743_sound⟩
def t15744 : Card gx false := ⟨Group204.side15744,Group204.side15744_sound⟩
def t15745 : Card gx false := ⟨Group204.side15745,Group204.side15745_sound⟩
def t15746 : Card gx false := ⟨Group204.side15746,Group204.side15746_sound⟩
def t15747 : Card gx false := ⟨Group204.side15747,Group204.side15747_sound⟩
def t15748 : Card gx false := ⟨Group204.side15748,Group204.side15748_sound⟩
def t15749 : Card gx false := ⟨Group204.side15749,Group204.side15749_sound⟩
def t15750 : Card gx false := ⟨Group204.side15750,Group204.side15750_sound⟩
def t15751 : Card gx false := ⟨Group204.side15751,Group204.side15751_sound⟩
def t15752 : Card gx false := ⟨Group204.side15752,Group204.side15752_sound⟩
def t15753 : Card gx false := ⟨Group204.side15753,Group204.side15753_sound⟩
def t15754 : Card gx false := ⟨Group204.side15754,Group204.side15754_sound⟩
def t15755 : Card gx false := ⟨Group204.side15755,Group204.side15755_sound⟩
def t15756 : Card gx false := ⟨Group204.side15756,Group204.side15756_sound⟩
def t15757 : Card gx false := ⟨Group204.side15757,Group204.side15757_sound⟩
def t15758 : Card gx false := ⟨Group204.side15758,Group204.side15758_sound⟩
def t15759 : Card gx false := ⟨Group204.side15759,Group204.side15759_sound⟩
def t15760 : Card gx false := ⟨Group204.side15760,Group204.side15760_sound⟩
def t15761 : Card gx false := ⟨Group204.side15761,Group204.side15761_sound⟩
def t15762 : Card gx false := ⟨Group204.side15762,Group204.side15762_sound⟩
def t15763 : Card gx false := ⟨Group204.side15763,Group204.side15763_sound⟩
def t15764 : Card gx false := ⟨Group204.side15764,Group204.side15764_sound⟩
def t15765 : Card gx false := ⟨Group204.side15765,Group204.side15765_sound⟩
def t15766 : Card gx false := ⟨Group204.side15766,Group204.side15766_sound⟩
def t15767 : Card gx false := ⟨Group204.side15767,Group204.side15767_sound⟩
def t15768 : Card gx false := ⟨Group204.side15768,Group204.side15768_sound⟩
def t15769 : Card gx false := ⟨Group204.side15769,Group204.side15769_sound⟩
def t15770 : Card gx false := ⟨Group204.side15770,Group204.side15770_sound⟩
def t15771 : Card gx false := ⟨Group204.side15771,Group204.side15771_sound⟩
def t15772 : Card gx false := ⟨Group204.side15772,Group204.side15772_sound⟩
def t15773 : Card gx false := ⟨Group204.side15773,Group204.side15773_sound⟩
def t15774 : Card gx false := ⟨Group204.side15774,Group204.side15774_sound⟩
def t15775 : Card gx false := ⟨Group204.side15775,Group204.side15775_sound⟩
def t15776 : Card gx false := ⟨Group204.side15776,Group204.side15776_sound⟩
def t15777 : Card gx false := ⟨Group204.side15777,Group204.side15777_sound⟩
def t15778 : Card gx false := ⟨Group204.side15778,Group204.side15778_sound⟩
def t15779 : Card gx false := ⟨Group204.side15779,Group204.side15779_sound⟩
def t15780 : Card gx false := ⟨Group204.side15780,Group204.side15780_sound⟩
def t15781 : Card gx false := ⟨Group204.side15781,Group204.side15781_sound⟩
def t15782 : Card gx false := ⟨Group204.side15782,Group204.side15782_sound⟩
def t15783 : Card gx false := ⟨Group204.side15783,Group204.side15783_sound⟩
def t15784 : Card gx false := ⟨Group204.side15784,Group204.side15784_sound⟩
def t15785 : Card gx false := ⟨Group204.side15785,Group204.side15785_sound⟩
def t15786 : Card gx false := ⟨Group204.side15786,Group204.side15786_sound⟩
def t15787 : Card gx false := ⟨Group204.side15787,Group204.side15787_sound⟩
def t15788 : Card gx false := ⟨Group204.side15788,Group204.side15788_sound⟩
def t15789 : Card gx false := ⟨Group204.side15789,Group204.side15789_sound⟩
def t15790 : Card gx false := ⟨Group204.side15790,Group204.side15790_sound⟩
def t15791 : Card gx false := ⟨Group204.side15791,Group204.side15791_sound⟩
def t15792 : Card gx false := ⟨Group204.side15792,Group204.side15792_sound⟩
def t15793 : Card gx false := ⟨Group204.side15793,Group204.side15793_sound⟩
def t15794 : Card gx false := ⟨Group204.side15794,Group204.side15794_sound⟩
def t15795 : Card gx false := ⟨Group204.side15795,Group204.side15795_sound⟩
def t15796 : Card gx false := ⟨Group204.side15796,Group204.side15796_sound⟩
def t15797 : Card gx false := ⟨Group204.side15797,Group204.side15797_sound⟩
def t15798 : Card gx false := ⟨Group204.side15798,Group204.side15798_sound⟩
def t15799 : Card gx false := ⟨Group204.side15799,Group204.side15799_sound⟩
def t15800 : Card gx false := ⟨Group204.side15800,Group204.side15800_sound⟩
def t15801 : Card gx false := ⟨Group204.side15801,Group204.side15801_sound⟩
def t15802 : Card gx false := ⟨Group204.side15802,Group204.side15802_sound⟩
def t15803 : Card gx false := ⟨Group204.side15803,Group204.side15803_sound⟩
def t15804 : Card gx false := ⟨Group204.side15804,Group204.side15804_sound⟩
def t15805 : Card gx false := ⟨Group204.side15805,Group204.side15805_sound⟩
def t15806 : Card gx false := ⟨Group204.side15806,Group204.side15806_sound⟩
def t15807 : Card gx false := ⟨Group204.side15807,Group204.side15807_sound⟩
def t15808 : Card gx false := ⟨Group204.side15808,Group204.side15808_sound⟩
def t15809 : Card gx false := ⟨Group204.side15809,Group204.side15809_sound⟩
def t15810 : Card gx false := ⟨Group204.side15810,Group204.side15810_sound⟩
def t15811 : Card gx false := ⟨Group204.side15811,Group204.side15811_sound⟩
def t15812 : Card gx false := ⟨Group204.side15812,Group204.side15812_sound⟩
def t15813 : Card gx false := ⟨Group204.side15813,Group204.side15813_sound⟩
def t15814 : Card gx false := ⟨Group204.side15814,Group204.side15814_sound⟩
def t15815 : Card gx false := ⟨Group204.side15815,Group204.side15815_sound⟩
def t15816 : Card gx false := ⟨Group204.side15816,Group204.side15816_sound⟩
def t15817 : Card gx false := ⟨Group204.side15817,Group204.side15817_sound⟩
def t15818 : Card gx false := ⟨Group204.side15818,Group204.side15818_sound⟩
def t15819 : Card gx false := ⟨Group204.side15819,Group204.side15819_sound⟩
def t15820 : Card gx false := ⟨Group204.side15820,Group204.side15820_sound⟩
def t15821 : Card gx false := ⟨Group204.side15821,Group204.side15821_sound⟩
def t15822 : Card gx false := ⟨Group204.side15822,Group204.side15822_sound⟩
def t15823 : Card gx false := ⟨Group204.side15823,Group204.side15823_sound⟩
def t15824 : Card gx false := ⟨Group204.side15824,Group204.side15824_sound⟩
def t15825 : Card gx false := ⟨Group204.side15825,Group204.side15825_sound⟩
def t15826 : Card gx false := ⟨Group204.side15826,Group204.side15826_sound⟩
def t15827 : Card gx false := ⟨Group204.side15827,Group204.side15827_sound⟩
def t15828 : Card gx false := ⟨Group204.side15828,Group204.side15828_sound⟩
def t15829 : Card gx false := ⟨Group204.side15829,Group204.side15829_sound⟩
def t15830 : Card gx false := ⟨Group205.side15830,Group205.side15830_sound⟩
def t15831 : Card gx false := ⟨Group205.side15831,Group205.side15831_sound⟩
def t15832 : Card gx false := ⟨Group205.side15832,Group205.side15832_sound⟩
def t15833 : Card gx false := ⟨Group205.side15833,Group205.side15833_sound⟩
def t15834 : Card gx false := ⟨Group205.side15834,Group205.side15834_sound⟩
def t15835 : Card gx false := ⟨Group205.side15835,Group205.side15835_sound⟩
def t15836 : Card gx false := ⟨Group205.side15836,Group205.side15836_sound⟩
def t15837 : Card gx false := ⟨Group205.side15837,Group205.side15837_sound⟩
def t15838 : Card gx false := ⟨Group205.side15838,Group205.side15838_sound⟩
def t15839 : Card gx false := ⟨Group205.side15839,Group205.side15839_sound⟩
def t15840 : Card gx false := ⟨Group205.side15840,Group205.side15840_sound⟩
def t15841 : Card gx false := ⟨Group205.side15841,Group205.side15841_sound⟩
def t15842 : Card gx false := ⟨Group205.side15842,Group205.side15842_sound⟩
def t15843 : Card gx false := ⟨Group205.side15843,Group205.side15843_sound⟩
def t15844 : Card gx false := ⟨Group205.side15844,Group205.side15844_sound⟩
def t15845 : Card gx false := ⟨Group205.side15845,Group205.side15845_sound⟩
def t15846 : Card gx false := ⟨Group205.side15846,Group205.side15846_sound⟩
def t15847 : Card gx false := ⟨Group205.side15847,Group205.side15847_sound⟩
def t15848 : Card gx false := ⟨Group205.side15848,Group205.side15848_sound⟩
def t15849 : Card gx false := ⟨Group205.side15849,Group205.side15849_sound⟩
def t15850 : Card gx false := ⟨Group205.side15850,Group205.side15850_sound⟩
def t15851 : Card gx false := ⟨Group205.side15851,Group205.side15851_sound⟩
def t15852 : Card gx false := ⟨Group205.side15852,Group205.side15852_sound⟩
def t15853 : Card gx false := ⟨Group205.side15853,Group205.side15853_sound⟩
def t15854 : Card gx false := ⟨Group205.side15854,Group205.side15854_sound⟩
def t15855 : Card gx false := ⟨Group205.side15855,Group205.side15855_sound⟩
def t15856 : Card gx false := ⟨Group205.side15856,Group205.side15856_sound⟩
def t15857 : Card gx false := ⟨Group205.side15857,Group205.side15857_sound⟩
def t15858 : Card gx false := ⟨Group205.side15858,Group205.side15858_sound⟩
def t15859 : Card gy true := ⟨Group205.side15859,Group205.side15859_sound⟩
def t15860 : Card gy true := ⟨Group205.side15860,Group205.side15860_sound⟩
def t15861 : Card gy true := ⟨Group205.side15861,Group205.side15861_sound⟩
def t15862 : Card gy true := ⟨Group205.side15862,Group205.side15862_sound⟩
def t15863 : Card gx false := ⟨Group205.side15863,Group205.side15863_sound⟩
def t15864 : Card gx false := ⟨Group205.side15864,Group205.side15864_sound⟩
def t15865 : Card gx false := ⟨Group205.side15865,Group205.side15865_sound⟩
def t15866 : Card gx false := ⟨Group205.side15866,Group205.side15866_sound⟩
def t15867 : Card gx false := ⟨Group205.side15867,Group205.side15867_sound⟩
def t15868 : Card gx false := ⟨Group205.side15868,Group205.side15868_sound⟩
def t15869 : Card gx false := ⟨Group205.side15869,Group205.side15869_sound⟩
def t15870 : Card gx false := ⟨Group205.side15870,Group205.side15870_sound⟩
def t15871 : Card gx false := ⟨Group205.side15871,Group205.side15871_sound⟩
def t15872 : Card gx false := ⟨Group205.side15872,Group205.side15872_sound⟩
def t15873 : Card gx false := ⟨Group205.side15873,Group205.side15873_sound⟩
def t15874 : Card gx false := ⟨Group205.side15874,Group205.side15874_sound⟩
def t15875 : Card gx false := ⟨Group205.side15875,Group205.side15875_sound⟩
def t15876 : Card gx false := ⟨Group205.side15876,Group205.side15876_sound⟩
def t15877 : Card gx false := ⟨Group205.side15877,Group205.side15877_sound⟩
def t15878 : Card gx false := ⟨Group205.side15878,Group205.side15878_sound⟩
def t15879 : Card gx false := ⟨Group205.side15879,Group205.side15879_sound⟩
def t15880 : Card gx false := ⟨Group205.side15880,Group205.side15880_sound⟩
def t15881 : Card gx false := ⟨Group205.side15881,Group205.side15881_sound⟩
def t15882 : Card gx false := ⟨Group205.side15882,Group205.side15882_sound⟩
def t15883 : Card gx false := ⟨Group205.side15883,Group205.side15883_sound⟩
def t15884 : Card gx false := ⟨Group205.side15884,Group205.side15884_sound⟩
def t15885 : Card gx false := ⟨Group205.side15885,Group205.side15885_sound⟩
def t15886 : Card gy true := ⟨Group205.side15886,Group205.side15886_sound⟩
def t15887 : Card gy true := ⟨Group205.side15887,Group205.side15887_sound⟩
def t15888 : Card gy true := ⟨Group205.side15888,Group205.side15888_sound⟩
def t15889 : Card gy true := ⟨Group205.side15889,Group205.side15889_sound⟩
def t15890 : Card gx false := ⟨Group205.side15890,Group205.side15890_sound⟩
def t15891 : Card gx false := ⟨Group205.side15891,Group205.side15891_sound⟩
def t15892 : Card gx false := ⟨Group205.side15892,Group205.side15892_sound⟩
def t15893 : Card gx false := ⟨Group205.side15893,Group205.side15893_sound⟩
def t15894 : Card gx false := ⟨Group205.side15894,Group205.side15894_sound⟩
def t15895 : Card gx false := ⟨Group205.side15895,Group205.side15895_sound⟩
def t15896 : Card gx false := ⟨Group205.side15896,Group205.side15896_sound⟩
def t15897 : Card gx false := ⟨Group205.side15897,Group205.side15897_sound⟩
def t15898 : Card gx false := ⟨Group205.side15898,Group205.side15898_sound⟩
def t15899 : Card gx false := ⟨Group205.side15899,Group205.side15899_sound⟩
def t15900 : Card gx false := ⟨Group205.side15900,Group205.side15900_sound⟩
def t15901 : Card gx false := ⟨Group205.side15901,Group205.side15901_sound⟩
def t15902 : Card gx false := ⟨Group205.side15902,Group205.side15902_sound⟩
def t15903 : Card gx false := ⟨Group205.side15903,Group205.side15903_sound⟩
def t15904 : Card gx false := ⟨Group205.side15904,Group205.side15904_sound⟩
def t15905 : Card gx false := ⟨Group205.side15905,Group205.side15905_sound⟩
def t15906 : Card gx false := ⟨Group205.side15906,Group205.side15906_sound⟩
def t15907 : Card gx false := ⟨Group205.side15907,Group205.side15907_sound⟩
def t15908 : Card gx false := ⟨Group205.side15908,Group205.side15908_sound⟩
def t15909 : Card gx false := ⟨Group205.side15909,Group205.side15909_sound⟩
def t15910 : Card gx false := ⟨Group205.side15910,Group205.side15910_sound⟩
def t15911 : Card gx false := ⟨Group205.side15911,Group205.side15911_sound⟩
def t15912 : Card gx false := ⟨Group205.side15912,Group205.side15912_sound⟩
def t15913 : Card gx false := ⟨Group205.side15913,Group205.side15913_sound⟩
def t15914 : Card gx false := ⟨Group205.side15914,Group205.side15914_sound⟩
def t15915 : Card gx false := ⟨Group205.side15915,Group205.side15915_sound⟩
def t15916 : Card gx false := ⟨Group205.side15916,Group205.side15916_sound⟩
def t15917 : Card gx false := ⟨Group205.side15917,Group205.side15917_sound⟩
def t15918 : Card gx false := ⟨Group205.side15918,Group205.side15918_sound⟩
def t15919 : Card gx false := ⟨Group205.side15919,Group205.side15919_sound⟩
def t15920 : Card gx false := ⟨Group205.side15920,Group205.side15920_sound⟩
def t15921 : Card gx false := ⟨Group205.side15921,Group205.side15921_sound⟩
def t15922 : Card gx false := ⟨Group205.side15922,Group205.side15922_sound⟩
def t15923 : Card gx false := ⟨Group205.side15923,Group205.side15923_sound⟩
def t15924 : Card gx false := ⟨Group205.side15924,Group205.side15924_sound⟩
def t15925 : Card gx false := ⟨Group205.side15925,Group205.side15925_sound⟩
def t15926 : Card gx false := ⟨Group205.side15926,Group205.side15926_sound⟩
def t15927 : Card gx false := ⟨Group205.side15927,Group205.side15927_sound⟩
def t15928 : Card gx false := ⟨Group205.side15928,Group205.side15928_sound⟩
def t15929 : Card gx false := ⟨Group205.side15929,Group205.side15929_sound⟩
def t15930 : Card gx false := ⟨Group205.side15930,Group205.side15930_sound⟩
def t15931 : Card gx false := ⟨Group205.side15931,Group205.side15931_sound⟩
def t15932 : Card gx false := ⟨Group205.side15932,Group205.side15932_sound⟩
def t15933 : Card gx false := ⟨Group205.side15933,Group205.side15933_sound⟩
def t15934 : Card gx false := ⟨Group205.side15934,Group205.side15934_sound⟩
def t15935 : Card gx false := ⟨Group205.side15935,Group205.side15935_sound⟩
def t15936 : Card gx false := ⟨Group205.side15936,Group205.side15936_sound⟩
def t15937 : Card gx false := ⟨Group205.side15937,Group205.side15937_sound⟩
def t15938 : Card gx false := ⟨Group205.side15938,Group205.side15938_sound⟩
def t15939 : Card gx false := ⟨Group205.side15939,Group205.side15939_sound⟩
def t15940 : Card gx false := ⟨Group205.side15940,Group205.side15940_sound⟩
def t15941 : Card gx false := ⟨Group205.side15941,Group205.side15941_sound⟩
def t15942 : Card gx false := ⟨Group205.side15942,Group205.side15942_sound⟩
def t15943 : Card gx false := ⟨Group205.side15943,Group205.side15943_sound⟩
def t15944 : Card gx false := ⟨Group205.side15944,Group205.side15944_sound⟩
def t15945 : Card gx false := ⟨Group205.side15945,Group205.side15945_sound⟩
def t15946 : Card gx false := ⟨Group205.side15946,Group205.side15946_sound⟩
def t15947 : Card gx false := ⟨Group205.side15947,Group205.side15947_sound⟩
def t15948 : Card gx false := ⟨Group205.side15948,Group205.side15948_sound⟩
def t15949 : Card gx false := ⟨Group206.side15949,Group206.side15949_sound⟩
def t15950 : Card gx false := ⟨Group206.side15950,Group206.side15950_sound⟩
def t15951 : Card gx false := ⟨Group206.side15951,Group206.side15951_sound⟩
def t15952 : Card gx false := ⟨Group206.side15952,Group206.side15952_sound⟩
def t15953 : Card gx false := ⟨Group206.side15953,Group206.side15953_sound⟩
def t15954 : Card gx false := ⟨Group206.side15954,Group206.side15954_sound⟩
def t15955 : Card gx false := ⟨Group206.side15955,Group206.side15955_sound⟩
def t15956 : Card gx false := ⟨Group206.side15956,Group206.side15956_sound⟩
def t15957 : Card gx false := ⟨Group206.side15957,Group206.side15957_sound⟩
def t15958 : Card gx false := ⟨Group206.side15958,Group206.side15958_sound⟩
def t15959 : Card gx false := ⟨Group206.side15959,Group206.side15959_sound⟩
def t15960 : Card gx false := ⟨Group206.side15960,Group206.side15960_sound⟩
def t15961 : Card gx false := ⟨Group206.side15961,Group206.side15961_sound⟩
def t15962 : Card gx false := ⟨Group206.side15962,Group206.side15962_sound⟩
def t15963 : Card gx false := ⟨Group206.side15963,Group206.side15963_sound⟩
def t15964 : Card gx false := ⟨Group206.side15964,Group206.side15964_sound⟩
def t15965 : Card gx false := ⟨Group206.side15965,Group206.side15965_sound⟩
def t15966 : Card gx false := ⟨Group206.side15966,Group206.side15966_sound⟩
def t15967 : Card gx false := ⟨Group206.side15967,Group206.side15967_sound⟩
def t15968 : Card gx false := ⟨Group206.side15968,Group206.side15968_sound⟩
def t15969 : Card gx false := ⟨Group206.side15969,Group206.side15969_sound⟩
def t15970 : Card gx false := ⟨Group206.side15970,Group206.side15970_sound⟩
def t15971 : Card gx false := ⟨Group206.side15971,Group206.side15971_sound⟩
def t15972 : Card gx false := ⟨Group206.side15972,Group206.side15972_sound⟩
def t15973 : Card gx false := ⟨Group206.side15973,Group206.side15973_sound⟩
def t15974 : Card gx false := ⟨Group206.side15974,Group206.side15974_sound⟩
def t15975 : Card gx false := ⟨Group206.side15975,Group206.side15975_sound⟩
def t15976 : Card gx false := ⟨Group206.side15976,Group206.side15976_sound⟩
def t15977 : Card gx false := ⟨Group206.side15977,Group206.side15977_sound⟩
def t15978 : Card gx false := ⟨Group206.side15978,Group206.side15978_sound⟩
def t15979 : Card gx false := ⟨Group206.side15979,Group206.side15979_sound⟩
def t15980 : Card gx false := ⟨Group206.side15980,Group206.side15980_sound⟩
def t15981 : Card gx false := ⟨Group206.side15981,Group206.side15981_sound⟩
def t15982 : Card gx false := ⟨Group206.side15982,Group206.side15982_sound⟩
def t15983 : Card gx false := ⟨Group206.side15983,Group206.side15983_sound⟩
def t15984 : Card gx false := ⟨Group206.side15984,Group206.side15984_sound⟩
def t15985 : Card gx false := ⟨Group206.side15985,Group206.side15985_sound⟩
def t15986 : Card gx false := ⟨Group206.side15986,Group206.side15986_sound⟩
def t15987 : Card gx false := ⟨Group206.side15987,Group206.side15987_sound⟩
def t15988 : Card gx false := ⟨Group206.side15988,Group206.side15988_sound⟩
def t15989 : Card gx false := ⟨Group206.side15989,Group206.side15989_sound⟩
def t15990 : Card gx false := ⟨Group206.side15990,Group206.side15990_sound⟩
def t15991 : Card gx false := ⟨Group206.side15991,Group206.side15991_sound⟩
def t15992 : Card gx false := ⟨Group206.side15992,Group206.side15992_sound⟩
def t15993 : Card gx false := ⟨Group206.side15993,Group206.side15993_sound⟩
def t15994 : Card gx false := ⟨Group206.side15994,Group206.side15994_sound⟩
def t15995 : Card gx false := ⟨Group206.side15995,Group206.side15995_sound⟩
def t15996 : Card gx false := ⟨Group206.side15996,Group206.side15996_sound⟩
def t15997 : Card gx false := ⟨Group206.side15997,Group206.side15997_sound⟩
def t15998 : Card gx false := ⟨Group206.side15998,Group206.side15998_sound⟩
def t15999 : Card gx false := ⟨Group206.side15999,Group206.side15999_sound⟩
def t16000 : Card gx false := ⟨Group206.side16000,Group206.side16000_sound⟩
def t16001 : Card gx false := ⟨Group206.side16001,Group206.side16001_sound⟩
def t16002 : Card gx false := ⟨Group206.side16002,Group206.side16002_sound⟩
def t16003 : Card gx false := ⟨Group206.side16003,Group206.side16003_sound⟩
def t16004 : Card gx false := ⟨Group206.side16004,Group206.side16004_sound⟩
def t16005 : Card gx false := ⟨Group206.side16005,Group206.side16005_sound⟩
def t16006 : Card gx false := ⟨Group206.side16006,Group206.side16006_sound⟩
def t16007 : Card gx false := ⟨Group206.side16007,Group206.side16007_sound⟩
def t16008 : Card gx false := ⟨Group206.side16008,Group206.side16008_sound⟩
def t16009 : Card gx false := ⟨Group206.side16009,Group206.side16009_sound⟩
def t16010 : Card gx false := ⟨Group206.side16010,Group206.side16010_sound⟩
def t16011 : Card gx false := ⟨Group206.side16011,Group206.side16011_sound⟩
def t16012 : Card gx false := ⟨Group206.side16012,Group206.side16012_sound⟩
def t16013 : Card gx false := ⟨Group206.side16013,Group206.side16013_sound⟩
def t16014 : Card gx false := ⟨Group206.side16014,Group206.side16014_sound⟩
def t16015 : Card gx false := ⟨Group206.side16015,Group206.side16015_sound⟩
def t16016 : Card gx false := ⟨Group206.side16016,Group206.side16016_sound⟩
def t16017 : Card gx false := ⟨Group206.side16017,Group206.side16017_sound⟩
def t16018 : Card gx false := ⟨Group206.side16018,Group206.side16018_sound⟩
def t16019 : Card gx false := ⟨Group206.side16019,Group206.side16019_sound⟩
def t16020 : Card gx false := ⟨Group206.side16020,Group206.side16020_sound⟩
def t16021 : Card gx false := ⟨Group206.side16021,Group206.side16021_sound⟩
def t16022 : Card gx false := ⟨Group206.side16022,Group206.side16022_sound⟩
def t16023 : Card gx false := ⟨Group206.side16023,Group206.side16023_sound⟩
def t16024 : Card gx false := ⟨Group206.side16024,Group206.side16024_sound⟩
def t16025 : Card gx false := ⟨Group206.side16025,Group206.side16025_sound⟩
def t16026 : Card gx false := ⟨Group206.side16026,Group206.side16026_sound⟩
def t16027 : Card gx false := ⟨Group206.side16027,Group206.side16027_sound⟩
def t16028 : Card gx false := ⟨Group206.side16028,Group206.side16028_sound⟩
def t16029 : Card gx false := ⟨Group206.side16029,Group206.side16029_sound⟩
def t16030 : Card gx false := ⟨Group206.side16030,Group206.side16030_sound⟩
def t16031 : Card gx false := ⟨Group206.side16031,Group206.side16031_sound⟩
def t16032 : Card gx false := ⟨Group206.side16032,Group206.side16032_sound⟩
def t16033 : Card gx false := ⟨Group206.side16033,Group206.side16033_sound⟩
def t16034 : Card gx false := ⟨Group206.side16034,Group206.side16034_sound⟩
def t16035 : Card gx false := ⟨Group206.side16035,Group206.side16035_sound⟩
def t16036 : Card gx false := ⟨Group206.side16036,Group206.side16036_sound⟩
def t16037 : Card gx false := ⟨Group206.side16037,Group206.side16037_sound⟩
def t16038 : Card gx false := ⟨Group206.side16038,Group206.side16038_sound⟩
def t16039 : Card gx false := ⟨Group206.side16039,Group206.side16039_sound⟩
def t16040 : Card gx false := ⟨Group206.side16040,Group206.side16040_sound⟩
def t16041 : Card gx false := ⟨Group206.side16041,Group206.side16041_sound⟩
def t16042 : Card gx false := ⟨Group206.side16042,Group206.side16042_sound⟩
def t16043 : Card gx false := ⟨Group206.side16043,Group206.side16043_sound⟩
def t16044 : Card gx false := ⟨Group206.side16044,Group206.side16044_sound⟩
def t16045 : Card gx false := ⟨Group206.side16045,Group206.side16045_sound⟩
def t16046 : Card gx false := ⟨Group206.side16046,Group206.side16046_sound⟩
def t16047 : Card gx false := ⟨Group206.side16047,Group206.side16047_sound⟩
def t16048 : Card gx false := ⟨Group206.side16048,Group206.side16048_sound⟩
def t16049 : Card gx false := ⟨Group206.side16049,Group206.side16049_sound⟩
def t16050 : Card gx false := ⟨Group206.side16050,Group206.side16050_sound⟩
def t16051 : Card gx false := ⟨Group206.side16051,Group206.side16051_sound⟩
def t16052 : Card gx false := ⟨Group207.side16052,Group207.side16052_sound⟩
def t16053 : Card gx false := ⟨Group207.side16053,Group207.side16053_sound⟩
def t16054 : Card gx false := ⟨Group207.side16054,Group207.side16054_sound⟩
def t16055 : Card gx false := ⟨Group207.side16055,Group207.side16055_sound⟩
def t16056 : Card gx false := ⟨Group207.side16056,Group207.side16056_sound⟩
def t16057 : Card gx false := ⟨Group207.side16057,Group207.side16057_sound⟩
def t16058 : Card gx false := ⟨Group207.side16058,Group207.side16058_sound⟩
def t16059 : Card gx false := ⟨Group207.side16059,Group207.side16059_sound⟩
def t16060 : Card gx false := ⟨Group207.side16060,Group207.side16060_sound⟩
def t16061 : Card gx false := ⟨Group207.side16061,Group207.side16061_sound⟩
def t16062 : Card gx false := ⟨Group207.side16062,Group207.side16062_sound⟩
def t16063 : Card gx false := ⟨Group207.side16063,Group207.side16063_sound⟩
def t16064 : Card gx false := ⟨Group207.side16064,Group207.side16064_sound⟩
def t16065 : Card gx false := ⟨Group207.side16065,Group207.side16065_sound⟩
def t16066 : Card gx false := ⟨Group207.side16066,Group207.side16066_sound⟩
def t16067 : Card gx false := ⟨Group207.side16067,Group207.side16067_sound⟩
def t16068 : Card gx false := ⟨Group207.side16068,Group207.side16068_sound⟩
def t16069 : Card gx false := ⟨Group207.side16069,Group207.side16069_sound⟩
def t16070 : Card gx false := ⟨Group207.side16070,Group207.side16070_sound⟩
def t16071 : Card gx false := ⟨Group207.side16071,Group207.side16071_sound⟩
def t16072 : Card gx false := ⟨Group207.side16072,Group207.side16072_sound⟩
def t16073 : Card gx false := ⟨Group207.side16073,Group207.side16073_sound⟩
def t16074 : Card gx false := ⟨Group207.side16074,Group207.side16074_sound⟩
def t16075 : Card gx false := ⟨Group207.side16075,Group207.side16075_sound⟩
def t16076 : Card gx false := ⟨Group207.side16076,Group207.side16076_sound⟩
def t16077 : Card gx false := ⟨Group207.side16077,Group207.side16077_sound⟩
def t16078 : Card gx false := ⟨Group207.side16078,Group207.side16078_sound⟩
def t16079 : Card gx false := ⟨Group207.side16079,Group207.side16079_sound⟩
def t16080 : Card gx false := ⟨Group207.side16080,Group207.side16080_sound⟩
def t16081 : Card gx false := ⟨Group207.side16081,Group207.side16081_sound⟩
def t16082 : Card gx false := ⟨Group207.side16082,Group207.side16082_sound⟩
def t16083 : Card gx false := ⟨Group207.side16083,Group207.side16083_sound⟩
def t16084 : Card gx false := ⟨Group207.side16084,Group207.side16084_sound⟩
def t16085 : Card gx false := ⟨Group207.side16085,Group207.side16085_sound⟩
def t16086 : Card gx false := ⟨Group207.side16086,Group207.side16086_sound⟩
def t16087 : Card gx false := ⟨Group207.side16087,Group207.side16087_sound⟩
def t16088 : Card gx false := ⟨Group207.side16088,Group207.side16088_sound⟩
def t16089 : Card gx false := ⟨Group207.side16089,Group207.side16089_sound⟩
def t16090 : Card gx false := ⟨Group207.side16090,Group207.side16090_sound⟩
def t16091 : Card gx false := ⟨Group207.side16091,Group207.side16091_sound⟩
def t16092 : Card gx false := ⟨Group207.side16092,Group207.side16092_sound⟩
def t16093 : Card gx false := ⟨Group207.side16093,Group207.side16093_sound⟩
def t16094 : Card gx false := ⟨Group207.side16094,Group207.side16094_sound⟩
def t16095 : Card gx false := ⟨Group207.side16095,Group207.side16095_sound⟩
def t16096 : Card gy true := ⟨Group207.side16096,Group207.side16096_sound⟩
def t16097 : Card gx false := ⟨Group207.side16097,Group207.side16097_sound⟩
def t16098 : Card gx false := ⟨Group207.side16098,Group207.side16098_sound⟩
def t16099 : Card gx false := ⟨Group207.side16099,Group207.side16099_sound⟩
def t16100 : Card gx false := ⟨Group207.side16100,Group207.side16100_sound⟩
def t16101 : Card gx false := ⟨Group207.side16101,Group207.side16101_sound⟩
def t16102 : Card gx false := ⟨Group207.side16102,Group207.side16102_sound⟩
def t16103 : Card gx false := ⟨Group207.side16103,Group207.side16103_sound⟩
def t16104 : Card gx false := ⟨Group207.side16104,Group207.side16104_sound⟩
def t16105 : Card gx false := ⟨Group207.side16105,Group207.side16105_sound⟩
def t16106 : Card gx false := ⟨Group207.side16106,Group207.side16106_sound⟩
def t16107 : Card gx false := ⟨Group207.side16107,Group207.side16107_sound⟩
def t16108 : Card gy true := ⟨Group207.side16108,Group207.side16108_sound⟩
def t16109 : Card gx false := ⟨Group207.side16109,Group207.side16109_sound⟩
def t16110 : Card gx false := ⟨Group207.side16110,Group207.side16110_sound⟩
def t16111 : Card gx false := ⟨Group207.side16111,Group207.side16111_sound⟩
def t16112 : Card gx false := ⟨Group207.side16112,Group207.side16112_sound⟩
def t16113 : Card gy true := ⟨Group207.side16113,Group207.side16113_sound⟩
def t16114 : Card gy true := ⟨Group207.side16114,Group207.side16114_sound⟩
def t16115 : Card gx false := ⟨Group207.side16115,Group207.side16115_sound⟩
def t16116 : Card gx false := ⟨Group207.side16116,Group207.side16116_sound⟩
def t16117 : Card gy true := ⟨Group207.side16117,Group207.side16117_sound⟩
def t16118 : Card gy true := ⟨Group207.side16118,Group207.side16118_sound⟩
def t16119 : Card gx false := ⟨Group207.side16119,Group207.side16119_sound⟩
def t16120 : Card gx false := ⟨Group207.side16120,Group207.side16120_sound⟩
def t16121 : Card gx false := ⟨Group207.side16121,Group207.side16121_sound⟩
def t16122 : Card gx false := ⟨Group207.side16122,Group207.side16122_sound⟩
def t16123 : Card gx false := ⟨Group207.side16123,Group207.side16123_sound⟩
def t16124 : Card gx false := ⟨Group207.side16124,Group207.side16124_sound⟩
def t16125 : Card gx false := ⟨Group207.side16125,Group207.side16125_sound⟩
def t16126 : Card gx false := ⟨Group207.side16126,Group207.side16126_sound⟩
def t16127 : Card gx false := ⟨Group207.side16127,Group207.side16127_sound⟩
def t16128 : Card gx false := ⟨Group207.side16128,Group207.side16128_sound⟩
def t16129 : Card gx false := ⟨Group207.side16129,Group207.side16129_sound⟩
def t16130 : Card gx false := ⟨Group207.side16130,Group207.side16130_sound⟩
def t16131 : Card gx false := ⟨Group207.side16131,Group207.side16131_sound⟩
def t16132 : Card gx false := ⟨Group207.side16132,Group207.side16132_sound⟩
def t16133 : Card gx false := ⟨Group207.side16133,Group207.side16133_sound⟩
def t16134 : Card gx false := ⟨Group207.side16134,Group207.side16134_sound⟩
def t16135 : Card gx false := ⟨Group207.side16135,Group207.side16135_sound⟩
def t16136 : Card gx false := ⟨Group207.side16136,Group207.side16136_sound⟩
def t16137 : Card gx false := ⟨Group207.side16137,Group207.side16137_sound⟩
def t16138 : Card gx false := ⟨Group207.side16138,Group207.side16138_sound⟩
def t16139 : Card gx false := ⟨Group207.side16139,Group207.side16139_sound⟩
def t16140 : Card gx false := ⟨Group207.side16140,Group207.side16140_sound⟩
def t16141 : Card gx false := ⟨Group207.side16141,Group207.side16141_sound⟩
def t16142 : Card gy true := ⟨Group207.side16142,Group207.side16142_sound⟩
def t16143 : Card gy true := ⟨Group207.side16143,Group207.side16143_sound⟩
def t16144 : Card gx false := ⟨Group207.side16144,Group207.side16144_sound⟩
def t16145 : Card gx false := ⟨Group207.side16145,Group207.side16145_sound⟩
def t16146 : Card gx false := ⟨Group207.side16146,Group207.side16146_sound⟩
def t16147 : Card gx false := ⟨Group207.side16147,Group207.side16147_sound⟩
def t16148 : Card gx false := ⟨Group207.side16148,Group207.side16148_sound⟩
def t16149 : Card gx false := ⟨Group207.side16149,Group207.side16149_sound⟩
def t16150 : Card gx false := ⟨Group207.side16150,Group207.side16150_sound⟩
def t16151 : Card gx false := ⟨Group207.side16151,Group207.side16151_sound⟩
def t16152 : Card gx false := ⟨Group207.side16152,Group207.side16152_sound⟩
def t16153 : Card gx false := ⟨Group207.side16153,Group207.side16153_sound⟩
def t16154 : Card gx false := ⟨Group207.side16154,Group207.side16154_sound⟩
def t16155 : Card gx false := ⟨Group207.side16155,Group207.side16155_sound⟩
def t16156 : Card gx false := ⟨Group207.side16156,Group207.side16156_sound⟩
def t16157 : Card gx false := ⟨Group207.side16157,Group207.side16157_sound⟩
def t16158 : Card gx false := ⟨Group207.side16158,Group207.side16158_sound⟩
def t16159 : Card gx false := ⟨Group207.side16159,Group207.side16159_sound⟩
def t16160 : Card gx false := ⟨Group207.side16160,Group207.side16160_sound⟩
def t16161 : Card gx false := ⟨Group207.side16161,Group207.side16161_sound⟩
def t16162 : Card gx false := ⟨Group207.side16162,Group207.side16162_sound⟩
def t16163 : Card gx false := ⟨Group207.side16163,Group207.side16163_sound⟩
def t16164 : Card gx false := ⟨Group207.side16164,Group207.side16164_sound⟩
def t16165 : Card gx false := ⟨Group207.side16165,Group207.side16165_sound⟩
def t16166 : Card gx false := ⟨Group207.side16166,Group207.side16166_sound⟩
def t16167 : Card gx false := ⟨Group207.side16167,Group207.side16167_sound⟩
def t16168 : Card gx false := ⟨Group207.side16168,Group207.side16168_sound⟩
def t16169 : Card gx false := ⟨Group207.side16169,Group207.side16169_sound⟩
def t16170 : Card gx false := ⟨Group207.side16170,Group207.side16170_sound⟩
def t16171 : Card gx false := ⟨Group207.side16171,Group207.side16171_sound⟩
def t16172 : Card gx false := ⟨Group207.side16172,Group207.side16172_sound⟩
def t16173 : Card gx false := ⟨Group207.side16173,Group207.side16173_sound⟩
def t16174 : Card gx false := ⟨Group207.side16174,Group207.side16174_sound⟩
def t16175 : Card gx false := ⟨Group207.side16175,Group207.side16175_sound⟩
def t16176 : Card gx false := ⟨Group207.side16176,Group207.side16176_sound⟩
def t16177 : Card gx false := ⟨Group207.side16177,Group207.side16177_sound⟩
def t16178 : Card gx false := ⟨Group207.side16178,Group207.side16178_sound⟩
def t16179 : Card gx false := ⟨Group207.side16179,Group207.side16179_sound⟩
def t16180 : Card gx false := ⟨Group207.side16180,Group207.side16180_sound⟩
def t16181 : Card gx false := ⟨Group207.side16181,Group207.side16181_sound⟩
def t16182 : Card gx false := ⟨Group207.side16182,Group207.side16182_sound⟩
def t16183 : Card gx false := ⟨Group207.side16183,Group207.side16183_sound⟩
def t16184 : Card gx false := ⟨Group207.side16184,Group207.side16184_sound⟩
def t16185 : Card gx false := ⟨Group207.side16185,Group207.side16185_sound⟩
def t16186 : Card gx false := ⟨Group207.side16186,Group207.side16186_sound⟩
def t16187 : Card gx false := ⟨Group207.side16187,Group207.side16187_sound⟩
def t16188 : Card gx false := ⟨Group207.side16188,Group207.side16188_sound⟩
def t16189 : Card gx false := ⟨Group207.side16189,Group207.side16189_sound⟩
def t16190 : Card gx false := ⟨Group207.side16190,Group207.side16190_sound⟩
def t16191 : Card gx false := ⟨Group207.side16191,Group207.side16191_sound⟩
def t16192 : Card gx false := ⟨Group207.side16192,Group207.side16192_sound⟩
def t16193 : Card gx false := ⟨Group207.side16193,Group207.side16193_sound⟩
def t16194 : Card gx false := ⟨Group207.side16194,Group207.side16194_sound⟩
def t16195 : Card gx false := ⟨Group207.side16195,Group207.side16195_sound⟩
def t16196 : Card gx false := ⟨Group207.side16196,Group207.side16196_sound⟩
def t16197 : Card gx false := ⟨Group207.side16197,Group207.side16197_sound⟩
def t16198 : Card gx false := ⟨Group207.side16198,Group207.side16198_sound⟩
def t16199 : Card gx false := ⟨Group207.side16199,Group207.side16199_sound⟩
def t16200 : Card gx false := ⟨Group207.side16200,Group207.side16200_sound⟩
def t16201 : Card gx false := ⟨Group207.side16201,Group207.side16201_sound⟩
def t16202 : Card gx false := ⟨Group207.side16202,Group207.side16202_sound⟩
def t16203 : Card gx false := ⟨Group207.side16203,Group207.side16203_sound⟩
def t16204 : Card gx false := ⟨Group207.side16204,Group207.side16204_sound⟩
def t16205 : Card gx false := ⟨Group207.side16205,Group207.side16205_sound⟩

def tree11 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 343000000000000000000000000
(.left false 250000000000000000000000000
(.stop 47 t15497 t15498)
(.right false 171500000000000000000000000
(.stop 47 t15499 t15500)
(.stop 47 t15499 t15501)))
(.left false 250000000000000000000000000
(.right false 514500000000000000000000000
(.stop 47 t15497 t15502)
(.stop 63 t15497 t15503))
(.right false 514500000000000000000000000
(.left false 375000000000000000000000000
(.stop 47 t15504 t15502)
(.stop 63 t15505 t15502))
(.left false 375000000000000000000000000
(.stop 63 t15504 t15503)
(.left true 105000000000000000000000000
(.stop 63 t15507 t15503)
(.stop 63 t15506 t15503))))))
(.right false 343000000000000000000000000
(.left false 750000000000000000000000000
(.right false 171500000000000000000000000
(.stop 47 t15508 t15500)
(.stop 63 t15508 t15501))
(.right false 171500000000000000000000000
(.stop 47 t15509 t15500)
(.stop 63 t15509 t15501)))
(.left false 750000000000000000000000000
(.right false 514500000000000000000000000
(.left true 105000000000000000000000000
(.stop 63 t15511 t15502)
(.stop 63 t15510 t15502))
(.left true 105000000000000000000000000
(.stop 63 t15511 t15503)
(.right true 105000000000000000000000000
(.stop 63 t15510 t15513)
(.stop 63 t15510 t15512))))
(.right false 514500000000000000000000000
(.left true 105000000000000000000000000
(.stop 63 t15515 t15502)
(.stop 63 t15514 t15502))
(.left true 105000000000000000000000000
(.stop 63 t15515 t15503)
(.right true 105000000000000000000000000
(.stop 63 t15514 t15513)
(.stop 63 t15514 t15512)))))))

theorem tree11_ok : Route.test 92 359 59082132112405 tree11 x1 y1 = true := by
  decide +kernel

def tree10 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 343000000000000000000000000
(.left false 250000000000000000000000000
(.stop 47 t15497 t15516)
(.right false 171500000000000000000000000
(.stop 47 t15499 t15517)
(.stop 47 t15499 t15518)))
(.left false 250000000000000000000000000
(.right false 514500000000000000000000000
(.stop 47 t15497 t15519)
(.stop 63 t15497 t15520))
(.right false 514500000000000000000000000
(.left false 375000000000000000000000000
(.stop 47 t15504 t15519)
(.stop 63 t15505 t15519))
(.left false 375000000000000000000000000
(.stop 63 t15504 t15520)
(.stop 63 t15505 t15520)))))
(.right false 343000000000000000000000000
(.left false 750000000000000000000000000
(.right false 171500000000000000000000000
(.stop 47 t15508 t15517)
(.stop 63 t15508 t15518))
(.right false 171500000000000000000000000
(.stop 63 t15509 t15517)
(.right false 257250000000000000000000000
(.stop 63 t15509 t15521)
(.stop 63 t15509 t15522))))
(.right false 514500000000000000000000000
(.left false 750000000000000000000000000
(.left true 105000000000000000000000000
(.stop 63 t15511 t15519)
(.stop 63 t15510 t15519))
(.left true 105000000000000000000000000
(.stop 63 t15515 t15519)
(.stop 63 t15514 t15519)))
(.left false 750000000000000000000000000
(.left true 105000000000000000000000000
(.stop 63 t15511 t15520)
(.stop 63 t15510 t15520))
(.left true 105000000000000000000000000
(.stop 63 t15515 t15520)
(.stop 63 t15514 t15520))))))

theorem tree10_ok : Route.test 92 359 59082132112405 tree10 x1 y0 = true := by
  decide +kernel

def tree01 : Route gx gy :=
(.left false 500000000000000000000000000
(.left true 1355000000000000000000000000
(.left false 250000000000000000000000000
(.left true 443750000000000000000000000
(.right false 343000000000000000000000000
(.left false 125000000000000000000000000
(.left true 215937500000000000000000000
(.stop 47 t15523 t15498)
(.stop 63 t15524 t15498))
(.left true 215937500000000000000000000
(.stop 47 t15525 t15498)
(.stop 95 t15526 t15498)))
(.left false 125000000000000000000000000
(.left true 215937500000000000000000000
(.stop 95 t15523 t15527)
(.right false 514500000000000000000000000
(.stop 63 t15524 t15502)
(.stop 95 t15524 t15503)))
(.left true 215937500000000000000000000
(.right false 514500000000000000000000000
(.stop 63 t15525 t15502)
(.stop 63 t15525 t15503))
(.right false 514500000000000000000000000
(.stop 95 t15526 t15502)
(.left true 310859375000000000000000000
(.stop 63 t15528 t15503)
(.stop 63 t15529 t15503))))))
(.left true 823437500000000000000000000
(.right false 343000000000000000000000000
(.left false 125000000000000000000000000
(.left true 614609375000000000000000000
(.stop 47 t15530 t15498)
(.stop 47 t15531 t15498))
(.left true 614609375000000000000000000
(.stop 47 t15532 t15498)
(.stop 47 t15533 t15498)))
(.left false 125000000000000000000000000
(.left true 614609375000000000000000000
(.right false 514500000000000000000000000
(.stop 47 t15530 t15502)
(.stop 47 t15530 t15503))
(.right false 514500000000000000000000000
(.stop 47 t15531 t15502)
(.stop 47 t15531 t15503)))
(.left true 614609375000000000000000000
(.right false 514500000000000000000000000
(.stop 47 t15532 t15502)
(.stop 63 t15532 t15503))
(.right false 514500000000000000000000000
(.stop 47 t15533 t15502)
(.stop 47 t15533 t15503)))))
(.right false 343000000000000000000000000
(.left false 125000000000000000000000000
(.left true 1070234375000000000000000000
(.stop 47 t15534 t15498)
(.stop 47 t15535 t15498))
(.left true 1070234375000000000000000000
(.left false 187500000000000000000000000
(.stop 47 t15536 t15498)
(.stop 47 t15537 t15498))
(.left false 187500000000000000000000000
(.stop 47 t15538 t15498)
(.stop 47 t15539 t15498))))
(.left false 125000000000000000000000000
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.stop 47 t15534 t15502)
(.stop 47 t15534 t15503))
(.right false 514500000000000000000000000
(.stop 47 t15535 t15502)
(.stop 47 t15535 t15503)))
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.left false 187500000000000000000000000
(.stop 47 t15536 t15502)
(.stop 47 t15537 t15502))
(.left false 187500000000000000000000000
(.stop 47 t15536 t15503)
(.stop 47 t15537 t15503)))
(.right false 514500000000000000000000000
(.left false 187500000000000000000000000
(.stop 47 t15538 t15502)
(.stop 47 t15539 t15502))
(.left false 187500000000000000000000000
(.stop 47 t15538 t15503)
(.stop 47 t15539 t15503))))))))
(.left true 443750000000000000000000000
(.right false 343000000000000000000000000
(.left false 375000000000000000000000000
(.left true 215937500000000000000000000
(.stop 47 t15540 t15498)
(.right false 171500000000000000000000000
(.stop 63 t15541 t15500)
(.stop 63 t15541 t15501)))
(.left true 215937500000000000000000000
(.stop 63 t15542 t15498)
(.right false 171500000000000000000000000
(.stop 63 t15543 t15500)
(.stop 63 t15543 t15501))))
(.left false 375000000000000000000000000
(.left true 215937500000000000000000000
(.right false 514500000000000000000000000
(.stop 63 t15540 t15502)
(.stop 63 t15540 t15503))
(.right false 514500000000000000000000000
(.left true 310859375000000000000000000
(.stop 63 t15544 t15502)
(.stop 63 t15545 t15502))
(.left true 310859375000000000000000000
(.stop 63 t15544 t15503)
(.stop 63 t15545 t15503))))
(.right false 514500000000000000000000000
(.left true 215937500000000000000000000
(.stop 63 t15542 t15502)
(.left true 310859375000000000000000000
(.stop 63 t15546 t15502)
(.stop 63 t15547 t15502)))
(.left true 215937500000000000000000000
(.stop 63 t15542 t15503)
(.left true 310859375000000000000000000
(.stop 63 t15546 t15503)
(.stop 63 t15547 t15503))))))
(.left true 823437500000000000000000000
(.right false 343000000000000000000000000
(.left false 375000000000000000000000000
(.left true 614609375000000000000000000
(.stop 63 t15548 t15498)
(.left false 312500000000000000000000000
(.stop 47 t15549 t15498)
(.stop 63 t15550 t15498)))
(.left true 614609375000000000000000000
(.stop 63 t15551 t15498)
(.left false 437500000000000000000000000
(.stop 63 t15552 t15498)
(.stop 63 t15553 t15498))))
(.left false 375000000000000000000000000
(.left true 614609375000000000000000000
(.right false 514500000000000000000000000
(.stop 63 t15548 t15502)
(.stop 63 t15548 t15503))
(.right false 514500000000000000000000000
(.stop 63 t15554 t15502)
(.stop 63 t15554 t15503)))
(.left true 614609375000000000000000000
(.right false 514500000000000000000000000
(.stop 63 t15551 t15502)
(.stop 63 t15551 t15503))
(.right false 514500000000000000000000000
(.stop 95 t15555 t15502)
(.left false 437500000000000000000000000
(.stop 63 t15552 t15503)
(.stop 63 t15553 t15503))))))
(.left false 375000000000000000000000000
(.right false 343000000000000000000000000
(.left true 1070234375000000000000000000
(.left false 312500000000000000000000000
(.stop 63 t15556 t15498)
(.left true 942089843750000000000000000
(.stop 47 t15557 t15498)
(.stop 47 t15558 t15498)))
(.left false 312500000000000000000000000
(.left true 1207871093750000000000000000
(.stop 47 t15559 t15498)
(.stop 47 t15560 t15498))
(.left true 1207871093750000000000000000
(.stop 63 t15561 t15498)
(.stop 47 t15562 t15498))))
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.left false 312500000000000000000000000
(.stop 47 t15556 t15502)
(.stop 63 t15563 t15502))
(.left false 312500000000000000000000000
(.stop 63 t15556 t15503)
(.stop 95 t15563 t15503)))
(.right false 514500000000000000000000000
(.left false 312500000000000000000000000
(.stop 47 t15564 t15502)
(.left true 1207871093750000000000000000
(.stop 47 t15561 t15502)
(.stop 47 t15562 t15502)))
(.left false 312500000000000000000000000
(.stop 47 t15564 t15503)
(.left true 1207871093750000000000000000
(.stop 47 t15561 t15503)
(.stop 47 t15562 t15503))))))
(.right false 343000000000000000000000000
(.left true 1070234375000000000000000000
(.left false 437500000000000000000000000
(.left true 942089843750000000000000000
(.stop 47 t15565 t15498)
(.stop 63 t15566 t15498))
(.left true 942089843750000000000000000
(.stop 63 t15567 t15498)
(.right false 171500000000000000000000000
(.stop 63 t15568 t15500)
(.stop 63 t15568 t15501))))
(.left false 437500000000000000000000000
(.left true 1207871093750000000000000000
(.right false 171500000000000000000000000
(.stop 47 t15569 t15500)
(.stop 63 t15569 t15501))
(.right false 171500000000000000000000000
(.stop 47 t15570 t15500)
(.stop 47 t15570 t15501)))
(.left true 1207871093750000000000000000
(.right false 171500000000000000000000000
(.stop 63 t15571 t15500)
(.stop 95 t15571 t15501))
(.right false 171500000000000000000000000
(.stop 95 t15572 t15500)
(.left true 1280249023437500000000000000
(.stop 63 t15573 t15501)
(.stop 63 t15574 t15501))))))
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.left false 437500000000000000000000000
(.left true 942089843750000000000000000
(.stop 47 t15565 t15502)
(.stop 63 t15566 t15502))
(.left true 942089843750000000000000000
(.stop 63 t15567 t15502)
(.stop 63 t15568 t15502)))
(.left false 437500000000000000000000000
(.left true 942089843750000000000000000
(.stop 47 t15565 t15503)
(.stop 63 t15566 t15503))
(.left true 942089843750000000000000000
(.stop 63 t15567 t15503)
(.stop 63 t15568 t15503))))
(.right false 514500000000000000000000000
(.left false 437500000000000000000000000
(.left true 1207871093750000000000000000
(.stop 63 t15569 t15502)
(.stop 63 t15570 t15502))
(.left true 1207871093750000000000000000
(.left true 1137866210937500000000000000
(.stop 63 t15575 t15502)
(.stop 63 t15576 t15502))
(.left true 1280249023437500000000000000
(.stop 63 t15573 t15502)
(.stop 63 t15574 t15502))))
(.left false 437500000000000000000000000
(.left true 1207871093750000000000000000
(.stop 63 t15569 t15503)
(.stop 63 t15570 t15503))
(.left true 1207871093750000000000000000
(.right false 600250000000000000000000000
(.stop 95 t15571 t15577)
(.stop 95 t15571 t15578))
(.right false 600250000000000000000000000
(.stop 95 t15572 t15577)
(.left true 1280249023437500000000000000
(.stop 63 t15573 t15578)
(.stop 63 t15574 t15578))))))))))))
(.left true 2873750000000000000000000000
(.left false 250000000000000000000000000
(.left true 2038437500000000000000000000
(.right false 343000000000000000000000000
(.left false 125000000000000000000000000
(.left true 1677734375000000000000000000
(.stop 47 t15579 t15498)
(.stop 31 t15580 t15498))
(.left true 1677734375000000000000000000
(.left false 187500000000000000000000000
(.stop 47 t15581 t15498)
(.stop 47 t15582 t15498))
(.stop 47 t15583 t15498)))
(.left false 125000000000000000000000000
(.left true 1677734375000000000000000000
(.right false 514500000000000000000000000
(.stop 47 t15579 t15502)
(.stop 47 t15579 t15503))
(.stop 47 t15580 t15527))
(.left true 1677734375000000000000000000
(.right false 514500000000000000000000000
(.left false 187500000000000000000000000
(.stop 47 t15581 t15502)
(.stop 47 t15582 t15502))
(.left false 187500000000000000000000000
(.stop 47 t15581 t15503)
(.stop 47 t15582 t15503)))
(.right false 514500000000000000000000000
(.stop 31 t15583 t15502)
(.stop 47 t15583 t15503)))))
(.left false 125000000000000000000000000
(.right false 343000000000000000000000000
(.left true 2437109375000000000000000000
(.stop 31 t15584 t15498)
(.stop 23 t15585 t15498))
(.left true 2437109375000000000000000000
(.stop 31 t15584 t15527)
(.stop 23 t15585 t15527)))
(.left true 2437109375000000000000000000
(.right false 343000000000000000000000000
(.stop 31 t15586 t15498)
(.stop 31 t15586 t15527))
(.stop 31 t15587 t15588))))
(.left true 2038437500000000000000000000
(.left false 375000000000000000000000000
(.right false 343000000000000000000000000
(.left true 1677734375000000000000000000
(.left false 312500000000000000000000000
(.left true 1511621093750000000000000000
(.stop 47 t15589 t15498)
(.stop 47 t15590 t15498))
(.left true 1511621093750000000000000000
(.stop 47 t15591 t15498)
(.stop 47 t15592 t15498)))
(.left false 312500000000000000000000000
(.stop 31 t15593 t15498)
(.stop 47 t15594 t15498)))
(.left true 1677734375000000000000000000
(.right false 514500000000000000000000000
(.left false 312500000000000000000000000
(.stop 47 t15595 t15502)
(.left true 1511621093750000000000000000
(.stop 47 t15591 t15502)
(.stop 47 t15592 t15502)))
(.left false 312500000000000000000000000
(.stop 47 t15595 t15503)
(.left true 1511621093750000000000000000
(.stop 47 t15591 t15503)
(.stop 47 t15592 t15503))))
(.right false 514500000000000000000000000
(.left false 312500000000000000000000000
(.stop 31 t15593 t15502)
(.stop 47 t15594 t15502))
(.left false 312500000000000000000000000
(.stop 31 t15593 t15503)
(.stop 47 t15594 t15503)))))
(.right false 343000000000000000000000000
(.left true 1677734375000000000000000000
(.left false 437500000000000000000000000
(.left true 1511621093750000000000000000
(.right false 171500000000000000000000000
(.stop 47 t15596 t15500)
(.stop 47 t15596 t15501))
(.stop 47 t15597 t15498))
(.left true 1511621093750000000000000000
(.right false 171500000000000000000000000
(.left true 1432124023437500000000000000
(.stop 47 t15598 t15500)
(.stop 47 t15599 t15500))
(.left true 1432124023437500000000000000
(.stop 63 t15598 t15501)
(.stop 47 t15599 t15501)))
(.right false 171500000000000000000000000
(.stop 47 t15600 t15500)
(.stop 47 t15600 t15501))))
(.left false 437500000000000000000000000
(.stop 63 t15601 t15498)
(.left true 1853339843750000000000000000
(.stop 47 t15602 t15498)
(.stop 31 t15603 t15498))))
(.left true 1677734375000000000000000000
(.right false 514500000000000000000000000
(.left false 437500000000000000000000000
(.left true 1511621093750000000000000000
(.stop 47 t15596 t15502)
(.stop 47 t15597 t15502))
(.left true 1511621093750000000000000000
(.left true 1432124023437500000000000000
(.stop 63 t15598 t15502)
(.stop 47 t15599 t15502))
(.stop 47 t15600 t15502)))
(.left false 437500000000000000000000000
(.left true 1511621093750000000000000000
(.stop 63 t15596 t15503)
(.stop 47 t15597 t15503))
(.left true 1511621093750000000000000000
(.left true 1432124023437500000000000000
(.right false 600250000000000000000000000
(.stop 47 t15598 t15577)
(.stop 63 t15598 t15578))
(.stop 63 t15599 t15503))
(.stop 63 t15600 t15503))))
(.left false 437500000000000000000000000
(.right false 514500000000000000000000000
(.stop 47 t15601 t15502)
(.stop 47 t15601 t15503))
(.right false 514500000000000000000000000
(.left true 1853339843750000000000000000
(.stop 47 t15602 t15502)
(.stop 31 t15603 t15502))
(.left true 1853339843750000000000000000
(.stop 47 t15602 t15503)
(.stop 31 t15603 t15503)))))))
(.left false 375000000000000000000000000
(.left true 2437109375000000000000000000
(.right false 343000000000000000000000000
(.stop 31 t15604 t15498)
(.stop 31 t15604 t15527))
(.right false 343000000000000000000000000
(.stop 23 t15605 t15498)
(.stop 23 t15605 t15527)))
(.left true 2437109375000000000000000000
(.right false 343000000000000000000000000
(.stop 47 t15606 t15498)
(.left false 437500000000000000000000000
(.stop 31 t15607 t15527)
(.stop 31 t15608 t15527)))
(.right false 343000000000000000000000000
(.stop 23 t15609 t15498)
(.stop 23 t15609 t15527))))))
(.left false 250000000000000000000000000
(.left true 3860937500000000000000000000
(.left false 125000000000000000000000000
(.left true 3348359375000000000000000000
(.stop 23 t15610 t15588)
(.stop 23 t15611 t15588))
(.left true 3348359375000000000000000000
(.stop 23 t15612 t15588)
(.stop 23 t15613 t15588)))
(.left false 125000000000000000000000000
(.stop 23 t15614 t15588)
(.stop 23 t15615 t15588)))
(.left true 3860937500000000000000000000
(.left false 375000000000000000000000000
(.left true 3348359375000000000000000000
(.stop 23 t15616 t15588)
(.stop 23 t15617 t15588))
(.left true 3348359375000000000000000000
(.stop 23 t15618 t15588)
(.stop 23 t15619 t15588)))
(.left false 375000000000000000000000000
(.stop 23 t15620 t15588)
(.left true 4411484375000000000000000000
(.stop 15 t15621 t15588)
(.stop 15 t15622 t15588)))))))
(.left true 1355000000000000000000000000
(.left false 750000000000000000000000000
(.left true 443750000000000000000000000
(.right false 343000000000000000000000000
(.left false 625000000000000000000000000
(.right false 171500000000000000000000000
(.stop 95 t15623 t15500)
(.left true 215937500000000000000000000
(.stop 47 t15624 t15501)
(.stop 63 t15625 t15501)))
(.right false 171500000000000000000000000
(.stop 63 t15626 t15500)
(.left true 215937500000000000000000000
(.stop 47 t15627 t15501)
(.stop 63 t15628 t15501))))
(.left false 625000000000000000000000000
(.right false 514500000000000000000000000
(.left true 215937500000000000000000000
(.stop 63 t15624 t15502)
(.left true 310859375000000000000000000
(.stop 63 t15629 t15502)
(.stop 63 t15630 t15502)))
(.left true 215937500000000000000000000
(.stop 63 t15624 t15503)
(.left true 310859375000000000000000000
(.stop 63 t15629 t15503)
(.stop 63 t15630 t15503))))
(.right false 514500000000000000000000000
(.left true 215937500000000000000000000
(.stop 63 t15627 t15502)
(.stop 95 t15628 t15502))
(.left true 215937500000000000000000000
(.stop 63 t15627 t15503)
(.right true 105000000000000000000000000
(.stop 63 t15628 t15513)
(.stop 95 t15628 t15512))))))
(.left true 823437500000000000000000000
(.right false 343000000000000000000000000
(.left false 625000000000000000000000000
(.left true 614609375000000000000000000
(.stop 63 t15631 t15498)
(.right false 171500000000000000000000000
(.stop 95 t15632 t15500)
(.left false 562500000000000000000000000
(.stop 63 t15633 t15501)
(.stop 63 t15634 t15501))))
(.left true 614609375000000000000000000
(.stop 63 t15635 t15498)
(.right false 171500000000000000000000000
(.stop 95 t15636 t15500)
(.left false 687500000000000000000000000
(.stop 63 t15637 t15501)
(.stop 63 t15638 t15501)))))
(.left false 625000000000000000000000000
(.left true 614609375000000000000000000
(.right false 514500000000000000000000000
(.stop 63 t15631 t15502)
(.stop 63 t15631 t15503))
(.right false 514500000000000000000000000
(.left false 562500000000000000000000000
(.stop 63 t15633 t15502)
(.stop 63 t15634 t15502))
(.left false 562500000000000000000000000
(.stop 63 t15633 t15503)
(.stop 95 t15634 t15503))))
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.stop 63 t15635 t15502)
(.left false 687500000000000000000000000
(.stop 95 t15637 t15502)
(.stop 95 t15638 t15502)))
(.left true 614609375000000000000000000
(.stop 63 t15635 t15503)
(.left true 714277343750000000000000000
(.stop 63 t15639 t15503)
(.stop 95 t15640 t15503))))))
(.left false 625000000000000000000000000
(.right false 343000000000000000000000000
(.left true 1070234375000000000000000000
(.left false 562500000000000000000000000
(.right false 171500000000000000000000000
(.left true 942089843750000000000000000
(.stop 63 t15641 t15500)
(.stop 63 t15642 t15500))
(.left true 942089843750000000000000000
(.stop 63 t15641 t15501)
(.stop 63 t15642 t15501)))
(.right false 171500000000000000000000000
(.left true 942089843750000000000000000
(.stop 63 t15643 t15500)
(.stop 63 t15644 t15500))
(.left true 942089843750000000000000000
(.stop 63 t15643 t15501)
(.stop 95 t15644 t15501))))
(.left false 562500000000000000000000000
(.left true 1207871093750000000000000000
(.right false 171500000000000000000000000
(.left true 1137866210937500000000000000
(.stop 63 t15645 t15500)
(.stop 63 t15646 t15500))
(.left true 1137866210937500000000000000
(.stop 63 t15645 t15501)
(.stop 95 t15646 t15501)))
(.right false 171500000000000000000000000
(.left true 1280249023437500000000000000
(.left false 531250000000000000000000000
(.stop 63 t15647 t15500)
(.stop 63 t15648 t15500))
(.left false 531250000000000000000000000
(.stop 63 t15649 t15500)
(.stop 63 t15650 t15500)))
(.left true 1280249023437500000000000000
(.left false 531250000000000000000000000
(.stop 63 t15647 t15501)
(.stop 63 t15648 t15501))
(.left false 531250000000000000000000000
(.stop 63 t15649 t15501)
(.stop 63 t15650 t15501)))))
(.left true 1207871093750000000000000000
(.right false 171500000000000000000000000
(.left true 1137866210937500000000000000
(.stop 63 t15651 t15500)
(.left false 593750000000000000000000000
(.stop 63 t15652 t15500)
(.stop 63 t15653 t15500)))
(.left true 1137866210937500000000000000
(.stop 95 t15651 t15501)
(.left false 593750000000000000000000000
(.stop 95 t15652 t15501)
(.stop 95 t15653 t15501))))
(.right false 171500000000000000000000000
(.left true 1280249023437500000000000000
(.left false 593750000000000000000000000
(.stop 95 t15654 t15500)
(.stop 95 t15655 t15500))
(.left false 593750000000000000000000000
(.stop 95 t15656 t15500)
(.right false 85750000000000000000000000
(.stop 95 t15657 t15658)
(.stop 95 t15657 t15659))))
(.left true 1280249023437500000000000000
(.left false 593750000000000000000000000
(.right false 257250000000000000000000000
(.stop 63 t15654 t15660)
(.stop 63 t15654 t15661))
(.right false 257250000000000000000000000
(.stop 95 t15655 t15660)
(.stop 95 t15655 t15661)))
(.left false 593750000000000000000000000
(.right false 257250000000000000000000000
(.stop 63 t15656 t15660)
(.stop 63 t15656 t15661))
(.right false 257250000000000000000000000
(.stop 95 t15657 t15660)
(.stop 95 t15657 t15661))))))))
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.left false 562500000000000000000000000
(.left true 942089843750000000000000000
(.stop 63 t15641 t15502)
(.stop 95 t15642 t15502))
(.left true 942089843750000000000000000
(.stop 63 t15643 t15502)
(.stop 95 t15644 t15502)))
(.left false 562500000000000000000000000
(.left true 942089843750000000000000000
(.stop 63 t15641 t15503)
(.stop 95 t15642 t15503))
(.left true 942089843750000000000000000
(.stop 63 t15643 t15503)
(.stop 127 t15644 t15503))))
(.right false 514500000000000000000000000
(.left false 562500000000000000000000000
(.left true 1207871093750000000000000000
(.left true 1137866210937500000000000000
(.stop 95 t15645 t15502)
(.left false 531250000000000000000000000
(.stop 63 t15662 t15502)
(.stop 95 t15663 t15502)))
(.left true 1280249023437500000000000000
(.left false 531250000000000000000000000
(.stop 63 t15647 t15502)
(.stop 95 t15648 t15502))
(.left false 531250000000000000000000000
(.stop 63 t15649 t15502)
(.stop 95 t15650 t15502))))
(.left true 1207871093750000000000000000
(.left true 1137866210937500000000000000
(.stop 95 t15651 t15502)
(.left false 593750000000000000000000000
(.stop 95 t15652 t15502)
(.right false 428750000000000000000000000
(.stop 95 t15653 t15664)
(.stop 95 t15653 t15665))))
(.left true 1280249023437500000000000000
(.left false 593750000000000000000000000
(.right false 428750000000000000000000000
(.stop 95 t15654 t15664)
(.stop 95 t15654 t15665))
(.right false 428750000000000000000000000
(.stop 95 t15655 t15664)
(.stop 95 t15655 t15665)))
(.left false 593750000000000000000000000
(.right false 428750000000000000000000000
(.stop 95 t15656 t15664)
(.stop 95 t15656 t15665))
(.right false 428750000000000000000000000
(.stop 127 t15657 t15664)
(.left true 1317327880859375000000000000
(.stop 95 t15666 t15665)
(.stop 95 t15667 t15665)))))))
(.left false 562500000000000000000000000
(.left true 1207871093750000000000000000
(.right false 600250000000000000000000000
(.left true 1137866210937500000000000000
(.stop 63 t15645 t15577)
(.stop 95 t15646 t15577))
(.left true 1137866210937500000000000000
(.stop 63 t15645 t15578)
(.stop 95 t15646 t15578)))
(.right false 600250000000000000000000000
(.left true 1280249023437500000000000000
(.left false 531250000000000000000000000
(.stop 63 t15647 t15577)
(.stop 63 t15648 t15577))
(.left false 531250000000000000000000000
(.stop 63 t15649 t15577)
(.stop 63 t15650 t15577)))
(.left true 1280249023437500000000000000
(.left false 531250000000000000000000000
(.stop 63 t15647 t15578)
(.stop 63 t15648 t15578))
(.left false 531250000000000000000000000
(.stop 63 t15649 t15578)
(.stop 63 t15650 t15578)))))
(.left true 1207871093750000000000000000
(.right false 600250000000000000000000000
(.left true 1137866210937500000000000000
(.stop 95 t15651 t15577)
(.left false 593750000000000000000000000
(.stop 63 t15652 t15577)
(.stop 95 t15653 t15577)))
(.left true 1137866210937500000000000000
(.stop 95 t15651 t15578)
(.left false 593750000000000000000000000
(.stop 95 t15652 t15578)
(.stop 95 t15653 t15578))))
(.left true 1280249023437500000000000000
(.right false 600250000000000000000000000
(.left false 593750000000000000000000000
(.stop 95 t15654 t15577)
(.stop 127 t15655 t15577))
(.left false 593750000000000000000000000
(.stop 95 t15654 t15578)
(.right true 105000000000000000000000000
(.stop 95 t15655 t15669)
(.stop 47 t15655 t15668))))
(.right false 600250000000000000000000000
(.left false 593750000000000000000000000
(.stop 95 t15656 t15577)
(.left true 1317327880859375000000000000
(.stop 95 t15666 t15577)
(.stop 95 t15667 t15577)))
(.left false 593750000000000000000000000
(.stop 95 t15656 t15578)
(.right true 105000000000000000000000000
(.stop 159 t15657 t15669)
(.stop 47 t15657 t15668))))))))))
(.right false 343000000000000000000000000
(.left true 1070234375000000000000000000
(.right false 171500000000000000000000000
(.left false 687500000000000000000000000
(.left true 942089843750000000000000000
(.stop 63 t15670 t15500)
(.stop 63 t15671 t15500))
(.left true 942089843750000000000000000
(.stop 63 t15672 t15500)
(.stop 95 t15673 t15500)))
(.left false 687500000000000000000000000
(.left true 942089843750000000000000000
(.stop 63 t15670 t15501)
(.stop 95 t15671 t15501))
(.left true 942089843750000000000000000
(.stop 63 t15672 t15501)
(.stop 95 t15673 t15501))))
(.left false 687500000000000000000000000
(.left true 1207871093750000000000000000
(.right false 171500000000000000000000000
(.left true 1137866210937500000000000000
(.stop 95 t15674 t15500)
(.left false 656250000000000000000000000
(.stop 95 t15675 t15500)
(.stop 95 t15676 t15500)))
(.left true 1137866210937500000000000000
(.stop 95 t15674 t15501)
(.left false 656250000000000000000000000
(.stop 95 t15675 t15501)
(.right false 257250000000000000000000000
(.stop 95 t15676 t15660)
(.stop 95 t15676 t15661)))))
(.right false 171500000000000000000000000
(.left false 656250000000000000000000000
(.left true 1280249023437500000000000000
(.right false 85750000000000000000000000
(.stop 95 t15677 t15658)
(.stop 95 t15677 t15659))
(.right false 85750000000000000000000000
(.stop 127 t15678 t15658)
(.left true 1317327880859375000000000000
(.stop 95 t15679 t15659)
(.stop 95 t15680 t15659))))
(.left true 1280249023437500000000000000
(.right false 85750000000000000000000000
(.stop 95 t15681 t15658)
(.stop 95 t15681 t15659))
(.right false 85750000000000000000000000
(.left true 1317327880859375000000000000
(.stop 95 t15682 t15658)
(.stop 95 t15683 t15658))
(.left true 1317327880859375000000000000
(.stop 95 t15682 t15659)
(.stop 127 t15683 t15659)))))
(.left false 656250000000000000000000000
(.left true 1280249023437500000000000000
(.right false 257250000000000000000000000
(.stop 95 t15677 t15660)
(.stop 95 t15677 t15661))
(.right false 257250000000000000000000000
(.left true 1317327880859375000000000000
(.stop 95 t15679 t15660)
(.stop 95 t15680 t15660))
(.left true 1317327880859375000000000000
(.stop 95 t15679 t15661)
(.stop 95 t15680 t15661))))
(.left true 1280249023437500000000000000
(.right false 257250000000000000000000000
(.stop 95 t15681 t15660)
(.stop 159 t15681 t15661))
(.right false 257250000000000000000000000
(.left true 1317327880859375000000000000
(.stop 95 t15682 t15660)
(.left false 671875000000000000000000000
(.stop 95 t15684 t15660)
(.stop 95 t15685 t15660)))
(.left true 1317327880859375000000000000
(.stop 191 t15682 t15661)
(.left false 671875000000000000000000000
(.stop 95 t15684 t15661)
(.stop 127 t15685 t15661))))))))
(.left true 1207871093750000000000000000
(.right false 171500000000000000000000000
(.left false 718750000000000000000000000
(.left true 1137866210937500000000000000
(.stop 63 t15686 t15500)
(.stop 95 t15687 t15500))
(.left true 1137866210937500000000000000
(.stop 63 t15688 t15500)
(.stop 95 t15689 t15500)))
(.right false 257250000000000000000000000
(.left true 1137866210937500000000000000
(.stop 95 t15690 t15660)
(.left false 718750000000000000000000000
(.stop 95 t15687 t15660)
(.stop 95 t15689 t15660)))
(.left true 1137866210937500000000000000
(.stop 95 t15690 t15661)
(.left false 718750000000000000000000000
(.stop 95 t15687 t15661)
(.stop 95 t15689 t15661)))))
(.right false 171500000000000000000000000
(.left false 718750000000000000000000000
(.left true 1280249023437500000000000000
(.right false 85750000000000000000000000
(.stop 95 t15691 t15658)
(.stop 95 t15691 t15659))
(.right false 85750000000000000000000000
(.left true 1317327880859375000000000000
(.stop 95 t15692 t15658)
(.left false 703125000000000000000000000
(.stop 95 t15693 t15658)
(.stop 95 t15694 t15658)))
(.left true 1317327880859375000000000000
(.stop 95 t15692 t15659)
(.left false 703125000000000000000000000
(.stop 95 t15693 t15659)
(.stop 95 t15694 t15659)))))
(.left true 1280249023437500000000000000
(.right false 85750000000000000000000000
(.stop 95 t15695 t15658)
(.stop 95 t15695 t15659))
(.right false 85750000000000000000000000
(.left true 1317327880859375000000000000
(.stop 95 t15696 t15658)
(.left false 734375000000000000000000000
(.stop 95 t15697 t15658)
(.stop 95 t15698 t15658)))
(.left true 1317327880859375000000000000
(.stop 127 t15696 t15659)
(.left false 734375000000000000000000000
(.stop 95 t15697 t15659)
(.stop 95 t15698 t15659))))))
(.left false 718750000000000000000000000
(.left true 1280249023437500000000000000
(.right false 257250000000000000000000000
(.stop 127 t15691 t15660)
(.left true 1243763427734375000000000000
(.stop 95 t15699 t15661)
(.stop 95 t15700 t15661)))
(.right false 257250000000000000000000000
(.left true 1317327880859375000000000000
(.stop 127 t15692 t15660)
(.left false 703125000000000000000000000
(.stop 95 t15693 t15660)
(.stop 127 t15694 t15660)))
(.left true 1317327880859375000000000000
(.left false 703125000000000000000000000
(.stop 95 t15701 t15661)
(.stop 95 t15702 t15661))
(.left false 703125000000000000000000000
(.stop 159 t15693 t15661)
(.right true 105000000000000000000000000
(.stop 95 t15694 t15704)
(.stop 47 t15694 t15703))))))
(.left true 1280249023437500000000000000
(.right false 257250000000000000000000000
(.stop 127 t15695 t15660)
(.left true 1243763427734375000000000000
(.stop 95 t15705 t15661)
(.stop 127 t15706 t15661)))
(.right false 257250000000000000000000000
(.left true 1317327880859375000000000000
(.left false 734375000000000000000000000
(.stop 95 t15707 t15660)
(.stop 95 t15708 t15660))
(.left false 734375000000000000000000000
(.stop 127 t15697 t15660)
(.stop 127 t15698 t15660)))
(.left true 1317327880859375000000000000
(.left false 734375000000000000000000000
(.stop 127 t15707 t15661)
(.stop 127 t15708 t15661))
(.left false 734375000000000000000000000
(.right true 105000000000000000000000000
(.stop 127 t15697 t15704)
(.stop 47 t15697 t15703))
(.right true 105000000000000000000000000
(.stop 127 t15698 t15704)
(.stop 47 t15698 t15703)))))))))))
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.left false 687500000000000000000000000
(.left true 942089843750000000000000000
(.stop 63 t15670 t15502)
(.stop 127 t15671 t15502))
(.left true 942089843750000000000000000
(.stop 63 t15672 t15502)
(.right false 428750000000000000000000000
(.stop 95 t15673 t15664)
(.stop 95 t15673 t15665))))
(.left false 687500000000000000000000000
(.left true 942089843750000000000000000
(.stop 95 t15670 t15503)
(.right false 600250000000000000000000000
(.stop 95 t15671 t15577)
(.stop 95 t15671 t15578)))
(.left true 942089843750000000000000000
(.stop 95 t15672 t15503)
(.right true 105000000000000000000000000
(.stop 95 t15673 t15513)
(.stop 63 t15673 t15512)))))
(.right false 514500000000000000000000000
(.left false 687500000000000000000000000
(.left true 1207871093750000000000000000
(.left true 1137866210937500000000000000
(.right false 428750000000000000000000000
(.stop 95 t15674 t15664)
(.stop 95 t15674 t15665))
(.left false 656250000000000000000000000
(.right false 428750000000000000000000000
(.stop 95 t15675 t15664)
(.stop 95 t15675 t15665))
(.right false 428750000000000000000000000
(.stop 95 t15676 t15664)
(.stop 95 t15676 t15665))))
(.left false 656250000000000000000000000
(.left true 1280249023437500000000000000
(.right false 428750000000000000000000000
(.stop 127 t15677 t15664)
(.right true 105000000000000000000000000
(.stop 95 t15677 t15710)
(.stop 47 t15677 t15709)))
(.right false 428750000000000000000000000
(.left true 1317327880859375000000000000
(.stop 127 t15679 t15664)
(.left false 640625000000000000000000000
(.stop 95 t15711 t15664)
(.stop 95 t15712 t15664)))
(.left true 1317327880859375000000000000
(.right true 105000000000000000000000000
(.stop 95 t15679 t15710)
(.stop 47 t15679 t15709))
(.left false 640625000000000000000000000
(.stop 95 t15711 t15665)
(.stop 95 t15712 t15665)))))
(.left true 1280249023437500000000000000
(.right false 428750000000000000000000000
(.left true 1243763427734375000000000000
(.stop 95 t15713 t15664)
(.stop 95 t15714 t15664))
(.right true 105000000000000000000000000
(.stop 127 t15681 t15710)
(.stop 47 t15681 t15709)))
(.right false 428750000000000000000000000
(.left true 1317327880859375000000000000
(.left false 671875000000000000000000000
(.stop 95 t15715 t15664)
(.stop 95 t15716 t15664))
(.left false 671875000000000000000000000
(.stop 127 t15684 t15664)
(.right true 105000000000000000000000000
(.stop 95 t15685 t15718)
(.stop 47 t15685 t15717))))
(.right true 105000000000000000000000000
(.left true 1317327880859375000000000000
(.stop 127 t15682 t15710)
(.left false 671875000000000000000000000
(.stop 95 t15684 t15710)
(.stop 95 t15685 t15710)))
(.stop 47 t15719 t15709))))))
(.left true 1207871093750000000000000000
(.right false 428750000000000000000000000
(.left true 1137866210937500000000000000
(.stop 95 t15690 t15664)
(.left false 718750000000000000000000000
(.stop 95 t15687 t15664)
(.stop 95 t15689 t15664)))
(.left true 1137866210937500000000000000
(.stop 95 t15690 t15665)
(.left false 718750000000000000000000000
(.stop 95 t15687 t15665)
(.stop 95 t15689 t15665))))
(.left false 718750000000000000000000000
(.left true 1280249023437500000000000000
(.right false 428750000000000000000000000
(.right true 105000000000000000000000000
(.stop 127 t15691 t15718)
(.stop 47 t15691 t15717))
(.right true 105000000000000000000000000
(.stop 159 t15691 t15710)
(.stop 47 t15691 t15709)))
(.right false 428750000000000000000000000
(.left true 1317327880859375000000000000
(.right true 105000000000000000000000000
(.stop 127 t15692 t15718)
(.stop 47 t15692 t15717))
(.left false 703125000000000000000000000
(.right true 105000000000000000000000000
(.stop 127 t15693 t15718)
(.stop 47 t15693 t15717))
(.right true 105000000000000000000000000
(.stop 127 t15694 t15718)
(.stop 47 t15694 t15717))))
(.right true 105000000000000000000000000
(.left true 1317327880859375000000000000
(.left false 703125000000000000000000000
(.stop 95 t15701 t15710)
(.stop 95 t15702 t15710))
(.left false 703125000000000000000000000
(.stop 127 t15693 t15710)
(.stop 159 t15694 t15710)))
(.stop 47 t15720 t15709))))
(.left true 1280249023437500000000000000
(.right false 428750000000000000000000000
(.right true 105000000000000000000000000
(.stop 127 t15695 t15718)
(.stop 47 t15695 t15717))
(.right true 105000000000000000000000000
(.stop 159 t15695 t15710)
(.stop 47 t15695 t15709)))
(.right false 428750000000000000000000000
(.right true 105000000000000000000000000
(.left true 1317327880859375000000000000
(.stop 159 t15696 t15718)
(.left false 734375000000000000000000000
(.stop 127 t15697 t15718)
(.stop 127 t15698 t15718)))
(.stop 47 t15721 t15717))
(.right true 105000000000000000000000000
(.left true 1317327880859375000000000000
(.left false 734375000000000000000000000
(.stop 95 t15707 t15710)
(.stop 127 t15708 t15710))
(.left false 734375000000000000000000000
(.stop 191 t15697 t15710)
(.right true 61250000000000000000000000
(.stop 95 t15698 t15723)
(.stop 47 t15698 t15722))))
(.stop 47 t15721 t15709)))))))
(.left false 687500000000000000000000000
(.left true 1207871093750000000000000000
(.right false 600250000000000000000000000
(.left true 1137866210937500000000000000
(.stop 95 t15674 t15577)
(.left false 656250000000000000000000000
(.stop 95 t15675 t15577)
(.stop 95 t15676 t15577)))
(.left true 1137866210937500000000000000
(.stop 95 t15674 t15578)
(.left false 656250000000000000000000000
(.stop 95 t15675 t15578)
(.stop 95 t15676 t15578))))
(.left true 1280249023437500000000000000
(.right false 600250000000000000000000000
(.left false 656250000000000000000000000
(.right true 105000000000000000000000000
(.stop 127 t15677 t15725)
(.stop 47 t15677 t15724))
(.right true 105000000000000000000000000
(.stop 159 t15681 t15725)
(.stop 47 t15681 t15724)))
(.left false 656250000000000000000000000
(.right true 105000000000000000000000000
(.stop 127 t15677 t15669)
(.stop 47 t15677 t15668))
(.right true 105000000000000000000000000
(.left true 1243763427734375000000000000
(.stop 95 t15713 t15669)
(.stop 95 t15714 t15669))
(.stop 47 t15681 t15668))))
(.left false 656250000000000000000000000
(.right false 600250000000000000000000000
(.right true 105000000000000000000000000
(.left true 1317327880859375000000000000
(.stop 95 t15679 t15725)
(.stop 127 t15680 t15725))
(.stop 47 t15678 t15724))
(.right true 105000000000000000000000000
(.left true 1317327880859375000000000000
(.stop 127 t15679 t15669)
(.left false 640625000000000000000000000
(.stop 95 t15711 t15669)
(.stop 95 t15712 t15669)))
(.stop 47 t15678 t15668)))
(.right false 600250000000000000000000000
(.right true 105000000000000000000000000
(.left true 1317327880859375000000000000
(.left false 671875000000000000000000000
(.stop 95 t15715 t15725)
(.stop 95 t15716 t15725))
(.left false 671875000000000000000000000
(.stop 95 t15684 t15725)
(.stop 127 t15685 t15725)))
(.stop 47 t15719 t15724))
(.right true 105000000000000000000000000
(.left true 1317327880859375000000000000
(.left false 671875000000000000000000000
(.stop 95 t15715 t15669)
(.stop 127 t15716 t15669))
(.left false 671875000000000000000000000
(.stop 127 t15684 t15669)
(.right true 61250000000000000000000000
(.stop 95 t15685 t15727)
(.stop 47 t15685 t15726))))
(.stop 47 t15719 t15668))))))
(.left true 1207871093750000000000000000
(.right false 600250000000000000000000000
(.left true 1137866210937500000000000000
(.stop 95 t15690 t15577)
(.left false 718750000000000000000000000
(.stop 95 t15687 t15577)
(.stop 95 t15689 t15577)))
(.left true 1137866210937500000000000000
(.stop 127 t15690 t15578)
(.left false 718750000000000000000000000
(.stop 127 t15687 t15578)
(.stop 127 t15689 t15578))))
(.left false 718750000000000000000000000
(.left true 1280249023437500000000000000
(.right false 600250000000000000000000000
(.right true 105000000000000000000000000
(.left true 1243763427734375000000000000
(.stop 95 t15699 t15725)
(.stop 95 t15700 t15725))
(.stop 47 t15691 t15724))
(.right true 105000000000000000000000000
(.left true 1243763427734375000000000000
(.stop 95 t15699 t15669)
(.stop 127 t15700 t15669))
(.stop 47 t15691 t15668)))
(.right false 600250000000000000000000000
(.right true 105000000000000000000000000
(.left true 1317327880859375000000000000
(.left false 703125000000000000000000000
(.stop 95 t15701 t15725)
(.stop 127 t15702 t15725))
(.left false 703125000000000000000000000
(.stop 255 t15693 t15725)
(.right true 61250000000000000000000000
(.stop 95 t15694 t15729)
(.stop 47 t15694 t15728))))
(.stop 47 t15720 t15724))
(.right true 105000000000000000000000000
(.left true 1317327880859375000000000000
(.left false 703125000000000000000000000
(.stop 127 t15701 t15669)
(.stop 127 t15702 t15669))
(.left false 703125000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t15693 t15727)
(.stop 47 t15693 t15726))
(.right true 61250000000000000000000000
(.stop 95 t15694 t15727)
(.stop 47 t15694 t15726))))
(.stop 47 t15720 t15668))))
(.left true 1280249023437500000000000000
(.right false 600250000000000000000000000
(.right true 105000000000000000000000000
(.left true 1243763427734375000000000000
(.stop 95 t15705 t15725)
(.stop 127 t15706 t15725))
(.stop 47 t15695 t15724))
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 127 t15695 t15727)
(.stop 47 t15695 t15726))
(.stop 47 t15695 t15668)))
(.right false 600250000000000000000000000
(.right true 105000000000000000000000000
(.left true 1317327880859375000000000000
(.left false 734375000000000000000000000
(.stop 127 t15707 t15725)
(.stop 127 t15708 t15725))
(.left false 734375000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t15697 t15729)
(.stop 47 t15697 t15728))
(.right true 61250000000000000000000000
(.stop 95 t15698 t15729)
(.stop 47 t15698 t15728))))
(.stop 47 t15721 t15724))
(.right true 105000000000000000000000000
(.left true 1317327880859375000000000000
(.left false 734375000000000000000000000
(.stop 127 t15707 t15669)
(.stop 127 t15708 t15669))
(.left false 734375000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t15697 t15727)
(.stop 47 t15697 t15726))
(.right true 61250000000000000000000000
(.stop 127 t15698 t15727)
(.stop 47 t15698 t15726))))
(.stop 47 t15721 t15668)))))))))))))
(.left true 443750000000000000000000000
(.right false 343000000000000000000000000
(.right false 171500000000000000000000000
(.stop 95 t15730 t15500)
(.left true 215937500000000000000000000
(.stop 63 t15731 t15501)
(.left false 875000000000000000000000000
(.stop 63 t15732 t15501)
(.stop 63 t15733 t15501))))
(.right false 514500000000000000000000000
(.left true 215937500000000000000000000
(.stop 63 t15731 t15502)
(.left false 875000000000000000000000000
(.stop 95 t15732 t15502)
(.stop 63 t15733 t15502)))
(.left true 215937500000000000000000000
(.right true 105000000000000000000000000
(.stop 63 t15731 t15513)
(.stop 63 t15731 t15512))
(.left false 875000000000000000000000000
(.right true 105000000000000000000000000
(.stop 63 t15732 t15513)
(.stop 95 t15732 t15512))
(.right true 105000000000000000000000000
(.stop 63 t15733 t15513)
(.stop 95 t15733 t15512))))))
(.left true 823437500000000000000000000
(.right false 343000000000000000000000000
(.left false 875000000000000000000000000
(.right false 171500000000000000000000000
(.left true 614609375000000000000000000
(.stop 63 t15734 t15500)
(.stop 95 t15735 t15500))
(.left true 614609375000000000000000000
(.stop 63 t15734 t15501)
(.stop 95 t15735 t15501)))
(.right false 171500000000000000000000000
(.left true 614609375000000000000000000
(.stop 63 t15736 t15500)
(.stop 63 t15737 t15500))
(.left true 614609375000000000000000000
(.stop 63 t15736 t15501)
(.stop 95 t15737 t15501))))
(.left false 875000000000000000000000000
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.stop 63 t15734 t15502)
(.right true 105000000000000000000000000
(.stop 95 t15735 t15739)
(.stop 95 t15735 t15738)))
(.left true 614609375000000000000000000
(.stop 63 t15734 t15503)
(.right true 105000000000000000000000000
(.stop 95 t15735 t15513)
(.stop 95 t15735 t15512))))
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.stop 63 t15736 t15502)
(.right true 105000000000000000000000000
(.stop 95 t15737 t15739)
(.stop 95 t15737 t15738)))
(.left true 614609375000000000000000000
(.stop 63 t15736 t15503)
(.right true 105000000000000000000000000
(.stop 95 t15737 t15513)
(.stop 95 t15737 t15512))))))
(.left false 875000000000000000000000000
(.right false 343000000000000000000000000
(.left true 1070234375000000000000000000
(.right false 171500000000000000000000000
(.left false 812500000000000000000000000
(.left true 942089843750000000000000000
(.stop 63 t15740 t15500)
(.stop 95 t15741 t15500))
(.left true 942089843750000000000000000
(.stop 63 t15742 t15500)
(.stop 63 t15743 t15500)))
(.left false 812500000000000000000000000
(.left true 942089843750000000000000000
(.stop 63 t15740 t15501)
(.stop 95 t15741 t15501))
(.left true 942089843750000000000000000
(.stop 63 t15742 t15501)
(.stop 95 t15743 t15501))))
(.left false 812500000000000000000000000
(.left true 1207871093750000000000000000
(.right false 171500000000000000000000000
(.left false 781250000000000000000000000
(.left true 1137866210937500000000000000
(.stop 63 t15744 t15500)
(.stop 95 t15745 t15500))
(.stop 127 t15746 t15500))
(.right false 257250000000000000000000000
(.left false 781250000000000000000000000
(.stop 127 t15747 t15660)
(.stop 95 t15746 t15660))
(.left true 1137866210937500000000000000
(.stop 95 t15748 t15661)
(.left false 781250000000000000000000000
(.stop 95 t15745 t15661)
(.stop 95 t15749 t15661)))))
(.right false 171500000000000000000000000
(.left false 781250000000000000000000000
(.left true 1280249023437500000000000000
(.right false 85750000000000000000000000
(.stop 95 t15750 t15658)
(.stop 95 t15750 t15659))
(.right false 85750000000000000000000000
(.left true 1317327880859375000000000000
(.stop 95 t15751 t15658)
(.left false 765625000000000000000000000
(.stop 95 t15752 t15658)
(.stop 95 t15753 t15658)))
(.left true 1317327880859375000000000000
(.stop 95 t15751 t15659)
(.left false 765625000000000000000000000
(.stop 95 t15752 t15659)
(.stop 95 t15753 t15659)))))
(.left true 1280249023437500000000000000
(.right false 85750000000000000000000000
(.stop 95 t15754 t15658)
(.stop 95 t15754 t15659))
(.right false 85750000000000000000000000
(.left true 1317327880859375000000000000
(.stop 95 t15755 t15658)
(.stop 127 t15756 t15658))
(.left true 1317327880859375000000000000
(.stop 95 t15755 t15659)
(.left false 796875000000000000000000000
(.stop 95 t15757 t15659)
(.stop 95 t15758 t15659))))))
(.left false 781250000000000000000000000
(.left true 1280249023437500000000000000
(.right false 257250000000000000000000000
(.stop 127 t15750 t15660)
(.right true 105000000000000000000000000
(.stop 127 t15750 t15704)
(.stop 63 t15750 t15703)))
(.right false 257250000000000000000000000
(.left true 1317327880859375000000000000
(.stop 159 t15751 t15660)
(.left false 765625000000000000000000000
(.stop 127 t15752 t15660)
(.stop 127 t15753 t15660)))
(.left true 1317327880859375000000000000
(.left false 765625000000000000000000000
(.stop 127 t15759 t15661)
(.stop 127 t15760 t15661))
(.left false 765625000000000000000000000
(.right true 105000000000000000000000000
(.stop 127 t15752 t15704)
(.stop 47 t15752 t15703))
(.right true 105000000000000000000000000
(.stop 127 t15753 t15704)
(.stop 47 t15753 t15703))))))
(.right false 257250000000000000000000000
(.left true 1280249023437500000000000000
(.stop 95 t15754 t15660)
(.left true 1317327880859375000000000000
(.stop 127 t15755 t15660)
(.left false 796875000000000000000000000
(.stop 127 t15757 t15660)
(.stop 95 t15758 t15660))))
(.left true 1280249023437500000000000000
(.stop 127 t15754 t15661)
(.right true 105000000000000000000000000
(.left true 1317327880859375000000000000
(.stop 127 t15755 t15704)
(.left false 796875000000000000000000000
(.stop 95 t15757 t15704)
(.stop 95 t15758 t15704)))
(.stop 63 t15761 t15703)))))))
(.right false 171500000000000000000000000
(.left true 1207871093750000000000000000
(.left false 843750000000000000000000000
(.stop 95 t15762 t15500)
(.stop 95 t15763 t15500))
(.left false 843750000000000000000000000
(.left true 1280249023437500000000000000
(.stop 127 t15764 t15500)
(.right false 85750000000000000000000000
(.stop 159 t15765 t15658)
(.left true 1317327880859375000000000000
(.stop 95 t15766 t15659)
(.stop 127 t15767 t15659))))
(.left true 1280249023437500000000000000
(.stop 95 t15768 t15500)
(.right false 85750000000000000000000000
(.stop 95 t15769 t15658)
(.stop 127 t15769 t15659)))))
(.left true 1207871093750000000000000000
(.right false 257250000000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t15762 t15660)
(.stop 95 t15763 t15660))
(.left false 843750000000000000000000000
(.stop 127 t15762 t15661)
(.stop 95 t15763 t15661)))
(.right false 257250000000000000000000000
(.left false 843750000000000000000000000
(.left true 1280249023437500000000000000
(.stop 95 t15764 t15660)
(.left true 1317327880859375000000000000
(.stop 95 t15766 t15660)
(.stop 255 t15767 t15660)))
(.left true 1280249023437500000000000000
(.stop 95 t15768 t15660)
(.left false 859375000000000000000000000
(.stop 127 t15770 t15660)
(.stop 95 t15771 t15660))))
(.left false 843750000000000000000000000
(.left true 1280249023437500000000000000
(.stop 127 t15764 t15661)
(.right true 105000000000000000000000000
(.left true 1317327880859375000000000000
(.stop 95 t15766 t15704)
(.stop 127 t15767 t15704))
(.stop 63 t15765 t15703)))
(.left true 1280249023437500000000000000
(.stop 95 t15768 t15661)
(.right true 105000000000000000000000000
(.stop 127 t15769 t15704)
(.stop 63 t15769 t15703)))))))))
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.left false 812500000000000000000000000
(.left true 942089843750000000000000000
(.stop 63 t15740 t15502)
(.right true 105000000000000000000000000
(.stop 95 t15741 t15739)
(.stop 63 t15741 t15738)))
(.left true 942089843750000000000000000
(.stop 63 t15742 t15502)
(.stop 127 t15743 t15502)))
(.left false 812500000000000000000000000
(.left true 942089843750000000000000000
(.stop 95 t15740 t15503)
(.right true 105000000000000000000000000
(.stop 95 t15741 t15513)
(.stop 63 t15741 t15512)))
(.left true 942089843750000000000000000
(.stop 95 t15742 t15503)
(.right true 105000000000000000000000000
(.stop 95 t15743 t15513)
(.stop 63 t15743 t15512)))))
(.right false 514500000000000000000000000
(.left false 812500000000000000000000000
(.left true 1207871093750000000000000000
(.right false 428750000000000000000000000
(.left true 1137866210937500000000000000
(.stop 95 t15748 t15664)
(.left false 781250000000000000000000000
(.stop 95 t15745 t15664)
(.stop 95 t15749 t15664)))
(.left true 1137866210937500000000000000
(.stop 95 t15748 t15665)
(.left false 781250000000000000000000000
(.stop 95 t15745 t15665)
(.stop 95 t15749 t15665))))
(.left false 781250000000000000000000000
(.left true 1280249023437500000000000000
(.right false 428750000000000000000000000
(.right true 105000000000000000000000000
(.stop 127 t15750 t15718)
(.stop 63 t15750 t15717))
(.right true 105000000000000000000000000
(.stop 127 t15750 t15710)
(.stop 47 t15750 t15709)))
(.right false 428750000000000000000000000
(.right true 105000000000000000000000000
(.left true 1317327880859375000000000000
(.stop 127 t15751 t15718)
(.left false 765625000000000000000000000
(.stop 127 t15752 t15718)
(.stop 127 t15753 t15718)))
(.stop 47 t15772 t15717))
(.right true 105000000000000000000000000
(.left true 1317327880859375000000000000
(.left false 765625000000000000000000000
(.stop 95 t15759 t15710)
(.stop 95 t15760 t15710))
(.left false 765625000000000000000000000
(.stop 191 t15752 t15710)
(.stop 159 t15753 t15710)))
(.stop 47 t15772 t15709))))
(.left true 1280249023437500000000000000
(.right false 428750000000000000000000000
(.right true 105000000000000000000000000
(.stop 127 t15754 t15718)
(.stop 63 t15754 t15717))
(.right true 105000000000000000000000000
(.stop 127 t15754 t15710)
(.stop 47 t15754 t15709)))
(.right false 428750000000000000000000000
(.right true 105000000000000000000000000
(.left true 1317327880859375000000000000
(.stop 127 t15755 t15718)
(.left false 796875000000000000000000000
(.stop 127 t15757 t15718)
(.stop 127 t15758 t15718)))
(.stop 47 t15761 t15717))
(.right true 105000000000000000000000000
(.left true 1317327880859375000000000000
(.stop 127 t15755 t15710)
(.left false 796875000000000000000000000
(.stop 127 t15757 t15710)
(.stop 127 t15758 t15710)))
(.stop 47 t15761 t15709))))))
(.left true 1207871093750000000000000000
(.right true 105000000000000000000000000
(.left false 843750000000000000000000000
(.left true 1137866210937500000000000000
(.stop 95 t15774 t15739)
(.stop 95 t15775 t15739))
(.stop 127 t15763 t15739))
(.stop 95 t15773 t15738))
(.left false 843750000000000000000000000
(.left true 1280249023437500000000000000
(.right false 428750000000000000000000000
(.stop 127 t15764 t15664)
(.right true 105000000000000000000000000
(.stop 95 t15764 t15710)
(.stop 63 t15764 t15709)))
(.right false 428750000000000000000000000
(.right true 105000000000000000000000000
(.left true 1317327880859375000000000000
(.stop 95 t15766 t15718)
(.stop 127 t15767 t15718))
(.stop 63 t15765 t15717))
(.right true 105000000000000000000000000
(.left true 1317327880859375000000000000
(.stop 127 t15766 t15710)
(.left false 828125000000000000000000000
(.stop 127 t15776 t15710)
(.stop 95 t15777 t15710)))
(.stop 47 t15765 t15709))))
(.left true 1280249023437500000000000000
(.right false 428750000000000000000000000
(.stop 127 t15768 t15664)
(.stop 159 t15768 t15665))
(.right false 428750000000000000000000000
(.right true 105000000000000000000000000
(.stop 159 t15769 t15718)
(.stop 63 t15769 t15717))
(.right true 105000000000000000000000000
(.left true 1317327880859375000000000000
(.stop 95 t15778 t15710)
(.stop 127 t15779 t15710))
(.stop 47 t15769 t15709)))))))
(.left false 812500000000000000000000000
(.left true 1207871093750000000000000000
(.right true 105000000000000000000000000
(.left true 1137866210937500000000000000
(.stop 95 t15748 t15513)
(.left false 781250000000000000000000000
(.stop 127 t15745 t15513)
(.stop 127 t15749 t15513)))
(.stop 63 t15780 t15512))
(.left false 781250000000000000000000000
(.left true 1280249023437500000000000000
(.right false 600250000000000000000000000
(.right true 105000000000000000000000000
(.stop 159 t15750 t15725)
(.stop 47 t15750 t15724))
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t15750 t15727)
(.stop 63 t15750 t15726))
(.stop 47 t15750 t15668)))
(.right false 600250000000000000000000000
(.right true 105000000000000000000000000
(.left true 1317327880859375000000000000
(.left false 765625000000000000000000000
(.stop 127 t15759 t15725)
(.stop 127 t15760 t15725))
(.left false 765625000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t15752 t15729)
(.stop 47 t15752 t15728))
(.right true 61250000000000000000000000
(.stop 95 t15753 t15729)
(.stop 47 t15753 t15728))))
(.stop 47 t15772 t15724))
(.right true 105000000000000000000000000
(.left true 1317327880859375000000000000
(.right true 61250000000000000000000000
(.stop 127 t15751 t15727)
(.stop 47 t15751 t15726))
(.left false 765625000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t15752 t15727)
(.stop 47 t15752 t15726))
(.right true 61250000000000000000000000
(.stop 95 t15753 t15727)
(.stop 47 t15753 t15726))))
(.stop 47 t15772 t15668))))
(.left true 1280249023437500000000000000
(.right false 600250000000000000000000000
(.right true 105000000000000000000000000
(.stop 127 t15754 t15725)
(.stop 47 t15754 t15724))
(.right true 105000000000000000000000000
(.stop 127 t15754 t15669)
(.stop 47 t15754 t15668)))
(.right false 600250000000000000000000000
(.right true 105000000000000000000000000
(.left true 1317327880859375000000000000
(.stop 159 t15755 t15725)
(.left false 796875000000000000000000000
(.stop 159 t15757 t15725)
(.stop 127 t15758 t15725)))
(.stop 47 t15761 t15724))
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left true 1317327880859375000000000000
(.stop 95 t15755 t15727)
(.stop 159 t15756 t15727))
(.stop 47 t15761 t15726))
(.stop 47 t15761 t15668))))))
(.left true 1207871093750000000000000000
(.right true 105000000000000000000000000
(.left false 843750000000000000000000000
(.left true 1137866210937500000000000000
(.stop 95 t15774 t15513)
(.stop 95 t15775 t15513))
(.stop 191 t15763 t15513))
(.stop 63 t15773 t15512))
(.left false 843750000000000000000000000
(.left true 1280249023437500000000000000
(.right true 105000000000000000000000000
(.right false 600250000000000000000000000
(.stop 127 t15764 t15725)
(.stop 127 t15764 t15669))
(.stop 63 t15764 t15512))
(.right false 600250000000000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left true 1317327880859375000000000000
(.stop 95 t15766 t15729)
(.stop 127 t15767 t15729))
(.stop 63 t15765 t15728))
(.stop 47 t15765 t15724))
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left true 1317327880859375000000000000
(.stop 95 t15766 t15727)
(.stop 127 t15767 t15727))
(.stop 63 t15765 t15726))
(.stop 47 t15765 t15668))))
(.right true 105000000000000000000000000
(.left true 1280249023437500000000000000
(.right false 600250000000000000000000000
(.stop 95 t15768 t15725)
(.stop 95 t15768 t15669))
(.right false 600250000000000000000000000
(.right true 61250000000000000000000000
(.stop 127 t15769 t15729)
(.stop 63 t15769 t15728))
(.right true 61250000000000000000000000
(.stop 127 t15769 t15727)
(.stop 63 t15769 t15726))))
(.stop 63 t15781 t15512))))))))
(.right false 343000000000000000000000000
(.left true 1070234375000000000000000000
(.right false 171500000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t15782 t15500)
(.stop 95 t15783 t15500))
(.left false 937500000000000000000000000
(.left true 942089843750000000000000000
(.stop 63 t15784 t15501)
(.stop 95 t15785 t15501))
(.left true 942089843750000000000000000
(.stop 63 t15786 t15501)
(.stop 95 t15787 t15501))))
(.left false 937500000000000000000000000
(.right false 171500000000000000000000000
(.left true 1207871093750000000000000000
(.left false 906250000000000000000000000
(.stop 95 t15788 t15500)
(.stop 95 t15789 t15500))
(.left false 906250000000000000000000000
(.left true 1280249023437500000000000000
(.stop 95 t15790 t15500)
(.right false 85750000000000000000000000
(.stop 95 t15791 t15658)
(.stop 95 t15791 t15659)))
(.left true 1280249023437500000000000000
(.stop 95 t15792 t15500)
(.stop 95 t15793 t15500))))
(.left true 1207871093750000000000000000
(.right false 257250000000000000000000000
(.stop 127 t15794 t15660)
(.left false 906250000000000000000000000
(.stop 95 t15788 t15661)
(.stop 95 t15789 t15661)))
(.right false 257250000000000000000000000
(.left false 906250000000000000000000000
(.left true 1280249023437500000000000000
(.stop 95 t15790 t15660)
(.stop 127 t15791 t15660))
(.left true 1280249023437500000000000000
(.stop 95 t15792 t15660)
(.stop 95 t15793 t15660)))
(.left false 906250000000000000000000000
(.left true 1280249023437500000000000000
(.stop 95 t15790 t15661)
(.stop 159 t15791 t15661))
(.left true 1280249023437500000000000000
(.stop 95 t15792 t15661)
(.stop 127 t15793 t15661))))))
(.right false 171500000000000000000000000
(.left true 1207871093750000000000000000
(.stop 95 t15795 t15500)
(.left false 968750000000000000000000000
(.left true 1280249023437500000000000000
(.stop 95 t15796 t15500)
(.stop 95 t15797 t15500))
(.stop 127 t15798 t15500)))
(.left true 1207871093750000000000000000
(.right false 257250000000000000000000000
(.stop 95 t15795 t15660)
(.stop 127 t15795 t15661))
(.right false 257250000000000000000000000
(.left false 968750000000000000000000000
(.left true 1280249023437500000000000000
(.stop 95 t15796 t15660)
(.stop 95 t15797 t15660))
(.stop 127 t15798 t15660))
(.left false 968750000000000000000000000
(.left true 1280249023437500000000000000
(.stop 95 t15796 t15661)
(.stop 95 t15797 t15661))
(.stop 255 t15798 t15661)))))))
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.left false 937500000000000000000000000
(.left true 942089843750000000000000000
(.stop 63 t15784 t15502)
(.stop 95 t15785 t15502))
(.left true 942089843750000000000000000
(.stop 63 t15786 t15502)
(.stop 95 t15787 t15502)))
(.left false 937500000000000000000000000
(.left true 942089843750000000000000000
(.stop 95 t15784 t15503)
(.right true 105000000000000000000000000
(.stop 95 t15785 t15513)
(.stop 63 t15785 t15512)))
(.left true 942089843750000000000000000
(.stop 95 t15786 t15503)
(.stop 95 t15787 t15503))))
(.right false 514500000000000000000000000
(.left false 937500000000000000000000000
(.left true 1207871093750000000000000000
(.right true 105000000000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t15788 t15739)
(.stop 95 t15789 t15739))
(.stop 95 t15794 t15738))
(.left false 906250000000000000000000000
(.left true 1280249023437500000000000000
(.right false 428750000000000000000000000
(.stop 95 t15790 t15664)
(.stop 127 t15790 t15665))
(.right false 428750000000000000000000000
(.right true 105000000000000000000000000
(.stop 127 t15791 t15718)
(.stop 63 t15791 t15717))
(.right true 105000000000000000000000000
(.stop 127 t15791 t15710)
(.stop 47 t15791 t15709))))
(.right true 105000000000000000000000000
(.left true 1280249023437500000000000000
(.stop 95 t15792 t15739)
(.right false 428750000000000000000000000
(.stop 95 t15793 t15718)
(.stop 95 t15793 t15710)))
(.stop 63 t15799 t15738))))
(.left true 1207871093750000000000000000
(.right true 105000000000000000000000000
(.stop 159 t15795 t15739)
(.stop 95 t15795 t15738))
(.right true 105000000000000000000000000
(.left false 968750000000000000000000000
(.left true 1280249023437500000000000000
(.stop 95 t15796 t15739)
(.stop 127 t15797 t15739))
(.left true 1280249023437500000000000000
(.stop 95 t15801 t15739)
(.stop 95 t15802 t15739)))
(.stop 95 t15800 t15738))))
(.left false 937500000000000000000000000
(.left true 1207871093750000000000000000
(.right true 105000000000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t15788 t15513)
(.stop 127 t15789 t15513))
(.stop 63 t15794 t15512))
(.right true 105000000000000000000000000
(.left false 906250000000000000000000000
(.left true 1280249023437500000000000000
(.stop 127 t15790 t15513)
(.right false 600250000000000000000000000
(.stop 127 t15791 t15725)
(.stop 159 t15791 t15669)))
(.left true 1280249023437500000000000000
(.stop 127 t15792 t15513)
(.right false 600250000000000000000000000
(.stop 127 t15793 t15725)
(.stop 127 t15793 t15669))))
(.stop 63 t15803 t15512)))
(.left true 1207871093750000000000000000
(.right true 105000000000000000000000000
(.stop 191 t15795 t15513)
(.stop 63 t15795 t15512))
(.right true 105000000000000000000000000
(.left false 968750000000000000000000000
(.left true 1280249023437500000000000000
(.stop 95 t15796 t15513)
(.stop 159 t15797 t15513))
(.left true 1280249023437500000000000000
(.stop 95 t15801 t15513)
(.stop 127 t15802 t15513)))
(.stop 63 t15800 t15512)))))))))))
(.left false 750000000000000000000000000
(.left true 2873750000000000000000000000
(.left true 2038437500000000000000000000
(.left false 625000000000000000000000000
(.right false 343000000000000000000000000
(.left true 1677734375000000000000000000
(.left false 562500000000000000000000000
(.left true 1511621093750000000000000000
(.right false 171500000000000000000000000
(.left true 1432124023437500000000000000
(.left false 531250000000000000000000000
(.stop 47 t15804 t15500)
(.stop 63 t15805 t15500))
(.stop 63 t15806 t15500))
(.left true 1432124023437500000000000000
(.left false 531250000000000000000000000
(.stop 63 t15804 t15501)
(.stop 63 t15805 t15501))
(.left false 531250000000000000000000000
(.stop 47 t15807 t15501)
(.stop 63 t15808 t15501))))
(.right false 171500000000000000000000000
(.left true 1593491210937500000000000000
(.stop 47 t15809 t15500)
(.stop 47 t15810 t15500))
(.left true 1593491210937500000000000000
(.stop 47 t15809 t15501)
(.stop 47 t15810 t15501))))
(.left true 1511621093750000000000000000
(.right false 171500000000000000000000000
(.left false 593750000000000000000000000
(.left true 1432124023437500000000000000
(.stop 63 t15811 t15500)
(.stop 63 t15812 t15500))
(.left true 1432124023437500000000000000
(.right false 85750000000000000000000000
(.stop 95 t15813 t15658)
(.stop 95 t15813 t15659))
(.stop 95 t15814 t15500)))
(.left false 593750000000000000000000000
(.left true 1432124023437500000000000000
(.right false 257250000000000000000000000
(.stop 63 t15811 t15660)
(.stop 63 t15811 t15661))
(.stop 63 t15812 t15501))
(.left true 1432124023437500000000000000
(.right false 257250000000000000000000000
(.stop 95 t15813 t15660)
(.stop 95 t15813 t15661))
(.right false 257250000000000000000000000
(.stop 63 t15814 t15660)
(.stop 63 t15814 t15661)))))
(.right false 171500000000000000000000000
(.left false 593750000000000000000000000
(.stop 63 t15815 t15500)
(.left true 1593491210937500000000000000
(.stop 63 t15816 t15500)
(.stop 47 t15817 t15500)))
(.left false 593750000000000000000000000
(.stop 63 t15815 t15501)
(.left true 1593491210937500000000000000
(.stop 63 t15816 t15501)
(.stop 47 t15817 t15501))))))
(.left false 562500000000000000000000000
(.left true 1853339843750000000000000000
(.stop 47 t15818 t15498)
(.stop 31 t15819 t15498))
(.left true 1853339843750000000000000000
(.right false 171500000000000000000000000
(.stop 47 t15820 t15500)
(.stop 47 t15820 t15501))
(.stop 47 t15821 t15498))))
(.left true 1677734375000000000000000000
(.left false 562500000000000000000000000
(.right false 514500000000000000000000000
(.left true 1511621093750000000000000000
(.left true 1432124023437500000000000000
(.left false 531250000000000000000000000
(.stop 63 t15804 t15502)
(.stop 95 t15805 t15502))
(.left false 531250000000000000000000000
(.stop 47 t15807 t15502)
(.stop 63 t15808 t15502)))
(.left true 1593491210937500000000000000
(.stop 63 t15809 t15502)
(.stop 47 t15810 t15502)))
(.left true 1511621093750000000000000000
(.left true 1432124023437500000000000000
(.right false 600250000000000000000000000
(.left false 531250000000000000000000000
(.stop 47 t15804 t15577)
(.stop 63 t15805 t15577))
(.left false 531250000000000000000000000
(.stop 63 t15804 t15578)
(.stop 63 t15805 t15578)))
(.left false 531250000000000000000000000
(.stop 63 t15807 t15503)
(.stop 95 t15808 t15503)))
(.left true 1593491210937500000000000000
(.stop 95 t15809 t15503)
(.stop 47 t15810 t15503))))
(.right false 514500000000000000000000000
(.left true 1511621093750000000000000000
(.left false 593750000000000000000000000
(.left true 1432124023437500000000000000
(.right false 428750000000000000000000000
(.stop 63 t15811 t15664)
(.stop 95 t15811 t15665))
(.stop 127 t15812 t15502))
(.left true 1432124023437500000000000000
(.right false 428750000000000000000000000
(.stop 95 t15813 t15664)
(.left true 1393265380859375000000000000
(.stop 95 t15822 t15665)
(.stop 95 t15823 t15665)))
(.right false 428750000000000000000000000
(.stop 95 t15814 t15664)
(.stop 95 t15814 t15665))))
(.left false 593750000000000000000000000
(.left true 1593491210937500000000000000
(.stop 63 t15824 t15502)
(.stop 47 t15825 t15502))
(.left true 1593491210937500000000000000
(.stop 63 t15816 t15502)
(.stop 47 t15817 t15502))))
(.left true 1511621093750000000000000000
(.left false 593750000000000000000000000
(.left true 1432124023437500000000000000
(.right false 600250000000000000000000000
(.stop 95 t15811 t15577)
(.stop 95 t15811 t15578))
(.right false 600250000000000000000000000
(.stop 63 t15812 t15577)
(.stop 63 t15812 t15578)))
(.left true 1432124023437500000000000000
(.right false 600250000000000000000000000
(.left true 1393265380859375000000000000
(.stop 95 t15822 t15577)
(.stop 95 t15823 t15577))
(.right true 105000000000000000000000000
(.stop 159 t15813 t15669)
(.stop 47 t15813 t15668)))
(.right false 600250000000000000000000000
(.stop 95 t15814 t15577)
(.stop 95 t15814 t15578))))
(.left false 593750000000000000000000000
(.left true 1593491210937500000000000000
(.stop 63 t15824 t15503)
(.stop 47 t15825 t15503))
(.left true 1593491210937500000000000000
(.right false 600250000000000000000000000
(.stop 63 t15816 t15577)
(.stop 63 t15816 t15578))
(.stop 47 t15817 t15503))))))
(.left false 562500000000000000000000000
(.right false 514500000000000000000000000
(.left true 1853339843750000000000000000
(.stop 47 t15818 t15502)
(.stop 31 t15819 t15502))
(.left true 1853339843750000000000000000
(.stop 47 t15818 t15503)
(.stop 31 t15819 t15503)))
(.right false 514500000000000000000000000
(.left true 1853339843750000000000000000
(.stop 47 t15820 t15502)
(.stop 31 t15821 t15502))
(.left true 1853339843750000000000000000
(.stop 63 t15820 t15503)
(.stop 47 t15821 t15503))))))
(.right false 343000000000000000000000000
(.left true 1677734375000000000000000000
(.left false 687500000000000000000000000
(.left true 1511621093750000000000000000
(.right false 171500000000000000000000000
(.left false 656250000000000000000000000
(.left true 1432124023437500000000000000
(.right false 85750000000000000000000000
(.left true 1393265380859375000000000000
(.stop 95 t15826 t15658)
(.stop 95 t15827 t15658))
(.left true 1393265380859375000000000000
(.stop 95 t15826 t15659)
(.stop 95 t15827 t15659)))
(.right false 85750000000000000000000000
(.stop 95 t15828 t15658)
(.stop 95 t15828 t15659)))
(.left true 1432124023437500000000000000
(.right false 85750000000000000000000000
(.left true 1393265380859375000000000000
(.stop 95 t15829 t15658)
(.stop 95 t15830 t15658))
(.left true 1393265380859375000000000000
(.left false 671875000000000000000000000
(.stop 95 t15831 t15659)
(.stop 95 t15832 t15659))
(.left false 671875000000000000000000000
(.stop 95 t15833 t15659)
(.stop 95 t15834 t15659))))
(.right false 85750000000000000000000000
(.left true 1471575927734375000000000000
(.stop 95 t15835 t15658)
(.stop 63 t15836 t15658))
(.left true 1471575927734375000000000000
(.stop 95 t15835 t15659)
(.stop 95 t15836 t15659)))))
(.left false 656250000000000000000000000
(.left true 1432124023437500000000000000
(.right false 257250000000000000000000000
(.left true 1393265380859375000000000000
(.stop 95 t15826 t15660)
(.stop 95 t15827 t15660))
(.left true 1393265380859375000000000000
(.stop 95 t15826 t15661)
(.stop 95 t15827 t15661)))
(.right false 257250000000000000000000000
(.stop 95 t15828 t15660)
(.stop 127 t15828 t15661)))
(.left true 1432124023437500000000000000
(.right false 257250000000000000000000000
(.left true 1393265380859375000000000000
(.left false 671875000000000000000000000
(.stop 95 t15831 t15660)
(.stop 95 t15832 t15660))
(.left false 671875000000000000000000000
(.stop 95 t15833 t15660)
(.stop 95 t15834 t15660)))
(.left true 1393265380859375000000000000
(.left false 671875000000000000000000000
(.stop 95 t15831 t15661)
(.stop 95 t15832 t15661))
(.left false 671875000000000000000000000
(.stop 95 t15833 t15661)
(.stop 95 t15834 t15661))))
(.right false 257250000000000000000000000
(.left true 1471575927734375000000000000
(.stop 95 t15835 t15660)
(.stop 95 t15836 t15660))
(.left true 1471575927734375000000000000
(.left false 671875000000000000000000000
(.stop 95 t15837 t15661)
(.stop 95 t15838 t15661))
(.stop 95 t15836 t15661))))))
(.right false 171500000000000000000000000
(.left false 656250000000000000000000000
(.left true 1593491210937500000000000000
(.stop 63 t15839 t15500)
(.stop 47 t15840 t15500))
(.left true 1593491210937500000000000000
(.stop 95 t15841 t15500)
(.stop 47 t15842 t15500)))
(.left false 656250000000000000000000000
(.left true 1593491210937500000000000000
(.stop 95 t15839 t15501)
(.stop 47 t15840 t15501))
(.left true 1593491210937500000000000000
(.right false 257250000000000000000000000
(.stop 63 t15841 t15660)
(.stop 95 t15841 t15661))
(.stop 63 t15842 t15501)))))
(.left true 1511621093750000000000000000
(.right false 171500000000000000000000000
(.left false 718750000000000000000000000
(.left true 1432124023437500000000000000
(.right false 85750000000000000000000000
(.left true 1393265380859375000000000000
(.left false 703125000000000000000000000
(.stop 95 t15843 t15658)
(.stop 95 t15844 t15658))
(.left false 703125000000000000000000000
(.stop 95 t15845 t15658)
(.stop 95 t15846 t15658)))
(.left true 1393265380859375000000000000
(.left false 703125000000000000000000000
(.stop 95 t15843 t15659)
(.stop 95 t15844 t15659))
(.left false 703125000000000000000000000
(.stop 95 t15845 t15659)
(.stop 95 t15846 t15659))))
(.right false 85750000000000000000000000
(.left true 1471575927734375000000000000
(.left false 703125000000000000000000000
(.stop 95 t15847 t15658)
(.stop 95 t15848 t15658))
(.stop 95 t15849 t15658))
(.left true 1471575927734375000000000000
(.left false 703125000000000000000000000
(.stop 95 t15847 t15659)
(.stop 95 t15848 t15659))
(.stop 95 t15849 t15659))))
(.left true 1432124023437500000000000000
(.right false 85750000000000000000000000
(.left true 1393265380859375000000000000
(.left false 734375000000000000000000000
(.stop 95 t15850 t15658)
(.stop 95 t15851 t15658))
(.left false 734375000000000000000000000
(.stop 95 t15852 t15658)
(.stop 95 t15853 t15658)))
(.left true 1393265380859375000000000000
(.left false 734375000000000000000000000
(.stop 127 t15850 t15659)
(.stop 127 t15851 t15659))
(.left false 734375000000000000000000000
(.stop 127 t15852 t15659)
(.stop 127 t15853 t15659))))
(.right false 85750000000000000000000000
(.left true 1471575927734375000000000000
(.left false 734375000000000000000000000
(.stop 95 t15854 t15658)
(.stop 95 t15855 t15658))
(.stop 95 t15856 t15658))
(.left true 1471575927734375000000000000
(.left false 734375000000000000000000000
(.stop 95 t15854 t15659)
(.stop 95 t15855 t15659))
(.left false 734375000000000000000000000
(.stop 95 t15857 t15659)
(.stop 95 t15858 t15659))))))
(.left false 718750000000000000000000000
(.left true 1432124023437500000000000000
(.right false 257250000000000000000000000
(.left true 1393265380859375000000000000
(.left false 703125000000000000000000000
(.stop 127 t15843 t15660)
(.stop 191 t15844 t15660))
(.left false 703125000000000000000000000
(.stop 95 t15845 t15660)
(.stop 127 t15846 t15660)))
(.left true 1393265380859375000000000000
(.left false 703125000000000000000000000
(.right false 300125000000000000000000000
(.stop 95 t15843 t15859)
(.stop 95 t15843 t15860))
(.right true 105000000000000000000000000
(.stop 127 t15844 t15704)
(.stop 47 t15844 t15703)))
(.left false 703125000000000000000000000
(.stop 159 t15845 t15661)
(.right false 300125000000000000000000000
(.stop 95 t15846 t15859)
(.stop 127 t15846 t15860)))))
(.right false 257250000000000000000000000
(.left true 1471575927734375000000000000
(.left false 703125000000000000000000000
(.stop 95 t15847 t15660)
(.stop 95 t15848 t15660))
(.stop 95 t15849 t15660))
(.left true 1471575927734375000000000000
(.left false 703125000000000000000000000
(.stop 95 t15847 t15661)
(.stop 127 t15848 t15661))
(.stop 191 t15849 t15661))))
(.left true 1432124023437500000000000000
(.right false 257250000000000000000000000
(.left true 1393265380859375000000000000
(.left false 734375000000000000000000000
(.right false 214375000000000000000000000
(.stop 95 t15850 t15861)
(.stop 95 t15850 t15862))
(.right false 214375000000000000000000000
(.stop 95 t15851 t15861)
(.stop 127 t15851 t15862)))
(.left false 734375000000000000000000000
(.right false 214375000000000000000000000
(.stop 95 t15852 t15861)
(.stop 95 t15852 t15862))
(.right false 214375000000000000000000000
(.stop 95 t15853 t15861)
(.stop 127 t15853 t15862))))
(.left true 1393265380859375000000000000
(.left false 734375000000000000000000000
(.right true 105000000000000000000000000
(.stop 127 t15850 t15704)
(.stop 47 t15850 t15703))
(.right true 105000000000000000000000000
(.stop 159 t15851 t15704)
(.stop 47 t15851 t15703)))
(.left false 734375000000000000000000000
(.right true 105000000000000000000000000
(.stop 127 t15852 t15704)
(.stop 47 t15852 t15703))
(.right true 105000000000000000000000000
(.stop 127 t15853 t15704)
(.stop 47 t15853 t15703)))))
(.right false 257250000000000000000000000
(.left true 1471575927734375000000000000
(.left false 734375000000000000000000000
(.stop 127 t15854 t15660)
(.right false 214375000000000000000000000
(.stop 95 t15855 t15861)
(.stop 95 t15855 t15862)))
(.left false 734375000000000000000000000
(.stop 95 t15857 t15660)
(.stop 95 t15858 t15660)))
(.left true 1471575927734375000000000000
(.left false 734375000000000000000000000
(.right false 300125000000000000000000000
(.stop 95 t15854 t15859)
(.stop 95 t15854 t15860))
(.right true 105000000000000000000000000
(.stop 127 t15855 t15704)
(.stop 47 t15855 t15703)))
(.left false 734375000000000000000000000
(.stop 95 t15857 t15661)
(.stop 95 t15858 t15661)))))))
(.right false 171500000000000000000000000
(.left false 718750000000000000000000000
(.left true 1593491210937500000000000000
(.right false 85750000000000000000000000
(.stop 95 t15863 t15658)
(.stop 95 t15863 t15659))
(.stop 63 t15864 t15500))
(.left true 1593491210937500000000000000
(.right false 85750000000000000000000000
(.stop 95 t15865 t15658)
(.left true 1552259521484375000000000000
(.stop 95 t15866 t15659)
(.stop 63 t15867 t15659)))
(.stop 63 t15868 t15500)))
(.left false 718750000000000000000000000
(.left true 1593491210937500000000000000
(.right false 257250000000000000000000000
(.stop 95 t15863 t15660)
(.stop 95 t15863 t15661))
(.stop 63 t15864 t15501))
(.left true 1593491210937500000000000000
(.right false 257250000000000000000000000
(.left true 1552259521484375000000000000
(.stop 95 t15866 t15660)
(.stop 63 t15867 t15660))
(.left true 1552259521484375000000000000
(.stop 95 t15866 t15661)
(.stop 95 t15867 t15661)))
(.stop 95 t15868 t15501))))))
(.left false 687500000000000000000000000
(.left true 1853339843750000000000000000
(.right false 171500000000000000000000000
(.stop 63 t15869 t15500)
(.stop 95 t15869 t15501))
(.stop 47 t15870 t15498))
(.left true 1853339843750000000000000000
(.right false 171500000000000000000000000
(.left false 718750000000000000000000000
(.stop 47 t15871 t15500)
(.stop 63 t15872 t15500))
(.left false 718750000000000000000000000
(.stop 63 t15871 t15501)
(.stop 63 t15872 t15501)))
(.stop 47 t15873 t15498))))
(.left true 1677734375000000000000000000
(.left false 687500000000000000000000000
(.right false 514500000000000000000000000
(.left true 1511621093750000000000000000
(.left false 656250000000000000000000000
(.left true 1432124023437500000000000000
(.right false 428750000000000000000000000
(.left true 1393265380859375000000000000
(.stop 191 t15826 t15664)
(.stop 127 t15827 t15664))
(.left true 1393265380859375000000000000
(.left false 640625000000000000000000000
(.stop 95 t15874 t15665)
(.stop 95 t15875 t15665))
(.left false 640625000000000000000000000
(.stop 95 t15876 t15665)
(.stop 95 t15877 t15665))))
(.right false 428750000000000000000000000
(.left true 1471575927734375000000000000
(.stop 95 t15878 t15664)
(.stop 63 t15879 t15664))
(.left true 1471575927734375000000000000
(.stop 95 t15878 t15665)
(.stop 95 t15879 t15665))))
(.left true 1432124023437500000000000000
(.right false 428750000000000000000000000
(.left true 1393265380859375000000000000
(.left false 671875000000000000000000000
(.stop 95 t15831 t15664)
(.stop 255 t15832 t15664))
(.left false 671875000000000000000000000
(.stop 95 t15833 t15664)
(.stop 127 t15834 t15664)))
(.left true 1393265380859375000000000000
(.left false 671875000000000000000000000
(.stop 127 t15831 t15665)
(.right true 105000000000000000000000000
(.stop 95 t15832 t15710)
(.stop 47 t15832 t15709)))
(.left false 671875000000000000000000000
(.stop 127 t15833 t15665)
(.right true 105000000000000000000000000
(.stop 95 t15834 t15710)
(.stop 47 t15834 t15709)))))
(.right false 428750000000000000000000000
(.left true 1471575927734375000000000000
(.left false 671875000000000000000000000
(.stop 95 t15837 t15664)
(.stop 95 t15838 t15664))
(.stop 95 t15836 t15664))
(.left true 1471575927734375000000000000
(.left false 671875000000000000000000000
(.stop 95 t15837 t15665)
(.stop 127 t15838 t15665))
(.stop 95 t15836 t15665)))))
(.left false 656250000000000000000000000
(.left true 1593491210937500000000000000
(.right false 428750000000000000000000000
(.stop 63 t15839 t15664)
(.stop 63 t15839 t15665))
(.stop 63 t15840 t15502))
(.left true 1593491210937500000000000000
(.right false 428750000000000000000000000
(.stop 95 t15841 t15664)
(.stop 95 t15841 t15665))
(.stop 63 t15842 t15502))))
(.left true 1511621093750000000000000000
(.left false 656250000000000000000000000
(.left true 1432124023437500000000000000
(.right false 600250000000000000000000000
(.left true 1393265380859375000000000000
(.right true 105000000000000000000000000
(.stop 127 t15826 t15725)
(.stop 47 t15826 t15724))
(.left false 640625000000000000000000000
(.stop 95 t15876 t15577)
(.stop 95 t15877 t15577)))
(.right true 105000000000000000000000000
(.left true 1393265380859375000000000000
(.left false 640625000000000000000000000
(.stop 95 t15874 t15669)
(.stop 95 t15875 t15669))
(.stop 159 t15827 t15669))
(.stop 47 t15880 t15668)))
(.right false 600250000000000000000000000
(.left true 1471575927734375000000000000
(.stop 127 t15878 t15577)
(.stop 95 t15879 t15577))
(.left true 1471575927734375000000000000
(.right true 105000000000000000000000000
(.stop 95 t15878 t15669)
(.stop 47 t15878 t15668))
(.stop 95 t15879 t15578))))
(.left true 1432124023437500000000000000
(.right false 600250000000000000000000000
(.right true 105000000000000000000000000
(.left true 1393265380859375000000000000
(.left false 671875000000000000000000000
(.stop 95 t15831 t15725)
(.stop 127 t15832 t15725))
(.left false 671875000000000000000000000
(.stop 95 t15833 t15725)
(.stop 127 t15834 t15725)))
(.stop 47 t15881 t15724))
(.right true 105000000000000000000000000
(.left true 1393265380859375000000000000
(.left false 671875000000000000000000000
(.stop 127 t15831 t15669)
(.right true 61250000000000000000000000
(.stop 95 t15832 t15727)
(.stop 47 t15832 t15726)))
(.left false 671875000000000000000000000
(.stop 95 t15833 t15669)
(.right true 61250000000000000000000000
(.stop 95 t15834 t15727)
(.stop 47 t15834 t15726))))
(.stop 47 t15881 t15668)))
(.right false 600250000000000000000000000
(.left true 1471575927734375000000000000
(.left false 671875000000000000000000000
(.stop 95 t15837 t15577)
(.right true 105000000000000000000000000
(.stop 95 t15838 t15725)
(.stop 47 t15838 t15724)))
(.stop 127 t15836 t15577))
(.right true 105000000000000000000000000
(.left true 1471575927734375000000000000
(.left false 671875000000000000000000000
(.stop 95 t15837 t15669)
(.stop 95 t15838 t15669))
(.stop 95 t15836 t15669))
(.stop 47 t15882 t15668)))))
(.left false 656250000000000000000000000
(.left true 1593491210937500000000000000
(.right false 600250000000000000000000000
(.stop 63 t15839 t15577)
(.stop 95 t15839 t15578))
(.stop 63 t15840 t15503))
(.left true 1593491210937500000000000000
(.right false 600250000000000000000000000
(.stop 95 t15841 t15577)
(.stop 127 t15841 t15578))
(.stop 95 t15842 t15503)))))
(.right false 514500000000000000000000000
(.left true 1511621093750000000000000000
(.left false 718750000000000000000000000
(.left true 1432124023437500000000000000
(.right false 428750000000000000000000000
(.left true 1393265380859375000000000000
(.left false 703125000000000000000000000
(.right true 105000000000000000000000000
(.stop 127 t15843 t15718)
(.stop 47 t15843 t15717))
(.right true 105000000000000000000000000
(.stop 159 t15844 t15718)
(.stop 47 t15844 t15717)))
(.left false 703125000000000000000000000
(.right true 105000000000000000000000000
(.stop 127 t15845 t15718)
(.stop 47 t15845 t15717))
(.right true 105000000000000000000000000
(.stop 127 t15846 t15718)
(.stop 47 t15846 t15717))))
(.left true 1393265380859375000000000000
(.right true 105000000000000000000000000
(.left false 703125000000000000000000000
(.stop 127 t15843 t15710)
(.right true 61250000000000000000000000
(.stop 95 t15844 t15723)
(.stop 47 t15844 t15722)))
(.stop 47 t15883 t15709))
(.left false 703125000000000000000000000
(.right true 105000000000000000000000000
(.stop 127 t15845 t15710)
(.stop 47 t15845 t15709))
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t15846 t15723)
(.stop 47 t15846 t15722))
(.stop 47 t15846 t15709)))))
(.right false 428750000000000000000000000
(.left true 1471575927734375000000000000
(.left false 703125000000000000000000000
(.stop 127 t15847 t15664)
(.right true 105000000000000000000000000
(.stop 95 t15848 t15718)
(.stop 47 t15848 t15717)))
(.left false 703125000000000000000000000
(.stop 95 t15884 t15664)
(.stop 95 t15885 t15664)))
(.left true 1471575927734375000000000000
(.left false 703125000000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t15847 t15710)
(.stop 47 t15847 t15709))
(.right true 105000000000000000000000000
(.stop 127 t15848 t15710)
(.stop 47 t15848 t15709)))
(.left false 703125000000000000000000000
(.stop 95 t15884 t15665)
(.stop 95 t15885 t15665)))))
(.left true 1432124023437500000000000000
(.right false 428750000000000000000000000
(.left true 1393265380859375000000000000
(.left false 734375000000000000000000000
(.right true 105000000000000000000000000
(.right false 385875000000000000000000000
(.stop 127 t15850 t15886)
(.stop 127 t15850 t15887))
(.stop 47 t15850 t15717))
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t15851 t15889)
(.stop 47 t15851 t15888))
(.stop 47 t15851 t15717)))
(.left false 734375000000000000000000000
(.right true 105000000000000000000000000
(.right false 385875000000000000000000000
(.stop 95 t15852 t15886)
(.stop 127 t15852 t15887))
(.stop 47 t15852 t15717))
(.right true 105000000000000000000000000
(.right false 385875000000000000000000000
(.stop 127 t15853 t15886)
(.stop 127 t15853 t15887))
(.stop 47 t15853 t15717))))
(.right true 105000000000000000000000000
(.left true 1393265380859375000000000000
(.left false 734375000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t15850 t15723)
(.stop 47 t15850 t15722))
(.right true 61250000000000000000000000
(.stop 127 t15851 t15723)
(.stop 47 t15851 t15722)))
(.left false 734375000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t15852 t15723)
(.stop 47 t15852 t15722))
(.right true 61250000000000000000000000
(.stop 95 t15853 t15723)
(.stop 47 t15853 t15722))))
(.stop 47 t15890 t15709)))
(.right false 428750000000000000000000000
(.left true 1471575927734375000000000000
(.left false 734375000000000000000000000
(.right true 105000000000000000000000000
(.stop 127 t15854 t15718)
(.stop 47 t15854 t15717))
(.right true 105000000000000000000000000
(.stop 159 t15855 t15718)
(.stop 47 t15855 t15717)))
(.left false 734375000000000000000000000
(.stop 127 t15857 t15664)
(.stop 159 t15858 t15664)))
(.left true 1471575927734375000000000000
(.left false 734375000000000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t15854 t15723)
(.stop 47 t15854 t15722))
(.stop 47 t15854 t15709))
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t15855 t15723)
(.stop 47 t15855 t15722))
(.stop 47 t15855 t15709)))
(.left false 734375000000000000000000000
(.stop 255 t15857 t15665)
(.right true 105000000000000000000000000
(.stop 95 t15858 t15710)
(.stop 47 t15858 t15709)))))))
(.left false 718750000000000000000000000
(.left true 1593491210937500000000000000
(.right false 428750000000000000000000000
(.left true 1552259521484375000000000000
(.stop 95 t15891 t15664)
(.stop 63 t15892 t15664))
(.left true 1552259521484375000000000000
(.stop 95 t15891 t15665)
(.stop 63 t15892 t15665)))
(.stop 95 t15864 t15502))
(.left true 1593491210937500000000000000
(.right false 428750000000000000000000000
(.left true 1552259521484375000000000000
(.stop 127 t15866 t15664)
(.stop 95 t15867 t15664))
(.left true 1552259521484375000000000000
(.left false 734375000000000000000000000
(.stop 95 t15893 t15665)
(.stop 95 t15894 t15665))
(.stop 95 t15867 t15665)))
(.right false 428750000000000000000000000
(.stop 63 t15868 t15664)
(.stop 63 t15868 t15665)))))
(.left true 1511621093750000000000000000
(.left false 718750000000000000000000000
(.left true 1432124023437500000000000000
(.right false 600250000000000000000000000
(.right true 105000000000000000000000000
(.left true 1393265380859375000000000000
(.left false 703125000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t15843 t15729)
(.stop 47 t15843 t15728))
(.right true 61250000000000000000000000
(.stop 95 t15844 t15729)
(.stop 47 t15844 t15728)))
(.left false 703125000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t15845 t15729)
(.stop 47 t15845 t15728))
(.right true 61250000000000000000000000
(.stop 95 t15846 t15729)
(.stop 47 t15846 t15728))))
(.stop 47 t15895 t15724))
(.right true 105000000000000000000000000
(.left true 1393265380859375000000000000
(.left false 703125000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t15843 t15727)
(.stop 47 t15843 t15726))
(.right true 61250000000000000000000000
(.stop 127 t15844 t15727)
(.stop 47 t15844 t15726)))
(.left false 703125000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t15845 t15727)
(.stop 47 t15845 t15726))
(.right true 61250000000000000000000000
(.stop 95 t15846 t15727)
(.stop 47 t15846 t15726))))
(.stop 47 t15895 t15668)))
(.right false 600250000000000000000000000
(.left true 1471575927734375000000000000
(.right true 105000000000000000000000000
(.left false 703125000000000000000000000
(.stop 127 t15847 t15725)
(.stop 191 t15848 t15725))
(.stop 47 t15896 t15724))
(.left false 703125000000000000000000000
(.stop 95 t15884 t15577)
(.stop 191 t15885 t15577)))
(.right true 105000000000000000000000000
(.left true 1471575927734375000000000000
(.left false 703125000000000000000000000
(.stop 127 t15847 t15669)
(.right true 61250000000000000000000000
(.stop 95 t15848 t15727)
(.stop 47 t15848 t15726)))
(.left false 703125000000000000000000000
(.stop 95 t15884 t15669)
(.stop 95 t15885 t15669)))
(.stop 47 t15897 t15668))))
(.left true 1432124023437500000000000000
(.right false 600250000000000000000000000
(.right true 105000000000000000000000000
(.left true 1393265380859375000000000000
(.left false 734375000000000000000000000
(.right true 61250000000000000000000000
(.stop 127 t15850 t15729)
(.stop 47 t15850 t15728))
(.right true 61250000000000000000000000
(.stop 127 t15851 t15729)
(.stop 47 t15851 t15728)))
(.left false 734375000000000000000000000
(.right true 61250000000000000000000000
(.stop 127 t15852 t15729)
(.stop 47 t15852 t15728))
(.right true 61250000000000000000000000
(.stop 127 t15853 t15729)
(.stop 47 t15853 t15728))))
(.stop 47 t15890 t15724))
(.right true 105000000000000000000000000
(.left true 1393265380859375000000000000
(.left false 734375000000000000000000000
(.right true 61250000000000000000000000
(.stop 127 t15850 t15727)
(.stop 47 t15850 t15726))
(.right true 61250000000000000000000000
(.stop 127 t15851 t15727)
(.stop 47 t15851 t15726)))
(.left false 734375000000000000000000000
(.right true 61250000000000000000000000
(.stop 127 t15852 t15727)
(.stop 47 t15852 t15726))
(.right true 61250000000000000000000000
(.stop 127 t15853 t15727)
(.stop 47 t15853 t15726))))
(.stop 47 t15890 t15668)))
(.right false 600250000000000000000000000
(.right true 105000000000000000000000000
(.left true 1471575927734375000000000000
(.left false 734375000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t15854 t15729)
(.stop 47 t15854 t15728))
(.right true 61250000000000000000000000
(.stop 95 t15855 t15729)
(.stop 47 t15855 t15728)))
(.left false 734375000000000000000000000
(.stop 95 t15857 t15725)
(.stop 127 t15858 t15725)))
(.stop 47 t15898 t15724))
(.right true 105000000000000000000000000
(.left true 1471575927734375000000000000
(.left false 734375000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t15854 t15727)
(.stop 47 t15854 t15726))
(.right true 61250000000000000000000000
(.stop 127 t15855 t15727)
(.stop 47 t15855 t15726)))
(.left false 734375000000000000000000000
(.stop 127 t15857 t15669)
(.stop 159 t15858 t15669)))
(.stop 47 t15898 t15668)))))
(.left false 718750000000000000000000000
(.left true 1593491210937500000000000000
(.right false 600250000000000000000000000
(.left true 1552259521484375000000000000
(.stop 95 t15891 t15577)
(.stop 95 t15892 t15577))
(.left true 1552259521484375000000000000
(.stop 159 t15891 t15578)
(.stop 95 t15892 t15578)))
(.right false 600250000000000000000000000
(.stop 63 t15864 t15577)
(.stop 63 t15864 t15578)))
(.left true 1593491210937500000000000000
(.right false 600250000000000000000000000
(.left true 1552259521484375000000000000
(.left false 734375000000000000000000000
(.stop 95 t15893 t15577)
(.stop 95 t15894 t15577))
(.stop 95 t15867 t15577))
(.right true 105000000000000000000000000
(.left true 1552259521484375000000000000
(.stop 127 t15866 t15669)
(.stop 95 t15867 t15669))
(.stop 47 t15865 t15668)))
(.right false 600250000000000000000000000
(.stop 95 t15868 t15577)
(.stop 95 t15868 t15578)))))))
(.left false 687500000000000000000000000
(.left true 1853339843750000000000000000
(.right false 514500000000000000000000000
(.left false 656250000000000000000000000
(.stop 47 t15899 t15502)
(.stop 47 t15900 t15502))
(.left false 656250000000000000000000000
(.stop 47 t15899 t15503)
(.stop 63 t15900 t15503)))
(.right false 514500000000000000000000000
(.stop 47 t15870 t15502)
(.stop 47 t15870 t15503)))
(.left true 1853339843750000000000000000
(.right false 514500000000000000000000000
(.left false 718750000000000000000000000
(.stop 63 t15871 t15502)
(.stop 95 t15872 t15502))
(.left false 718750000000000000000000000
(.stop 95 t15871 t15503)
(.left true 1764350585937500000000000000
(.stop 63 t15901 t15503)
(.stop 47 t15902 t15503))))
(.right false 514500000000000000000000000
(.stop 47 t15873 t15502)
(.stop 47 t15873 t15503)))))))
(.left false 625000000000000000000000000
(.left true 2437109375000000000000000000
(.right false 343000000000000000000000000
(.left false 562500000000000000000000000
(.stop 31 t15903 t15498)
(.stop 31 t15904 t15498))
(.left false 562500000000000000000000000
(.stop 47 t15903 t15527)
(.stop 47 t15904 t15527)))
(.right false 343000000000000000000000000
(.stop 23 t15905 t15498)
(.stop 31 t15905 t15527)))
(.left true 2437109375000000000000000000
(.right false 343000000000000000000000000
(.left false 687500000000000000000000000
(.stop 47 t15906 t15498)
(.stop 47 t15907 t15498))
(.left false 687500000000000000000000000
(.left true 2233027343750000000000000000
(.stop 31 t15908 t15527)
(.stop 31 t15909 t15527))
(.left true 2233027343750000000000000000
(.stop 47 t15910 t15527)
(.stop 31 t15911 t15527))))
(.right false 343000000000000000000000000
(.stop 31 t15912 t15498)
(.stop 63 t15912 t15527)))))
(.left true 3860937500000000000000000000
(.left false 625000000000000000000000000
(.left true 3348359375000000000000000000
(.stop 23 t15913 t15588)
(.stop 23 t15914 t15588))
(.left true 3348359375000000000000000000
(.right false 343000000000000000000000000
(.stop 23 t15915 t15498)
(.stop 23 t15915 t15527))
(.stop 23 t15916 t15588)))
(.left false 625000000000000000000000000
(.left true 4411484375000000000000000000
(.stop 15 t15917 t15588)
(.stop 15 t15918 t15588))
(.left true 4411484375000000000000000000
(.stop 15 t15919 t15588)
(.stop 15 t15920 t15588)))))
(.left true 2873750000000000000000000000
(.left true 2038437500000000000000000000
(.left false 875000000000000000000000000
(.right false 343000000000000000000000000
(.left true 1677734375000000000000000000
(.left false 812500000000000000000000000
(.left true 1511621093750000000000000000
(.right false 171500000000000000000000000
(.left false 781250000000000000000000000
(.left true 1432124023437500000000000000
(.right false 85750000000000000000000000
(.left true 1393265380859375000000000000
(.left false 765625000000000000000000000
(.stop 95 t15921 t15658)
(.stop 95 t15922 t15658))
(.left false 765625000000000000000000000
(.stop 95 t15923 t15658)
(.stop 95 t15924 t15658)))
(.left true 1393265380859375000000000000
(.left false 765625000000000000000000000
(.stop 127 t15921 t15659)
(.stop 127 t15922 t15659))
(.left false 765625000000000000000000000
(.stop 127 t15923 t15659)
(.stop 127 t15924 t15659))))
(.right false 85750000000000000000000000
(.left true 1471575927734375000000000000
(.left false 765625000000000000000000000
(.stop 95 t15925 t15658)
(.stop 95 t15926 t15658))
(.left false 765625000000000000000000000
(.stop 95 t15927 t15658)
(.stop 95 t15928 t15658)))
(.left true 1471575927734375000000000000
(.left false 765625000000000000000000000
(.stop 127 t15925 t15659)
(.stop 127 t15926 t15659))
(.left false 765625000000000000000000000
(.stop 95 t15927 t15659)
(.stop 95 t15928 t15659)))))
(.left true 1432124023437500000000000000
(.right false 85750000000000000000000000
(.left true 1393265380859375000000000000
(.left false 796875000000000000000000000
(.stop 95 t15929 t15658)
(.stop 95 t15930 t15658))
(.left false 796875000000000000000000000
(.stop 95 t15931 t15658)
(.stop 95 t15932 t15658)))
(.left true 1393265380859375000000000000
(.left false 796875000000000000000000000
(.stop 127 t15929 t15659)
(.stop 95 t15930 t15659))
(.left false 796875000000000000000000000
(.stop 127 t15931 t15659)
(.stop 127 t15932 t15659))))
(.right false 85750000000000000000000000
(.left false 796875000000000000000000000
(.left true 1471575927734375000000000000
(.stop 95 t15933 t15658)
(.stop 95 t15934 t15658))
(.left true 1471575927734375000000000000
(.stop 95 t15935 t15658)
(.stop 95 t15936 t15658)))
(.left false 796875000000000000000000000
(.left true 1471575927734375000000000000
(.stop 127 t15933 t15659)
(.stop 95 t15934 t15659))
(.left true 1471575927734375000000000000
(.stop 95 t15935 t15659)
(.stop 95 t15936 t15659))))))
(.left false 781250000000000000000000000
(.left true 1432124023437500000000000000
(.right false 257250000000000000000000000
(.left true 1393265380859375000000000000
(.left false 765625000000000000000000000
(.right false 214375000000000000000000000
(.stop 95 t15921 t15861)
(.stop 127 t15921 t15862))
(.right false 214375000000000000000000000
(.stop 95 t15922 t15861)
(.stop 127 t15922 t15862)))
(.left false 765625000000000000000000000
(.right false 214375000000000000000000000
(.stop 95 t15923 t15861)
(.stop 127 t15923 t15862))
(.right false 214375000000000000000000000
(.stop 95 t15924 t15861)
(.stop 127 t15924 t15862))))
(.left true 1393265380859375000000000000
(.left false 765625000000000000000000000
(.right true 105000000000000000000000000
(.stop 191 t15921 t15704)
(.stop 47 t15921 t15703))
(.right true 105000000000000000000000000
(.stop 159 t15922 t15704)
(.stop 47 t15922 t15703)))
(.left false 765625000000000000000000000
(.right true 105000000000000000000000000
(.stop 159 t15923 t15704)
(.stop 47 t15923 t15703))
(.right true 105000000000000000000000000
(.stop 159 t15924 t15704)
(.stop 47 t15924 t15703)))))
(.right false 257250000000000000000000000
(.left true 1471575927734375000000000000
(.left false 765625000000000000000000000
(.right false 214375000000000000000000000
(.stop 95 t15925 t15861)
(.stop 95 t15925 t15862))
(.right false 214375000000000000000000000
(.stop 95 t15926 t15861)
(.stop 127 t15926 t15862)))
(.left false 765625000000000000000000000
(.stop 95 t15927 t15660)
(.stop 95 t15928 t15660)))
(.left true 1471575927734375000000000000
(.left false 765625000000000000000000000
(.right true 105000000000000000000000000
(.stop 127 t15925 t15704)
(.stop 47 t15925 t15703))
(.right true 105000000000000000000000000
(.stop 127 t15926 t15704)
(.stop 47 t15926 t15703)))
(.left false 765625000000000000000000000
(.stop 127 t15927 t15661)
(.stop 127 t15928 t15661)))))
(.left true 1432124023437500000000000000
(.right false 257250000000000000000000000
(.left true 1393265380859375000000000000
(.left false 796875000000000000000000000
(.right false 214375000000000000000000000
(.stop 95 t15929 t15861)
(.stop 127 t15929 t15862))
(.stop 159 t15930 t15660))
(.left false 796875000000000000000000000
(.right false 214375000000000000000000000
(.stop 95 t15931 t15861)
(.stop 127 t15931 t15862))
(.right false 214375000000000000000000000
(.stop 95 t15932 t15861)
(.stop 127 t15932 t15862))))
(.left true 1393265380859375000000000000
(.left false 796875000000000000000000000
(.right true 105000000000000000000000000
(.stop 127 t15929 t15704)
(.stop 47 t15929 t15703))
(.right true 105000000000000000000000000
(.stop 127 t15930 t15704)
(.stop 47 t15930 t15703)))
(.left false 796875000000000000000000000
(.right true 105000000000000000000000000
(.stop 127 t15931 t15704)
(.stop 47 t15931 t15703))
(.right true 105000000000000000000000000
(.stop 127 t15932 t15704)
(.stop 47 t15932 t15703)))))
(.right false 257250000000000000000000000
(.left false 796875000000000000000000000
(.left true 1471575927734375000000000000
(.right false 214375000000000000000000000
(.stop 95 t15933 t15861)
(.stop 127 t15933 t15862))
(.stop 127 t15934 t15660))
(.left true 1471575927734375000000000000
(.right false 214375000000000000000000000
(.stop 95 t15935 t15861)
(.stop 95 t15935 t15862))
(.stop 127 t15936 t15660)))
(.left false 796875000000000000000000000
(.left true 1471575927734375000000000000
(.right true 105000000000000000000000000
(.stop 127 t15933 t15704)
(.stop 47 t15933 t15703))
(.stop 191 t15934 t15661))
(.left true 1471575927734375000000000000
(.right true 105000000000000000000000000
(.stop 127 t15935 t15704)
(.stop 47 t15935 t15703))
(.stop 191 t15936 t15661)))))))
(.right false 171500000000000000000000000
(.left false 781250000000000000000000000
(.left true 1593491210937500000000000000
(.right false 85750000000000000000000000
(.left false 765625000000000000000000000
(.stop 95 t15937 t15658)
(.stop 95 t15938 t15658))
(.left false 765625000000000000000000000
(.stop 95 t15937 t15659)
(.stop 95 t15938 t15659)))
(.stop 95 t15939 t15500))
(.left true 1593491210937500000000000000
(.right false 85750000000000000000000000
(.left false 796875000000000000000000000
(.stop 95 t15940 t15658)
(.stop 95 t15941 t15658))
(.left false 796875000000000000000000000
(.stop 95 t15940 t15659)
(.stop 95 t15941 t15659)))
(.stop 95 t15942 t15500)))
(.left false 781250000000000000000000000
(.left true 1593491210937500000000000000
(.right false 257250000000000000000000000
(.left false 765625000000000000000000000
(.stop 95 t15937 t15660)
(.stop 95 t15938 t15660))
(.left false 765625000000000000000000000
(.stop 127 t15937 t15661)
(.stop 159 t15938 t15661)))
(.stop 127 t15939 t15501))
(.left true 1593491210937500000000000000
(.right false 257250000000000000000000000
(.left false 796875000000000000000000000
(.stop 127 t15940 t15660)
(.stop 127 t15941 t15660))
(.left false 796875000000000000000000000
(.left true 1552259521484375000000000000
(.stop 95 t15943 t15661)
(.stop 95 t15944 t15661))
(.left true 1552259521484375000000000000
(.stop 95 t15945 t15661)
(.stop 95 t15946 t15661))))
(.right false 257250000000000000000000000
(.stop 95 t15942 t15660)
(.stop 95 t15942 t15661))))))
(.left true 1511621093750000000000000000
(.right false 171500000000000000000000000
(.left false 843750000000000000000000000
(.left true 1432124023437500000000000000
(.right false 85750000000000000000000000
(.left false 828125000000000000000000000
(.left true 1393265380859375000000000000
(.stop 95 t15947 t15658)
(.stop 95 t15948 t15658))
(.stop 127 t15949 t15658))
(.left false 828125000000000000000000000
(.left true 1393265380859375000000000000
(.stop 95 t15947 t15659)
(.stop 95 t15948 t15659))
(.left true 1393265380859375000000000000
(.stop 95 t15950 t15659)
(.stop 95 t15951 t15659))))
(.right false 85750000000000000000000000
(.left false 828125000000000000000000000
(.left true 1471575927734375000000000000
(.stop 95 t15952 t15658)
(.stop 95 t15953 t15658))
(.stop 127 t15954 t15658))
(.left false 828125000000000000000000000
(.left true 1471575927734375000000000000
(.stop 95 t15952 t15659)
(.stop 95 t15953 t15659))
(.left true 1471575927734375000000000000
(.stop 95 t15955 t15659)
(.stop 95 t15956 t15659)))))
(.left true 1432124023437500000000000000
(.right false 85750000000000000000000000
(.left false 859375000000000000000000000
(.stop 95 t15957 t15658)
(.stop 95 t15958 t15658))
(.left false 859375000000000000000000000
(.stop 127 t15957 t15659)
(.stop 127 t15958 t15659)))
(.right false 85750000000000000000000000
(.left false 859375000000000000000000000
(.stop 95 t15959 t15658)
(.stop 95 t15960 t15658))
(.left false 859375000000000000000000000
(.stop 127 t15959 t15659)
(.stop 95 t15960 t15659)))))
(.left false 843750000000000000000000000
(.left true 1432124023437500000000000000
(.right false 257250000000000000000000000
(.left false 828125000000000000000000000
(.left true 1393265380859375000000000000
(.stop 127 t15947 t15660)
(.stop 159 t15948 t15660))
(.left true 1393265380859375000000000000
(.stop 127 t15950 t15660)
(.stop 127 t15951 t15660)))
(.left true 1393265380859375000000000000
(.left false 828125000000000000000000000
(.right true 105000000000000000000000000
(.stop 127 t15947 t15704)
(.stop 47 t15947 t15703))
(.stop 159 t15950 t15661))
(.left false 828125000000000000000000000
(.right true 105000000000000000000000000
(.stop 127 t15948 t15704)
(.stop 47 t15948 t15703))
(.right true 105000000000000000000000000
(.stop 127 t15951 t15704)
(.stop 47 t15951 t15703)))))
(.right false 257250000000000000000000000
(.left false 828125000000000000000000000
(.left true 1471575927734375000000000000
(.stop 127 t15952 t15660)
(.stop 95 t15953 t15660))
(.left true 1471575927734375000000000000
(.stop 127 t15955 t15660)
(.stop 95 t15956 t15660)))
(.left false 828125000000000000000000000
(.left true 1471575927734375000000000000
(.right true 105000000000000000000000000
(.stop 127 t15952 t15704)
(.stop 47 t15952 t15703))
(.stop 159 t15953 t15661))
(.left true 1471575927734375000000000000
(.stop 255 t15955 t15661)
(.stop 127 t15956 t15661)))))
(.left true 1432124023437500000000000000
(.right false 257250000000000000000000000
(.left false 859375000000000000000000000
(.left true 1393265380859375000000000000
(.stop 95 t15961 t15660)
(.stop 127 t15962 t15660))
(.left true 1393265380859375000000000000
(.stop 95 t15963 t15660)
(.stop 95 t15964 t15660)))
(.right true 105000000000000000000000000
(.left false 859375000000000000000000000
(.stop 191 t15957 t15704)
(.stop 127 t15958 t15704))
(.stop 63 t15965 t15703)))
(.right false 257250000000000000000000000
(.left false 859375000000000000000000000
(.left true 1471575927734375000000000000
(.stop 95 t15966 t15660)
(.stop 95 t15967 t15660))
(.stop 127 t15960 t15660))
(.left false 859375000000000000000000000
(.left true 1471575927734375000000000000
(.stop 127 t15966 t15661)
(.stop 127 t15967 t15661))
(.left true 1471575927734375000000000000
(.stop 127 t15968 t15661)
(.stop 127 t15969 t15661)))))))
(.right false 171500000000000000000000000
(.left false 843750000000000000000000000
(.left true 1593491210937500000000000000
(.right false 85750000000000000000000000
(.left false 828125000000000000000000000
(.stop 95 t15970 t15658)
(.stop 95 t15971 t15658))
(.left false 828125000000000000000000000
(.stop 95 t15970 t15659)
(.stop 95 t15971 t15659)))
(.stop 95 t15972 t15500))
(.left true 1593491210937500000000000000
(.right false 85750000000000000000000000
(.left false 859375000000000000000000000
(.stop 95 t15973 t15658)
(.stop 95 t15974 t15658))
(.left false 859375000000000000000000000
(.stop 95 t15973 t15659)
(.stop 95 t15974 t15659)))
(.stop 95 t15975 t15500)))
(.left false 843750000000000000000000000
(.left true 1593491210937500000000000000
(.right false 257250000000000000000000000
(.left false 828125000000000000000000000
(.stop 127 t15970 t15660)
(.stop 127 t15971 t15660))
(.left false 828125000000000000000000000
(.left true 1552259521484375000000000000
(.stop 95 t15976 t15661)
(.stop 95 t15977 t15661))
(.left true 1552259521484375000000000000
(.stop 95 t15978 t15661)
(.stop 95 t15979 t15661))))
(.right false 257250000000000000000000000
(.stop 95 t15972 t15660)
(.stop 95 t15972 t15661)))
(.left true 1593491210937500000000000000
(.right false 257250000000000000000000000
(.left false 859375000000000000000000000
(.stop 127 t15973 t15660)
(.stop 95 t15974 t15660))
(.left false 859375000000000000000000000
(.stop 255 t15973 t15661)
(.stop 127 t15974 t15661)))
(.right false 257250000000000000000000000
(.stop 95 t15975 t15660)
(.stop 95 t15975 t15661)))))))
(.left false 812500000000000000000000000
(.left true 1853339843750000000000000000
(.right false 171500000000000000000000000
(.left false 781250000000000000000000000
(.stop 63 t15980 t15500)
(.stop 95 t15981 t15500))
(.left false 781250000000000000000000000
(.stop 95 t15980 t15501)
(.left true 1764350585937500000000000000
(.stop 63 t15982 t15501)
(.stop 47 t15983 t15501))))
(.stop 63 t15984 t15498))
(.left true 1853339843750000000000000000
(.right false 171500000000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t15985 t15500)
(.stop 127 t15986 t15500))
(.left false 843750000000000000000000000
(.left true 1764350585937500000000000000
(.stop 63 t15987 t15501)
(.stop 47 t15988 t15501))
(.left true 1764350585937500000000000000
(.stop 63 t15989 t15501)
(.stop 47 t15990 t15501))))
(.right false 171500000000000000000000000
(.stop 47 t15991 t15500)
(.stop 63 t15991 t15501)))))
(.left true 1677734375000000000000000000
(.left false 812500000000000000000000000
(.right false 514500000000000000000000000
(.left true 1511621093750000000000000000
(.left false 781250000000000000000000000
(.left true 1432124023437500000000000000
(.right false 428750000000000000000000000
(.left true 1393265380859375000000000000
(.right true 105000000000000000000000000
(.left false 765625000000000000000000000
(.right true 61250000000000000000000000
(.stop 127 t15921 t15889)
(.stop 63 t15921 t15888))
(.right true 61250000000000000000000000
(.stop 127 t15922 t15889)
(.stop 63 t15922 t15888)))
(.stop 47 t15992 t15717))
(.left false 765625000000000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t15923 t15889)
(.stop 47 t15923 t15888))
(.stop 47 t15923 t15717))
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t15924 t15889)
(.stop 47 t15924 t15888))
(.stop 47 t15924 t15717))))
(.right true 105000000000000000000000000
(.left true 1393265380859375000000000000
(.left false 765625000000000000000000000
(.right true 61250000000000000000000000
(.stop 127 t15921 t15723)
(.stop 47 t15921 t15722))
(.right true 61250000000000000000000000
(.stop 127 t15922 t15723)
(.stop 47 t15922 t15722)))
(.left false 765625000000000000000000000
(.right true 61250000000000000000000000
(.stop 127 t15923 t15723)
(.stop 47 t15923 t15722))
(.right true 61250000000000000000000000
(.stop 127 t15924 t15723)
(.stop 47 t15924 t15722))))
(.stop 47 t15993 t15709)))
(.right false 428750000000000000000000000
(.left true 1471575927734375000000000000
(.left false 765625000000000000000000000
(.right true 105000000000000000000000000
(.right false 385875000000000000000000000
(.stop 127 t15925 t15886)
(.stop 127 t15925 t15887))
(.stop 47 t15925 t15717))
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t15926 t15889)
(.stop 47 t15926 t15888))
(.stop 47 t15926 t15717)))
(.left false 765625000000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t15927 t15718)
(.stop 47 t15927 t15717))
(.right true 105000000000000000000000000
(.stop 95 t15928 t15718)
(.stop 47 t15928 t15717))))
(.left true 1471575927734375000000000000
(.right true 105000000000000000000000000
(.left false 765625000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t15925 t15723)
(.stop 47 t15925 t15722))
(.right true 61250000000000000000000000
(.stop 95 t15926 t15723)
(.stop 47 t15926 t15722)))
(.stop 47 t15994 t15709))
(.left false 765625000000000000000000000
(.right true 105000000000000000000000000
(.stop 127 t15927 t15710)
(.stop 47 t15927 t15709))
(.right true 105000000000000000000000000
(.stop 127 t15928 t15710)
(.stop 47 t15928 t15709))))))
(.left true 1432124023437500000000000000
(.right false 428750000000000000000000000
(.right true 105000000000000000000000000
(.left true 1393265380859375000000000000
(.left false 796875000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t15929 t15889)
(.stop 63 t15929 t15888))
(.stop 127 t15930 t15718))
(.left false 796875000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t15931 t15889)
(.stop 63 t15931 t15888))
(.stop 159 t15932 t15718)))
(.stop 47 t15995 t15717))
(.right true 105000000000000000000000000
(.left true 1393265380859375000000000000
(.left false 796875000000000000000000000
(.right true 61250000000000000000000000
(.stop 127 t15929 t15723)
(.stop 47 t15929 t15722))
(.right true 61250000000000000000000000
(.stop 95 t15930 t15723)
(.stop 47 t15930 t15722)))
(.left false 796875000000000000000000000
(.right true 61250000000000000000000000
(.stop 127 t15931 t15723)
(.stop 47 t15931 t15722))
(.right true 61250000000000000000000000
(.stop 95 t15932 t15723)
(.stop 47 t15932 t15722))))
(.stop 47 t15995 t15709)))
(.right false 428750000000000000000000000
(.left true 1471575927734375000000000000
(.left false 796875000000000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t15933 t15889)
(.stop 47 t15933 t15888))
(.stop 47 t15933 t15717))
(.right true 105000000000000000000000000
(.stop 159 t15935 t15718)
(.stop 47 t15935 t15717)))
(.left false 796875000000000000000000000
(.right true 105000000000000000000000000
(.stop 127 t15934 t15718)
(.stop 47 t15934 t15717))
(.right true 105000000000000000000000000
(.stop 127 t15936 t15718)
(.stop 47 t15936 t15717))))
(.right true 105000000000000000000000000
(.left false 796875000000000000000000000
(.left true 1471575927734375000000000000
(.right true 61250000000000000000000000
(.stop 95 t15933 t15723)
(.stop 47 t15933 t15722))
(.stop 127 t15934 t15710))
(.left true 1471575927734375000000000000
(.right true 61250000000000000000000000
(.stop 95 t15935 t15723)
(.stop 47 t15935 t15722))
(.stop 127 t15936 t15710)))
(.stop 47 t15996 t15709)))))
(.left false 781250000000000000000000000
(.left true 1593491210937500000000000000
(.right false 428750000000000000000000000
(.left true 1552259521484375000000000000
(.left false 765625000000000000000000000
(.stop 95 t15997 t15664)
(.stop 95 t15998 t15664))
(.stop 95 t15999 t15664))
(.left true 1552259521484375000000000000
(.left false 765625000000000000000000000
(.stop 95 t15997 t15665)
(.stop 127 t15998 t15665))
(.stop 95 t15999 t15665)))
(.right false 428750000000000000000000000
(.stop 95 t15939 t15664)
(.stop 95 t15939 t15665)))
(.left true 1593491210937500000000000000
(.right false 428750000000000000000000000
(.left false 796875000000000000000000000
(.left true 1552259521484375000000000000
(.stop 95 t15943 t15664)
(.stop 95 t15944 t15664))
(.left true 1552259521484375000000000000
(.stop 95 t15945 t15664)
(.stop 95 t15946 t15664)))
(.left false 796875000000000000000000000
(.left true 1552259521484375000000000000
(.stop 127 t15943 t15665)
(.stop 95 t15944 t15665))
(.left true 1552259521484375000000000000
(.stop 127 t15945 t15665)
(.stop 95 t15946 t15665))))
(.right false 428750000000000000000000000
(.stop 95 t15942 t15664)
(.stop 95 t15942 t15665)))))
(.left true 1511621093750000000000000000
(.left false 781250000000000000000000000
(.left true 1432124023437500000000000000
(.right false 600250000000000000000000000
(.right true 105000000000000000000000000
(.left true 1393265380859375000000000000
(.left false 765625000000000000000000000
(.right true 61250000000000000000000000
(.stop 127 t15921 t15729)
(.stop 47 t15921 t15728))
(.right true 61250000000000000000000000
(.stop 127 t15922 t15729)
(.stop 47 t15922 t15728)))
(.left false 765625000000000000000000000
(.right true 61250000000000000000000000
(.stop 127 t15923 t15729)
(.stop 47 t15923 t15728))
(.right true 61250000000000000000000000
(.stop 127 t15924 t15729)
(.stop 47 t15924 t15728))))
(.stop 47 t15993 t15724))
(.right true 105000000000000000000000000
(.left true 1393265380859375000000000000
(.left false 765625000000000000000000000
(.right true 61250000000000000000000000
(.stop 127 t15921 t15727)
(.stop 47 t15921 t15726))
(.right true 61250000000000000000000000
(.stop 127 t15922 t15727)
(.stop 47 t15922 t15726)))
(.left false 765625000000000000000000000
(.right true 61250000000000000000000000
(.stop 127 t15923 t15727)
(.stop 47 t15923 t15726))
(.right true 61250000000000000000000000
(.stop 127 t15924 t15727)
(.stop 47 t15924 t15726))))
(.stop 47 t15993 t15668)))
(.right false 600250000000000000000000000
(.right true 105000000000000000000000000
(.left true 1471575927734375000000000000
(.left false 765625000000000000000000000
(.right true 61250000000000000000000000
(.stop 127 t15925 t15729)
(.stop 47 t15925 t15728))
(.right true 61250000000000000000000000
(.stop 127 t15926 t15729)
(.stop 47 t15926 t15728)))
(.left false 765625000000000000000000000
(.stop 127 t15927 t15725)
(.stop 159 t15928 t15725)))
(.stop 47 t16000 t15724))
(.right true 105000000000000000000000000
(.left true 1471575927734375000000000000
(.left false 765625000000000000000000000
(.right true 61250000000000000000000000
(.stop 127 t15925 t15727)
(.stop 47 t15925 t15726))
(.right true 61250000000000000000000000
(.stop 127 t15926 t15727)
(.stop 47 t15926 t15726)))
(.left false 765625000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t15927 t15727)
(.stop 47 t15927 t15726))
(.right true 61250000000000000000000000
(.stop 95 t15928 t15727)
(.stop 47 t15928 t15726))))
(.stop 47 t16000 t15668))))
(.left true 1432124023437500000000000000
(.right false 600250000000000000000000000
(.right true 105000000000000000000000000
(.left true 1393265380859375000000000000
(.left false 796875000000000000000000000
(.right true 61250000000000000000000000
(.stop 127 t15929 t15729)
(.stop 47 t15929 t15728))
(.right true 61250000000000000000000000
(.stop 95 t15930 t15729)
(.stop 47 t15930 t15728)))
(.left false 796875000000000000000000000
(.right true 61250000000000000000000000
(.stop 127 t15931 t15729)
(.stop 47 t15931 t15728))
(.right true 61250000000000000000000000
(.stop 127 t15932 t15729)
(.stop 47 t15932 t15728))))
(.stop 47 t15995 t15724))
(.right true 105000000000000000000000000
(.left true 1393265380859375000000000000
(.left false 796875000000000000000000000
(.right true 61250000000000000000000000
(.stop 127 t15929 t15727)
(.stop 47 t15929 t15726))
(.right true 61250000000000000000000000
(.stop 127 t15930 t15727)
(.stop 47 t15930 t15726)))
(.left false 796875000000000000000000000
(.right true 61250000000000000000000000
(.stop 127 t15931 t15727)
(.stop 47 t15931 t15726))
(.right true 61250000000000000000000000
(.stop 127 t15932 t15727)
(.stop 47 t15932 t15726))))
(.stop 47 t15995 t15668)))
(.right false 600250000000000000000000000
(.right true 105000000000000000000000000
(.left true 1471575927734375000000000000
(.left false 796875000000000000000000000
(.right true 61250000000000000000000000
(.stop 127 t15933 t15729)
(.stop 47 t15933 t15728))
(.right true 61250000000000000000000000
(.stop 127 t15935 t15729)
(.stop 47 t15935 t15728)))
(.left false 796875000000000000000000000
(.stop 191 t15934 t15725)
(.stop 159 t15936 t15725)))
(.stop 47 t15996 t15724))
(.right true 105000000000000000000000000
(.left true 1471575927734375000000000000
(.left false 796875000000000000000000000
(.right true 61250000000000000000000000
(.stop 127 t15933 t15727)
(.stop 47 t15933 t15726))
(.right true 61250000000000000000000000
(.stop 127 t15935 t15727)
(.stop 47 t15935 t15726)))
(.left false 796875000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t15934 t15727)
(.stop 47 t15934 t15726))
(.right true 61250000000000000000000000
(.stop 95 t15936 t15727)
(.stop 47 t15936 t15726))))
(.stop 47 t15996 t15668)))))
(.left false 781250000000000000000000000
(.left true 1593491210937500000000000000
(.right false 600250000000000000000000000
(.left true 1552259521484375000000000000
(.right true 105000000000000000000000000
(.stop 159 t16001 t15725)
(.stop 47 t16001 t15724))
(.stop 95 t15999 t15577))
(.right true 105000000000000000000000000
(.left true 1552259521484375000000000000
(.left false 765625000000000000000000000
(.stop 95 t15997 t15669)
(.stop 95 t15998 t15669))
(.stop 95 t15999 t15669))
(.stop 47 t16002 t15668)))
(.right false 600250000000000000000000000
(.stop 95 t15939 t15577)
(.stop 95 t15939 t15578)))
(.left true 1593491210937500000000000000
(.right false 600250000000000000000000000
(.right true 105000000000000000000000000
(.left false 796875000000000000000000000
(.left true 1552259521484375000000000000
(.stop 95 t15943 t15725)
(.stop 95 t15944 t15725))
(.left true 1552259521484375000000000000
(.stop 95 t15945 t15725)
(.stop 95 t15946 t15725)))
(.stop 47 t16003 t15724))
(.right true 105000000000000000000000000
(.left false 796875000000000000000000000
(.left true 1552259521484375000000000000
(.stop 95 t15943 t15669)
(.stop 95 t15944 t15669))
(.left true 1552259521484375000000000000
(.stop 127 t15945 t15669)
(.stop 95 t15946 t15669)))
(.stop 47 t16003 t15668)))
(.right false 600250000000000000000000000
(.stop 95 t15942 t15577)
(.stop 127 t15942 t15578))))))
(.right false 514500000000000000000000000
(.left true 1511621093750000000000000000
(.left false 843750000000000000000000000
(.left true 1432124023437500000000000000
(.right false 428750000000000000000000000
(.right true 105000000000000000000000000
(.left false 828125000000000000000000000
(.left true 1393265380859375000000000000
(.stop 127 t15947 t15718)
(.stop 127 t15948 t15718))
(.left true 1393265380859375000000000000
(.stop 127 t15950 t15718)
(.stop 127 t15951 t15718)))
(.stop 47 t16004 t15717))
(.right true 105000000000000000000000000
(.left true 1393265380859375000000000000
(.left false 828125000000000000000000000
(.stop 127 t15947 t15710)
(.stop 127 t15950 t15710))
(.left false 828125000000000000000000000
(.stop 191 t15948 t15710)
(.stop 127 t15951 t15710)))
(.stop 47 t16004 t15709)))
(.right false 428750000000000000000000000
(.right true 105000000000000000000000000
(.left false 828125000000000000000000000
(.left true 1471575927734375000000000000
(.stop 127 t15952 t15718)
(.stop 127 t15953 t15718))
(.left true 1471575927734375000000000000
(.stop 127 t15955 t15718)
(.stop 95 t15956 t15718)))
(.stop 47 t16005 t15717))
(.right true 105000000000000000000000000
(.left false 828125000000000000000000000
(.left true 1471575927734375000000000000
(.stop 159 t15952 t15710)
(.stop 127 t15953 t15710))
(.left true 1471575927734375000000000000
(.stop 127 t15955 t15710)
(.stop 127 t15956 t15710)))
(.stop 47 t16005 t15709))))
(.left true 1432124023437500000000000000
(.right false 428750000000000000000000000
(.right true 105000000000000000000000000
(.left false 859375000000000000000000000
(.left true 1393265380859375000000000000
(.stop 95 t15961 t15718)
(.stop 127 t15962 t15718))
(.stop 159 t15958 t15718))
(.stop 47 t15965 t15717))
(.right true 105000000000000000000000000
(.left false 859375000000000000000000000
(.left true 1393265380859375000000000000
(.stop 127 t15961 t15710)
(.stop 127 t15962 t15710))
(.left true 1393265380859375000000000000
(.stop 95 t15963 t15710)
(.stop 127 t15964 t15710)))
(.stop 47 t15965 t15709)))
(.right false 428750000000000000000000000
(.right true 105000000000000000000000000
(.left false 859375000000000000000000000
(.left true 1471575927734375000000000000
(.stop 95 t15966 t15718)
(.stop 95 t15967 t15718))
(.stop 127 t15960 t15718))
(.stop 47 t16006 t15717))
(.right true 105000000000000000000000000
(.left false 859375000000000000000000000
(.left true 1471575927734375000000000000
(.stop 127 t15966 t15710)
(.stop 127 t15967 t15710))
(.stop 159 t15960 t15710))
(.stop 47 t16006 t15709)))))
(.left false 843750000000000000000000000
(.left true 1593491210937500000000000000
(.right false 428750000000000000000000000
(.left false 828125000000000000000000000
(.left true 1552259521484375000000000000
(.stop 127 t15976 t15664)
(.stop 95 t15977 t15664))
(.left true 1552259521484375000000000000
(.stop 127 t15978 t15664)
(.stop 95 t15979 t15664)))
(.right true 105000000000000000000000000
(.left false 828125000000000000000000000
(.stop 159 t15970 t15710)
(.stop 127 t15971 t15710))
(.stop 47 t16007 t15709)))
(.right false 428750000000000000000000000
(.stop 95 t15972 t15664)
(.stop 95 t15972 t15665)))
(.left true 1593491210937500000000000000
(.right false 428750000000000000000000000
(.left false 859375000000000000000000000
(.left true 1552259521484375000000000000
(.stop 127 t16008 t15664)
(.stop 95 t16009 t15664))
(.left true 1552259521484375000000000000
(.stop 95 t16010 t15664)
(.stop 95 t16011 t15664)))
(.right true 105000000000000000000000000
(.left false 859375000000000000000000000
(.stop 127 t15973 t15710)
(.stop 127 t15974 t15710))
(.stop 47 t16012 t15709)))
(.right false 428750000000000000000000000
(.stop 95 t15975 t15664)
(.stop 127 t15975 t15665)))))
(.left true 1511621093750000000000000000
(.left false 843750000000000000000000000
(.left true 1432124023437500000000000000
(.right false 600250000000000000000000000
(.right true 105000000000000000000000000
(.left true 1393265380859375000000000000
(.left false 828125000000000000000000000
(.stop 191 t15947 t15725)
(.stop 127 t15950 t15725))
(.left false 828125000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t15948 t15729)
(.stop 47 t15948 t15728))
(.stop 159 t15951 t15725)))
(.stop 47 t16004 t15724))
(.right true 105000000000000000000000000
(.left true 1393265380859375000000000000
(.right true 61250000000000000000000000
(.left false 828125000000000000000000000
(.stop 95 t15947 t15727)
(.stop 95 t15950 t15727))
(.stop 47 t16013 t15726))
(.left false 828125000000000000000000000
(.right true 61250000000000000000000000
(.stop 127 t15948 t15727)
(.stop 47 t15948 t15726))
(.right true 61250000000000000000000000
(.stop 95 t15951 t15727)
(.stop 47 t15951 t15726))))
(.stop 47 t16004 t15668)))
(.right false 600250000000000000000000000
(.right true 105000000000000000000000000
(.left false 828125000000000000000000000
(.left true 1471575927734375000000000000
(.right true 61250000000000000000000000
(.stop 95 t15952 t15729)
(.stop 47 t15952 t15728))
(.stop 159 t15953 t15725))
(.left true 1471575927734375000000000000
(.stop 159 t15955 t15725)
(.stop 127 t15956 t15725)))
(.stop 47 t16005 t15724))
(.right true 105000000000000000000000000
(.left false 828125000000000000000000000
(.left true 1471575927734375000000000000
(.right true 61250000000000000000000000
(.stop 95 t15952 t15727)
(.stop 47 t15952 t15726))
(.right true 61250000000000000000000000
(.stop 95 t15953 t15727)
(.stop 47 t15953 t15726)))
(.left true 1471575927734375000000000000
(.right true 61250000000000000000000000
(.stop 95 t15955 t15727)
(.stop 47 t15955 t15726))
(.stop 159 t15956 t15669)))
(.stop 47 t16005 t15668))))
(.left true 1432124023437500000000000000
(.right false 600250000000000000000000000
(.right true 105000000000000000000000000
(.left false 859375000000000000000000000
(.left true 1393265380859375000000000000
(.stop 127 t15961 t15725)
(.stop 127 t15962 t15725))
(.left true 1393265380859375000000000000
(.stop 127 t15963 t15725)
(.stop 127 t15964 t15725)))
(.stop 47 t15965 t15724))
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left false 859375000000000000000000000
(.stop 127 t15957 t15727)
(.stop 127 t15958 t15727))
(.stop 47 t15965 t15726))
(.stop 47 t15965 t15668)))
(.right false 600250000000000000000000000
(.right true 105000000000000000000000000
(.left false 859375000000000000000000000
(.left true 1471575927734375000000000000
(.stop 127 t15966 t15725)
(.stop 127 t15967 t15725))
(.left true 1471575927734375000000000000
(.stop 127 t15968 t15725)
(.stop 127 t15969 t15725)))
(.stop 47 t16006 t15724))
(.right true 105000000000000000000000000
(.left false 859375000000000000000000000
(.left true 1471575927734375000000000000
(.stop 159 t15966 t15669)
(.stop 127 t15967 t15669))
(.left true 1471575927734375000000000000
(.stop 127 t15968 t15669)
(.stop 127 t15969 t15669)))
(.stop 47 t16006 t15668)))))
(.left false 843750000000000000000000000
(.left true 1593491210937500000000000000
(.right false 600250000000000000000000000
(.right true 105000000000000000000000000
(.left false 828125000000000000000000000
(.left true 1552259521484375000000000000
(.stop 95 t15976 t15725)
(.stop 95 t15977 t15725))
(.left true 1552259521484375000000000000
(.stop 95 t15978 t15725)
(.stop 95 t15979 t15725)))
(.stop 47 t16007 t15724))
(.right true 105000000000000000000000000
(.left false 828125000000000000000000000
(.left true 1552259521484375000000000000
(.stop 127 t15976 t15669)
(.stop 95 t15977 t15669))
(.left true 1552259521484375000000000000
(.stop 127 t15978 t15669)
(.stop 95 t15979 t15669)))
(.stop 47 t16007 t15668)))
(.right false 600250000000000000000000000
(.stop 127 t15972 t15577)
(.right true 105000000000000000000000000
(.stop 95 t15972 t15669)
(.stop 47 t15972 t15668))))
(.left true 1593491210937500000000000000
(.right false 600250000000000000000000000
(.right true 105000000000000000000000000
(.left false 859375000000000000000000000
(.stop 159 t15973 t15725)
(.stop 127 t15974 t15725))
(.stop 47 t16012 t15724))
(.right true 105000000000000000000000000
(.left false 859375000000000000000000000
(.left true 1552259521484375000000000000
(.stop 127 t16008 t15669)
(.stop 95 t16009 t15669))
(.stop 191 t15974 t15669))
(.stop 47 t16012 t15668)))
(.right false 600250000000000000000000000
(.stop 191 t15975 t15577)
(.right true 105000000000000000000000000
(.stop 95 t15975 t15669)
(.stop 47 t15975 t15668))))))))
(.left false 812500000000000000000000000
(.left true 1853339843750000000000000000
(.right false 514500000000000000000000000
(.left false 781250000000000000000000000
(.left true 1764350585937500000000000000
(.stop 63 t16014 t15502)
(.stop 47 t16015 t15502))
(.left true 1764350585937500000000000000
(.stop 63 t15982 t15502)
(.stop 47 t15983 t15502)))
(.left false 781250000000000000000000000
(.left true 1764350585937500000000000000
(.stop 63 t16014 t15503)
(.stop 47 t16015 t15503))
(.left true 1764350585937500000000000000
(.stop 95 t15982 t15503)
(.stop 47 t15983 t15503))))
(.right false 514500000000000000000000000
(.stop 47 t15984 t15502)
(.stop 63 t15984 t15503)))
(.left true 1853339843750000000000000000
(.right false 514500000000000000000000000
(.left false 843750000000000000000000000
(.left true 1764350585937500000000000000
(.stop 95 t15987 t15502)
(.stop 47 t15988 t15502))
(.left true 1764350585937500000000000000
(.stop 95 t15989 t15502)
(.stop 47 t15990 t15502)))
(.left false 843750000000000000000000000
(.left true 1764350585937500000000000000
(.stop 95 t15987 t15503)
(.stop 63 t15988 t15503))
(.left true 1764350585937500000000000000
(.stop 95 t15989 t15503)
(.stop 63 t15990 t15503))))
(.right false 514500000000000000000000000
(.stop 63 t15991 t15502)
(.stop 95 t15991 t15503))))))
(.right false 343000000000000000000000000
(.left true 1677734375000000000000000000
(.left false 937500000000000000000000000
(.left true 1511621093750000000000000000
(.right false 171500000000000000000000000
(.left false 906250000000000000000000000
(.left true 1432124023437500000000000000
(.right false 85750000000000000000000000
(.stop 127 t16016 t15658)
(.left false 890625000000000000000000000
(.stop 95 t16017 t15659)
(.stop 95 t16018 t15659)))
(.right false 85750000000000000000000000
(.stop 127 t16019 t15658)
(.left false 890625000000000000000000000
(.stop 95 t16020 t15659)
(.stop 95 t16021 t15659))))
(.left true 1432124023437500000000000000
(.right false 85750000000000000000000000
(.stop 95 t16022 t15658)
(.stop 95 t16022 t15659))
(.right false 85750000000000000000000000
(.stop 95 t16023 t15658)
(.stop 95 t16023 t15659))))
(.left false 906250000000000000000000000
(.left true 1432124023437500000000000000
(.right false 257250000000000000000000000
(.left false 890625000000000000000000000
(.stop 127 t16017 t15660)
(.stop 95 t16018 t15660))
(.right true 105000000000000000000000000
(.left false 890625000000000000000000000
(.stop 127 t16017 t15704)
(.stop 95 t16018 t15704))
(.stop 63 t16016 t15703)))
(.right false 257250000000000000000000000
(.left false 890625000000000000000000000
(.stop 127 t16020 t15660)
(.stop 95 t16021 t15660))
(.left false 890625000000000000000000000
(.stop 159 t16020 t15661)
(.stop 127 t16021 t15661))))
(.left true 1432124023437500000000000000
(.right false 257250000000000000000000000
(.stop 127 t16022 t15660)
(.right true 105000000000000000000000000
(.stop 127 t16022 t15704)
(.stop 63 t16022 t15703)))
(.right false 257250000000000000000000000
(.stop 127 t16023 t15660)
(.left false 921875000000000000000000000
(.stop 127 t16024 t15661)
(.stop 95 t16025 t15661))))))
(.right false 171500000000000000000000000
(.left false 906250000000000000000000000
(.left true 1593491210937500000000000000
(.right false 85750000000000000000000000
(.stop 95 t16026 t15658)
(.stop 159 t16026 t15659))
(.stop 95 t16027 t15500))
(.left true 1593491210937500000000000000
(.right false 85750000000000000000000000
(.stop 95 t16028 t15658)
(.stop 95 t16028 t15659))
(.stop 95 t16029 t15500)))
(.left false 906250000000000000000000000
(.left true 1593491210937500000000000000
(.right false 257250000000000000000000000
(.left false 890625000000000000000000000
(.stop 95 t16030 t15660)
(.stop 95 t16031 t15660))
(.left false 890625000000000000000000000
(.stop 127 t16030 t15661)
(.stop 95 t16031 t15661)))
(.right false 257250000000000000000000000
(.stop 95 t16027 t15660)
(.stop 95 t16027 t15661)))
(.left true 1593491210937500000000000000
(.right false 257250000000000000000000000
(.stop 127 t16028 t15660)
(.left false 921875000000000000000000000
(.stop 95 t16032 t15661)
(.stop 95 t16033 t15661)))
(.right false 257250000000000000000000000
(.stop 95 t16029 t15660)
(.stop 95 t16029 t15661))))))
(.left true 1511621093750000000000000000
(.right false 171500000000000000000000000
(.left false 968750000000000000000000000
(.left true 1432124023437500000000000000
(.stop 127 t16034 t15500)
(.right false 85750000000000000000000000
(.stop 95 t16035 t15658)
(.stop 95 t16035 t15659)))
(.left true 1432124023437500000000000000
(.stop 95 t16036 t15500)
(.stop 95 t16037 t15500)))
(.left false 968750000000000000000000000
(.right false 257250000000000000000000000
(.left true 1432124023437500000000000000
(.stop 95 t16034 t15660)
(.stop 95 t16035 t15660))
(.left true 1432124023437500000000000000
(.stop 127 t16034 t15661)
(.stop 127 t16035 t15661)))
(.right false 257250000000000000000000000
(.left true 1432124023437500000000000000
(.stop 95 t16036 t15660)
(.stop 95 t16037 t15660))
(.left true 1432124023437500000000000000
(.stop 95 t16036 t15661)
(.stop 95 t16037 t15661)))))
(.right false 171500000000000000000000000
(.left false 968750000000000000000000000
(.left true 1593491210937500000000000000
(.stop 159 t16038 t15500)
(.stop 95 t16039 t15500))
(.left true 1593491210937500000000000000
(.stop 95 t16040 t15500)
(.stop 95 t16041 t15500)))
(.left false 968750000000000000000000000
(.left true 1593491210937500000000000000
(.right false 257250000000000000000000000
(.stop 95 t16038 t15660)
(.stop 127 t16038 t15661))
(.right false 257250000000000000000000000
(.stop 95 t16039 t15660)
(.stop 95 t16039 t15661)))
(.left true 1593491210937500000000000000
(.right false 257250000000000000000000000
(.stop 95 t16040 t15660)
(.stop 95 t16040 t15661))
(.right false 257250000000000000000000000
(.stop 95 t16041 t15660)
(.stop 95 t16041 t15661)))))))
(.left false 937500000000000000000000000
(.left true 1853339843750000000000000000
(.right false 171500000000000000000000000
(.left false 906250000000000000000000000
(.left true 1764350585937500000000000000
(.stop 63 t16042 t15500)
(.stop 47 t16043 t15500))
(.left true 1764350585937500000000000000
(.stop 63 t16044 t15500)
(.stop 47 t16045 t15500)))
(.left false 906250000000000000000000000
(.left true 1764350585937500000000000000
(.stop 95 t16042 t15501)
(.stop 47 t16043 t15501))
(.left true 1764350585937500000000000000
(.stop 95 t16044 t15501)
(.stop 63 t16045 t15501))))
(.right false 171500000000000000000000000
(.stop 63 t16046 t15500)
(.stop 63 t16046 t15501)))
(.left true 1853339843750000000000000000
(.right false 171500000000000000000000000
(.left false 968750000000000000000000000
(.left true 1764350585937500000000000000
(.stop 63 t16047 t15500)
(.stop 63 t16048 t15500))
(.stop 159 t16049 t15500))
(.left false 968750000000000000000000000
(.left true 1764350585937500000000000000
(.stop 95 t16047 t15501)
(.stop 63 t16048 t15501))
(.left true 1764350585937500000000000000
(.stop 95 t16050 t15501)
(.stop 63 t16051 t15501))))
(.left false 968750000000000000000000000
(.stop 95 t16052 t15498)
(.stop 95 t16053 t15498)))))
(.left true 1677734375000000000000000000
(.left false 937500000000000000000000000
(.right false 514500000000000000000000000
(.left true 1511621093750000000000000000
(.left false 906250000000000000000000000
(.left true 1432124023437500000000000000
(.right false 428750000000000000000000000
(.right true 105000000000000000000000000
(.left false 890625000000000000000000000
(.stop 127 t16017 t15718)
(.stop 127 t16018 t15718))
(.stop 47 t16016 t15717))
(.right true 105000000000000000000000000
(.left false 890625000000000000000000000
(.stop 127 t16017 t15710)
(.stop 127 t16018 t15710))
(.stop 47 t16016 t15709)))
(.right false 428750000000000000000000000
(.right true 105000000000000000000000000
(.left false 890625000000000000000000000
(.stop 127 t16020 t15718)
(.stop 95 t16021 t15718))
(.stop 47 t16019 t15717))
(.right true 105000000000000000000000000
(.left false 890625000000000000000000000
(.stop 127 t16020 t15710)
(.stop 127 t16021 t15710))
(.stop 47 t16019 t15709))))
(.left true 1432124023437500000000000000
(.right false 428750000000000000000000000
(.right true 105000000000000000000000000
(.stop 127 t16022 t15718)
(.stop 63 t16022 t15717))
(.right true 105000000000000000000000000
(.stop 159 t16022 t15710)
(.stop 47 t16022 t15709)))
(.right false 428750000000000000000000000
(.right true 105000000000000000000000000
(.stop 127 t16023 t15718)
(.stop 47 t16023 t15717))
(.right true 105000000000000000000000000
(.stop 159 t16023 t15710)
(.stop 47 t16023 t15709)))))
(.left false 906250000000000000000000000
(.left true 1593491210937500000000000000
(.right false 428750000000000000000000000
(.left false 890625000000000000000000000
(.stop 359 t16030 t15664)
(.stop 127 t16031 t15664))
(.right true 105000000000000000000000000
(.left false 890625000000000000000000000
(.stop 127 t16030 t15710)
(.stop 95 t16031 t15710))
(.stop 47 t16026 t15709)))
(.right false 428750000000000000000000000
(.stop 95 t16027 t15664)
(.stop 127 t16027 t15665)))
(.left true 1593491210937500000000000000
(.right false 428750000000000000000000000
(.right true 105000000000000000000000000
(.stop 127 t16028 t15718)
(.stop 47 t16028 t15717))
(.right true 105000000000000000000000000
(.stop 159 t16028 t15710)
(.stop 47 t16028 t15709)))
(.right false 428750000000000000000000000
(.stop 95 t16029 t15664)
(.stop 127 t16029 t15665)))))
(.left true 1511621093750000000000000000
(.left false 906250000000000000000000000
(.left true 1432124023437500000000000000
(.right false 600250000000000000000000000
(.right true 105000000000000000000000000
(.left false 890625000000000000000000000
(.stop 159 t16017 t15725)
(.stop 127 t16018 t15725))
(.stop 47 t16016 t15724))
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 127 t16016 t15727)
(.stop 47 t16016 t15726))
(.stop 47 t16016 t15668)))
(.right false 600250000000000000000000000
(.right true 105000000000000000000000000
(.left false 890625000000000000000000000
(.stop 127 t16020 t15725)
(.stop 127 t16021 t15725))
(.stop 47 t16019 t15724))
(.right true 105000000000000000000000000
(.left false 890625000000000000000000000
(.stop 191 t16020 t15669)
(.stop 127 t16021 t15669))
(.stop 47 t16019 t15668))))
(.left true 1432124023437500000000000000
(.right true 105000000000000000000000000
(.right false 600250000000000000000000000
(.stop 191 t16022 t15725)
(.right true 61250000000000000000000000
(.stop 127 t16022 t15727)
(.stop 63 t16022 t15726)))
(.stop 47 t16022 t15512))
(.right false 600250000000000000000000000
(.right true 105000000000000000000000000
(.left false 921875000000000000000000000
(.stop 127 t16024 t15725)
(.stop 95 t16025 t15725))
(.stop 47 t16023 t15724))
(.right true 105000000000000000000000000
(.left false 921875000000000000000000000
(.stop 127 t16024 t15669)
(.stop 127 t16025 t15669))
(.stop 47 t16023 t15668)))))
(.left false 906250000000000000000000000
(.left true 1593491210937500000000000000
(.right false 600250000000000000000000000
(.right true 105000000000000000000000000
(.left false 890625000000000000000000000
(.stop 127 t16030 t15725)
(.stop 127 t16031 t15725))
(.stop 47 t16026 t15724))
(.right true 105000000000000000000000000
(.left false 890625000000000000000000000
(.stop 127 t16030 t15669)
(.stop 127 t16031 t15669))
(.stop 47 t16026 t15668)))
(.right false 600250000000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t16027 t15725)
(.stop 47 t16027 t15724))
(.right true 105000000000000000000000000
(.stop 95 t16027 t15669)
(.stop 47 t16027 t15668))))
(.left true 1593491210937500000000000000
(.right false 600250000000000000000000000
(.right true 105000000000000000000000000
(.stop 255 t16028 t15725)
(.stop 47 t16028 t15724))
(.right true 105000000000000000000000000
(.left false 921875000000000000000000000
(.stop 127 t16032 t15669)
(.stop 95 t16033 t15669))
(.stop 47 t16028 t15668)))
(.right false 600250000000000000000000000
(.stop 191 t16029 t15577)
(.right true 105000000000000000000000000
(.stop 95 t16029 t15669)
(.stop 47 t16029 t15668)))))))
(.right false 514500000000000000000000000
(.left true 1511621093750000000000000000
(.left false 968750000000000000000000000
(.left true 1432124023437500000000000000
(.right false 428750000000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t16034 t15718)
(.stop 63 t16034 t15717))
(.right true 105000000000000000000000000
(.stop 127 t16034 t15710)
(.stop 47 t16034 t15709)))
(.right false 428750000000000000000000000
(.right true 105000000000000000000000000
(.stop 127 t16035 t15718)
(.stop 47 t16035 t15717))
(.right true 105000000000000000000000000
(.stop 127 t16035 t15710)
(.stop 47 t16035 t15709))))
(.left true 1432124023437500000000000000
(.right false 428750000000000000000000000
(.stop 127 t16036 t15664)
(.stop 255 t16036 t15665))
(.right false 428750000000000000000000000
(.stop 127 t16037 t15664)
(.right true 105000000000000000000000000
(.stop 95 t16037 t15710)
(.stop 47 t16037 t15709)))))
(.left false 968750000000000000000000000
(.left true 1593491210937500000000000000
(.right false 428750000000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t16038 t15718)
(.stop 47 t16038 t15717))
(.right true 105000000000000000000000000
(.stop 127 t16038 t15710)
(.stop 47 t16038 t15709)))
(.right false 428750000000000000000000000
(.stop 95 t16039 t15664)
(.stop 127 t16039 t15665)))
(.left true 1593491210937500000000000000
(.right false 428750000000000000000000000
(.stop 127 t16040 t15664)
(.stop 159 t16040 t15665))
(.right false 428750000000000000000000000
(.stop 95 t16041 t15664)
(.stop 95 t16041 t15665)))))
(.left true 1511621093750000000000000000
(.left false 968750000000000000000000000
(.left true 1432124023437500000000000000
(.right true 105000000000000000000000000
(.right false 600250000000000000000000000
(.stop 127 t16034 t15725)
(.stop 127 t16034 t15669))
(.stop 47 t16034 t15512))
(.right true 105000000000000000000000000
(.right false 600250000000000000000000000
(.stop 127 t16035 t15725)
(.stop 127 t16035 t15669))
(.stop 47 t16035 t15512)))
(.right true 105000000000000000000000000
(.left true 1432124023437500000000000000
(.right false 600250000000000000000000000
(.stop 95 t16036 t15725)
(.stop 127 t16036 t15669))
(.right false 600250000000000000000000000
(.stop 127 t16037 t15725)
(.stop 127 t16037 t15669)))
(.stop 63 t16054 t15512)))
(.left false 968750000000000000000000000
(.left true 1593491210937500000000000000
(.right false 600250000000000000000000000
(.right true 105000000000000000000000000
(.stop 127 t16038 t15725)
(.stop 47 t16038 t15724))
(.right true 105000000000000000000000000
(.stop 127 t16038 t15669)
(.stop 47 t16038 t15668)))
(.right false 600250000000000000000000000
(.stop 127 t16039 t15577)
(.right true 105000000000000000000000000
(.stop 95 t16039 t15669)
(.stop 47 t16039 t15668))))
(.left true 1593491210937500000000000000
(.right true 105000000000000000000000000
(.right false 600250000000000000000000000
(.stop 95 t16040 t15725)
(.stop 127 t16040 t15669))
(.stop 47 t16040 t15512))
(.right false 600250000000000000000000000
(.stop 127 t16041 t15577)
(.stop 159 t16041 t15578)))))))
(.left false 937500000000000000000000000
(.left true 1853339843750000000000000000
(.right false 514500000000000000000000000
(.left false 906250000000000000000000000
(.left true 1764350585937500000000000000
(.stop 95 t16042 t15502)
(.stop 63 t16043 t15502))
(.left true 1764350585937500000000000000
(.stop 95 t16044 t15502)
(.stop 63 t16045 t15502)))
(.left false 906250000000000000000000000
(.left true 1764350585937500000000000000
(.stop 127 t16042 t15503)
(.stop 63 t16043 t15503))
(.left true 1764350585937500000000000000
(.right false 600250000000000000000000000
(.stop 95 t16044 t15577)
(.stop 95 t16044 t15578))
(.stop 63 t16045 t15503))))
(.right false 514500000000000000000000000
(.stop 95 t16046 t15502)
(.left false 906250000000000000000000000
(.stop 47 t16055 t15503)
(.stop 63 t16056 t15503))))
(.left true 1853339843750000000000000000
(.right false 514500000000000000000000000
(.left false 968750000000000000000000000
(.left true 1764350585937500000000000000
(.stop 95 t16047 t15502)
(.stop 63 t16048 t15502))
(.left true 1764350585937500000000000000
(.stop 95 t16050 t15502)
(.stop 63 t16051 t15502)))
(.left false 968750000000000000000000000
(.left true 1764350585937500000000000000
(.right false 600250000000000000000000000
(.stop 95 t16047 t15577)
(.stop 95 t16047 t15578))
(.stop 63 t16048 t15503))
(.left true 1764350585937500000000000000
(.stop 191 t16050 t15503)
(.stop 95 t16051 t15503))))
(.right false 514500000000000000000000000
(.left false 968750000000000000000000000
(.stop 63 t16052 t15502)
(.stop 63 t16053 t15502))
(.left false 968750000000000000000000000
(.stop 63 t16052 t15503)
(.stop 63 t16053 t15503))))))))
(.left false 875000000000000000000000000
(.left true 2437109375000000000000000000
(.right false 343000000000000000000000000
(.left false 812500000000000000000000000
(.left true 2233027343750000000000000000
(.stop 47 t16057 t15498)
(.stop 31 t16058 t15498))
(.left true 2233027343750000000000000000
(.stop 47 t16059 t15498)
(.stop 31 t16060 t15498)))
(.left false 812500000000000000000000000
(.left true 2233027343750000000000000000
(.stop 47 t16057 t15527)
(.stop 31 t16058 t15527))
(.left true 2233027343750000000000000000
(.stop 63 t16059 t15527)
(.stop 31 t16060 t15527))))
(.right false 343000000000000000000000000
(.left false 812500000000000000000000000
(.stop 31 t16061 t15498)
(.stop 31 t16062 t15498))
(.left false 812500000000000000000000000
(.stop 31 t16061 t15527)
(.stop 31 t16062 t15527))))
(.left true 2437109375000000000000000000
(.right false 343000000000000000000000000
(.left false 937500000000000000000000000
(.left true 2233027343750000000000000000
(.stop 47 t16063 t15498)
(.stop 31 t16064 t15498))
(.left true 2233027343750000000000000000
(.stop 47 t16065 t15498)
(.stop 31 t16066 t15498)))
(.left false 937500000000000000000000000
(.left true 2233027343750000000000000000
(.right false 514500000000000000000000000
(.stop 47 t16063 t15502)
(.stop 47 t16063 t15503))
(.stop 31 t16064 t15527))
(.left true 2233027343750000000000000000
(.right false 514500000000000000000000000
(.stop 47 t16065 t15502)
(.stop 47 t16065 t15503))
(.stop 47 t16066 t15527))))
(.left false 937500000000000000000000000
(.right false 343000000000000000000000000
(.stop 31 t16067 t15498)
(.stop 31 t16067 t15527))
(.right false 343000000000000000000000000
(.stop 31 t16068 t15498)
(.stop 47 t16068 t15527))))))
(.left false 875000000000000000000000000
(.left true 3860937500000000000000000000
(.left true 3348359375000000000000000000
(.right false 343000000000000000000000000
(.stop 23 t16069 t15498)
(.stop 31 t16069 t15527))
(.left false 812500000000000000000000000
(.stop 23 t16070 t15588)
(.stop 23 t16071 t15588)))
(.left true 4411484375000000000000000000
(.stop 23 t16072 t15588)
(.stop 15 t16073 t15588)))
(.left true 3860937500000000000000000000
(.left true 3348359375000000000000000000
(.left false 937500000000000000000000000
(.stop 47 t16074 t15588)
(.right false 343000000000000000000000000
(.stop 23 t16075 t15498)
(.stop 23 t16075 t15527)))
(.left false 937500000000000000000000000
(.stop 23 t16076 t15588)
(.stop 23 t16077 t15588)))
(.left true 4411484375000000000000000000
(.left false 937500000000000000000000000
(.stop 15 t16078 t15588)
(.stop 15 t16079 t15588))
(.left false 937500000000000000000000000
(.stop 15 t16080 t15588)
(.stop 15 t16081 t15588)))))))))

theorem tree01_ok : Route.test 92 359 59082132112405 tree01 x0 y1 = true := by
  decide +kernel

def tree00 : Route gx gy :=
(.left false 500000000000000000000000000
(.left true 1355000000000000000000000000
(.left false 250000000000000000000000000
(.left true 443750000000000000000000000
(.right false 343000000000000000000000000
(.left false 125000000000000000000000000
(.right false 171500000000000000000000000
(.stop 95 t16082 t15517)
(.left true 215937500000000000000000000
(.stop 47 t15523 t15518)
(.stop 63 t15524 t15518)))
(.left true 215937500000000000000000000
(.stop 63 t15525 t15516)
(.right false 171500000000000000000000000
(.stop 63 t15526 t15517)
(.stop 63 t15526 t15518))))
(.right false 514500000000000000000000000
(.left false 125000000000000000000000000
(.left true 215937500000000000000000000
(.stop 63 t15523 t15519)
(.stop 63 t15524 t15519))
(.left true 215937500000000000000000000
(.stop 63 t15525 t15519)
(.stop 95 t15526 t15519)))
(.left false 125000000000000000000000000
(.left true 215937500000000000000000000
(.stop 63 t15523 t15520)
(.stop 95 t15524 t15520))
(.left true 215937500000000000000000000
(.stop 63 t15525 t15520)
(.left true 310859375000000000000000000
(.stop 63 t15528 t15520)
(.stop 63 t15529 t15520))))))
(.right false 343000000000000000000000000
(.left true 823437500000000000000000000
(.left false 125000000000000000000000000
(.left true 614609375000000000000000000
(.stop 47 t15530 t15516)
(.stop 47 t15531 t15516))
(.left true 614609375000000000000000000
(.stop 63 t15532 t15516)
(.right false 171500000000000000000000000
(.stop 47 t15533 t15517)
(.stop 47 t15533 t15518))))
(.left false 125000000000000000000000000
(.left true 1070234375000000000000000000
(.right false 171500000000000000000000000
(.stop 47 t15534 t15517)
(.stop 47 t15534 t15518))
(.right false 171500000000000000000000000
(.stop 47 t15535 t15517)
(.stop 47 t15535 t15518)))
(.left true 1070234375000000000000000000
(.right false 171500000000000000000000000
(.left false 187500000000000000000000000
(.stop 47 t15536 t15517)
(.stop 47 t15537 t15517))
(.stop 47 t16083 t15518))
(.right false 171500000000000000000000000
(.left false 187500000000000000000000000
(.stop 47 t15538 t15517)
(.stop 47 t15539 t15517))
(.stop 47 t16084 t15518)))))
(.left true 823437500000000000000000000
(.left false 125000000000000000000000000
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.stop 47 t15530 t15519)
(.stop 47 t15531 t15519))
(.left true 614609375000000000000000000
(.stop 63 t15530 t15520)
(.stop 47 t15531 t15520)))
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.stop 47 t15532 t15519)
(.stop 47 t15533 t15519))
(.left true 614609375000000000000000000
(.stop 63 t15532 t15520)
(.stop 63 t15533 t15520))))
(.left false 125000000000000000000000000
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.stop 47 t15534 t15519)
(.stop 47 t15534 t15520))
(.right false 514500000000000000000000000
(.stop 47 t15535 t15519)
(.stop 47 t15535 t15520)))
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.stop 47 t16083 t15519)
(.stop 47 t16083 t15520))
(.right false 514500000000000000000000000
(.stop 47 t16084 t15519)
(.stop 47 t16084 t15520)))))))
(.left true 443750000000000000000000000
(.right false 343000000000000000000000000
(.left false 375000000000000000000000000
(.right false 171500000000000000000000000
(.left true 215937500000000000000000000
(.stop 47 t15540 t15517)
(.stop 63 t15541 t15517))
(.left true 215937500000000000000000000
(.stop 47 t15540 t15518)
(.left true 310859375000000000000000000
(.stop 47 t15544 t15518)
(.stop 47 t15545 t15518))))
(.right false 171500000000000000000000000
(.left true 215937500000000000000000000
(.stop 47 t15542 t15517)
(.stop 63 t15543 t15517))
(.left true 215937500000000000000000000
(.stop 47 t15542 t15518)
(.right false 257250000000000000000000000
(.stop 63 t15543 t15521)
(.stop 63 t15543 t15522)))))
(.left false 375000000000000000000000000
(.right false 514500000000000000000000000
(.left true 215937500000000000000000000
(.stop 63 t15540 t15519)
(.left true 310859375000000000000000000
(.stop 63 t15544 t15519)
(.stop 63 t15545 t15519)))
(.left true 215937500000000000000000000
(.stop 63 t15540 t15520)
(.left true 310859375000000000000000000
(.stop 63 t15544 t15520)
(.stop 63 t15545 t15520))))
(.right false 514500000000000000000000000
(.left true 215937500000000000000000000
(.stop 63 t15542 t15519)
(.left true 310859375000000000000000000
(.stop 63 t15546 t15519)
(.stop 63 t15547 t15519)))
(.left true 215937500000000000000000000
(.stop 63 t15542 t15520)
(.left true 310859375000000000000000000
(.stop 63 t15546 t15520)
(.stop 63 t15547 t15520))))))
(.left true 823437500000000000000000000
(.right false 343000000000000000000000000
(.left false 375000000000000000000000000
(.left true 614609375000000000000000000
(.stop 63 t15548 t15516)
(.right false 171500000000000000000000000
(.stop 63 t15554 t15517)
(.stop 63 t15554 t15518)))
(.left true 614609375000000000000000000
(.right false 171500000000000000000000000
(.stop 63 t15551 t15517)
(.stop 63 t15551 t15518))
(.right false 171500000000000000000000000
(.stop 63 t15555 t15517)
(.stop 95 t15555 t15518))))
(.left false 375000000000000000000000000
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.stop 63 t15548 t15519)
(.stop 63 t15554 t15519))
(.left true 614609375000000000000000000
(.stop 63 t15548 t15520)
(.stop 63 t15554 t15520)))
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.stop 63 t15551 t15519)
(.stop 95 t15555 t15519))
(.left true 614609375000000000000000000
(.stop 63 t15551 t15520)
(.stop 191 t15555 t15520)))))
(.right false 343000000000000000000000000
(.left false 375000000000000000000000000
(.left true 1070234375000000000000000000
(.right false 171500000000000000000000000
(.left false 312500000000000000000000000
(.stop 47 t15556 t15517)
(.stop 63 t15563 t15517))
(.left false 312500000000000000000000000
(.stop 47 t15556 t15518)
(.stop 63 t15563 t15518)))
(.left false 312500000000000000000000000
(.right false 171500000000000000000000000
(.stop 47 t15564 t15517)
(.stop 47 t15564 t15518))
(.right false 171500000000000000000000000
(.left true 1207871093750000000000000000
(.stop 47 t15561 t15517)
(.stop 47 t15562 t15517))
(.stop 47 t16085 t15518))))
(.left true 1070234375000000000000000000
(.right false 171500000000000000000000000
(.left false 437500000000000000000000000
(.left true 942089843750000000000000000
(.stop 47 t15565 t15517)
(.stop 47 t15566 t15517))
(.left true 942089843750000000000000000
(.stop 47 t15567 t15517)
(.stop 63 t15568 t15517)))
(.left false 437500000000000000000000000
(.stop 63 t16086 t15518)
(.left true 942089843750000000000000000
(.stop 47 t15567 t15518)
(.stop 47 t15568 t15518))))
(.left false 437500000000000000000000000
(.right false 171500000000000000000000000
(.left true 1207871093750000000000000000
(.stop 63 t15569 t15517)
(.stop 47 t15570 t15517))
(.stop 63 t16087 t15518))
(.right false 171500000000000000000000000
(.left true 1207871093750000000000000000
(.left true 1137866210937500000000000000
(.stop 63 t15575 t15517)
(.stop 63 t15576 t15517))
(.left true 1280249023437500000000000000
(.stop 63 t15573 t15517)
(.stop 63 t15574 t15517)))
(.left true 1207871093750000000000000000
(.stop 47 t15571 t15518)
(.stop 47 t15572 t15518))))))
(.left false 375000000000000000000000000
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.left false 312500000000000000000000000
(.stop 47 t15556 t15519)
(.stop 47 t15563 t15519))
(.left false 312500000000000000000000000
(.stop 47 t15556 t15520)
(.stop 47 t15563 t15520)))
(.right false 514500000000000000000000000
(.left false 312500000000000000000000000
(.stop 47 t15564 t15519)
(.stop 47 t16085 t15519))
(.left false 312500000000000000000000000
(.stop 47 t15564 t15520)
(.stop 47 t16085 t15520))))
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.left false 437500000000000000000000000
(.stop 63 t16086 t15519)
(.stop 63 t16088 t15519))
(.left false 437500000000000000000000000
(.stop 63 t16086 t15520)
(.stop 63 t16088 t15520)))
(.right false 514500000000000000000000000
(.left false 437500000000000000000000000
(.stop 47 t16087 t15519)
(.stop 63 t16089 t15519))
(.left false 437500000000000000000000000
(.stop 47 t16087 t15520)
(.stop 47 t16089 t15520)))))))))
(.left true 2873750000000000000000000000
(.left false 250000000000000000000000000
(.left true 2038437500000000000000000000
(.right false 343000000000000000000000000
(.left false 125000000000000000000000000
(.left true 1677734375000000000000000000
(.left true 1511621093750000000000000000
(.stop 47 t16090 t15516)
(.stop 47 t16091 t15516))
(.stop 47 t15580 t15516))
(.left true 1677734375000000000000000000
(.left false 187500000000000000000000000
(.stop 47 t15581 t15516)
(.left true 1511621093750000000000000000
(.stop 47 t16092 t15516)
(.stop 31 t16093 t15516)))
(.left true 1853339843750000000000000000
(.stop 31 t16094 t15516)
(.stop 31 t16095 t15516))))
(.left false 125000000000000000000000000
(.left true 1677734375000000000000000000
(.right false 514500000000000000000000000
(.stop 47 t15579 t15519)
(.stop 31 t15579 t15520))
(.stop 31 t15580 t16096))
(.left true 1677734375000000000000000000
(.right false 514500000000000000000000000
(.stop 47 t16097 t15519)
(.stop 47 t16097 t15520))
(.stop 47 t15583 t16096))))
(.right false 343000000000000000000000000
(.left false 125000000000000000000000000
(.left true 2437109375000000000000000000
(.stop 31 t15584 t15516)
(.stop 23 t15585 t15516))
(.left true 2437109375000000000000000000
(.stop 31 t15586 t15516)
(.stop 23 t15587 t15516)))
(.left false 125000000000000000000000000
(.left true 2437109375000000000000000000
(.stop 31 t15584 t16096)
(.stop 23 t15585 t16096))
(.left true 2437109375000000000000000000
(.stop 31 t15586 t16096)
(.stop 23 t15587 t16096)))))
(.left true 2038437500000000000000000000
(.right false 343000000000000000000000000
(.left false 375000000000000000000000000
(.left true 1677734375000000000000000000
(.left false 312500000000000000000000000
(.left true 1511621093750000000000000000
(.stop 47 t15589 t15516)
(.stop 47 t15590 t15516))
(.left true 1511621093750000000000000000
(.right false 171500000000000000000000000
(.stop 47 t15591 t15517)
(.stop 47 t15591 t15518))
(.stop 47 t15592 t15516)))
(.left false 312500000000000000000000000
(.stop 47 t15593 t15516)
(.stop 47 t15594 t15516)))
(.left true 1677734375000000000000000000
(.left false 437500000000000000000000000
(.left true 1511621093750000000000000000
(.right false 171500000000000000000000000
(.stop 47 t15596 t15517)
(.stop 47 t15596 t15518))
(.right false 171500000000000000000000000
(.stop 47 t15597 t15517)
(.stop 47 t15597 t15518)))
(.left true 1511621093750000000000000000
(.right false 171500000000000000000000000
(.left true 1432124023437500000000000000
(.stop 63 t15598 t15517)
(.stop 47 t15599 t15517))
(.stop 47 t16098 t15518))
(.right false 171500000000000000000000000
(.stop 47 t15600 t15517)
(.stop 47 t15600 t15518))))
(.left false 437500000000000000000000000
(.left true 1853339843750000000000000000
(.stop 47 t16099 t15516)
(.stop 31 t16100 t15516))
(.left true 1853339843750000000000000000
(.stop 47 t15602 t15516)
(.stop 31 t15603 t15516)))))
(.left false 375000000000000000000000000
(.left true 1677734375000000000000000000
(.right false 514500000000000000000000000
(.stop 47 t16101 t15519)
(.stop 47 t16101 t15520))
(.right false 514500000000000000000000000
(.stop 31 t16102 t15519)
(.stop 31 t16102 t15520)))
(.left true 1677734375000000000000000000
(.right false 514500000000000000000000000
(.left false 437500000000000000000000000
(.stop 47 t16103 t15519)
(.stop 47 t16104 t15519))
(.left false 437500000000000000000000000
(.stop 47 t16103 t15520)
(.stop 47 t16104 t15520)))
(.right false 514500000000000000000000000
(.stop 47 t16105 t15519)
(.stop 31 t16105 t15520)))))
(.left false 375000000000000000000000000
(.right false 343000000000000000000000000
(.left true 2437109375000000000000000000
(.stop 31 t15604 t15516)
(.stop 23 t15605 t15516))
(.left true 2437109375000000000000000000
(.stop 31 t15604 t16096)
(.stop 23 t15605 t16096)))
(.right false 343000000000000000000000000
(.left true 2437109375000000000000000000
(.stop 63 t15606 t15516)
(.stop 23 t15609 t15516))
(.left true 2437109375000000000000000000
(.stop 31 t15606 t16096)
(.stop 23 t15609 t16096))))))
(.left false 250000000000000000000000000
(.left true 3860937500000000000000000000
(.right false 343000000000000000000000000
(.left false 125000000000000000000000000
(.stop 23 t16106 t15516)
(.stop 23 t16107 t15516))
(.left false 125000000000000000000000000
(.stop 23 t16106 t16096)
(.stop 23 t16107 t16096)))
(.left false 125000000000000000000000000
(.stop 23 t15614 t16108)
(.stop 31 t15615 t16108)))
(.left true 3860937500000000000000000000
(.left false 375000000000000000000000000
(.right false 343000000000000000000000000
(.stop 31 t16109 t15516)
(.stop 23 t16109 t16096))
(.right false 343000000000000000000000000
(.left true 3348359375000000000000000000
(.stop 23 t15618 t15516)
(.stop 23 t15619 t15516))
(.stop 31 t16110 t16096)))
(.left false 375000000000000000000000000
(.left true 4411484375000000000000000000
(.stop 23 t16111 t16108)
(.stop 15 t16112 t16108))
(.left true 4411484375000000000000000000
(.stop 23 t15621 t16108)
(.stop 15 t15622 t16108)))))))
(.left true 1355000000000000000000000000
(.left false 750000000000000000000000000
(.left true 443750000000000000000000000
(.right false 343000000000000000000000000
(.right false 171500000000000000000000000
(.left false 625000000000000000000000000
(.stop 95 t15623 t15517)
(.stop 95 t15626 t15517))
(.left false 625000000000000000000000000
(.left true 215937500000000000000000000
(.stop 47 t15624 t15518)
(.stop 95 t15625 t15518))
(.right false 257250000000000000000000000
(.stop 95 t15626 t15521)
(.stop 95 t15626 t15522))))
(.right false 514500000000000000000000000
(.left false 625000000000000000000000000
(.left true 215937500000000000000000000
(.stop 63 t15624 t15519)
(.left true 310859375000000000000000000
(.stop 63 t15629 t15519)
(.stop 63 t15630 t15519)))
(.left true 215937500000000000000000000
(.stop 63 t15627 t15519)
(.stop 95 t15628 t15519)))
(.left false 625000000000000000000000000
(.left true 215937500000000000000000000
(.stop 63 t15624 t15520)
(.left true 310859375000000000000000000
(.stop 63 t15629 t15520)
(.stop 63 t15630 t15520)))
(.left true 215937500000000000000000000
(.stop 63 t15627 t15520)
(.stop 95 t15628 t15520)))))
(.right false 343000000000000000000000000
(.left true 823437500000000000000000000
(.left false 625000000000000000000000000
(.right false 171500000000000000000000000
(.left true 614609375000000000000000000
(.stop 63 t15631 t15517)
(.stop 95 t15632 t15517))
(.left true 614609375000000000000000000
(.stop 63 t15631 t15518)
(.left false 562500000000000000000000000
(.stop 63 t15633 t15518)
(.stop 63 t15634 t15518))))
(.right false 171500000000000000000000000
(.left true 614609375000000000000000000
(.stop 63 t15635 t15517)
(.stop 95 t15636 t15517))
(.left true 614609375000000000000000000
(.stop 63 t15635 t15518)
(.right false 257250000000000000000000000
(.stop 95 t15636 t15521)
(.stop 95 t15636 t15522)))))
(.left false 625000000000000000000000000
(.left true 1070234375000000000000000000
(.right false 171500000000000000000000000
(.left false 562500000000000000000000000
(.left true 942089843750000000000000000
(.stop 63 t15641 t15517)
(.stop 63 t15642 t15517))
(.left true 942089843750000000000000000
(.stop 63 t15643 t15517)
(.stop 95 t15644 t15517)))
(.left false 562500000000000000000000000
(.left true 942089843750000000000000000
(.stop 63 t15641 t15518)
(.stop 63 t15642 t15518))
(.left true 942089843750000000000000000
(.stop 63 t15643 t15518)
(.stop 63 t15644 t15518))))
(.left false 562500000000000000000000000
(.right false 171500000000000000000000000
(.left true 1207871093750000000000000000
(.left true 1137866210937500000000000000
(.stop 63 t15645 t15517)
(.left false 531250000000000000000000000
(.stop 63 t15662 t15517)
(.stop 63 t15663 t15517)))
(.left true 1280249023437500000000000000
(.left false 531250000000000000000000000
(.stop 63 t15647 t15517)
(.right false 85750000000000000000000000
(.stop 63 t15648 t16113)
(.stop 47 t15648 t16114)))
(.left false 531250000000000000000000000
(.stop 63 t15649 t15517)
(.right false 85750000000000000000000000
(.stop 63 t15650 t16113)
(.stop 47 t15650 t16114)))))
(.left true 1207871093750000000000000000
(.stop 63 t16115 t15518)
(.stop 63 t16116 t15518)))
(.right false 171500000000000000000000000
(.left true 1207871093750000000000000000
(.left true 1137866210937500000000000000
(.stop 95 t15651 t15517)
(.left false 593750000000000000000000000
(.stop 95 t15652 t15517)
(.right false 85750000000000000000000000
(.stop 63 t15653 t16113)
(.stop 63 t15653 t16114))))
(.left true 1280249023437500000000000000
(.left false 593750000000000000000000000
(.right false 85750000000000000000000000
(.stop 95 t15654 t16113)
(.stop 63 t15654 t16114))
(.right false 85750000000000000000000000
(.stop 95 t15655 t16113)
(.stop 63 t15655 t16114)))
(.left false 593750000000000000000000000
(.right false 85750000000000000000000000
(.stop 95 t15656 t16113)
(.stop 47 t15656 t16114))
(.right false 85750000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t15657 t16117)
(.stop 47 t15657 t16118))
(.stop 63 t15657 t16114)))))
(.left true 1207871093750000000000000000
(.stop 95 t16119 t15518)
(.stop 95 t16120 t15518)))))
(.left true 1070234375000000000000000000
(.right false 171500000000000000000000000
(.left false 687500000000000000000000000
(.left true 942089843750000000000000000
(.stop 63 t15670 t15517)
(.stop 95 t15671 t15517))
(.left true 942089843750000000000000000
(.stop 63 t15672 t15517)
(.stop 95 t15673 t15517)))
(.left false 687500000000000000000000000
(.left true 942089843750000000000000000
(.stop 63 t15670 t15518)
(.stop 63 t15671 t15518))
(.left true 942089843750000000000000000
(.stop 63 t15672 t15518)
(.stop 95 t15673 t15518))))
(.right false 171500000000000000000000000
(.left false 687500000000000000000000000
(.left true 1207871093750000000000000000
(.right false 85750000000000000000000000
(.left true 1137866210937500000000000000
(.stop 95 t15674 t16113)
(.left false 656250000000000000000000000
(.stop 95 t15675 t16113)
(.stop 95 t15676 t16113)))
(.stop 95 t16121 t16114))
(.left false 656250000000000000000000000
(.left true 1280249023437500000000000000
(.right false 85750000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t15677 t16117)
(.stop 47 t15677 t16118))
(.stop 63 t15677 t16114))
(.right false 85750000000000000000000000
(.right true 163750000000000000000000000
(.left true 1317327880859375000000000000
(.stop 95 t15679 t16117)
(.stop 95 t15680 t16117))
(.stop 47 t15678 t16118))
(.stop 63 t15678 t16114)))
(.left true 1280249023437500000000000000
(.right false 85750000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t15681 t16117)
(.stop 47 t15681 t16118))
(.stop 63 t15681 t16114))
(.right false 85750000000000000000000000
(.right true 163750000000000000000000000
(.left true 1317327880859375000000000000
(.stop 95 t15682 t16117)
(.stop 127 t15683 t16117))
(.stop 47 t15719 t16118))
(.stop 63 t15719 t16114)))))
(.left true 1207871093750000000000000000
(.right false 85750000000000000000000000
(.left false 718750000000000000000000000
(.left true 1137866210937500000000000000
(.stop 63 t15686 t16113)
(.stop 95 t15687 t16113))
(.left true 1137866210937500000000000000
(.stop 63 t15688 t16113)
(.stop 95 t15689 t16113)))
(.stop 159 t16122 t16114))
(.left false 718750000000000000000000000
(.left true 1280249023437500000000000000
(.right false 85750000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t15691 t16117)
(.stop 47 t15691 t16118))
(.stop 63 t15691 t16114))
(.right false 85750000000000000000000000
(.right true 163750000000000000000000000
(.left true 1317327880859375000000000000
(.stop 95 t15692 t16117)
(.left false 703125000000000000000000000
(.stop 95 t15693 t16117)
(.stop 95 t15694 t16117)))
(.stop 47 t15720 t16118))
(.stop 63 t15720 t16114)))
(.left true 1280249023437500000000000000
(.right false 85750000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t15695 t16117)
(.stop 47 t15695 t16118))
(.stop 63 t15695 t16114))
(.right false 85750000000000000000000000
(.right true 163750000000000000000000000
(.left true 1317327880859375000000000000
(.stop 95 t15696 t16117)
(.left false 734375000000000000000000000
(.stop 95 t15697 t16117)
(.stop 95 t15698 t16117)))
(.stop 47 t15721 t16118))
(.stop 63 t15721 t16114))))))
(.left false 687500000000000000000000000
(.left true 1207871093750000000000000000
(.right false 257250000000000000000000000
(.stop 63 t16121 t15521)
(.stop 63 t16121 t15522))
(.right false 257250000000000000000000000
(.stop 63 t16123 t15521)
(.stop 63 t16123 t15522)))
(.left true 1207871093750000000000000000
(.right false 257250000000000000000000000
(.stop 95 t16122 t15521)
(.stop 63 t16122 t15522))
(.right false 257250000000000000000000000
(.stop 95 t16124 t15521)
(.stop 63 t16124 t15522))))))))
(.left true 823437500000000000000000000
(.left false 625000000000000000000000000
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.stop 63 t15631 t15519)
(.left false 562500000000000000000000000
(.stop 63 t15633 t15519)
(.stop 63 t15634 t15519)))
(.left true 614609375000000000000000000
(.stop 95 t15631 t15520)
(.left false 562500000000000000000000000
(.stop 63 t15633 t15520)
(.stop 63 t15634 t15520))))
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.stop 63 t15635 t15519)
(.left false 687500000000000000000000000
(.stop 63 t15637 t15519)
(.stop 95 t15638 t15519)))
(.left true 614609375000000000000000000
(.stop 95 t15635 t15520)
(.stop 127 t15636 t15520))))
(.left false 625000000000000000000000000
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t16125 t15519)
(.left true 942089843750000000000000000
(.stop 63 t15643 t15519)
(.stop 63 t15644 t15519)))
(.left false 562500000000000000000000000
(.stop 63 t16125 t15520)
(.stop 95 t16126 t15520)))
(.right false 514500000000000000000000000
(.left false 562500000000000000000000000
(.stop 63 t16127 t15519)
(.left true 1207871093750000000000000000
(.stop 63 t16119 t15519)
(.stop 47 t16120 t15519)))
(.left false 562500000000000000000000000
(.stop 63 t16127 t15520)
(.stop 63 t16128 t15520))))
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.left false 687500000000000000000000000
(.left true 942089843750000000000000000
(.stop 63 t15670 t15519)
(.stop 63 t15671 t15519))
(.left true 942089843750000000000000000
(.stop 63 t15672 t15519)
(.stop 63 t15673 t15519)))
(.left false 687500000000000000000000000
(.stop 95 t16129 t15520)
(.stop 95 t16130 t15520)))
(.right false 514500000000000000000000000
(.left false 687500000000000000000000000
(.left true 1207871093750000000000000000
(.stop 63 t16121 t15519)
(.stop 63 t16123 t15519))
(.left true 1207871093750000000000000000
(.stop 63 t16122 t15519)
(.stop 63 t16124 t15519)))
(.left false 687500000000000000000000000
(.stop 63 t16131 t15520)
(.stop 95 t16132 t15520))))))))
(.left true 443750000000000000000000000
(.right false 343000000000000000000000000
(.right false 171500000000000000000000000
(.left false 875000000000000000000000000
(.stop 63 t16133 t15517)
(.stop 63 t16134 t15517))
(.right false 257250000000000000000000000
(.left false 875000000000000000000000000
(.stop 63 t16133 t15521)
(.stop 63 t16134 t15521))
(.left true 215937500000000000000000000
(.stop 63 t15731 t15522)
(.stop 95 t16135 t15522))))
(.right false 514500000000000000000000000
(.left true 215937500000000000000000000
(.stop 63 t15731 t15519)
(.left false 875000000000000000000000000
(.stop 95 t15732 t15519)
(.stop 95 t15733 t15519)))
(.left true 215937500000000000000000000
(.stop 63 t15731 t15520)
(.left false 875000000000000000000000000
(.stop 95 t15732 t15520)
(.stop 95 t15733 t15520)))))
(.right false 343000000000000000000000000
(.left true 823437500000000000000000000
(.left false 875000000000000000000000000
(.right false 171500000000000000000000000
(.left true 614609375000000000000000000
(.stop 63 t15734 t15517)
(.stop 95 t15735 t15517))
(.left true 614609375000000000000000000
(.stop 63 t15734 t15518)
(.right false 257250000000000000000000000
(.stop 95 t15735 t15521)
(.stop 95 t15735 t15522))))
(.right false 171500000000000000000000000
(.left true 614609375000000000000000000
(.stop 63 t15736 t15517)
(.stop 95 t15737 t15517))
(.left true 614609375000000000000000000
(.stop 63 t15736 t15518)
(.right false 257250000000000000000000000
(.stop 63 t15737 t15521)
(.stop 95 t15737 t15522)))))
(.left false 875000000000000000000000000
(.left true 1070234375000000000000000000
(.right false 171500000000000000000000000
(.left false 812500000000000000000000000
(.left true 942089843750000000000000000
(.stop 63 t15740 t15517)
(.stop 95 t15741 t15517))
(.left true 942089843750000000000000000
(.stop 63 t15742 t15517)
(.stop 95 t15743 t15517)))
(.left false 812500000000000000000000000
(.left true 942089843750000000000000000
(.stop 63 t15740 t15518)
(.stop 95 t15741 t15518))
(.right false 257250000000000000000000000
(.stop 95 t16136 t15521)
(.stop 95 t16136 t15522))))
(.right false 171500000000000000000000000
(.left false 812500000000000000000000000
(.left true 1207871093750000000000000000
(.right false 85750000000000000000000000
(.left false 781250000000000000000000000
(.left true 1137866210937500000000000000
(.stop 63 t15744 t16113)
(.stop 95 t15745 t16113))
(.stop 95 t15746 t16113))
(.stop 127 t15780 t16114))
(.left false 781250000000000000000000000
(.left true 1280249023437500000000000000
(.right false 85750000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t15750 t16117)
(.stop 47 t15750 t16118))
(.stop 63 t15750 t16114))
(.right false 85750000000000000000000000
(.right true 163750000000000000000000000
(.left true 1317327880859375000000000000
(.stop 95 t15751 t16117)
(.left false 765625000000000000000000000
(.stop 95 t15752 t16117)
(.stop 95 t15753 t16117)))
(.stop 47 t15772 t16118))
(.stop 95 t15772 t16114)))
(.right false 85750000000000000000000000
(.left true 1280249023437500000000000000
(.right true 163750000000000000000000000
(.stop 95 t15754 t16117)
(.stop 47 t15754 t16118))
(.right true 163750000000000000000000000
(.left true 1317327880859375000000000000
(.stop 95 t15755 t16117)
(.stop 127 t15756 t16117))
(.stop 47 t15761 t16118)))
(.left true 1280249023437500000000000000
(.stop 63 t15754 t16114)
(.stop 95 t15761 t16114)))))
(.left true 1207871093750000000000000000
(.right false 85750000000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t15762 t16113)
(.stop 95 t15763 t16113))
(.stop 95 t15773 t16114))
(.left false 843750000000000000000000000
(.right false 85750000000000000000000000
(.left true 1280249023437500000000000000
(.stop 95 t15764 t16113)
(.right true 163750000000000000000000000
(.left true 1317327880859375000000000000
(.stop 95 t15766 t16117)
(.stop 95 t15767 t16117))
(.stop 47 t15765 t16118)))
(.stop 159 t16137 t16114))
(.right false 85750000000000000000000000
(.left true 1280249023437500000000000000
(.stop 95 t15768 t16113)
(.right true 163750000000000000000000000
(.stop 95 t15769 t16117)
(.stop 47 t15769 t16118)))
(.stop 127 t15781 t16114)))))
(.left false 812500000000000000000000000
(.left true 1207871093750000000000000000
(.right false 257250000000000000000000000
(.stop 95 t15780 t15521)
(.stop 63 t15780 t15522))
(.right false 257250000000000000000000000
(.stop 95 t16138 t15521)
(.stop 63 t16138 t15522)))
(.left true 1207871093750000000000000000
(.right false 257250000000000000000000000
(.stop 95 t15773 t15521)
(.stop 63 t15773 t15522))
(.right false 257250000000000000000000000
(.stop 95 t16139 t15521)
(.stop 95 t16139 t15522))))))
(.left true 1070234375000000000000000000
(.right false 171500000000000000000000000
(.left false 937500000000000000000000000
(.left true 942089843750000000000000000
(.stop 63 t15784 t15517)
(.stop 95 t15785 t15517))
(.left true 942089843750000000000000000
(.stop 63 t15786 t15517)
(.stop 63 t15787 t15517)))
(.left false 937500000000000000000000000
(.right false 257250000000000000000000000
(.stop 95 t15782 t15521)
(.stop 95 t15782 t15522))
(.right false 257250000000000000000000000
(.stop 95 t15783 t15521)
(.stop 95 t15783 t15522))))
(.right false 171500000000000000000000000
(.left false 937500000000000000000000000
(.left true 1207871093750000000000000000
(.right false 85750000000000000000000000
(.stop 127 t15794 t16113)
(.stop 95 t15794 t16114))
(.right false 85750000000000000000000000
(.left false 906250000000000000000000000
(.left true 1280249023437500000000000000
(.stop 95 t15790 t16113)
(.stop 159 t15791 t16113))
(.left true 1280249023437500000000000000
(.stop 95 t15792 t16113)
(.stop 95 t15793 t16113)))
(.left false 906250000000000000000000000
(.stop 95 t16140 t16114)
(.stop 95 t15799 t16114))))
(.left true 1207871093750000000000000000
(.right false 85750000000000000000000000
(.stop 95 t15795 t16113)
(.stop 95 t15795 t16114))
(.right false 85750000000000000000000000
(.left false 968750000000000000000000000
(.left true 1280249023437500000000000000
(.stop 95 t15796 t16113)
(.stop 95 t15797 t16113))
(.stop 95 t15798 t16113))
(.left false 968750000000000000000000000
(.stop 95 t16141 t16114)
(.stop 95 t15798 t16114)))))
(.left false 937500000000000000000000000
(.left true 1207871093750000000000000000
(.right false 257250000000000000000000000
(.stop 95 t15794 t15521)
(.stop 63 t15794 t15522))
(.right false 257250000000000000000000000
(.stop 95 t15803 t15521)
(.stop 95 t15803 t15522)))
(.left true 1207871093750000000000000000
(.right false 257250000000000000000000000
(.stop 95 t15795 t15521)
(.stop 63 t15795 t15522))
(.right false 257250000000000000000000000
(.stop 95 t15800 t15521)
(.stop 95 t15800 t15522))))))))
(.left true 823437500000000000000000000
(.right false 514500000000000000000000000
(.left false 875000000000000000000000000
(.left true 614609375000000000000000000
(.stop 63 t15734 t15519)
(.right false 428750000000000000000000000
(.stop 95 t15735 t16142)
(.stop 95 t15735 t16143)))
(.left true 614609375000000000000000000
(.stop 63 t15736 t15519)
(.stop 95 t15737 t15519)))
(.left false 875000000000000000000000000
(.left true 614609375000000000000000000
(.stop 95 t15734 t15520)
(.stop 95 t15735 t15520))
(.left true 614609375000000000000000000
(.stop 63 t15736 t15520)
(.stop 95 t15737 t15520))))
(.left false 875000000000000000000000000
(.right false 514500000000000000000000000
(.left true 1070234375000000000000000000
(.left false 812500000000000000000000000
(.left true 942089843750000000000000000
(.stop 63 t15740 t15519)
(.stop 63 t15741 t15519))
(.left true 942089843750000000000000000
(.stop 63 t15742 t15519)
(.stop 63 t15743 t15519)))
(.left false 812500000000000000000000000
(.left true 1207871093750000000000000000
(.stop 95 t15780 t15519)
(.stop 63 t16138 t15519))
(.left true 1207871093750000000000000000
(.stop 95 t15773 t15519)
(.stop 95 t16139 t15519))))
(.left true 1070234375000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t16144 t15520)
(.stop 95 t16136 t15520))
(.left false 812500000000000000000000000
(.stop 95 t16145 t15520)
(.stop 127 t16146 t15520))))
(.right false 514500000000000000000000000
(.left true 1070234375000000000000000000
(.left false 937500000000000000000000000
(.left true 942089843750000000000000000
(.stop 63 t15784 t15519)
(.stop 63 t15785 t15519))
(.left true 942089843750000000000000000
(.stop 63 t15786 t15519)
(.stop 63 t15787 t15519)))
(.left false 937500000000000000000000000
(.left true 1207871093750000000000000000
(.stop 95 t15794 t15519)
(.stop 95 t15803 t15519))
(.left true 1207871093750000000000000000
(.stop 95 t15795 t15519)
(.stop 95 t15800 t15519))))
(.left true 1070234375000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t15782 t15520)
(.stop 95 t15783 t15520))
(.left false 937500000000000000000000000
(.stop 127 t16147 t15520)
(.stop 127 t16148 t15520)))))))))
(.left false 750000000000000000000000000
(.left true 2873750000000000000000000000
(.left true 2038437500000000000000000000
(.left false 625000000000000000000000000
(.right false 343000000000000000000000000
(.left true 1677734375000000000000000000
(.left false 562500000000000000000000000
(.left true 1511621093750000000000000000
(.right false 171500000000000000000000000
(.left true 1432124023437500000000000000
(.left false 531250000000000000000000000
(.stop 63 t15804 t15517)
(.stop 95 t15805 t15517))
(.left false 531250000000000000000000000
(.stop 47 t15807 t15517)
(.stop 63 t15808 t15517)))
(.stop 47 t16149 t15518))
(.right false 171500000000000000000000000
(.left true 1593491210937500000000000000
(.stop 63 t15809 t15517)
(.stop 47 t15810 t15517))
(.stop 47 t16150 t15518)))
(.left true 1511621093750000000000000000
(.right false 171500000000000000000000000
(.left false 593750000000000000000000000
(.left true 1432124023437500000000000000
(.right false 85750000000000000000000000
(.stop 95 t15811 t16113)
(.stop 47 t15811 t16114))
(.right false 85750000000000000000000000
(.stop 63 t15812 t16113)
(.stop 47 t15812 t16114)))
(.left true 1432124023437500000000000000
(.right false 85750000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t15813 t16117)
(.stop 47 t15813 t16118))
(.stop 63 t15813 t16114))
(.right false 85750000000000000000000000
(.stop 95 t15814 t16113)
(.stop 47 t15814 t16114))))
(.stop 63 t16151 t15518))
(.right false 171500000000000000000000000
(.left false 593750000000000000000000000
(.left true 1593491210937500000000000000
(.stop 63 t15824 t15517)
(.stop 47 t15825 t15517))
(.left true 1593491210937500000000000000
(.stop 63 t15816 t15517)
(.stop 47 t15817 t15517)))
(.stop 47 t16152 t15518))))
(.left false 562500000000000000000000000
(.left true 1853339843750000000000000000
(.right false 171500000000000000000000000
(.stop 47 t15818 t15517)
(.stop 31 t15818 t15518))
(.stop 47 t15819 t15516))
(.left true 1853339843750000000000000000
(.right false 171500000000000000000000000
(.stop 47 t15820 t15517)
(.stop 47 t15820 t15518))
(.stop 47 t15821 t15516))))
(.left true 1677734375000000000000000000
(.right false 514500000000000000000000000
(.left false 562500000000000000000000000
(.stop 63 t16153 t15519)
(.left true 1511621093750000000000000000
(.stop 47 t16151 t15519)
(.stop 47 t16152 t15519)))
(.left false 562500000000000000000000000
(.stop 47 t16153 t15520)
(.stop 47 t16154 t15520)))
(.right false 514500000000000000000000000
(.left false 562500000000000000000000000
(.stop 31 t16155 t15519)
(.stop 47 t16156 t15519))
(.stop 47 t16157 t15520))))
(.right false 343000000000000000000000000
(.left true 1677734375000000000000000000
(.left false 687500000000000000000000000
(.left true 1511621093750000000000000000
(.right false 171500000000000000000000000
(.left false 656250000000000000000000000
(.left true 1432124023437500000000000000
(.right false 85750000000000000000000000
(.right true 163750000000000000000000000
(.left true 1393265380859375000000000000
(.stop 95 t15826 t16117)
(.stop 95 t15827 t16117))
(.stop 47 t15880 t16118))
(.stop 63 t15880 t16114))
(.right false 85750000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t15828 t16117)
(.stop 47 t15828 t16118))
(.stop 47 t15828 t16114)))
(.left true 1432124023437500000000000000
(.right false 85750000000000000000000000
(.right true 163750000000000000000000000
(.left true 1393265380859375000000000000
(.stop 127 t15829 t16117)
(.stop 127 t15830 t16117))
(.stop 47 t15881 t16118))
(.stop 63 t15881 t16114))
(.right false 85750000000000000000000000
(.right true 163750000000000000000000000
(.left true 1471575927734375000000000000
(.stop 95 t15835 t16117)
(.stop 95 t15836 t16117))
(.stop 47 t15882 t16118))
(.stop 63 t15882 t16114))))
(.left false 656250000000000000000000000
(.stop 63 t16158 t15518)
(.stop 63 t16159 t15518)))
(.right false 171500000000000000000000000
(.left false 656250000000000000000000000
(.left true 1593491210937500000000000000
(.right false 85750000000000000000000000
(.stop 63 t15839 t16113)
(.stop 47 t15839 t16114))
(.stop 47 t15840 t15517))
(.left true 1593491210937500000000000000
(.right false 85750000000000000000000000
(.stop 95 t15841 t16113)
(.stop 47 t15841 t16114))
(.stop 63 t15842 t15517)))
(.stop 63 t16160 t15518)))
(.left true 1511621093750000000000000000
(.right false 171500000000000000000000000
(.left false 718750000000000000000000000
(.left true 1432124023437500000000000000
(.right false 85750000000000000000000000
(.right true 163750000000000000000000000
(.left true 1393265380859375000000000000
(.left false 703125000000000000000000000
(.stop 95 t15843 t16117)
(.stop 95 t15844 t16117))
(.left false 703125000000000000000000000
(.stop 95 t15845 t16117)
(.stop 95 t15846 t16117)))
(.stop 47 t15895 t16118))
(.stop 63 t15895 t16114))
(.right false 85750000000000000000000000
(.right true 163750000000000000000000000
(.left true 1471575927734375000000000000
(.left false 703125000000000000000000000
(.stop 95 t15847 t16117)
(.stop 95 t15848 t16117))
(.stop 95 t15849 t16117))
(.stop 47 t15897 t16118))
(.stop 63 t15897 t16114)))
(.left true 1432124023437500000000000000
(.right false 85750000000000000000000000
(.right true 163750000000000000000000000
(.left true 1393265380859375000000000000
(.left false 734375000000000000000000000
(.stop 95 t15850 t16117)
(.stop 95 t15851 t16117))
(.left false 734375000000000000000000000
(.stop 95 t15852 t16117)
(.stop 95 t15853 t16117)))
(.stop 47 t15890 t16118))
(.stop 63 t15890 t16114))
(.right false 85750000000000000000000000
(.right true 163750000000000000000000000
(.left true 1471575927734375000000000000
(.left false 734375000000000000000000000
(.stop 95 t15854 t16117)
(.stop 95 t15855 t16117))
(.left false 734375000000000000000000000
(.stop 95 t15857 t16117)
(.stop 95 t15858 t16117)))
(.stop 47 t15898 t16118))
(.stop 63 t15898 t16114))))
(.right false 257250000000000000000000000
(.stop 95 t16161 t15521)
(.stop 63 t16161 t15522)))
(.right false 171500000000000000000000000
(.left false 718750000000000000000000000
(.left true 1593491210937500000000000000
(.right false 85750000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t15863 t16117)
(.stop 47 t15863 t16118))
(.stop 47 t15863 t16114))
(.stop 95 t15864 t15517))
(.left true 1593491210937500000000000000
(.right false 85750000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t15865 t16117)
(.stop 47 t15865 t16118))
(.stop 63 t15865 t16114))
(.right false 85750000000000000000000000
(.stop 63 t15868 t16113)
(.stop 47 t15868 t16114))))
(.stop 95 t16162 t15518))))
(.left false 687500000000000000000000000
(.left true 1853339843750000000000000000
(.right false 171500000000000000000000000
(.left false 656250000000000000000000000
(.stop 47 t15899 t15517)
(.stop 47 t15900 t15517))
(.stop 47 t15869 t15518))
(.stop 47 t15870 t15516))
(.left true 1853339843750000000000000000
(.right false 171500000000000000000000000
(.left false 718750000000000000000000000
(.stop 63 t15871 t15517)
(.stop 95 t15872 t15517))
(.stop 47 t16163 t15518))
(.right false 171500000000000000000000000
(.stop 47 t15873 t15517)
(.stop 31 t15873 t15518)))))
(.left true 1677734375000000000000000000
(.right false 514500000000000000000000000
(.left false 687500000000000000000000000
(.left true 1511621093750000000000000000
(.stop 47 t16164 t15519)
(.stop 47 t16160 t15519))
(.left true 1511621093750000000000000000
(.stop 63 t16161 t15519)
(.stop 47 t16162 t15519)))
(.left false 687500000000000000000000000
(.stop 63 t16165 t15520)
(.stop 63 t16166 t15520)))
(.right false 514500000000000000000000000
(.left false 687500000000000000000000000
(.stop 47 t16167 t15519)
(.stop 47 t16168 t15519))
(.left false 687500000000000000000000000
(.stop 47 t16167 t15520)
(.stop 47 t16168 t15520))))))
(.left false 625000000000000000000000000
(.right false 343000000000000000000000000
(.left true 2437109375000000000000000000
(.left false 562500000000000000000000000
(.stop 31 t15903 t15516)
(.stop 47 t15904 t15516))
(.stop 31 t15905 t15516))
(.left true 2437109375000000000000000000
(.stop 47 t16169 t16096)
(.stop 23 t15905 t16096)))
(.right false 343000000000000000000000000
(.left true 2437109375000000000000000000
(.left false 687500000000000000000000000
(.stop 47 t15906 t15516)
(.left true 2233027343750000000000000000
(.stop 31 t15910 t15516)
(.stop 31 t15911 t15516)))
(.stop 47 t15912 t15516))
(.left true 2437109375000000000000000000
(.left false 687500000000000000000000000
(.stop 31 t15906 t16096)
(.stop 47 t15907 t16096))
(.stop 31 t15912 t16096)))))
(.left true 3860937500000000000000000000
(.left false 625000000000000000000000000
(.left true 3348359375000000000000000000
(.right false 343000000000000000000000000
(.stop 23 t15913 t15516)
(.stop 23 t15913 t16096))
(.stop 23 t15914 t16108))
(.left true 3348359375000000000000000000
(.right false 343000000000000000000000000
(.stop 23 t15915 t15516)
(.stop 23 t15915 t16096))
(.right false 343000000000000000000000000
(.stop 23 t15916 t15516)
(.stop 15 t15916 t16096))))
(.left false 625000000000000000000000000
(.left true 4411484375000000000000000000
(.stop 23 t15917 t16108)
(.stop 15 t15918 t16108))
(.left true 4411484375000000000000000000
(.stop 23 t15919 t16108)
(.stop 15 t15920 t16108)))))
(.left true 2873750000000000000000000000
(.left true 2038437500000000000000000000
(.left false 875000000000000000000000000
(.right false 343000000000000000000000000
(.left true 1677734375000000000000000000
(.left false 812500000000000000000000000
(.right false 171500000000000000000000000
(.left true 1511621093750000000000000000
(.left false 781250000000000000000000000
(.left true 1432124023437500000000000000
(.right false 85750000000000000000000000
(.right true 163750000000000000000000000
(.left true 1393265380859375000000000000
(.left false 765625000000000000000000000
(.stop 95 t15921 t16117)
(.stop 95 t15922 t16117))
(.left false 765625000000000000000000000
(.stop 95 t15923 t16117)
(.stop 95 t15924 t16117)))
(.stop 47 t15993 t16118))
(.stop 63 t15993 t16114))
(.right false 85750000000000000000000000
(.right true 163750000000000000000000000
(.left true 1471575927734375000000000000
(.left false 765625000000000000000000000
(.stop 95 t15925 t16117)
(.stop 95 t15926 t16117))
(.left false 765625000000000000000000000
(.stop 95 t15927 t16117)
(.stop 95 t15928 t16117)))
(.stop 47 t16000 t16118))
(.stop 63 t16000 t16114)))
(.left true 1432124023437500000000000000
(.right false 85750000000000000000000000
(.right true 163750000000000000000000000
(.left true 1393265380859375000000000000
(.left false 796875000000000000000000000
(.stop 95 t15929 t16117)
(.stop 95 t15930 t16117))
(.left false 796875000000000000000000000
(.stop 95 t15931 t16117)
(.stop 95 t15932 t16117)))
(.stop 47 t15995 t16118))
(.stop 95 t15995 t16114))
(.right false 85750000000000000000000000
(.right true 163750000000000000000000000
(.left false 796875000000000000000000000
(.left true 1471575927734375000000000000
(.stop 95 t15933 t16117)
(.stop 95 t15934 t16117))
(.left true 1471575927734375000000000000
(.stop 95 t15935 t16117)
(.stop 95 t15936 t16117)))
(.stop 47 t15996 t16118))
(.stop 63 t15996 t16114))))
(.left false 781250000000000000000000000
(.left true 1593491210937500000000000000
(.right false 85750000000000000000000000
(.right true 163750000000000000000000000
(.left false 765625000000000000000000000
(.stop 95 t15937 t16117)
(.stop 95 t15938 t16117))
(.stop 47 t16002 t16118))
(.stop 63 t16002 t16114))
(.right false 85750000000000000000000000
(.stop 95 t15939 t16113)
(.stop 47 t15939 t16114)))
(.left true 1593491210937500000000000000
(.right false 85750000000000000000000000
(.right true 163750000000000000000000000
(.left false 796875000000000000000000000
(.stop 95 t15940 t16117)
(.stop 95 t15941 t16117))
(.stop 47 t16003 t16118))
(.stop 63 t16003 t16114))
(.right false 85750000000000000000000000
(.stop 95 t15942 t16113)
(.stop 47 t15942 t16114)))))
(.left true 1511621093750000000000000000
(.right false 257250000000000000000000000
(.stop 95 t16170 t15521)
(.stop 63 t16170 t15522))
(.left false 781250000000000000000000000
(.stop 63 t16171 t15518)
(.stop 63 t16172 t15518))))
(.right false 171500000000000000000000000
(.left true 1511621093750000000000000000
(.left false 843750000000000000000000000
(.left true 1432124023437500000000000000
(.right false 85750000000000000000000000
(.right true 163750000000000000000000000
(.left false 828125000000000000000000000
(.left true 1393265380859375000000000000
(.stop 95 t15947 t16117)
(.stop 95 t15948 t16117))
(.stop 127 t15949 t16117))
(.stop 47 t16004 t16118))
(.stop 95 t16004 t16114))
(.right false 85750000000000000000000000
(.right true 163750000000000000000000000
(.left false 828125000000000000000000000
(.left true 1471575927734375000000000000
(.stop 95 t15952 t16117)
(.stop 95 t15953 t16117))
(.stop 127 t15954 t16117))
(.stop 47 t16005 t16118))
(.stop 63 t16005 t16114)))
(.left true 1432124023437500000000000000
(.right false 85750000000000000000000000
(.right true 163750000000000000000000000
(.left false 859375000000000000000000000
(.stop 127 t15957 t16117)
(.stop 95 t15958 t16117))
(.stop 47 t15965 t16118))
(.stop 95 t15965 t16114))
(.right false 85750000000000000000000000
(.right true 163750000000000000000000000
(.left false 859375000000000000000000000
(.stop 95 t15959 t16117)
(.stop 95 t15960 t16117))
(.stop 47 t16006 t16118))
(.stop 63 t16006 t16114))))
(.left false 843750000000000000000000000
(.left true 1593491210937500000000000000
(.right false 85750000000000000000000000
(.left false 828125000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t15970 t16117)
(.stop 47 t15970 t16118))
(.right true 163750000000000000000000000
(.stop 95 t15971 t16117)
(.stop 47 t15971 t16118)))
(.stop 63 t16007 t16114))
(.right false 85750000000000000000000000
(.stop 95 t15972 t16113)
(.stop 63 t15972 t16114)))
(.left true 1593491210937500000000000000
(.right false 85750000000000000000000000
(.left false 859375000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t15973 t16117)
(.stop 47 t15973 t16118))
(.right true 163750000000000000000000000
(.stop 95 t15974 t16117)
(.stop 47 t15974 t16118)))
(.stop 63 t16012 t16114))
(.right false 85750000000000000000000000
(.stop 95 t15975 t16113)
(.stop 63 t15975 t16114)))))
(.left true 1511621093750000000000000000
(.right false 257250000000000000000000000
(.stop 95 t16173 t15521)
(.stop 63 t16173 t15522))
(.left false 843750000000000000000000000
(.stop 63 t16174 t15518)
(.stop 63 t16175 t15518)))))
(.left false 812500000000000000000000000
(.left true 1853339843750000000000000000
(.right false 171500000000000000000000000
(.left false 781250000000000000000000000
(.left true 1764350585937500000000000000
(.stop 63 t16014 t15517)
(.stop 47 t16015 t15517))
(.left true 1764350585937500000000000000
(.stop 63 t15982 t15517)
(.stop 47 t15983 t15517)))
(.stop 47 t16176 t15518))
(.right false 171500000000000000000000000
(.stop 47 t15984 t15517)
(.stop 47 t15984 t15518)))
(.left true 1853339843750000000000000000
(.right false 171500000000000000000000000
(.left false 843750000000000000000000000
(.left true 1764350585937500000000000000
(.stop 63 t15987 t15517)
(.stop 47 t15988 t15517))
(.left true 1764350585937500000000000000
(.stop 63 t15989 t15517)
(.stop 47 t15990 t15517)))
(.stop 63 t16177 t15518))
(.right false 171500000000000000000000000
(.stop 63 t15991 t15517)
(.stop 47 t15991 t15518)))))
(.left true 1677734375000000000000000000
(.right false 514500000000000000000000000
(.left false 812500000000000000000000000
(.left true 1511621093750000000000000000
(.stop 63 t16170 t15519)
(.stop 47 t16178 t15519))
(.left true 1511621093750000000000000000
(.stop 63 t16173 t15519)
(.stop 63 t16179 t15519)))
(.left false 812500000000000000000000000
(.stop 95 t16180 t15520)
(.stop 95 t16181 t15520)))
(.right false 514500000000000000000000000
(.left false 812500000000000000000000000
(.stop 63 t16182 t15519)
(.stop 95 t16183 t15519))
(.left false 812500000000000000000000000
(.stop 47 t16182 t15520)
(.stop 47 t16183 t15520)))))
(.right false 343000000000000000000000000
(.left true 1677734375000000000000000000
(.left false 937500000000000000000000000
(.right false 171500000000000000000000000
(.left true 1511621093750000000000000000
(.left false 906250000000000000000000000
(.left true 1432124023437500000000000000
(.right false 85750000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t16016 t16117)
(.stop 47 t16016 t16118))
(.stop 95 t16016 t16114))
(.right false 85750000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t16019 t16117)
(.stop 47 t16019 t16118))
(.stop 63 t16019 t16114)))
(.left true 1432124023437500000000000000
(.right false 85750000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16022 t16117)
(.stop 47 t16022 t16118))
(.stop 95 t16022 t16114))
(.right false 85750000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16023 t16117)
(.stop 47 t16023 t16118))
(.stop 63 t16023 t16114))))
(.left false 906250000000000000000000000
(.left true 1593491210937500000000000000
(.right false 85750000000000000000000000
(.left false 890625000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16030 t16117)
(.stop 47 t16030 t16118))
(.stop 127 t16031 t16113))
(.stop 63 t16026 t16114))
(.right false 85750000000000000000000000
(.stop 95 t16027 t16113)
(.stop 63 t16027 t16114)))
(.left true 1593491210937500000000000000
(.right false 85750000000000000000000000
(.left false 921875000000000000000000000
(.stop 95 t16032 t16113)
(.stop 95 t16033 t16113))
(.stop 63 t16028 t16114))
(.right false 85750000000000000000000000
(.stop 95 t16029 t16113)
(.stop 63 t16029 t16114)))))
(.left true 1511621093750000000000000000
(.right false 257250000000000000000000000
(.stop 95 t16184 t15521)
(.stop 63 t16184 t15522))
(.left false 906250000000000000000000000
(.stop 95 t16185 t15518)
(.stop 95 t16186 t15518))))
(.right false 171500000000000000000000000
(.left true 1511621093750000000000000000
(.left false 968750000000000000000000000
(.left true 1432124023437500000000000000
(.right false 85750000000000000000000000
(.stop 95 t16034 t16113)
(.stop 63 t16034 t16114))
(.right false 85750000000000000000000000
(.stop 127 t16035 t16113)
(.stop 63 t16035 t16114)))
(.left true 1432124023437500000000000000
(.right false 85750000000000000000000000
(.stop 95 t16036 t16113)
(.stop 63 t16036 t16114))
(.right false 85750000000000000000000000
(.stop 95 t16037 t16113)
(.stop 63 t16037 t16114))))
(.left false 968750000000000000000000000
(.left true 1593491210937500000000000000
(.right false 85750000000000000000000000
(.stop 127 t16038 t16113)
(.stop 63 t16038 t16114))
(.right false 85750000000000000000000000
(.stop 95 t16039 t16113)
(.stop 63 t16039 t16114)))
(.left true 1593491210937500000000000000
(.right false 85750000000000000000000000
(.stop 95 t16040 t16113)
(.stop 63 t16040 t16114))
(.right false 85750000000000000000000000
(.stop 95 t16041 t16113)
(.stop 63 t16041 t16114)))))
(.left true 1511621093750000000000000000
(.right false 257250000000000000000000000
(.stop 95 t16187 t15521)
(.stop 63 t16187 t15522))
(.left false 968750000000000000000000000
(.stop 95 t16188 t15518)
(.stop 95 t16189 t15518)))))
(.left false 937500000000000000000000000
(.left true 1853339843750000000000000000
(.right false 171500000000000000000000000
(.left false 906250000000000000000000000
(.left true 1764350585937500000000000000
(.stop 95 t16042 t15517)
(.stop 63 t16043 t15517))
(.left true 1764350585937500000000000000
(.stop 95 t16044 t15517)
(.stop 63 t16045 t15517)))
(.stop 63 t16190 t15518))
(.right false 171500000000000000000000000
(.stop 95 t16046 t15517)
(.stop 47 t16046 t15518)))
(.left true 1853339843750000000000000000
(.right false 171500000000000000000000000
(.left false 968750000000000000000000000
(.left true 1764350585937500000000000000
(.stop 95 t16047 t15517)
(.stop 63 t16048 t15517))
(.left true 1764350585937500000000000000
(.stop 95 t16050 t15517)
(.stop 63 t16051 t15517)))
(.stop 95 t16191 t15518))
(.right false 171500000000000000000000000
(.left false 968750000000000000000000000
(.stop 47 t16052 t15517)
(.stop 63 t16053 t15517))
(.stop 47 t16192 t15518)))))
(.left true 1677734375000000000000000000
(.right false 514500000000000000000000000
(.left false 937500000000000000000000000
(.left true 1511621093750000000000000000
(.stop 63 t16184 t15519)
(.stop 63 t16193 t15519))
(.left true 1511621093750000000000000000
(.stop 63 t16187 t15519)
(.stop 63 t16194 t15519)))
(.left false 937500000000000000000000000
(.stop 95 t16195 t15520)
(.stop 95 t16196 t15520)))
(.left false 937500000000000000000000000
(.right false 514500000000000000000000000
(.left true 1853339843750000000000000000
(.stop 47 t16190 t15519)
(.stop 47 t16046 t15519))
(.stop 47 t16197 t15520))
(.right false 514500000000000000000000000
(.left true 1853339843750000000000000000
(.stop 47 t16191 t15519)
(.stop 47 t16192 t15519))
(.stop 63 t16198 t15520))))))
(.left false 875000000000000000000000000
(.right false 343000000000000000000000000
(.left true 2437109375000000000000000000
(.left false 812500000000000000000000000
(.left true 2233027343750000000000000000
(.stop 47 t16057 t15516)
(.stop 31 t16058 t15516))
(.left true 2233027343750000000000000000
(.stop 47 t16059 t15516)
(.stop 31 t16060 t15516)))
(.left false 812500000000000000000000000
(.stop 31 t16061 t15516)
(.stop 31 t16062 t15516)))
(.left true 2437109375000000000000000000
(.left false 812500000000000000000000000
(.stop 47 t16199 t16096)
(.right false 514500000000000000000000000
(.stop 31 t16200 t15519)
(.stop 31 t16200 t15520)))
(.left false 812500000000000000000000000
(.stop 23 t16061 t16096)
(.stop 23 t16062 t16096))))
(.right false 343000000000000000000000000
(.left true 2437109375000000000000000000
(.left false 937500000000000000000000000
(.left true 2233027343750000000000000000
(.stop 47 t16063 t15516)
(.stop 31 t16064 t15516))
(.left true 2233027343750000000000000000
(.stop 127 t16065 t15516)
(.stop 47 t16066 t15516)))
(.left false 937500000000000000000000000
(.stop 31 t16067 t15516)
(.stop 47 t16068 t15516)))
(.left true 2437109375000000000000000000
(.left false 937500000000000000000000000
(.right false 514500000000000000000000000
(.stop 47 t16201 t15519)
(.stop 31 t16201 t15520))
(.right false 514500000000000000000000000
(.stop 47 t16202 t15519)
(.stop 31 t16202 t15520)))
(.left false 937500000000000000000000000
(.stop 31 t16067 t16096)
(.stop 31 t16068 t16096))))))
(.left false 875000000000000000000000000
(.left true 3860937500000000000000000000
(.left true 3348359375000000000000000000
(.right false 343000000000000000000000000
(.stop 31 t16069 t15516)
(.stop 23 t16069 t16096))
(.right false 343000000000000000000000000
(.stop 23 t16203 t15516)
(.stop 23 t16203 t16096)))
(.left true 4411484375000000000000000000
(.right false 343000000000000000000000000
(.stop 15 t16072 t15516)
(.stop 15 t16072 t16096))
(.left false 812500000000000000000000000
(.stop 15 t16204 t16108)
(.stop 15 t16205 t16108))))
(.left true 3860937500000000000000000000
(.left true 3348359375000000000000000000
(.right false 343000000000000000000000000
(.left false 937500000000000000000000000
(.stop 23 t16074 t15516)
(.stop 23 t16075 t15516))
(.left false 937500000000000000000000000
(.stop 23 t16074 t16096)
(.stop 23 t16075 t16096)))
(.left false 937500000000000000000000000
(.right false 343000000000000000000000000
(.stop 23 t16076 t15516)
(.stop 15 t16076 t16096))
(.right false 343000000000000000000000000
(.stop 23 t16077 t15516)
(.stop 15 t16077 t16096))))
(.left true 4411484375000000000000000000
(.left false 937500000000000000000000000
(.stop 23 t16078 t16108)
(.stop 23 t16079 t16108))
(.left false 937500000000000000000000000
(.stop 15 t16080 t16108)
(.stop 23 t16081 t16108)))))))))

theorem tree00_ok : Route.test 92 359 59082132112405 tree00 x0 y0 = true := by
  decide +kernel

theorem proved (h : row ∈ pairs) : Packed.Proved (valid_wide row.band) (valid_narrow row.band)
    (pairForm row h) 92 359 row.intermediate := by
  intro i j hi hj
  cases i <;> cases j
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y0_ok tree00_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y1_ok tree01_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y0_ok tree10_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y1_ok tree11_ok

end Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R033
