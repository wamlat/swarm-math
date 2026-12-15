import Subthree.CheckedTree
import Subthree.Sides.Part054
import Subthree.Sides.Part055
import Subthree.Sides.Part058
import Subthree.Sides.Part085
import Subthree.Sides.Part086
import Subthree.Sides.Part104
import Subthree.Sides.Part105
import Subthree.Sides.Part106
import Subthree.Sides.Part107

/-! All 1341 leaves for one intermediate bound. -/
noncomputable section
namespace Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R020
open Curve Tables Kernel

set_option maxHeartbeats 1500000000
set_option maxRecDepth 100000

def row : PairRow := ⟨.b0,13,0,-28,82112937,57781846699965⟩
theorem member : row ∈ pairs := by decide +kernel
def gx : Grid := ⟨260,92,0,280⟩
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

def t07467 : Card gx false := ⟨Group104.side07467,Group104.side07467_sound⟩
def t01957 : Card gy true := ⟨Group054.side01957,Group054.side01957_sound⟩
def t07468 : Card gx false := ⟨Group104.side07468,Group104.side07468_sound⟩
def t07469 : Card gx false := ⟨Group104.side07469,Group104.side07469_sound⟩
def t01962 : Card gy true := ⟨Group054.side01962,Group054.side01962_sound⟩
def t07470 : Card gx false := ⟨Group104.side07470,Group104.side07470_sound⟩
def t07471 : Card gx false := ⟨Group104.side07471,Group104.side07471_sound⟩
def t01963 : Card gy true := ⟨Group054.side01963,Group054.side01963_sound⟩
def t01964 : Card gy true := ⟨Group054.side01964,Group054.side01964_sound⟩
def t01965 : Card gy true := ⟨Group054.side01965,Group054.side01965_sound⟩
def t07472 : Card gx false := ⟨Group104.side07472,Group104.side07472_sound⟩
def t07473 : Card gx false := ⟨Group104.side07473,Group104.side07473_sound⟩
def t01966 : Card gy true := ⟨Group054.side01966,Group054.side01966_sound⟩
def t02569 : Card gy true := ⟨Group058.side02569,Group058.side02569_sound⟩
def t02570 : Card gy true := ⟨Group058.side02570,Group058.side02570_sound⟩
def t07474 : Card gx false := ⟨Group104.side07474,Group104.side07474_sound⟩
def t07475 : Card gx false := ⟨Group104.side07475,Group104.side07475_sound⟩
def t07476 : Card gx false := ⟨Group104.side07476,Group104.side07476_sound⟩
def t07477 : Card gx false := ⟨Group104.side07477,Group104.side07477_sound⟩
def t01960 : Card gy true := ⟨Group054.side01960,Group054.side01960_sound⟩
def t07478 : Card gx false := ⟨Group104.side07478,Group104.side07478_sound⟩
def t07479 : Card gx false := ⟨Group104.side07479,Group104.side07479_sound⟩
def t02008 : Card gy true := ⟨Group055.side02008,Group055.side02008_sound⟩
def t02009 : Card gy true := ⟨Group055.side02009,Group055.side02009_sound⟩
def t01972 : Card gy true := ⟨Group054.side01972,Group054.side01972_sound⟩
def t01973 : Card gy true := ⟨Group055.side01973,Group055.side01973_sound⟩
def t01974 : Card gy true := ⟨Group055.side01974,Group055.side01974_sound⟩
def t07480 : Card gx false := ⟨Group104.side07480,Group104.side07480_sound⟩
def t01979 : Card gy true := ⟨Group055.side01979,Group055.side01979_sound⟩
def t07481 : Card gx false := ⟨Group104.side07481,Group104.side07481_sound⟩
def t01981 : Card gy true := ⟨Group055.side01981,Group055.side01981_sound⟩
def t01982 : Card gy true := ⟨Group055.side01982,Group055.side01982_sound⟩
def t01983 : Card gy true := ⟨Group055.side01983,Group055.side01983_sound⟩
def t01984 : Card gy true := ⟨Group055.side01984,Group055.side01984_sound⟩
def t07482 : Card gx false := ⟨Group104.side07482,Group104.side07482_sound⟩
def t07483 : Card gx false := ⟨Group104.side07483,Group104.side07483_sound⟩
def t01985 : Card gy true := ⟨Group055.side01985,Group055.side01985_sound⟩
def t07484 : Card gx false := ⟨Group104.side07484,Group104.side07484_sound⟩
def t01989 : Card gy true := ⟨Group055.side01989,Group055.side01989_sound⟩
def t07485 : Card gx false := ⟨Group104.side07485,Group104.side07485_sound⟩
def t01976 : Card gy true := ⟨Group055.side01976,Group055.side01976_sound⟩
def t01991 : Card gy true := ⟨Group055.side01991,Group055.side01991_sound⟩
def t07486 : Card gx false := ⟨Group104.side07486,Group104.side07486_sound⟩
def t02011 : Card gy true := ⟨Group055.side02011,Group055.side02011_sound⟩
def t07487 : Card gx false := ⟨Group104.side07487,Group104.side07487_sound⟩
def t02016 : Card gy true := ⟨Group055.side02016,Group055.side02016_sound⟩
def t07488 : Card gx false := ⟨Group104.side07488,Group104.side07488_sound⟩
def t07489 : Card gx false := ⟨Group104.side07489,Group104.side07489_sound⟩
def t07490 : Card gx false := ⟨Group104.side07490,Group104.side07490_sound⟩
def t07491 : Card gx false := ⟨Group104.side07491,Group104.side07491_sound⟩
def t07492 : Card gx false := ⟨Group104.side07492,Group104.side07492_sound⟩
def t07493 : Card gx false := ⟨Group104.side07493,Group104.side07493_sound⟩
def t01998 : Card gy true := ⟨Group055.side01998,Group055.side01998_sound⟩
def t07494 : Card gx false := ⟨Group104.side07494,Group104.side07494_sound⟩
def t07495 : Card gx false := ⟨Group104.side07495,Group104.side07495_sound⟩
def t07496 : Card gx false := ⟨Group104.side07496,Group104.side07496_sound⟩
def t07497 : Card gx false := ⟨Group104.side07497,Group104.side07497_sound⟩
def t07498 : Card gx false := ⟨Group104.side07498,Group104.side07498_sound⟩
def t07499 : Card gx false := ⟨Group104.side07499,Group104.side07499_sound⟩
def t07500 : Card gx false := ⟨Group104.side07500,Group104.side07500_sound⟩
def t07501 : Card gx false := ⟨Group104.side07501,Group104.side07501_sound⟩
def t07502 : Card gx false := ⟨Group104.side07502,Group104.side07502_sound⟩
def t02573 : Card gy true := ⟨Group058.side02573,Group058.side02573_sound⟩
def t02574 : Card gy true := ⟨Group058.side02574,Group058.side02574_sound⟩
def t07503 : Card gx false := ⟨Group104.side07503,Group104.side07503_sound⟩
def t07504 : Card gx false := ⟨Group104.side07504,Group104.side07504_sound⟩
def t07505 : Card gx false := ⟨Group104.side07505,Group104.side07505_sound⟩
def t07506 : Card gx false := ⟨Group104.side07506,Group104.side07506_sound⟩
def t07507 : Card gx false := ⟨Group104.side07507,Group104.side07507_sound⟩
def t07508 : Card gx false := ⟨Group104.side07508,Group104.side07508_sound⟩
def t07509 : Card gx false := ⟨Group104.side07509,Group104.side07509_sound⟩
def t07510 : Card gx false := ⟨Group104.side07510,Group104.side07510_sound⟩
def t07511 : Card gx false := ⟨Group104.side07511,Group104.side07511_sound⟩
def t07512 : Card gx false := ⟨Group104.side07512,Group104.side07512_sound⟩
def t07513 : Card gx false := ⟨Group104.side07513,Group104.side07513_sound⟩
def t07514 : Card gx false := ⟨Group104.side07514,Group104.side07514_sound⟩
def t07515 : Card gx false := ⟨Group104.side07515,Group104.side07515_sound⟩
def t07516 : Card gx false := ⟨Group104.side07516,Group104.side07516_sound⟩
def t07517 : Card gx false := ⟨Group104.side07517,Group104.side07517_sound⟩
def t07518 : Card gx false := ⟨Group104.side07518,Group104.side07518_sound⟩
def t02012 : Card gy true := ⟨Group055.side02012,Group055.side02012_sound⟩
def t07519 : Card gx false := ⟨Group104.side07519,Group104.side07519_sound⟩
def t07520 : Card gx false := ⟨Group104.side07520,Group104.side07520_sound⟩
def t07521 : Card gx false := ⟨Group104.side07521,Group104.side07521_sound⟩
def t07522 : Card gx false := ⟨Group104.side07522,Group104.side07522_sound⟩
def t07523 : Card gx false := ⟨Group104.side07523,Group104.side07523_sound⟩
def t07524 : Card gx false := ⟨Group104.side07524,Group104.side07524_sound⟩
def t07525 : Card gx false := ⟨Group104.side07525,Group104.side07525_sound⟩
def t07526 : Card gx false := ⟨Group104.side07526,Group104.side07526_sound⟩
def t07527 : Card gx false := ⟨Group104.side07527,Group104.side07527_sound⟩
def t07528 : Card gx false := ⟨Group104.side07528,Group104.side07528_sound⟩
def t07529 : Card gx false := ⟨Group104.side07529,Group104.side07529_sound⟩
def t07530 : Card gx false := ⟨Group104.side07530,Group104.side07530_sound⟩
def t07531 : Card gx false := ⟨Group104.side07531,Group104.side07531_sound⟩
def t07532 : Card gx false := ⟨Group104.side07532,Group104.side07532_sound⟩
def t07533 : Card gx false := ⟨Group104.side07533,Group104.side07533_sound⟩
def t07534 : Card gx false := ⟨Group104.side07534,Group104.side07534_sound⟩
def t07535 : Card gx false := ⟨Group104.side07535,Group104.side07535_sound⟩
def t07536 : Card gx false := ⟨Group104.side07536,Group104.side07536_sound⟩
def t07537 : Card gx false := ⟨Group104.side07537,Group104.side07537_sound⟩
def t07538 : Card gx false := ⟨Group104.side07538,Group104.side07538_sound⟩
def t07539 : Card gx false := ⟨Group104.side07539,Group104.side07539_sound⟩
def t07540 : Card gx false := ⟨Group104.side07540,Group104.side07540_sound⟩
def t07541 : Card gx false := ⟨Group104.side07541,Group104.side07541_sound⟩
def t07542 : Card gx false := ⟨Group104.side07542,Group104.side07542_sound⟩
def t07543 : Card gx false := ⟨Group104.side07543,Group104.side07543_sound⟩
def t07544 : Card gx false := ⟨Group104.side07544,Group104.side07544_sound⟩
def t07545 : Card gx false := ⟨Group104.side07545,Group104.side07545_sound⟩
def t07546 : Card gx false := ⟨Group104.side07546,Group104.side07546_sound⟩
def t07547 : Card gx false := ⟨Group104.side07547,Group104.side07547_sound⟩
def t07548 : Card gx false := ⟨Group104.side07548,Group104.side07548_sound⟩
def t07549 : Card gx false := ⟨Group104.side07549,Group104.side07549_sound⟩
def t07550 : Card gx false := ⟨Group105.side07550,Group105.side07550_sound⟩
def t07551 : Card gx false := ⟨Group105.side07551,Group105.side07551_sound⟩
def t07552 : Card gx false := ⟨Group105.side07552,Group105.side07552_sound⟩
def t07553 : Card gx false := ⟨Group105.side07553,Group105.side07553_sound⟩
def t07554 : Card gx false := ⟨Group105.side07554,Group105.side07554_sound⟩
def t07555 : Card gx false := ⟨Group105.side07555,Group105.side07555_sound⟩
def t07556 : Card gx false := ⟨Group105.side07556,Group105.side07556_sound⟩
def t07557 : Card gx false := ⟨Group105.side07557,Group105.side07557_sound⟩
def t07558 : Card gx false := ⟨Group105.side07558,Group105.side07558_sound⟩
def t07559 : Card gx false := ⟨Group105.side07559,Group105.side07559_sound⟩
def t07560 : Card gx false := ⟨Group105.side07560,Group105.side07560_sound⟩
def t07561 : Card gx false := ⟨Group105.side07561,Group105.side07561_sound⟩
def t07562 : Card gx false := ⟨Group105.side07562,Group105.side07562_sound⟩
def t07563 : Card gx false := ⟨Group105.side07563,Group105.side07563_sound⟩
def t07564 : Card gx false := ⟨Group105.side07564,Group105.side07564_sound⟩
def t07565 : Card gx false := ⟨Group105.side07565,Group105.side07565_sound⟩
def t07566 : Card gx false := ⟨Group105.side07566,Group105.side07566_sound⟩
def t07567 : Card gx false := ⟨Group105.side07567,Group105.side07567_sound⟩
def t07568 : Card gx false := ⟨Group105.side07568,Group105.side07568_sound⟩
def t07569 : Card gx false := ⟨Group105.side07569,Group105.side07569_sound⟩
def t07570 : Card gx false := ⟨Group105.side07570,Group105.side07570_sound⟩
def t07571 : Card gx false := ⟨Group105.side07571,Group105.side07571_sound⟩
def t07572 : Card gx false := ⟨Group105.side07572,Group105.side07572_sound⟩
def t07573 : Card gx false := ⟨Group105.side07573,Group105.side07573_sound⟩
def t07574 : Card gx false := ⟨Group105.side07574,Group105.side07574_sound⟩
def t07575 : Card gx false := ⟨Group105.side07575,Group105.side07575_sound⟩
def t07576 : Card gx false := ⟨Group105.side07576,Group105.side07576_sound⟩
def t07577 : Card gx false := ⟨Group105.side07577,Group105.side07577_sound⟩
def t07578 : Card gx false := ⟨Group105.side07578,Group105.side07578_sound⟩
def t07579 : Card gx false := ⟨Group105.side07579,Group105.side07579_sound⟩
def t07580 : Card gx false := ⟨Group105.side07580,Group105.side07580_sound⟩
def t07581 : Card gx false := ⟨Group105.side07581,Group105.side07581_sound⟩
def t07582 : Card gx false := ⟨Group105.side07582,Group105.side07582_sound⟩
def t07583 : Card gx false := ⟨Group105.side07583,Group105.side07583_sound⟩
def t07584 : Card gx false := ⟨Group105.side07584,Group105.side07584_sound⟩
def t07585 : Card gx false := ⟨Group105.side07585,Group105.side07585_sound⟩
def t07586 : Card gx false := ⟨Group105.side07586,Group105.side07586_sound⟩
def t07587 : Card gx false := ⟨Group105.side07587,Group105.side07587_sound⟩
def t07588 : Card gx false := ⟨Group105.side07588,Group105.side07588_sound⟩
def t07589 : Card gx false := ⟨Group105.side07589,Group105.side07589_sound⟩
def t07590 : Card gx false := ⟨Group105.side07590,Group105.side07590_sound⟩
def t07591 : Card gx false := ⟨Group105.side07591,Group105.side07591_sound⟩
def t07592 : Card gx false := ⟨Group105.side07592,Group105.side07592_sound⟩
def t07593 : Card gx false := ⟨Group105.side07593,Group105.side07593_sound⟩
def t07594 : Card gx false := ⟨Group105.side07594,Group105.side07594_sound⟩
def t07595 : Card gx false := ⟨Group105.side07595,Group105.side07595_sound⟩
def t07596 : Card gx false := ⟨Group105.side07596,Group105.side07596_sound⟩
def t07597 : Card gx false := ⟨Group105.side07597,Group105.side07597_sound⟩
def t07598 : Card gx false := ⟨Group105.side07598,Group105.side07598_sound⟩
def t07599 : Card gx false := ⟨Group105.side07599,Group105.side07599_sound⟩
def t07600 : Card gx false := ⟨Group105.side07600,Group105.side07600_sound⟩
def t07601 : Card gx false := ⟨Group105.side07601,Group105.side07601_sound⟩
def t07602 : Card gx false := ⟨Group105.side07602,Group105.side07602_sound⟩
def t07603 : Card gx false := ⟨Group105.side07603,Group105.side07603_sound⟩
def t07604 : Card gx false := ⟨Group105.side07604,Group105.side07604_sound⟩
def t07605 : Card gx false := ⟨Group105.side07605,Group105.side07605_sound⟩
def t07606 : Card gx false := ⟨Group105.side07606,Group105.side07606_sound⟩
def t07607 : Card gx false := ⟨Group105.side07607,Group105.side07607_sound⟩
def t07608 : Card gx false := ⟨Group105.side07608,Group105.side07608_sound⟩
def t07609 : Card gx false := ⟨Group105.side07609,Group105.side07609_sound⟩
def t07610 : Card gx false := ⟨Group105.side07610,Group105.side07610_sound⟩
def t07611 : Card gx false := ⟨Group105.side07611,Group105.side07611_sound⟩
def t07612 : Card gx false := ⟨Group105.side07612,Group105.side07612_sound⟩
def t07613 : Card gx false := ⟨Group105.side07613,Group105.side07613_sound⟩
def t07614 : Card gx false := ⟨Group105.side07614,Group105.side07614_sound⟩
def t07615 : Card gx false := ⟨Group105.side07615,Group105.side07615_sound⟩
def t07616 : Card gx false := ⟨Group105.side07616,Group105.side07616_sound⟩
def t07617 : Card gx false := ⟨Group105.side07617,Group105.side07617_sound⟩
def t07618 : Card gx false := ⟨Group105.side07618,Group105.side07618_sound⟩
def t07619 : Card gx false := ⟨Group105.side07619,Group105.side07619_sound⟩
def t07620 : Card gx false := ⟨Group105.side07620,Group105.side07620_sound⟩
def t07621 : Card gx false := ⟨Group105.side07621,Group105.side07621_sound⟩
def t07622 : Card gx false := ⟨Group105.side07622,Group105.side07622_sound⟩
def t07623 : Card gx false := ⟨Group105.side07623,Group105.side07623_sound⟩
def t07624 : Card gx false := ⟨Group105.side07624,Group105.side07624_sound⟩
def t07625 : Card gx false := ⟨Group105.side07625,Group105.side07625_sound⟩
def t07626 : Card gx false := ⟨Group105.side07626,Group105.side07626_sound⟩
def t07627 : Card gx false := ⟨Group105.side07627,Group105.side07627_sound⟩
def t07628 : Card gx false := ⟨Group105.side07628,Group105.side07628_sound⟩
def t07629 : Card gx false := ⟨Group105.side07629,Group105.side07629_sound⟩
def t07630 : Card gx false := ⟨Group105.side07630,Group105.side07630_sound⟩
def t07631 : Card gx false := ⟨Group105.side07631,Group105.side07631_sound⟩
def t07632 : Card gx false := ⟨Group105.side07632,Group105.side07632_sound⟩
def t07633 : Card gx false := ⟨Group105.side07633,Group105.side07633_sound⟩
def t07634 : Card gx false := ⟨Group105.side07634,Group105.side07634_sound⟩
def t07635 : Card gx false := ⟨Group105.side07635,Group105.side07635_sound⟩
def t07636 : Card gx false := ⟨Group105.side07636,Group105.side07636_sound⟩
def t07637 : Card gx false := ⟨Group105.side07637,Group105.side07637_sound⟩
def t07638 : Card gx false := ⟨Group105.side07638,Group105.side07638_sound⟩
def t07639 : Card gx false := ⟨Group105.side07639,Group105.side07639_sound⟩
def t07640 : Card gx false := ⟨Group105.side07640,Group105.side07640_sound⟩
def t07641 : Card gx false := ⟨Group105.side07641,Group105.side07641_sound⟩
def t07642 : Card gx false := ⟨Group105.side07642,Group105.side07642_sound⟩
def t07643 : Card gx false := ⟨Group105.side07643,Group105.side07643_sound⟩
def t07644 : Card gx false := ⟨Group105.side07644,Group105.side07644_sound⟩
def t07645 : Card gx false := ⟨Group105.side07645,Group105.side07645_sound⟩
def t07646 : Card gx false := ⟨Group105.side07646,Group105.side07646_sound⟩
def t07647 : Card gx false := ⟨Group105.side07647,Group105.side07647_sound⟩
def t07648 : Card gx false := ⟨Group105.side07648,Group105.side07648_sound⟩
def t07649 : Card gx false := ⟨Group105.side07649,Group105.side07649_sound⟩
def t07650 : Card gx false := ⟨Group105.side07650,Group105.side07650_sound⟩
def t07651 : Card gx false := ⟨Group105.side07651,Group105.side07651_sound⟩
def t07652 : Card gx false := ⟨Group105.side07652,Group105.side07652_sound⟩
def t07653 : Card gx false := ⟨Group105.side07653,Group105.side07653_sound⟩
def t07654 : Card gx false := ⟨Group105.side07654,Group105.side07654_sound⟩
def t07655 : Card gx false := ⟨Group105.side07655,Group105.side07655_sound⟩
def t07656 : Card gx false := ⟨Group105.side07656,Group105.side07656_sound⟩
def t07657 : Card gx false := ⟨Group105.side07657,Group105.side07657_sound⟩
def t07658 : Card gx false := ⟨Group105.side07658,Group105.side07658_sound⟩
def t07659 : Card gx false := ⟨Group105.side07659,Group105.side07659_sound⟩
def t07660 : Card gx false := ⟨Group105.side07660,Group105.side07660_sound⟩
def t07661 : Card gx false := ⟨Group105.side07661,Group105.side07661_sound⟩
def t07662 : Card gx false := ⟨Group105.side07662,Group105.side07662_sound⟩
def t07663 : Card gx false := ⟨Group105.side07663,Group105.side07663_sound⟩
def t07664 : Card gx false := ⟨Group105.side07664,Group105.side07664_sound⟩
def t07665 : Card gx false := ⟨Group105.side07665,Group105.side07665_sound⟩
def t07666 : Card gx false := ⟨Group105.side07666,Group105.side07666_sound⟩
def t07667 : Card gx false := ⟨Group105.side07667,Group105.side07667_sound⟩
def t07668 : Card gx false := ⟨Group105.side07668,Group105.side07668_sound⟩
def t07669 : Card gx false := ⟨Group105.side07669,Group105.side07669_sound⟩
def t07670 : Card gx false := ⟨Group105.side07670,Group105.side07670_sound⟩
def t07671 : Card gx false := ⟨Group105.side07671,Group105.side07671_sound⟩
def t07672 : Card gx false := ⟨Group105.side07672,Group105.side07672_sound⟩
def t07673 : Card gx false := ⟨Group105.side07673,Group105.side07673_sound⟩
def t07674 : Card gx false := ⟨Group105.side07674,Group105.side07674_sound⟩
def t07675 : Card gx false := ⟨Group105.side07675,Group105.side07675_sound⟩
def t07676 : Card gx false := ⟨Group105.side07676,Group105.side07676_sound⟩
def t07677 : Card gx false := ⟨Group105.side07677,Group105.side07677_sound⟩
def t07678 : Card gx false := ⟨Group105.side07678,Group105.side07678_sound⟩
def t07679 : Card gx false := ⟨Group105.side07679,Group105.side07679_sound⟩
def t07680 : Card gx false := ⟨Group105.side07680,Group105.side07680_sound⟩
def t07681 : Card gx false := ⟨Group105.side07681,Group105.side07681_sound⟩
def t07682 : Card gx false := ⟨Group105.side07682,Group105.side07682_sound⟩
def t07683 : Card gx false := ⟨Group105.side07683,Group105.side07683_sound⟩
def t07684 : Card gx false := ⟨Group105.side07684,Group105.side07684_sound⟩
def t07685 : Card gx false := ⟨Group105.side07685,Group105.side07685_sound⟩
def t07686 : Card gx false := ⟨Group105.side07686,Group105.side07686_sound⟩
def t07687 : Card gx false := ⟨Group105.side07687,Group105.side07687_sound⟩
def t07688 : Card gx false := ⟨Group105.side07688,Group105.side07688_sound⟩
def t07689 : Card gx false := ⟨Group105.side07689,Group105.side07689_sound⟩
def t07690 : Card gx false := ⟨Group105.side07690,Group105.side07690_sound⟩
def t07691 : Card gx false := ⟨Group105.side07691,Group105.side07691_sound⟩
def t07692 : Card gx false := ⟨Group105.side07692,Group105.side07692_sound⟩
def t07693 : Card gx false := ⟨Group105.side07693,Group105.side07693_sound⟩
def t07694 : Card gx false := ⟨Group105.side07694,Group105.side07694_sound⟩
def t07695 : Card gx false := ⟨Group105.side07695,Group105.side07695_sound⟩
def t07696 : Card gx false := ⟨Group105.side07696,Group105.side07696_sound⟩
def t07697 : Card gx false := ⟨Group105.side07697,Group105.side07697_sound⟩
def t07698 : Card gx false := ⟨Group105.side07698,Group105.side07698_sound⟩
def t07699 : Card gx false := ⟨Group105.side07699,Group105.side07699_sound⟩
def t07700 : Card gx false := ⟨Group105.side07700,Group105.side07700_sound⟩
def t07701 : Card gx false := ⟨Group105.side07701,Group105.side07701_sound⟩
def t07702 : Card gx false := ⟨Group105.side07702,Group105.side07702_sound⟩
def t07703 : Card gx false := ⟨Group105.side07703,Group105.side07703_sound⟩
def t07704 : Card gx false := ⟨Group105.side07704,Group105.side07704_sound⟩
def t07705 : Card gx false := ⟨Group105.side07705,Group105.side07705_sound⟩
def t07706 : Card gx false := ⟨Group105.side07706,Group105.side07706_sound⟩
def t07707 : Card gx false := ⟨Group105.side07707,Group105.side07707_sound⟩
def t07708 : Card gx false := ⟨Group105.side07708,Group105.side07708_sound⟩
def t07709 : Card gx false := ⟨Group105.side07709,Group105.side07709_sound⟩
def t07710 : Card gx false := ⟨Group105.side07710,Group105.side07710_sound⟩
def t07711 : Card gx false := ⟨Group105.side07711,Group105.side07711_sound⟩
def t07712 : Card gx false := ⟨Group105.side07712,Group105.side07712_sound⟩
def t07713 : Card gx false := ⟨Group105.side07713,Group105.side07713_sound⟩
def t07714 : Card gx false := ⟨Group105.side07714,Group105.side07714_sound⟩
def t07715 : Card gx false := ⟨Group105.side07715,Group105.side07715_sound⟩
def t07716 : Card gx false := ⟨Group105.side07716,Group105.side07716_sound⟩
def t07717 : Card gx false := ⟨Group105.side07717,Group105.side07717_sound⟩
def t07718 : Card gx false := ⟨Group105.side07718,Group105.side07718_sound⟩
def t07719 : Card gx false := ⟨Group105.side07719,Group105.side07719_sound⟩
def t07720 : Card gx false := ⟨Group105.side07720,Group105.side07720_sound⟩
def t07721 : Card gx false := ⟨Group105.side07721,Group105.side07721_sound⟩
def t07722 : Card gx false := ⟨Group105.side07722,Group105.side07722_sound⟩
def t07723 : Card gx false := ⟨Group105.side07723,Group105.side07723_sound⟩
def t07724 : Card gx false := ⟨Group105.side07724,Group105.side07724_sound⟩
def t07725 : Card gx false := ⟨Group105.side07725,Group105.side07725_sound⟩
def t07726 : Card gx false := ⟨Group105.side07726,Group105.side07726_sound⟩
def t07727 : Card gx false := ⟨Group105.side07727,Group105.side07727_sound⟩
def t07728 : Card gx false := ⟨Group105.side07728,Group105.side07728_sound⟩
def t07729 : Card gx false := ⟨Group105.side07729,Group105.side07729_sound⟩
def t07730 : Card gx false := ⟨Group105.side07730,Group105.side07730_sound⟩
def t07731 : Card gx false := ⟨Group105.side07731,Group105.side07731_sound⟩
def t07732 : Card gx false := ⟨Group105.side07732,Group105.side07732_sound⟩
def t07733 : Card gx false := ⟨Group106.side07733,Group106.side07733_sound⟩
def t07734 : Card gx false := ⟨Group106.side07734,Group106.side07734_sound⟩
def t07735 : Card gx false := ⟨Group106.side07735,Group106.side07735_sound⟩
def t07736 : Card gx false := ⟨Group106.side07736,Group106.side07736_sound⟩
def t07737 : Card gx false := ⟨Group106.side07737,Group106.side07737_sound⟩
def t07738 : Card gx false := ⟨Group106.side07738,Group106.side07738_sound⟩
def t07739 : Card gx false := ⟨Group106.side07739,Group106.side07739_sound⟩
def t05651 : Card gy true := ⟨Group085.side05651,Group085.side05651_sound⟩
def t05652 : Card gy true := ⟨Group086.side05652,Group086.side05652_sound⟩
def t07740 : Card gx false := ⟨Group106.side07740,Group106.side07740_sound⟩
def t07741 : Card gx false := ⟨Group106.side07741,Group106.side07741_sound⟩
def t07742 : Card gx false := ⟨Group106.side07742,Group106.side07742_sound⟩
def t07743 : Card gx false := ⟨Group106.side07743,Group106.side07743_sound⟩
def t07744 : Card gx false := ⟨Group106.side07744,Group106.side07744_sound⟩
def t07745 : Card gx false := ⟨Group106.side07745,Group106.side07745_sound⟩
def t07746 : Card gx false := ⟨Group106.side07746,Group106.side07746_sound⟩
def t07747 : Card gx false := ⟨Group106.side07747,Group106.side07747_sound⟩
def t07748 : Card gx false := ⟨Group106.side07748,Group106.side07748_sound⟩
def t07749 : Card gx false := ⟨Group106.side07749,Group106.side07749_sound⟩
def t07750 : Card gx false := ⟨Group106.side07750,Group106.side07750_sound⟩
def t07751 : Card gx false := ⟨Group106.side07751,Group106.side07751_sound⟩
def t07752 : Card gx false := ⟨Group106.side07752,Group106.side07752_sound⟩
def t07753 : Card gx false := ⟨Group106.side07753,Group106.side07753_sound⟩
def t07754 : Card gx false := ⟨Group106.side07754,Group106.side07754_sound⟩
def t07755 : Card gx false := ⟨Group106.side07755,Group106.side07755_sound⟩
def t07756 : Card gx false := ⟨Group106.side07756,Group106.side07756_sound⟩
def t07757 : Card gx false := ⟨Group106.side07757,Group106.side07757_sound⟩
def t07758 : Card gx false := ⟨Group106.side07758,Group106.side07758_sound⟩
def t07759 : Card gx false := ⟨Group106.side07759,Group106.side07759_sound⟩
def t07760 : Card gx false := ⟨Group106.side07760,Group106.side07760_sound⟩
def t07761 : Card gx false := ⟨Group106.side07761,Group106.side07761_sound⟩
def t07762 : Card gx false := ⟨Group106.side07762,Group106.side07762_sound⟩
def t07763 : Card gx false := ⟨Group106.side07763,Group106.side07763_sound⟩
def t07764 : Card gx false := ⟨Group106.side07764,Group106.side07764_sound⟩
def t07765 : Card gx false := ⟨Group106.side07765,Group106.side07765_sound⟩
def t07766 : Card gx false := ⟨Group106.side07766,Group106.side07766_sound⟩
def t07767 : Card gx false := ⟨Group106.side07767,Group106.side07767_sound⟩
def t07768 : Card gx false := ⟨Group106.side07768,Group106.side07768_sound⟩
def t07769 : Card gx false := ⟨Group106.side07769,Group106.side07769_sound⟩
def t07770 : Card gx false := ⟨Group106.side07770,Group106.side07770_sound⟩
def t07771 : Card gx false := ⟨Group106.side07771,Group106.side07771_sound⟩
def t07772 : Card gx false := ⟨Group106.side07772,Group106.side07772_sound⟩
def t07773 : Card gx false := ⟨Group106.side07773,Group106.side07773_sound⟩
def t07774 : Card gx false := ⟨Group106.side07774,Group106.side07774_sound⟩
def t07775 : Card gx false := ⟨Group106.side07775,Group106.side07775_sound⟩
def t07776 : Card gx false := ⟨Group106.side07776,Group106.side07776_sound⟩
def t07777 : Card gx false := ⟨Group106.side07777,Group106.side07777_sound⟩
def t07778 : Card gx false := ⟨Group106.side07778,Group106.side07778_sound⟩
def t07779 : Card gx false := ⟨Group106.side07779,Group106.side07779_sound⟩
def t07780 : Card gx false := ⟨Group106.side07780,Group106.side07780_sound⟩
def t07781 : Card gx false := ⟨Group106.side07781,Group106.side07781_sound⟩
def t07782 : Card gx false := ⟨Group106.side07782,Group106.side07782_sound⟩
def t07783 : Card gx false := ⟨Group106.side07783,Group106.side07783_sound⟩
def t07784 : Card gx false := ⟨Group106.side07784,Group106.side07784_sound⟩
def t07785 : Card gx false := ⟨Group106.side07785,Group106.side07785_sound⟩
def t07786 : Card gx false := ⟨Group106.side07786,Group106.side07786_sound⟩
def t07787 : Card gx false := ⟨Group106.side07787,Group106.side07787_sound⟩
def t07788 : Card gx false := ⟨Group106.side07788,Group106.side07788_sound⟩
def t07789 : Card gx false := ⟨Group106.side07789,Group106.side07789_sound⟩
def t07790 : Card gx false := ⟨Group106.side07790,Group106.side07790_sound⟩
def t07791 : Card gx false := ⟨Group106.side07791,Group106.side07791_sound⟩
def t07792 : Card gx false := ⟨Group106.side07792,Group106.side07792_sound⟩
def t07793 : Card gx false := ⟨Group106.side07793,Group106.side07793_sound⟩
def t07794 : Card gx false := ⟨Group106.side07794,Group106.side07794_sound⟩
def t07795 : Card gx false := ⟨Group106.side07795,Group106.side07795_sound⟩
def t07796 : Card gx false := ⟨Group106.side07796,Group106.side07796_sound⟩
def t07797 : Card gx false := ⟨Group106.side07797,Group106.side07797_sound⟩
def t07798 : Card gx false := ⟨Group106.side07798,Group106.side07798_sound⟩
def t07799 : Card gx false := ⟨Group106.side07799,Group106.side07799_sound⟩
def t07800 : Card gx false := ⟨Group106.side07800,Group106.side07800_sound⟩
def t07801 : Card gx false := ⟨Group106.side07801,Group106.side07801_sound⟩
def t07802 : Card gx false := ⟨Group106.side07802,Group106.side07802_sound⟩
def t07803 : Card gx false := ⟨Group106.side07803,Group106.side07803_sound⟩
def t07804 : Card gx false := ⟨Group106.side07804,Group106.side07804_sound⟩
def t07805 : Card gx false := ⟨Group106.side07805,Group106.side07805_sound⟩
def t07806 : Card gx false := ⟨Group106.side07806,Group106.side07806_sound⟩
def t07807 : Card gx false := ⟨Group106.side07807,Group106.side07807_sound⟩
def t07808 : Card gx false := ⟨Group106.side07808,Group106.side07808_sound⟩
def t07809 : Card gx false := ⟨Group106.side07809,Group106.side07809_sound⟩
def t07810 : Card gx false := ⟨Group106.side07810,Group106.side07810_sound⟩
def t07811 : Card gx false := ⟨Group106.side07811,Group106.side07811_sound⟩
def t07812 : Card gx false := ⟨Group106.side07812,Group106.side07812_sound⟩
def t07813 : Card gx false := ⟨Group106.side07813,Group106.side07813_sound⟩
def t07814 : Card gx false := ⟨Group106.side07814,Group106.side07814_sound⟩
def t07815 : Card gx false := ⟨Group106.side07815,Group106.side07815_sound⟩
def t07816 : Card gx false := ⟨Group106.side07816,Group106.side07816_sound⟩
def t07817 : Card gx false := ⟨Group106.side07817,Group106.side07817_sound⟩
def t07818 : Card gx false := ⟨Group106.side07818,Group106.side07818_sound⟩
def t07819 : Card gx false := ⟨Group106.side07819,Group106.side07819_sound⟩
def t07820 : Card gx false := ⟨Group106.side07820,Group106.side07820_sound⟩
def t07821 : Card gx false := ⟨Group106.side07821,Group106.side07821_sound⟩
def t07822 : Card gx false := ⟨Group106.side07822,Group106.side07822_sound⟩
def t07823 : Card gx false := ⟨Group106.side07823,Group106.side07823_sound⟩
def t07824 : Card gx false := ⟨Group106.side07824,Group106.side07824_sound⟩
def t07825 : Card gx false := ⟨Group106.side07825,Group106.side07825_sound⟩
def t07826 : Card gx false := ⟨Group106.side07826,Group106.side07826_sound⟩
def t07827 : Card gx false := ⟨Group106.side07827,Group106.side07827_sound⟩
def t07828 : Card gx false := ⟨Group106.side07828,Group106.side07828_sound⟩
def t07829 : Card gx false := ⟨Group106.side07829,Group106.side07829_sound⟩
def t07830 : Card gx false := ⟨Group106.side07830,Group106.side07830_sound⟩
def t07831 : Card gx false := ⟨Group106.side07831,Group106.side07831_sound⟩
def t07832 : Card gx false := ⟨Group106.side07832,Group106.side07832_sound⟩
def t07833 : Card gx false := ⟨Group106.side07833,Group106.side07833_sound⟩
def t07834 : Card gx false := ⟨Group106.side07834,Group106.side07834_sound⟩
def t07835 : Card gx false := ⟨Group106.side07835,Group106.side07835_sound⟩
def t07836 : Card gx false := ⟨Group106.side07836,Group106.side07836_sound⟩
def t07837 : Card gx false := ⟨Group106.side07837,Group106.side07837_sound⟩
def t07838 : Card gx false := ⟨Group106.side07838,Group106.side07838_sound⟩
def t07839 : Card gx false := ⟨Group106.side07839,Group106.side07839_sound⟩
def t07840 : Card gx false := ⟨Group106.side07840,Group106.side07840_sound⟩
def t07841 : Card gx false := ⟨Group106.side07841,Group106.side07841_sound⟩
def t07842 : Card gx false := ⟨Group106.side07842,Group106.side07842_sound⟩
def t07843 : Card gx false := ⟨Group106.side07843,Group106.side07843_sound⟩
def t07844 : Card gx false := ⟨Group106.side07844,Group106.side07844_sound⟩
def t07845 : Card gx false := ⟨Group106.side07845,Group106.side07845_sound⟩
def t07846 : Card gx false := ⟨Group106.side07846,Group106.side07846_sound⟩
def t07847 : Card gx false := ⟨Group106.side07847,Group106.side07847_sound⟩
def t07848 : Card gx false := ⟨Group106.side07848,Group106.side07848_sound⟩
def t07849 : Card gx false := ⟨Group106.side07849,Group106.side07849_sound⟩
def t07850 : Card gx false := ⟨Group106.side07850,Group106.side07850_sound⟩
def t07851 : Card gx false := ⟨Group106.side07851,Group106.side07851_sound⟩
def t07852 : Card gx false := ⟨Group106.side07852,Group106.side07852_sound⟩
def t07853 : Card gx false := ⟨Group106.side07853,Group106.side07853_sound⟩
def t07854 : Card gx false := ⟨Group106.side07854,Group106.side07854_sound⟩
def t07855 : Card gx false := ⟨Group106.side07855,Group106.side07855_sound⟩
def t07856 : Card gx false := ⟨Group106.side07856,Group106.side07856_sound⟩
def t07857 : Card gx false := ⟨Group106.side07857,Group106.side07857_sound⟩
def t07858 : Card gx false := ⟨Group106.side07858,Group106.side07858_sound⟩
def t07859 : Card gx false := ⟨Group106.side07859,Group106.side07859_sound⟩
def t07860 : Card gx false := ⟨Group106.side07860,Group106.side07860_sound⟩
def t07861 : Card gx false := ⟨Group106.side07861,Group106.side07861_sound⟩
def t07862 : Card gx false := ⟨Group106.side07862,Group106.side07862_sound⟩
def t07863 : Card gx false := ⟨Group106.side07863,Group106.side07863_sound⟩
def t07864 : Card gx false := ⟨Group106.side07864,Group106.side07864_sound⟩
def t07865 : Card gx false := ⟨Group106.side07865,Group106.side07865_sound⟩
def t07866 : Card gx false := ⟨Group106.side07866,Group106.side07866_sound⟩
def t07867 : Card gx false := ⟨Group106.side07867,Group106.side07867_sound⟩
def t07868 : Card gx false := ⟨Group106.side07868,Group106.side07868_sound⟩
def t07869 : Card gx false := ⟨Group106.side07869,Group106.side07869_sound⟩
def t07870 : Card gx false := ⟨Group106.side07870,Group106.side07870_sound⟩
def t07871 : Card gx false := ⟨Group106.side07871,Group106.side07871_sound⟩
def t07872 : Card gx false := ⟨Group106.side07872,Group106.side07872_sound⟩
def t07873 : Card gx false := ⟨Group106.side07873,Group106.side07873_sound⟩
def t07874 : Card gx false := ⟨Group106.side07874,Group106.side07874_sound⟩
def t07875 : Card gx false := ⟨Group106.side07875,Group106.side07875_sound⟩
def t07876 : Card gx false := ⟨Group106.side07876,Group106.side07876_sound⟩
def t07877 : Card gx false := ⟨Group106.side07877,Group106.side07877_sound⟩
def t07878 : Card gx false := ⟨Group106.side07878,Group106.side07878_sound⟩
def t07879 : Card gx false := ⟨Group106.side07879,Group106.side07879_sound⟩
def t07880 : Card gx false := ⟨Group106.side07880,Group106.side07880_sound⟩
def t07881 : Card gx false := ⟨Group107.side07881,Group107.side07881_sound⟩
def t07882 : Card gx false := ⟨Group107.side07882,Group107.side07882_sound⟩
def t07883 : Card gx false := ⟨Group107.side07883,Group107.side07883_sound⟩
def t07884 : Card gx false := ⟨Group107.side07884,Group107.side07884_sound⟩
def t07885 : Card gx false := ⟨Group107.side07885,Group107.side07885_sound⟩
def t07886 : Card gx false := ⟨Group107.side07886,Group107.side07886_sound⟩
def t07887 : Card gx false := ⟨Group107.side07887,Group107.side07887_sound⟩
def t07888 : Card gx false := ⟨Group107.side07888,Group107.side07888_sound⟩
def t07889 : Card gx false := ⟨Group107.side07889,Group107.side07889_sound⟩
def t07890 : Card gx false := ⟨Group107.side07890,Group107.side07890_sound⟩
def t07891 : Card gx false := ⟨Group107.side07891,Group107.side07891_sound⟩
def t07892 : Card gx false := ⟨Group107.side07892,Group107.side07892_sound⟩
def t07893 : Card gx false := ⟨Group107.side07893,Group107.side07893_sound⟩
def t07894 : Card gx false := ⟨Group107.side07894,Group107.side07894_sound⟩
def t07895 : Card gx false := ⟨Group107.side07895,Group107.side07895_sound⟩
def t07896 : Card gx false := ⟨Group107.side07896,Group107.side07896_sound⟩
def t07897 : Card gx false := ⟨Group107.side07897,Group107.side07897_sound⟩
def t07898 : Card gx false := ⟨Group107.side07898,Group107.side07898_sound⟩
def t07899 : Card gx false := ⟨Group107.side07899,Group107.side07899_sound⟩
def t07900 : Card gx false := ⟨Group107.side07900,Group107.side07900_sound⟩
def t07901 : Card gx false := ⟨Group107.side07901,Group107.side07901_sound⟩
def t07902 : Card gx false := ⟨Group107.side07902,Group107.side07902_sound⟩
def t07903 : Card gx false := ⟨Group107.side07903,Group107.side07903_sound⟩
def t07904 : Card gx false := ⟨Group107.side07904,Group107.side07904_sound⟩
def t07905 : Card gx false := ⟨Group107.side07905,Group107.side07905_sound⟩
def t07906 : Card gx false := ⟨Group107.side07906,Group107.side07906_sound⟩
def t07907 : Card gx false := ⟨Group107.side07907,Group107.side07907_sound⟩
def t07908 : Card gx false := ⟨Group107.side07908,Group107.side07908_sound⟩
def t07909 : Card gx false := ⟨Group107.side07909,Group107.side07909_sound⟩
def t07910 : Card gx false := ⟨Group107.side07910,Group107.side07910_sound⟩
def t07911 : Card gx false := ⟨Group107.side07911,Group107.side07911_sound⟩
def t07912 : Card gx false := ⟨Group107.side07912,Group107.side07912_sound⟩
def t07913 : Card gx false := ⟨Group107.side07913,Group107.side07913_sound⟩
def t07914 : Card gx false := ⟨Group107.side07914,Group107.side07914_sound⟩
def t07915 : Card gx false := ⟨Group107.side07915,Group107.side07915_sound⟩
def t07916 : Card gx false := ⟨Group107.side07916,Group107.side07916_sound⟩
def t07917 : Card gx false := ⟨Group107.side07917,Group107.side07917_sound⟩
def t07918 : Card gx false := ⟨Group107.side07918,Group107.side07918_sound⟩
def t07919 : Card gx false := ⟨Group107.side07919,Group107.side07919_sound⟩
def t07920 : Card gx false := ⟨Group107.side07920,Group107.side07920_sound⟩
def t07921 : Card gx false := ⟨Group107.side07921,Group107.side07921_sound⟩
def t07922 : Card gx false := ⟨Group107.side07922,Group107.side07922_sound⟩
def t07923 : Card gx false := ⟨Group107.side07923,Group107.side07923_sound⟩
def t07924 : Card gx false := ⟨Group107.side07924,Group107.side07924_sound⟩
def t07925 : Card gx false := ⟨Group107.side07925,Group107.side07925_sound⟩
def t07926 : Card gx false := ⟨Group107.side07926,Group107.side07926_sound⟩
def t07927 : Card gx false := ⟨Group107.side07927,Group107.side07927_sound⟩
def t07928 : Card gx false := ⟨Group107.side07928,Group107.side07928_sound⟩
def t07929 : Card gx false := ⟨Group107.side07929,Group107.side07929_sound⟩
def t07930 : Card gx false := ⟨Group107.side07930,Group107.side07930_sound⟩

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
(.stop 63 t07467 t01957)
(.left false 62500000000000000000000000
(.stop 95 t07468 t01957)
(.stop 95 t07469 t01957)))
(.right true 23203125000000000000000000
(.left true 9765625000000000000000000
(.stop 63 t07467 t01962)
(.stop 95 t07470 t01962))
(.stop 95 t07471 t01963)))
(.right true 6875000000000000000000000
(.left true 9765625000000000000000000
(.stop 63 t07467 t01964)
(.left false 62500000000000000000000000
(.stop 95 t07468 t01964)
(.stop 95 t07469 t01964)))
(.right true 23203125000000000000000000
(.left true 9765625000000000000000000
(.stop 63 t07467 t01965)
(.left false 62500000000000000000000000
(.stop 95 t07468 t01965)
(.left true 32958984375000000000000000
(.stop 63 t07472 t01965)
(.stop 63 t07473 t01965))))
(.left true 9765625000000000000000000
(.stop 63 t07467 t01966)
(.right false 124500000000000000000000000
(.stop 63 t07470 t02569)
(.stop 95 t07470 t02570))))))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 9765625000000000000000000
(.stop 63 t07474 t01957)
(.left false 187500000000000000000000000
(.left true 32958984375000000000000000
(.stop 63 t07475 t01957)
(.stop 63 t07476 t01957))
(.stop 95 t07477 t01957)))
(.left true 9765625000000000000000000
(.stop 95 t07474 t01960)
(.right true 23203125000000000000000000
(.left false 187500000000000000000000000
(.stop 63 t07478 t01962)
(.stop 63 t07477 t01962))
(.stop 63 t07479 t01963))))
(.right true 6875000000000000000000000
(.left true 9765625000000000000000000
(.stop 63 t07474 t01964)
(.left false 187500000000000000000000000
(.left true 32958984375000000000000000
(.stop 63 t07475 t01964)
(.stop 63 t07476 t01964))
(.stop 95 t07477 t01964)))
(.right true 23203125000000000000000000
(.left true 9765625000000000000000000
(.stop 63 t07474 t01965)
(.left false 187500000000000000000000000
(.left true 32958984375000000000000000
(.stop 63 t07475 t01965)
(.stop 63 t07476 t01965))
(.right false 124500000000000000000000000
(.stop 95 t07477 t02008)
(.stop 95 t07477 t02009))))
(.left true 9765625000000000000000000
(.stop 63 t07474 t01966)
(.left false 187500000000000000000000000
(.stop 95 t07478 t01966)
(.stop 95 t07477 t01966)))))))
(.left false 125000000000000000000000000
(.right false 249000000000000000000000000
(.left true 9765625000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t07467 t01972)
(.right true 23203125000000000000000000
(.stop 63 t07467 t01973)
(.stop 95 t07467 t01974)))
(.left false 62500000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t07468 t01972)
(.left true 32958984375000000000000000
(.stop 95 t07480 t01979)
(.stop 95 t07481 t01979)))
(.right true 6875000000000000000000000
(.stop 95 t07469 t01972)
(.left true 32958984375000000000000000
(.right true 23203125000000000000000000
(.stop 63 t07472 t01973)
(.stop 95 t07472 t01974))
(.stop 95 t07473 t01979)))))
(.left true 9765625000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t07467 t01981)
(.right true 23203125000000000000000000
(.stop 63 t07467 t01982)
(.stop 95 t07467 t01983)))
(.left false 62500000000000000000000000
(.left true 32958984375000000000000000
(.stop 127 t07480 t01984)
(.stop 95 t07481 t01984))
(.left true 32958984375000000000000000
(.right true 6875000000000000000000000
(.stop 63 t07472 t01981)
(.right true 23203125000000000000000000
(.stop 63 t07472 t01982)
(.stop 95 t07472 t01983)))
(.stop 95 t07473 t01984)))))
(.right false 249000000000000000000000000
(.left true 9765625000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t07474 t01972)
(.right true 23203125000000000000000000
(.stop 63 t07474 t01973)
(.stop 95 t07474 t01974)))
(.left false 187500000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t07478 t01972)
(.right true 23203125000000000000000000
(.stop 95 t07478 t01973)
(.left true 32958984375000000000000000
(.stop 95 t07475 t01974)
(.stop 63 t07476 t01974))))
(.right true 6875000000000000000000000
(.stop 95 t07477 t01972)
(.right true 23203125000000000000000000
(.stop 95 t07477 t01973)
(.left true 32958984375000000000000000
(.stop 95 t07482 t01974)
(.stop 63 t07483 t01974))))))
(.left true 9765625000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t07474 t01981)
(.right true 23203125000000000000000000
(.stop 63 t07474 t01982)
(.stop 95 t07474 t01983)))
(.left false 187500000000000000000000000
(.left true 32958984375000000000000000
(.right true 6875000000000000000000000
(.stop 63 t07475 t01981)
(.right true 23203125000000000000000000
(.stop 63 t07475 t01982)
(.stop 95 t07475 t01983)))
(.stop 95 t07476 t01984))
(.right true 6875000000000000000000000
(.stop 95 t07477 t01981)
(.left true 32958984375000000000000000
(.stop 95 t07482 t01985)
(.stop 95 t07483 t01985))))))))
(.left true 263671875000000000000000000
(.left false 125000000000000000000000000
(.right false 166000000000000000000000000
(.left true 152587890625000000000000000
(.stop 95 t07484 t01989)
(.stop 63 t07485 t01989))
(.left true 152587890625000000000000000
(.right false 249000000000000000000000000
(.stop 95 t07484 t01976)
(.stop 95 t07484 t01984))
(.stop 95 t07485 t01991)))
(.right false 166000000000000000000000000
(.left true 152587890625000000000000000
(.right false 83000000000000000000000000
(.left false 187500000000000000000000000
(.stop 63 t07486 t02011)
(.stop 63 t07487 t02011))
(.left false 187500000000000000000000000
(.stop 95 t07486 t02016)
(.stop 95 t07487 t02016)))
(.left false 187500000000000000000000000
(.stop 63 t07488 t01989)
(.stop 63 t07489 t01989)))
(.left true 152587890625000000000000000
(.right false 249000000000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t07486 t01976)
(.stop 95 t07487 t01976))
(.left false 187500000000000000000000000
(.stop 95 t07486 t01984)
(.stop 95 t07487 t01984)))
(.left false 187500000000000000000000000
(.stop 95 t07488 t01991)
(.stop 95 t07489 t01991)))))
(.left false 125000000000000000000000000
(.left true 418701171875000000000000000
(.right false 166000000000000000000000000
(.stop 63 t07490 t01989)
(.stop 63 t07490 t01991))
(.right false 166000000000000000000000000
(.stop 63 t07491 t01989)
(.stop 63 t07491 t01991)))
(.left true 418701171875000000000000000
(.right false 166000000000000000000000000
(.stop 63 t07492 t01989)
(.stop 127 t07492 t01991))
(.left false 187500000000000000000000000
(.stop 95 t07493 t01998)
(.stop 127 t07494 t01998))))))
(.left true 78125000000000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.left false 375000000000000000000000000
(.right true 6875000000000000000000000
(.left true 9765625000000000000000000
(.stop 63 t07495 t01957)
(.left true 32958984375000000000000000
(.stop 63 t07496 t01957)
(.stop 63 t07497 t01957)))
(.right true 23203125000000000000000000
(.stop 95 t07498 t01962)
(.stop 63 t07498 t01963)))
(.right true 6875000000000000000000000
(.left true 9765625000000000000000000
(.stop 63 t07499 t01957)
(.stop 63 t07500 t01957))
(.right true 23203125000000000000000000
(.stop 95 t07501 t01962)
(.stop 63 t07501 t01963))))
(.left false 375000000000000000000000000
(.right true 6875000000000000000000000
(.left true 9765625000000000000000000
(.stop 63 t07495 t01964)
(.left true 32958984375000000000000000
(.stop 63 t07496 t01964)
(.stop 63 t07497 t01964)))
(.right true 23203125000000000000000000
(.left true 9765625000000000000000000
(.stop 63 t07495 t01965)
(.right false 124500000000000000000000000
(.stop 95 t07502 t02008)
(.stop 95 t07502 t02009)))
(.right false 124500000000000000000000000
(.stop 95 t07498 t02569)
(.stop 95 t07498 t02570))))
(.right true 6875000000000000000000000
(.stop 95 t07501 t01964)
(.right true 23203125000000000000000000
(.right false 124500000000000000000000000
(.stop 95 t07501 t02008)
(.stop 95 t07501 t02009))
(.stop 95 t07501 t01966)))))
(.right false 249000000000000000000000000
(.left false 375000000000000000000000000
(.right true 6875000000000000000000000
(.left true 9765625000000000000000000
(.stop 63 t07495 t01972)
(.stop 95 t07502 t01972))
(.right true 23203125000000000000000000
(.left true 9765625000000000000000000
(.stop 63 t07495 t01973)
(.left true 32958984375000000000000000
(.stop 63 t07496 t01973)
(.stop 63 t07497 t01973)))
(.left true 9765625000000000000000000
(.stop 95 t07495 t01974)
(.left true 32958984375000000000000000
(.stop 95 t07496 t01974)
(.stop 95 t07497 t01974)))))
(.right true 6875000000000000000000000
(.stop 95 t07501 t01972)
(.right true 23203125000000000000000000
(.stop 95 t07501 t01973)
(.right false 207500000000000000000000000
(.stop 95 t07501 t02573)
(.stop 95 t07501 t02574)))))
(.left false 375000000000000000000000000
(.left true 9765625000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t07495 t01981)
(.right true 23203125000000000000000000
(.stop 63 t07495 t01982)
(.stop 95 t07495 t01983)))
(.right true 6875000000000000000000000
(.stop 95 t07502 t01981)
(.left true 32958984375000000000000000
(.right true 23203125000000000000000000
(.stop 63 t07496 t01982)
(.stop 95 t07496 t01983))
(.right true 23203125000000000000000000
(.stop 63 t07497 t01982)
(.stop 95 t07497 t01983)))))
(.right true 6875000000000000000000000
(.stop 95 t07501 t01981)
(.right true 23203125000000000000000000
(.stop 95 t07501 t01982)
(.left true 9765625000000000000000000
(.stop 95 t07499 t01983)
(.stop 95 t07500 t01983)))))))
(.left true 263671875000000000000000000
(.left false 375000000000000000000000000
(.right false 166000000000000000000000000
(.left true 152587890625000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t07503 t01957)
(.stop 95 t07503 t01960))
(.right true 6875000000000000000000000
(.stop 63 t07503 t01964)
(.right true 23203125000000000000000000
(.stop 63 t07503 t01965)
(.stop 63 t07503 t01966))))
(.right false 83000000000000000000000000
(.left false 312500000000000000000000000
(.stop 63 t07504 t02011)
(.stop 63 t07505 t02011))
(.left false 312500000000000000000000000
(.stop 63 t07504 t02016)
(.stop 95 t07505 t02016))))
(.left true 152587890625000000000000000
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t07503 t01972)
(.left false 312500000000000000000000000
(.stop 95 t07506 t01979)
(.stop 95 t07507 t01979)))
(.left false 312500000000000000000000000
(.stop 95 t07506 t01984)
(.stop 95 t07507 t01984)))
(.right false 249000000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t07504 t01976)
(.stop 95 t07505 t01976))
(.left false 312500000000000000000000000
(.stop 95 t07504 t01984)
(.stop 95 t07505 t01984)))))
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.left true 152587890625000000000000000
(.right true 6875000000000000000000000
(.stop 63 t07508 t01957)
(.stop 95 t07508 t01960))
(.right true 6875000000000000000000000
(.stop 63 t07509 t01957)
(.stop 95 t07509 t01960)))
(.left true 152587890625000000000000000
(.right true 6875000000000000000000000
(.stop 63 t07508 t01964)
(.right true 23203125000000000000000000
(.stop 63 t07508 t01965)
(.stop 63 t07508 t01966)))
(.right true 6875000000000000000000000
(.stop 63 t07509 t01964)
(.right true 23203125000000000000000000
(.stop 63 t07509 t01965)
(.stop 63 t07509 t01966)))))
(.right false 249000000000000000000000000
(.left true 152587890625000000000000000
(.right true 6875000000000000000000000
(.stop 63 t07508 t01972)
(.right true 23203125000000000000000000
(.stop 63 t07508 t01973)
(.stop 63 t07508 t01974)))
(.right true 6875000000000000000000000
(.stop 63 t07509 t01972)
(.right true 23203125000000000000000000
(.stop 63 t07509 t01973)
(.stop 63 t07509 t01974))))
(.left true 152587890625000000000000000
(.right true 6875000000000000000000000
(.stop 63 t07508 t01981)
(.stop 95 t07508 t01985))
(.left true 203094482421875000000000000
(.stop 95 t07510 t01984)
(.stop 95 t07511 t01984))))))
(.left false 375000000000000000000000000
(.left true 418701171875000000000000000
(.right false 166000000000000000000000000
(.left false 312500000000000000000000000
(.stop 63 t07512 t01989)
(.stop 63 t07513 t01989))
(.left false 312500000000000000000000000
(.stop 95 t07512 t01991)
(.stop 95 t07513 t01991)))
(.right false 166000000000000000000000000
(.left false 312500000000000000000000000
(.stop 63 t07514 t01989)
(.stop 63 t07515 t01989))
(.left false 312500000000000000000000000
(.stop 63 t07514 t01991)
(.stop 95 t07515 t01991))))
(.left true 418701171875000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.left false 437500000000000000000000000
(.stop 63 t07516 t02011)
(.stop 63 t07517 t02011))
(.right true 6875000000000000000000000
(.stop 63 t07518 t01964)
(.left false 437500000000000000000000000
(.stop 63 t07516 t02012)
(.stop 63 t07517 t02012))))
(.right false 249000000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t07516 t01976)
(.stop 95 t07517 t01976))
(.left false 437500000000000000000000000
(.stop 95 t07516 t01984)
(.stop 95 t07517 t01984))))
(.right false 166000000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t07519 t01989)
(.stop 95 t07520 t01989))
(.left false 437500000000000000000000000
(.stop 95 t07519 t01991)
(.left true 514984130859375000000000000
(.stop 63 t07521 t01991)
(.stop 63 t07522 t01991)))))))))
(.left true 2109375000000000000000000000
(.left false 250000000000000000000000000
(.left true 1220703125000000000000000000
(.left false 125000000000000000000000000
(.left true 889892578125000000000000000
(.left true 749664306640625000000000000
(.stop 63 t07523 t01998)
(.left false 62500000000000000000000000
(.stop 63 t07524 t01998)
(.stop 63 t07525 t01998)))
(.left true 1046600341796875000000000000
(.left false 62500000000000000000000000
(.right false 166000000000000000000000000
(.stop 63 t07526 t01989)
(.stop 63 t07526 t01991))
(.right false 166000000000000000000000000
(.left true 966129302978515625000000000
(.stop 47 t07527 t01989)
(.stop 47 t07528 t01989))
(.left true 966129302978515625000000000
(.stop 47 t07527 t01991)
(.stop 63 t07528 t01991))))
(.left false 62500000000000000000000000
(.right false 166000000000000000000000000
(.left true 1131420135498046875000000000
(.stop 47 t07529 t01989)
(.stop 47 t07530 t01989))
(.left true 1131420135498046875000000000
(.stop 47 t07529 t01991)
(.stop 47 t07530 t01991)))
(.right false 166000000000000000000000000
(.left true 1131420135498046875000000000
(.stop 63 t07531 t01989)
(.stop 63 t07532 t01989))
(.left true 1131420135498046875000000000
(.stop 63 t07531 t01991)
(.stop 63 t07532 t01991))))))
(.left true 889892578125000000000000000
(.left true 749664306640625000000000000
(.stop 95 t07533 t01998)
(.left false 187500000000000000000000000
(.stop 63 t07534 t01998)
(.stop 63 t07535 t01998)))
(.left true 1046600341796875000000000000
(.left false 187500000000000000000000000
(.right false 166000000000000000000000000
(.left true 966129302978515625000000000
(.stop 47 t07536 t01989)
(.stop 63 t07537 t01989))
(.left true 966129302978515625000000000
(.stop 47 t07536 t01991)
(.stop 63 t07537 t01991)))
(.right false 166000000000000000000000000
(.left true 966129302978515625000000000
(.stop 63 t07538 t01989)
(.stop 63 t07539 t01989))
(.left true 966129302978515625000000000
(.stop 63 t07538 t01991)
(.stop 63 t07539 t01991))))
(.left false 187500000000000000000000000
(.right false 166000000000000000000000000
(.left true 1131420135498046875000000000
(.left false 156250000000000000000000000
(.stop 47 t07540 t01989)
(.stop 63 t07541 t01989))
(.left false 156250000000000000000000000
(.stop 47 t07542 t01989)
(.stop 63 t07543 t01989)))
(.left true 1131420135498046875000000000
(.left false 156250000000000000000000000
(.stop 63 t07540 t01991)
(.stop 63 t07541 t01991))
(.left false 156250000000000000000000000
(.stop 63 t07542 t01991)
(.stop 63 t07543 t01991))))
(.right false 166000000000000000000000000
(.left true 1131420135498046875000000000
(.left false 218750000000000000000000000
(.stop 63 t07544 t01989)
(.stop 63 t07545 t01989))
(.left false 218750000000000000000000000
(.left true 1175496578216552734375000000
(.stop 63 t07546 t01989)
(.stop 63 t07547 t01989))
(.left true 1175496578216552734375000000
(.stop 63 t07548 t01989)
(.right false 83000000000000000000000000
(.stop 63 t07549 t02011)
(.stop 63 t07549 t02016)))))
(.left true 1131420135498046875000000000
(.left false 218750000000000000000000000
(.stop 63 t07544 t01991)
(.right false 249000000000000000000000000
(.stop 63 t07545 t01976)
(.stop 63 t07545 t01984)))
(.left false 218750000000000000000000000
(.right false 249000000000000000000000000
(.stop 63 t07550 t01976)
(.stop 63 t07550 t01984))
(.right false 249000000000000000000000000
(.left true 1175496578216552734375000000
(.stop 63 t07548 t01976)
(.stop 63 t07549 t01976))
(.left true 1175496578216552734375000000
(.stop 63 t07548 t01984)
(.stop 63 t07549 t01984))))))))))
(.left true 1624755859375000000000000000
(.left false 125000000000000000000000000
(.left true 1413116455078125000000000000
(.left false 62500000000000000000000000
(.right false 166000000000000000000000000
(.left true 1314563751220703125000000000
(.stop 47 t07551 t01989)
(.stop 47 t07552 t01989))
(.left true 1314563751220703125000000000
(.stop 47 t07551 t01991)
(.stop 47 t07552 t01991)))
(.left true 1314563751220703125000000000
(.right false 166000000000000000000000000
(.stop 47 t07553 t01989)
(.stop 63 t07553 t01991))
(.right false 166000000000000000000000000
(.stop 47 t07554 t01989)
(.stop 47 t07554 t01991))))
(.left false 62500000000000000000000000
(.stop 47 t07555 t01998)
(.left true 1516475677490234375000000000
(.stop 47 t07556 t01998)
(.stop 47 t07557 t01998))))
(.left true 1413116455078125000000000000
(.left false 187500000000000000000000000
(.left true 1314563751220703125000000000
(.right false 166000000000000000000000000
(.left false 156250000000000000000000000
(.stop 47 t07558 t01989)
(.stop 63 t07559 t01989))
(.left false 156250000000000000000000000
(.stop 47 t07558 t01991)
(.stop 63 t07559 t01991)))
(.right false 166000000000000000000000000
(.left false 156250000000000000000000000
(.stop 47 t07560 t01989)
(.stop 47 t07561 t01989))
(.left false 156250000000000000000000000
(.stop 47 t07560 t01991)
(.stop 47 t07561 t01991))))
(.left true 1314563751220703125000000000
(.right false 166000000000000000000000000
(.left false 218750000000000000000000000
(.left true 1267054080963134765625000000
(.stop 63 t07562 t01989)
(.stop 47 t07563 t01989))
(.left true 1267054080963134765625000000
(.right false 83000000000000000000000000
(.stop 63 t07564 t02011)
(.stop 63 t07564 t02016))
(.stop 63 t07565 t01989)))
(.left false 218750000000000000000000000
(.left true 1267054080963134765625000000
(.stop 63 t07562 t01991)
(.stop 63 t07563 t01991))
(.left true 1267054080963134765625000000
(.right false 249000000000000000000000000
(.stop 63 t07564 t01976)
(.stop 63 t07564 t01984))
(.right false 249000000000000000000000000
(.stop 63 t07565 t01976)
(.stop 63 t07565 t01984)))))
(.right false 166000000000000000000000000
(.left false 218750000000000000000000000
(.stop 47 t07566 t01989)
(.left true 1363246440887451171875000000
(.stop 63 t07567 t01989)
(.stop 47 t07568 t01989)))
(.left false 218750000000000000000000000
(.stop 63 t07566 t01991)
(.left true 1363246440887451171875000000
(.stop 63 t07567 t01991)
(.stop 47 t07568 t01991))))))
(.left false 187500000000000000000000000
(.left true 1516475677490234375000000000
(.right false 166000000000000000000000000
(.stop 47 t07569 t01989)
(.stop 47 t07569 t01991))
(.stop 47 t07570 t01998))
(.left true 1516475677490234375000000000
(.right false 166000000000000000000000000
(.stop 47 t07571 t01989)
(.stop 63 t07571 t01991))
(.stop 47 t07572 t01998)))))
(.left false 125000000000000000000000000
(.left true 1856536865234375000000000000
(.left false 62500000000000000000000000
(.stop 47 t07573 t01998)
(.stop 47 t07574 t01998))
(.stop 31 t07575 t01998))
(.left true 1856536865234375000000000000
(.left false 187500000000000000000000000
(.stop 47 t07576 t01998)
(.stop 47 t07577 t01998))
(.stop 31 t07578 t01998)))))
(.left true 1220703125000000000000000000
(.left false 375000000000000000000000000
(.left true 889892578125000000000000000
(.left false 312500000000000000000000000
(.left true 749664306640625000000000000
(.stop 63 t07579 t01998)
(.stop 95 t07580 t01998))
(.left true 749664306640625000000000000
(.stop 63 t07581 t01998)
(.stop 127 t07582 t01998)))
(.left true 1046600341796875000000000000
(.left false 312500000000000000000000000
(.right false 166000000000000000000000000
(.left true 966129302978515625000000000
(.stop 63 t07583 t01989)
(.stop 63 t07584 t01989))
(.left true 966129302978515625000000000
(.stop 63 t07583 t01991)
(.stop 63 t07584 t01991)))
(.right false 166000000000000000000000000
(.left true 966129302978515625000000000
(.stop 63 t07585 t01989)
(.stop 95 t07586 t01989))
(.left true 966129302978515625000000000
(.stop 63 t07585 t01991)
(.stop 95 t07586 t01991))))
(.left false 312500000000000000000000000
(.right false 166000000000000000000000000
(.left true 1131420135498046875000000000
(.left false 281250000000000000000000000
(.left true 1088459491729736328125000000
(.stop 63 t07587 t01989)
(.stop 63 t07588 t01989))
(.left true 1088459491729736328125000000
(.stop 63 t07589 t01989)
(.stop 63 t07590 t01989)))
(.left false 281250000000000000000000000
(.left true 1175496578216552734375000000
(.right false 83000000000000000000000000
(.stop 63 t07591 t02011)
(.stop 63 t07591 t02016))
(.right false 83000000000000000000000000
(.stop 95 t07592 t02011)
(.right true 6875000000000000000000000
(.stop 63 t07592 t01964)
(.stop 47 t07592 t02012))))
(.left true 1175496578216552734375000000
(.right false 83000000000000000000000000
(.stop 63 t07593 t02011)
(.stop 95 t07593 t02016))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t07594 t01957)
(.stop 47 t07594 t01960))
(.right true 6875000000000000000000000
(.stop 63 t07594 t01964)
(.stop 47 t07594 t02012))))))
(.left true 1131420135498046875000000000
(.left false 281250000000000000000000000
(.right false 249000000000000000000000000
(.stop 63 t07595 t01976)
(.stop 63 t07595 t01984))
(.right false 249000000000000000000000000
(.stop 95 t07596 t01976)
(.stop 63 t07596 t01984)))
(.left false 281250000000000000000000000
(.right false 249000000000000000000000000
(.left true 1175496578216552734375000000
(.stop 63 t07591 t01976)
(.right true 6875000000000000000000000
(.stop 63 t07592 t01972)
(.stop 47 t07592 t01979)))
(.left true 1175496578216552734375000000
(.stop 63 t07591 t01984)
(.right true 6875000000000000000000000
(.stop 63 t07592 t01981)
(.stop 47 t07592 t01985))))
(.right false 249000000000000000000000000
(.left true 1175496578216552734375000000
(.stop 95 t07593 t01976)
(.right true 6875000000000000000000000
(.stop 63 t07594 t01972)
(.stop 47 t07594 t01979)))
(.left true 1175496578216552734375000000
(.stop 95 t07593 t01984)
(.right true 6875000000000000000000000
(.stop 63 t07594 t01981)
(.stop 47 t07594 t01985)))))))
(.right false 166000000000000000000000000
(.left true 1131420135498046875000000000
(.left false 343750000000000000000000000
(.left true 1088459491729736328125000000
(.stop 63 t07597 t01989)
(.stop 63 t07598 t01989))
(.left true 1088459491729736328125000000
(.stop 63 t07599 t01989)
(.stop 95 t07600 t01989)))
(.left false 343750000000000000000000000
(.left true 1175496578216552734375000000
(.right false 83000000000000000000000000
(.stop 95 t07601 t02011)
(.stop 95 t07601 t02016))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t07602 t01957)
(.stop 47 t07602 t01960))
(.right true 6875000000000000000000000
(.stop 95 t07602 t01964)
(.stop 47 t07602 t02012))))
(.left true 1175496578216552734375000000
(.right false 83000000000000000000000000
(.stop 95 t07603 t02011)
(.right true 6875000000000000000000000
(.stop 63 t07603 t01964)
(.stop 47 t07603 t02012)))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t07604 t01957)
(.stop 47 t07604 t01960))
(.right true 6875000000000000000000000
(.stop 95 t07604 t01964)
(.stop 47 t07604 t02012))))))
(.left true 1131420135498046875000000000
(.left false 343750000000000000000000000
(.right false 249000000000000000000000000
(.stop 95 t07605 t01976)
(.stop 95 t07605 t01984))
(.right false 249000000000000000000000000
(.stop 95 t07606 t01976)
(.stop 95 t07606 t01984)))
(.left false 343750000000000000000000000
(.right false 249000000000000000000000000
(.left true 1175496578216552734375000000
(.stop 95 t07601 t01976)
(.right true 6875000000000000000000000
(.stop 95 t07602 t01972)
(.stop 47 t07602 t01979)))
(.left true 1175496578216552734375000000
(.stop 95 t07601 t01984)
(.right true 6875000000000000000000000
(.stop 95 t07602 t01981)
(.stop 47 t07602 t01985))))
(.right false 249000000000000000000000000
(.left true 1175496578216552734375000000
(.right true 6875000000000000000000000
(.stop 63 t07603 t01972)
(.stop 63 t07603 t01979))
(.right true 6875000000000000000000000
(.stop 95 t07604 t01972)
(.stop 63 t07604 t01979)))
(.left true 1175496578216552734375000000
(.stop 127 t07603 t01984)
(.right true 6875000000000000000000000
(.stop 95 t07604 t01981)
(.stop 63 t07604 t01985))))))))))
(.left true 889892578125000000000000000
(.left false 437500000000000000000000000
(.right false 166000000000000000000000000
(.left true 749664306640625000000000000
(.stop 63 t07607 t01989)
(.stop 63 t07608 t01989))
(.left true 749664306640625000000000000
(.stop 63 t07607 t01991)
(.stop 63 t07608 t01991)))
(.right false 166000000000000000000000000
(.left true 749664306640625000000000000
(.stop 63 t07609 t01989)
(.stop 63 t07610 t01989))
(.left true 749664306640625000000000000
(.stop 63 t07609 t01991)
(.stop 63 t07610 t01991))))
(.left true 1046600341796875000000000000
(.left false 437500000000000000000000000
(.right false 166000000000000000000000000
(.left true 966129302978515625000000000
(.stop 63 t07611 t01989)
(.stop 95 t07612 t01989))
(.left true 966129302978515625000000000
(.stop 63 t07611 t01991)
(.stop 95 t07612 t01991)))
(.right false 166000000000000000000000000
(.left true 966129302978515625000000000
(.stop 63 t07613 t01989)
(.stop 95 t07614 t01989))
(.left true 966129302978515625000000000
(.stop 63 t07613 t01991)
(.stop 95 t07614 t01991))))
(.left false 437500000000000000000000000
(.right false 166000000000000000000000000
(.left true 1131420135498046875000000000
(.left false 406250000000000000000000000
(.right false 83000000000000000000000000
(.stop 95 t07615 t02011)
(.stop 95 t07615 t02016))
(.right false 83000000000000000000000000
(.stop 95 t07616 t02011)
(.stop 95 t07616 t02016)))
(.left false 406250000000000000000000000
(.left true 1175496578216552734375000000
(.right false 83000000000000000000000000
(.stop 95 t07617 t02011)
(.stop 95 t07617 t02016))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t07618 t01957)
(.stop 47 t07618 t01960))
(.right true 6875000000000000000000000
(.stop 95 t07618 t01964)
(.stop 63 t07618 t02012))))
(.left true 1175496578216552734375000000
(.right false 83000000000000000000000000
(.stop 95 t07619 t02011)
(.stop 95 t07619 t02016))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t07620 t01957)
(.stop 63 t07620 t01960))
(.right true 6875000000000000000000000
(.stop 95 t07620 t01964)
(.stop 63 t07620 t02012))))))
(.left true 1131420135498046875000000000
(.left false 406250000000000000000000000
(.right false 249000000000000000000000000
(.stop 95 t07615 t01976)
(.stop 95 t07615 t01984))
(.right false 249000000000000000000000000
(.stop 95 t07616 t01976)
(.stop 95 t07616 t01984)))
(.left false 406250000000000000000000000
(.right false 249000000000000000000000000
(.left true 1175496578216552734375000000
(.stop 95 t07617 t01976)
(.right true 6875000000000000000000000
(.stop 95 t07618 t01972)
(.stop 63 t07618 t01979)))
(.left true 1175496578216552734375000000
(.stop 95 t07617 t01984)
(.right true 6875000000000000000000000
(.stop 95 t07618 t01981)
(.stop 63 t07618 t01985))))
(.right false 249000000000000000000000000
(.left true 1175496578216552734375000000
(.stop 95 t07619 t01976)
(.right true 6875000000000000000000000
(.stop 95 t07620 t01972)
(.stop 63 t07620 t01979)))
(.left true 1175496578216552734375000000
(.stop 95 t07619 t01984)
(.right true 6875000000000000000000000
(.stop 95 t07620 t01981)
(.stop 63 t07620 t01985)))))))
(.right false 166000000000000000000000000
(.left true 1131420135498046875000000000
(.left false 468750000000000000000000000
(.stop 95 t07621 t01989)
(.stop 95 t07622 t01989))
(.left false 468750000000000000000000000
(.left true 1175496578216552734375000000
(.right false 83000000000000000000000000
(.stop 95 t07623 t02011)
(.stop 95 t07623 t02016))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t07624 t01957)
(.stop 63 t07624 t01960))
(.right true 6875000000000000000000000
(.stop 95 t07624 t01964)
(.stop 63 t07624 t02012))))
(.right false 83000000000000000000000000
(.left true 1175496578216552734375000000
(.stop 95 t07625 t02011)
(.stop 95 t07626 t02011))
(.left true 1175496578216552734375000000
(.stop 95 t07625 t02016)
(.stop 127 t07626 t02016)))))
(.left true 1131420135498046875000000000
(.left false 468750000000000000000000000
(.right false 249000000000000000000000000
(.stop 95 t07621 t01976)
(.stop 95 t07621 t01984))
(.stop 95 t07622 t01991))
(.left false 468750000000000000000000000
(.right false 249000000000000000000000000
(.left true 1175496578216552734375000000
(.stop 95 t07623 t01976)
(.right true 6875000000000000000000000
(.stop 95 t07624 t01972)
(.stop 63 t07624 t01979)))
(.left true 1175496578216552734375000000
(.stop 95 t07623 t01984)
(.right true 6875000000000000000000000
(.stop 95 t07624 t01981)
(.stop 63 t07624 t01985))))
(.right false 249000000000000000000000000
(.left true 1175496578216552734375000000
(.stop 95 t07625 t01976)
(.stop 95 t07626 t01976))
(.left true 1175496578216552734375000000
(.stop 95 t07625 t01984)
(.stop 95 t07626 t01984))))))))))
(.left false 375000000000000000000000000
(.left true 1624755859375000000000000000
(.left true 1413116455078125000000000000
(.left false 312500000000000000000000000
(.left true 1314563751220703125000000000
(.right false 166000000000000000000000000
(.left false 281250000000000000000000000
(.left true 1267054080963134765625000000
(.right false 83000000000000000000000000
(.stop 95 t07627 t02011)
(.right true 6875000000000000000000000
(.stop 63 t07627 t01964)
(.stop 47 t07627 t02012)))
(.right false 83000000000000000000000000
(.stop 63 t07628 t02011)
(.right true 6875000000000000000000000
(.stop 63 t07628 t01964)
(.stop 47 t07628 t02012))))
(.left true 1267054080963134765625000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t07629 t01957)
(.stop 47 t07629 t01960))
(.right true 6875000000000000000000000
(.stop 63 t07629 t01964)
(.stop 47 t07629 t02012)))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t07630 t01957)
(.stop 47 t07630 t01960))
(.right true 6875000000000000000000000
(.stop 63 t07630 t01964)
(.stop 47 t07630 t02012)))))
(.left false 281250000000000000000000000
(.left true 1267054080963134765625000000
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t07627 t01972)
(.stop 47 t07627 t01979))
(.right true 6875000000000000000000000
(.stop 63 t07627 t01981)
(.stop 47 t07627 t01985)))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t07628 t01972)
(.stop 47 t07628 t01979))
(.right true 6875000000000000000000000
(.stop 63 t07628 t01981)
(.stop 47 t07628 t01985))))
(.left true 1267054080963134765625000000
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t07629 t01972)
(.stop 47 t07629 t01979))
(.right true 6875000000000000000000000
(.stop 63 t07629 t01981)
(.stop 47 t07629 t01985)))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t07630 t01972)
(.stop 47 t07630 t01979))
(.right true 6875000000000000000000000
(.stop 63 t07630 t01981)
(.stop 47 t07630 t01985))))))
(.right false 166000000000000000000000000
(.left false 281250000000000000000000000
(.left true 1363246440887451171875000000
(.right false 83000000000000000000000000
(.stop 63 t07631 t02011)
(.stop 63 t07631 t02016))
(.stop 47 t07632 t01989))
(.left true 1363246440887451171875000000
(.right false 83000000000000000000000000
(.left false 296875000000000000000000000
(.stop 63 t07633 t02011)
(.stop 63 t07634 t02011))
(.right true 6875000000000000000000000
(.stop 63 t07635 t01964)
(.stop 47 t07635 t02012)))
(.stop 63 t07636 t01989)))
(.left false 281250000000000000000000000
(.left true 1363246440887451171875000000
(.right false 249000000000000000000000000
(.stop 63 t07631 t01976)
(.stop 63 t07631 t01984))
(.stop 63 t07632 t01991))
(.left true 1363246440887451171875000000
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t07635 t01972)
(.stop 47 t07635 t01979))
(.right true 6875000000000000000000000
(.stop 63 t07635 t01981)
(.stop 47 t07635 t01985)))
(.stop 63 t07636 t01991)))))
(.left true 1314563751220703125000000000
(.right false 166000000000000000000000000
(.left false 343750000000000000000000000
(.left true 1267054080963134765625000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left false 328125000000000000000000000
(.stop 63 t07637 t01957)
(.stop 63 t07638 t01957))
(.stop 47 t07639 t01960))
(.right true 6875000000000000000000000
(.left false 328125000000000000000000000
(.stop 63 t07637 t01964)
(.stop 63 t07638 t01964))
(.stop 47 t07639 t02012)))
(.right false 83000000000000000000000000
(.left false 328125000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t07640 t01957)
(.stop 47 t07640 t01960))
(.right true 6875000000000000000000000
(.stop 63 t07641 t01957)
(.stop 47 t07641 t01960)))
(.right true 6875000000000000000000000
(.left false 328125000000000000000000000
(.stop 63 t07640 t01964)
(.stop 63 t07641 t01964))
(.stop 47 t07642 t02012))))
(.left true 1267054080963134765625000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left false 359375000000000000000000000
(.stop 63 t07643 t01957)
(.stop 95 t07644 t01957))
(.stop 47 t07645 t01960))
(.right true 6875000000000000000000000
(.left false 359375000000000000000000000
(.stop 63 t07643 t01964)
(.stop 95 t07644 t01964))
(.stop 47 t07645 t02012)))
(.right false 83000000000000000000000000
(.left false 359375000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t07646 t01957)
(.stop 47 t07646 t01960))
(.right true 6875000000000000000000000
(.stop 95 t07647 t01957)
(.stop 47 t07647 t01960)))
(.right true 6875000000000000000000000
(.left false 359375000000000000000000000
(.stop 63 t07646 t01964)
(.stop 95 t07647 t01964))
(.stop 47 t07648 t02012)))))
(.left false 343750000000000000000000000
(.left true 1267054080963134765625000000
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.left false 328125000000000000000000000
(.stop 63 t07637 t01972)
(.stop 63 t07638 t01972))
(.stop 47 t07639 t01979))
(.right true 6875000000000000000000000
(.left false 328125000000000000000000000
(.stop 63 t07637 t01981)
(.stop 63 t07638 t01981))
(.stop 47 t07639 t01985)))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.left false 328125000000000000000000000
(.stop 63 t07640 t01972)
(.stop 63 t07641 t01972))
(.stop 47 t07642 t01979))
(.right true 6875000000000000000000000
(.left false 328125000000000000000000000
(.stop 63 t07640 t01981)
(.stop 63 t07641 t01981))
(.stop 47 t07642 t01985))))
(.left true 1267054080963134765625000000
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.left false 359375000000000000000000000
(.stop 63 t07643 t01972)
(.stop 95 t07644 t01972))
(.stop 47 t07645 t01979))
(.right true 6875000000000000000000000
(.left false 359375000000000000000000000
(.stop 63 t07643 t01981)
(.stop 95 t07644 t01981))
(.stop 47 t07645 t01985)))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.left false 359375000000000000000000000
(.stop 63 t07646 t01972)
(.stop 95 t07647 t01972))
(.stop 47 t07648 t01979))
(.right true 6875000000000000000000000
(.left false 359375000000000000000000000
(.stop 63 t07646 t01981)
(.stop 95 t07647 t01981))
(.stop 47 t07648 t01985))))))
(.right false 166000000000000000000000000
(.left false 343750000000000000000000000
(.left true 1363246440887451171875000000
(.right false 83000000000000000000000000
(.left false 328125000000000000000000000
(.stop 63 t07649 t02011)
(.right true 6875000000000000000000000
(.stop 63 t07650 t01957)
(.stop 47 t07650 t01960)))
(.left false 328125000000000000000000000
(.stop 63 t07649 t02016)
(.right true 6875000000000000000000000
(.stop 63 t07650 t01964)
(.stop 47 t07650 t02012))))
(.right false 83000000000000000000000000
(.stop 63 t07651 t02011)
(.stop 63 t07651 t02016)))
(.left true 1363246440887451171875000000
(.right false 83000000000000000000000000
(.left false 359375000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t07652 t01957)
(.stop 47 t07652 t01960))
(.right true 6875000000000000000000000
(.stop 63 t07653 t01957)
(.stop 47 t07653 t01960)))
(.left false 359375000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t07652 t01964)
(.stop 47 t07652 t02012))
(.right true 6875000000000000000000000
(.stop 63 t07653 t01964)
(.stop 47 t07653 t02012))))
(.right false 83000000000000000000000000
(.left false 359375000000000000000000000
(.stop 63 t07654 t02011)
(.stop 63 t07655 t02011))
(.left false 359375000000000000000000000
(.stop 63 t07654 t02016)
(.stop 63 t07655 t02016)))))
(.left false 343750000000000000000000000
(.left true 1363246440887451171875000000
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t07656 t01972)
(.stop 47 t07656 t01979))
(.left false 328125000000000000000000000
(.stop 63 t07649 t01984)
(.right true 6875000000000000000000000
(.stop 63 t07650 t01981)
(.stop 47 t07650 t01985))))
(.right false 249000000000000000000000000
(.stop 63 t07651 t01976)
(.stop 63 t07651 t01984)))
(.left true 1363246440887451171875000000
(.right false 249000000000000000000000000
(.left false 359375000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t07652 t01972)
(.stop 47 t07652 t01979))
(.right true 6875000000000000000000000
(.stop 63 t07653 t01972)
(.stop 47 t07653 t01979)))
(.left false 359375000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t07652 t01981)
(.stop 47 t07652 t01985))
(.right true 6875000000000000000000000
(.stop 63 t07653 t01981)
(.stop 47 t07653 t01985))))
(.right false 249000000000000000000000000
(.left false 359375000000000000000000000
(.stop 63 t07654 t01976)
(.stop 63 t07655 t01976))
(.left false 359375000000000000000000000
(.stop 63 t07654 t01984)
(.stop 63 t07655 t01984))))))))
(.left false 312500000000000000000000000
(.left true 1516475677490234375000000000
(.right false 166000000000000000000000000
(.left false 281250000000000000000000000
(.stop 47 t07657 t01989)
(.stop 47 t07658 t01989))
(.left false 281250000000000000000000000
(.stop 47 t07657 t01991)
(.stop 63 t07658 t01991)))
(.stop 47 t07659 t01998))
(.left true 1516475677490234375000000000
(.right false 166000000000000000000000000
(.left false 343750000000000000000000000
(.stop 63 t07660 t01989)
(.left true 1464188098907470703125000000
(.stop 63 t07661 t01989)
(.stop 47 t07662 t01989)))
(.left false 343750000000000000000000000
(.left true 1464188098907470703125000000
(.stop 63 t07663 t01991)
(.stop 47 t07664 t01991))
(.left true 1464188098907470703125000000
(.stop 63 t07661 t01991)
(.stop 47 t07662 t01991))))
(.right false 166000000000000000000000000
(.stop 47 t07665 t01989)
(.stop 47 t07665 t01991)))))
(.left true 1856536865234375000000000000
(.left false 312500000000000000000000000
(.stop 47 t07666 t01998)
(.stop 63 t07667 t01998))
(.stop 47 t07668 t01998)))
(.left true 1624755859375000000000000000
(.left true 1413116455078125000000000000
(.left false 437500000000000000000000000
(.left true 1314563751220703125000000000
(.right false 166000000000000000000000000
(.left false 406250000000000000000000000
(.left true 1267054080963134765625000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left false 390625000000000000000000000
(.stop 95 t07669 t01957)
(.stop 95 t07670 t01957))
(.stop 47 t07671 t01960))
(.right true 6875000000000000000000000
(.left false 390625000000000000000000000
(.stop 95 t07669 t01964)
(.stop 95 t07670 t01964))
(.stop 47 t07671 t02012)))
(.right false 83000000000000000000000000
(.left false 390625000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t07672 t01957)
(.stop 47 t07672 t01960))
(.right true 6875000000000000000000000
(.stop 95 t07673 t01957)
(.stop 47 t07673 t01960)))
(.right true 6875000000000000000000000
(.left false 390625000000000000000000000
(.stop 95 t07672 t01964)
(.stop 95 t07673 t01964))
(.stop 47 t07674 t02012))))
(.left true 1267054080963134765625000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left false 421875000000000000000000000
(.stop 95 t07675 t01957)
(.stop 95 t07676 t01957))
(.stop 63 t07677 t01960))
(.right true 6875000000000000000000000
(.left false 421875000000000000000000000
(.stop 95 t07675 t01964)
(.stop 95 t07676 t01964))
(.stop 63 t07677 t02012)))
(.right false 83000000000000000000000000
(.left false 421875000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t07678 t01957)
(.stop 47 t07678 t01960))
(.right true 6875000000000000000000000
(.stop 95 t07679 t01957)
(.stop 47 t07679 t01960)))
(.right true 6875000000000000000000000
(.left false 421875000000000000000000000
(.stop 95 t07678 t01964)
(.stop 95 t07679 t01964))
(.stop 47 t07680 t02012)))))
(.left false 406250000000000000000000000
(.left true 1267054080963134765625000000
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.left false 390625000000000000000000000
(.stop 95 t07669 t01972)
(.stop 95 t07670 t01972))
(.stop 63 t07671 t01979))
(.right true 6875000000000000000000000
(.left false 390625000000000000000000000
(.stop 95 t07669 t01981)
(.stop 95 t07670 t01981))
(.stop 63 t07671 t01985)))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.left false 390625000000000000000000000
(.stop 95 t07672 t01972)
(.stop 95 t07673 t01972))
(.stop 47 t07674 t01979))
(.right true 6875000000000000000000000
(.left false 390625000000000000000000000
(.stop 95 t07672 t01981)
(.stop 95 t07673 t01981))
(.stop 63 t07674 t01985))))
(.left true 1267054080963134765625000000
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.left false 421875000000000000000000000
(.stop 95 t07675 t01972)
(.stop 95 t07676 t01972))
(.stop 63 t07677 t01979))
(.right true 6875000000000000000000000
(.left false 421875000000000000000000000
(.stop 95 t07675 t01981)
(.stop 95 t07676 t01981))
(.stop 63 t07677 t01985)))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.left false 421875000000000000000000000
(.stop 95 t07678 t01972)
(.stop 95 t07679 t01972))
(.stop 63 t07680 t01979))
(.right true 6875000000000000000000000
(.left false 421875000000000000000000000
(.stop 95 t07678 t01981)
(.stop 95 t07679 t01981))
(.stop 63 t07680 t01985))))))
(.right false 166000000000000000000000000
(.left false 406250000000000000000000000
(.left true 1363246440887451171875000000
(.right false 83000000000000000000000000
(.left false 390625000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t07681 t01957)
(.stop 47 t07681 t01960))
(.right true 6875000000000000000000000
(.stop 63 t07682 t01957)
(.stop 47 t07682 t01960)))
(.left false 390625000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t07681 t01964)
(.stop 47 t07681 t02012))
(.right true 6875000000000000000000000
(.stop 63 t07682 t01964)
(.stop 47 t07682 t02012))))
(.right false 83000000000000000000000000
(.left false 390625000000000000000000000
(.stop 63 t07683 t02011)
(.stop 63 t07684 t02011))
(.left false 390625000000000000000000000
(.stop 63 t07683 t02016)
(.stop 95 t07684 t02016))))
(.left true 1363246440887451171875000000
(.right false 83000000000000000000000000
(.left false 421875000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t07685 t01957)
(.stop 47 t07685 t01960))
(.right true 6875000000000000000000000
(.stop 95 t07686 t01957)
(.stop 47 t07686 t01960)))
(.left false 421875000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t07685 t01964)
(.stop 47 t07685 t02012))
(.right true 6875000000000000000000000
(.stop 95 t07686 t01964)
(.stop 47 t07686 t02012))))
(.right false 83000000000000000000000000
(.left false 421875000000000000000000000
(.stop 95 t07687 t02011)
(.stop 95 t07688 t02011))
(.left false 421875000000000000000000000
(.stop 95 t07687 t02016)
(.stop 95 t07688 t02016)))))
(.left false 406250000000000000000000000
(.left true 1363246440887451171875000000
(.right false 249000000000000000000000000
(.left false 390625000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t07681 t01972)
(.stop 47 t07681 t01979))
(.right true 6875000000000000000000000
(.stop 63 t07682 t01972)
(.stop 47 t07682 t01979)))
(.left false 390625000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t07681 t01981)
(.stop 47 t07681 t01985))
(.right true 6875000000000000000000000
(.stop 63 t07682 t01981)
(.stop 47 t07682 t01985))))
(.right false 249000000000000000000000000
(.left false 390625000000000000000000000
(.stop 63 t07683 t01976)
(.stop 95 t07684 t01976))
(.left false 390625000000000000000000000
(.stop 63 t07683 t01984)
(.stop 95 t07684 t01984))))
(.left true 1363246440887451171875000000
(.right false 249000000000000000000000000
(.left false 421875000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t07685 t01972)
(.stop 47 t07685 t01979))
(.right true 6875000000000000000000000
(.stop 95 t07686 t01972)
(.stop 47 t07686 t01979)))
(.left false 421875000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t07685 t01981)
(.stop 47 t07685 t01985))
(.right true 6875000000000000000000000
(.stop 95 t07686 t01981)
(.stop 47 t07686 t01985))))
(.right false 249000000000000000000000000
(.left false 421875000000000000000000000
(.stop 95 t07687 t01976)
(.stop 95 t07688 t01976))
(.left false 421875000000000000000000000
(.stop 95 t07687 t01984)
(.stop 95 t07688 t01984)))))))
(.left true 1314563751220703125000000000
(.right false 166000000000000000000000000
(.left false 468750000000000000000000000
(.left true 1267054080963134765625000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t07689 t01957)
(.stop 63 t07689 t01960))
(.right true 6875000000000000000000000
(.stop 159 t07689 t01964)
(.stop 63 t07689 t02012)))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left false 453125000000000000000000000
(.stop 95 t07690 t01957)
(.stop 95 t07691 t01957))
(.stop 63 t07692 t01960))
(.right true 6875000000000000000000000
(.left false 453125000000000000000000000
(.stop 95 t07690 t01964)
(.stop 95 t07691 t01964))
(.stop 63 t07692 t02012))))
(.left true 1267054080963134765625000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t07693 t01957)
(.stop 63 t07693 t01960))
(.right true 6875000000000000000000000
(.stop 95 t07693 t01964)
(.stop 63 t07693 t02012)))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t07694 t01957)
(.stop 63 t07694 t01960))
(.right true 6875000000000000000000000
(.stop 95 t07694 t01964)
(.stop 63 t07694 t02012)))))
(.left false 468750000000000000000000000
(.right false 249000000000000000000000000
(.left true 1267054080963134765625000000
(.right true 6875000000000000000000000
(.stop 159 t07689 t01972)
(.stop 63 t07689 t01979))
(.right true 6875000000000000000000000
(.left false 453125000000000000000000000
(.stop 95 t07690 t01972)
(.stop 95 t07691 t01972))
(.stop 63 t07692 t01979)))
(.left true 1267054080963134765625000000
(.right true 6875000000000000000000000
(.stop 159 t07689 t01981)
(.stop 63 t07689 t01985))
(.right true 6875000000000000000000000
(.left false 453125000000000000000000000
(.stop 95 t07690 t01981)
(.stop 95 t07691 t01981))
(.stop 63 t07692 t01985))))
(.right false 249000000000000000000000000
(.left true 1267054080963134765625000000
(.right true 6875000000000000000000000
(.stop 95 t07693 t01972)
(.stop 63 t07693 t01979))
(.right true 6875000000000000000000000
(.stop 95 t07694 t01972)
(.stop 63 t07694 t01979)))
(.left true 1267054080963134765625000000
(.right true 6875000000000000000000000
(.stop 95 t07693 t01981)
(.stop 63 t07693 t01985))
(.right true 6875000000000000000000000
(.stop 95 t07694 t01981)
(.stop 63 t07694 t01985))))))
(.right false 166000000000000000000000000
(.left false 468750000000000000000000000
(.left true 1363246440887451171875000000
(.right false 83000000000000000000000000
(.left false 453125000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t07695 t01957)
(.stop 47 t07695 t01960))
(.right true 6875000000000000000000000
(.stop 95 t07696 t01957)
(.stop 47 t07696 t01960)))
(.right true 6875000000000000000000000
(.left false 453125000000000000000000000
(.stop 95 t07695 t01964)
(.stop 95 t07696 t01964))
(.stop 47 t07697 t02012)))
(.right false 83000000000000000000000000
(.left false 453125000000000000000000000
(.stop 95 t07698 t02011)
(.stop 95 t07699 t02011))
(.left false 453125000000000000000000000
(.stop 95 t07698 t02016)
(.stop 95 t07699 t02016))))
(.left true 1363246440887451171875000000
(.right false 83000000000000000000000000
(.left false 484375000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t07700 t01957)
(.stop 47 t07700 t01960))
(.stop 95 t07701 t02011))
(.right true 6875000000000000000000000
(.stop 95 t07702 t01964)
(.stop 63 t07702 t02012)))
(.right false 83000000000000000000000000
(.left false 484375000000000000000000000
(.stop 95 t07703 t02011)
(.stop 95 t07704 t02011))
(.left false 484375000000000000000000000
(.stop 95 t07703 t02016)
(.stop 95 t07704 t02016)))))
(.left false 468750000000000000000000000
(.left true 1363246440887451171875000000
(.right false 249000000000000000000000000
(.left false 453125000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t07695 t01972)
(.stop 47 t07695 t01979))
(.right true 6875000000000000000000000
(.stop 95 t07696 t01972)
(.stop 47 t07696 t01979)))
(.left false 453125000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t07695 t01981)
(.stop 47 t07695 t01985))
(.right true 6875000000000000000000000
(.stop 95 t07696 t01981)
(.stop 47 t07696 t01985))))
(.right false 249000000000000000000000000
(.left false 453125000000000000000000000
(.stop 95 t07698 t01976)
(.stop 95 t07699 t01976))
(.left false 453125000000000000000000000
(.stop 95 t07698 t01984)
(.stop 95 t07699 t01984))))
(.left true 1363246440887451171875000000
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t07702 t01972)
(.stop 63 t07702 t01979))
(.left false 484375000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t07700 t01981)
(.stop 63 t07700 t01985))
(.stop 95 t07701 t01984)))
(.right false 249000000000000000000000000
(.left false 484375000000000000000000000
(.stop 95 t07703 t01976)
(.stop 95 t07704 t01976))
(.left false 484375000000000000000000000
(.stop 95 t07703 t01984)
(.stop 95 t07704 t01984))))))))
(.left false 437500000000000000000000000
(.left true 1516475677490234375000000000
(.right false 166000000000000000000000000
(.left false 406250000000000000000000000
(.left true 1464188098907470703125000000
(.stop 63 t07705 t01989)
(.stop 47 t07706 t01989))
(.left true 1464188098907470703125000000
(.stop 95 t07707 t01989)
(.stop 47 t07708 t01989)))
(.left false 406250000000000000000000000
(.left true 1464188098907470703125000000
(.stop 95 t07705 t01991)
(.stop 47 t07706 t01991))
(.left true 1464188098907470703125000000
(.right false 249000000000000000000000000
(.stop 63 t07707 t01976)
(.stop 63 t07707 t01984))
(.stop 63 t07708 t01991))))
(.right false 166000000000000000000000000
(.stop 63 t07709 t01989)
(.stop 63 t07709 t01991)))
(.left true 1516475677490234375000000000
(.right false 166000000000000000000000000
(.left false 468750000000000000000000000
(.left true 1464188098907470703125000000
(.stop 95 t07710 t01989)
(.stop 63 t07711 t01989))
(.left true 1464188098907470703125000000
(.stop 95 t07712 t01989)
(.stop 63 t07713 t01989)))
(.left false 468750000000000000000000000
(.left true 1464188098907470703125000000
(.right false 249000000000000000000000000
(.stop 63 t07710 t01976)
(.stop 63 t07710 t01984))
(.stop 63 t07711 t01991))
(.left true 1464188098907470703125000000
(.right false 249000000000000000000000000
(.stop 63 t07712 t01976)
(.stop 63 t07712 t01984))
(.stop 63 t07713 t01991))))
(.right false 166000000000000000000000000
(.stop 95 t07714 t01989)
(.left false 468750000000000000000000000
(.stop 47 t07715 t01991)
(.stop 47 t07716 t01991))))))
(.left true 1856536865234375000000000000
(.left false 437500000000000000000000000
(.left true 1738071441650390625000000000
(.stop 47 t07717 t01998)
(.stop 47 t07718 t01998))
(.left true 1738071441650390625000000000
(.stop 47 t07719 t01998)
(.stop 47 t07720 t01998)))
(.left false 437500000000000000000000000
(.stop 31 t07721 t01998)
(.stop 31 t07722 t01998)))))))
(.left true 3349609375000000000000000000
(.left false 250000000000000000000000000
(.left true 2681884765625000000000000000
(.left false 125000000000000000000000000
(.stop 31 t07723 t01998)
(.stop 47 t07724 t01998))
(.left false 125000000000000000000000000
(.stop 23 t07725 t01998)
(.stop 23 t07726 t01998)))
(.left true 2681884765625000000000000000
(.left false 375000000000000000000000000
(.left true 2384185791015625000000000000
(.stop 31 t07727 t01998)
(.stop 23 t07728 t01998))
(.left true 2384185791015625000000000000
(.stop 31 t07729 t01998)
(.stop 23 t07730 t01998)))
(.left false 375000000000000000000000000
(.stop 23 t07731 t01998)
(.stop 23 t07732 t01998))))
(.left false 250000000000000000000000000
(.left true 4119873046875000000000000000
(.stop 23 t07733 t01998)
(.stop 23 t07734 t01998))
(.left true 4119873046875000000000000000
(.left false 375000000000000000000000000
(.stop 23 t07735 t01998)
(.stop 23 t07736 t01998))
(.left false 375000000000000000000000000
(.stop 15 t07737 t01998)
(.stop 15 t07738 t01998)))))))
(.left true 625000000000000000000000000
(.left false 750000000000000000000000000
(.left true 78125000000000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.right false 41500000000000000000000000
(.stop 95 t07739 t05651)
(.stop 95 t07739 t05652))
(.right true 23203125000000000000000000
(.stop 95 t07739 t01962)
(.stop 63 t07739 t01963)))
(.right true 6875000000000000000000000
(.stop 95 t07739 t01964)
(.right true 23203125000000000000000000
(.right false 124500000000000000000000000
(.stop 95 t07739 t02008)
(.stop 95 t07739 t02009))
(.stop 95 t07739 t01966))))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t07739 t01972)
(.right true 23203125000000000000000000
(.stop 95 t07739 t01973)
(.right false 207500000000000000000000000
(.stop 95 t07739 t02573)
(.stop 95 t07739 t02574))))
(.right true 6875000000000000000000000
(.stop 95 t07739 t01981)
(.right true 23203125000000000000000000
(.stop 95 t07739 t01982)
(.left true 9765625000000000000000000
(.stop 95 t07740 t01983)
(.stop 95 t07741 t01983))))))
(.left true 263671875000000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.left false 625000000000000000000000000
(.right true 6875000000000000000000000
(.left true 152587890625000000000000000
(.stop 63 t07742 t01957)
(.stop 63 t07743 t01957))
(.right true 23203125000000000000000000
(.stop 95 t07744 t01962)
(.stop 95 t07744 t01963)))
(.right true 6875000000000000000000000
(.stop 95 t07745 t01957)
(.right true 23203125000000000000000000
(.stop 95 t07745 t01962)
(.stop 95 t07745 t01963))))
(.left false 625000000000000000000000000
(.right true 6875000000000000000000000
(.left true 152587890625000000000000000
(.stop 63 t07742 t01964)
(.stop 63 t07743 t01964))
(.right true 23203125000000000000000000
(.left true 152587890625000000000000000
(.stop 63 t07742 t01965)
(.stop 63 t07743 t01965))
(.left true 152587890625000000000000000
(.stop 63 t07742 t01966)
(.stop 63 t07743 t01966))))
(.right true 6875000000000000000000000
(.stop 95 t07745 t01964)
(.right true 23203125000000000000000000
(.left true 152587890625000000000000000
(.stop 63 t07746 t01965)
(.stop 63 t07747 t01965))
(.stop 95 t07745 t01966)))))
(.right false 249000000000000000000000000
(.left false 625000000000000000000000000
(.left true 152587890625000000000000000
(.right true 6875000000000000000000000
(.stop 63 t07742 t01972)
(.right true 23203125000000000000000000
(.stop 63 t07742 t01973)
(.stop 63 t07742 t01974)))
(.right true 6875000000000000000000000
(.stop 63 t07743 t01972)
(.right true 23203125000000000000000000
(.stop 63 t07743 t01973)
(.stop 63 t07743 t01974))))
(.right true 6875000000000000000000000
(.stop 95 t07745 t01972)
(.left true 152587890625000000000000000
(.right true 23203125000000000000000000
(.stop 63 t07746 t01973)
(.stop 63 t07746 t01974))
(.right true 23203125000000000000000000
(.stop 63 t07747 t01973)
(.stop 63 t07747 t01974)))))
(.left false 625000000000000000000000000
(.left true 152587890625000000000000000
(.right true 6875000000000000000000000
(.stop 63 t07742 t01981)
(.stop 95 t07742 t01985))
(.right true 6875000000000000000000000
(.stop 63 t07743 t01981)
(.stop 95 t07743 t01985)))
(.left true 152587890625000000000000000
(.right true 6875000000000000000000000
(.stop 63 t07746 t01981)
(.stop 95 t07746 t01985))
(.right true 6875000000000000000000000
(.stop 63 t07747 t01981)
(.stop 95 t07747 t01985))))))
(.left false 625000000000000000000000000
(.right false 166000000000000000000000000
(.left true 418701171875000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t07748 t01957)
(.stop 95 t07748 t01960))
(.right true 6875000000000000000000000
(.stop 63 t07748 t01964)
(.right true 23203125000000000000000000
(.stop 63 t07748 t01965)
(.stop 63 t07748 t01966))))
(.right false 83000000000000000000000000
(.left true 514984130859375000000000000
(.stop 63 t07749 t02011)
(.stop 63 t07750 t02011))
(.left true 514984130859375000000000000
(.stop 63 t07749 t02016)
(.stop 63 t07750 t02016))))
(.left true 418701171875000000000000000
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t07748 t01972)
(.left true 335235595703125000000000000
(.stop 63 t07751 t01979)
(.stop 63 t07752 t01979)))
(.left true 335235595703125000000000000
(.stop 95 t07751 t01984)
(.stop 95 t07752 t01984)))
(.right false 249000000000000000000000000
(.left true 514984130859375000000000000
(.stop 95 t07749 t01976)
(.stop 95 t07750 t01976))
(.left true 514984130859375000000000000
(.stop 95 t07749 t01984)
(.stop 95 t07750 t01984)))))
(.right false 166000000000000000000000000
(.left true 418701171875000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t07753 t01957)
(.stop 95 t07753 t01960))
(.right true 6875000000000000000000000
(.stop 63 t07753 t01964)
(.right true 23203125000000000000000000
(.stop 63 t07753 t01965)
(.stop 63 t07753 t01966))))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t07754 t01957)
(.left true 514984130859375000000000000
(.stop 63 t07755 t01960)
(.stop 63 t07756 t01960)))
(.right true 6875000000000000000000000
(.stop 95 t07754 t01964)
(.left true 514984130859375000000000000
(.stop 63 t07755 t02012)
(.stop 63 t07756 t02012)))))
(.left true 418701171875000000000000000
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t07753 t01972)
(.stop 95 t07753 t01979))
(.stop 95 t07753 t01984))
(.right false 249000000000000000000000000
(.left true 514984130859375000000000000
(.stop 95 t07755 t01976)
(.stop 95 t07756 t01976))
(.left true 514984130859375000000000000
(.stop 95 t07755 t01984)
(.stop 95 t07756 t01984))))))))
(.left true 78125000000000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t07757 t01957)
(.right true 23203125000000000000000000
(.stop 63 t07757 t01962)
(.stop 63 t07757 t01963)))
(.right true 6875000000000000000000000
(.stop 63 t07757 t01964)
(.right true 23203125000000000000000000
(.stop 63 t07757 t01965)
(.stop 95 t07757 t01966))))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t07757 t01972)
(.right true 23203125000000000000000000
(.stop 95 t07757 t01973)
(.stop 95 t07757 t01974)))
(.right true 6875000000000000000000000
(.stop 63 t07757 t01981)
(.right true 23203125000000000000000000
(.stop 95 t07757 t01982)
(.stop 95 t07757 t01983)))))
(.left true 263671875000000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 152587890625000000000000000
(.stop 63 t07758 t01957)
(.stop 95 t07759 t01957))
(.right true 23203125000000000000000000
(.stop 95 t07760 t01962)
(.stop 95 t07760 t01963)))
(.right true 6875000000000000000000000
(.left true 152587890625000000000000000
(.stop 63 t07758 t01964)
(.stop 95 t07759 t01964))
(.right true 23203125000000000000000000
(.left true 152587890625000000000000000
(.stop 63 t07758 t01965)
(.stop 95 t07759 t01965))
(.right false 124500000000000000000000000
(.stop 95 t07760 t02569)
(.stop 95 t07760 t02570)))))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t07760 t01972)
(.right true 23203125000000000000000000
(.left true 152587890625000000000000000
(.stop 95 t07758 t01973)
(.stop 95 t07759 t01973))
(.left true 152587890625000000000000000
(.stop 95 t07758 t01974)
(.stop 95 t07759 t01974))))
(.left true 152587890625000000000000000
(.right true 6875000000000000000000000
(.stop 63 t07758 t01981)
(.right true 23203125000000000000000000
(.stop 95 t07758 t01982)
(.stop 95 t07758 t01983)))
(.right true 6875000000000000000000000
(.stop 95 t07759 t01981)
(.right true 23203125000000000000000000
(.stop 95 t07759 t01982)
(.stop 95 t07759 t01983))))))
(.right false 166000000000000000000000000
(.left true 418701171875000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t07761 t01957)
(.left false 875000000000000000000000000
(.stop 95 t07762 t01960)
(.stop 95 t07763 t01960)))
(.right true 6875000000000000000000000
(.stop 95 t07761 t01964)
(.left false 875000000000000000000000000
(.right true 23203125000000000000000000
(.stop 63 t07762 t01965)
(.stop 63 t07762 t01966))
(.right true 23203125000000000000000000
(.stop 63 t07763 t01965)
(.stop 63 t07763 t01966)))))
(.left false 875000000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t07764 t01957)
(.stop 95 t07764 t01960))
(.right true 6875000000000000000000000
(.stop 95 t07764 t01964)
(.right true 23203125000000000000000000
(.stop 95 t07764 t01965)
(.stop 95 t07764 t01966))))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t07765 t01957)
(.stop 95 t07765 t01960))
(.right true 6875000000000000000000000
(.stop 95 t07765 t01964)
(.right true 23203125000000000000000000
(.stop 95 t07765 t01965)
(.stop 95 t07765 t01966))))))
(.left true 418701171875000000000000000
(.right false 249000000000000000000000000
(.left false 875000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t07762 t01972)
(.stop 95 t07762 t01979))
(.right true 6875000000000000000000000
(.stop 63 t07763 t01972)
(.stop 95 t07763 t01979)))
(.left false 875000000000000000000000000
(.stop 95 t07762 t01984)
(.stop 95 t07763 t01984)))
(.left false 875000000000000000000000000
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t07764 t01972)
(.left true 514984130859375000000000000
(.stop 63 t07766 t01979)
(.stop 95 t07767 t01979)))
(.left true 514984130859375000000000000
(.stop 95 t07766 t01984)
(.stop 95 t07767 t01984)))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t07765 t01972)
(.right true 23203125000000000000000000
(.stop 95 t07765 t01973)
(.stop 95 t07765 t01974)))
(.left true 514984130859375000000000000
(.stop 95 t07768 t01984)
(.stop 95 t07769 t01984)))))))))
(.left false 750000000000000000000000000
(.left true 2109375000000000000000000000
(.left true 1220703125000000000000000000
(.left false 625000000000000000000000000
(.left true 889892578125000000000000000
(.right false 166000000000000000000000000
(.left true 749664306640625000000000000
(.stop 95 t07770 t01989)
(.left false 562500000000000000000000000
(.stop 63 t07771 t01989)
(.stop 63 t07772 t01989)))
(.left true 749664306640625000000000000
(.left false 562500000000000000000000000
(.stop 63 t07773 t01991)
(.stop 63 t07774 t01991))
(.left false 562500000000000000000000000
(.stop 63 t07771 t01991)
(.stop 95 t07772 t01991))))
(.left true 1046600341796875000000000000
(.right false 166000000000000000000000000
(.left false 562500000000000000000000000
(.left true 966129302978515625000000000
(.stop 63 t07775 t01989)
(.stop 95 t07776 t01989))
(.right false 83000000000000000000000000
(.stop 95 t07777 t02011)
(.stop 95 t07777 t02016)))
(.left false 562500000000000000000000000
(.left true 966129302978515625000000000
(.stop 63 t07775 t01991)
(.stop 95 t07776 t01991))
(.right false 249000000000000000000000000
(.stop 95 t07777 t01976)
(.stop 95 t07777 t01984))))
(.left false 562500000000000000000000000
(.right false 166000000000000000000000000
(.left true 1131420135498046875000000000
(.left false 531250000000000000000000000
(.stop 95 t07778 t01989)
(.stop 95 t07779 t01989))
(.left false 531250000000000000000000000
(.right false 83000000000000000000000000
(.left true 1175496578216552734375000000
(.stop 95 t07780 t02011)
(.stop 95 t07781 t02011))
(.left true 1175496578216552734375000000
(.stop 95 t07780 t02016)
(.stop 95 t07781 t02016)))
(.right false 83000000000000000000000000
(.stop 95 t07782 t02011)
(.stop 95 t07782 t02016))))
(.left true 1131420135498046875000000000
(.left false 531250000000000000000000000
(.stop 95 t07778 t01991)
(.stop 95 t07779 t01991))
(.left false 531250000000000000000000000
(.right false 249000000000000000000000000
(.left true 1175496578216552734375000000
(.stop 95 t07780 t01976)
(.stop 95 t07781 t01976))
(.left true 1175496578216552734375000000
(.stop 95 t07780 t01984)
(.stop 95 t07781 t01984)))
(.right false 249000000000000000000000000
(.stop 95 t07782 t01976)
(.stop 95 t07782 t01984)))))
(.right false 166000000000000000000000000
(.left true 1131420135498046875000000000
(.right false 83000000000000000000000000
(.stop 95 t07783 t02011)
(.stop 95 t07783 t02016))
(.left false 593750000000000000000000000
(.right false 83000000000000000000000000
(.stop 95 t07784 t02011)
(.stop 95 t07784 t02016))
(.stop 95 t07785 t01989)))
(.left true 1131420135498046875000000000
(.right false 249000000000000000000000000
(.stop 95 t07783 t01976)
(.stop 95 t07783 t01984))
(.left false 593750000000000000000000000
(.right false 249000000000000000000000000
(.stop 95 t07784 t01976)
(.stop 95 t07784 t01984))
(.stop 191 t07785 t01991)))))))
(.left true 889892578125000000000000000
(.right false 166000000000000000000000000
(.left true 749664306640625000000000000
(.right false 83000000000000000000000000
(.stop 95 t07786 t02011)
(.stop 95 t07786 t02016))
(.left false 687500000000000000000000000
(.stop 63 t07787 t01989)
(.stop 63 t07788 t01989)))
(.left true 749664306640625000000000000
(.right false 249000000000000000000000000
(.stop 95 t07786 t01976)
(.stop 95 t07786 t01984))
(.right false 249000000000000000000000000
(.left false 687500000000000000000000000
(.stop 63 t07787 t01976)
(.stop 63 t07788 t01976))
(.stop 95 t07789 t01984))))
(.left true 1046600341796875000000000000
(.right false 166000000000000000000000000
(.left false 687500000000000000000000000
(.right false 83000000000000000000000000
(.stop 95 t07790 t02011)
(.stop 95 t07790 t02016))
(.right false 83000000000000000000000000
(.stop 95 t07791 t02011)
(.stop 95 t07791 t02016)))
(.left false 687500000000000000000000000
(.right false 249000000000000000000000000
(.stop 95 t07790 t01976)
(.stop 95 t07790 t01984))
(.right false 249000000000000000000000000
(.stop 95 t07791 t01976)
(.stop 95 t07791 t01984))))
(.right false 166000000000000000000000000
(.left false 687500000000000000000000000
(.left true 1131420135498046875000000000
(.stop 95 t07792 t01989)
(.right false 83000000000000000000000000
(.stop 127 t07793 t02011)
(.left false 656250000000000000000000000
(.stop 95 t07794 t02016)
(.stop 95 t07795 t02016))))
(.right false 83000000000000000000000000
(.left true 1131420135498046875000000000
(.stop 95 t07796 t02011)
(.stop 95 t07797 t02011))
(.left true 1131420135498046875000000000
(.stop 95 t07796 t02016)
(.stop 95 t07797 t02016))))
(.left false 687500000000000000000000000
(.left true 1131420135498046875000000000
(.stop 127 t07792 t01991)
(.right false 249000000000000000000000000
(.stop 127 t07793 t01976)
(.stop 127 t07793 t01984)))
(.right false 249000000000000000000000000
(.left true 1131420135498046875000000000
(.stop 95 t07796 t01976)
(.stop 95 t07797 t01976))
(.left true 1131420135498046875000000000
(.stop 95 t07796 t01984)
(.stop 95 t07797 t01984))))))))
(.left false 625000000000000000000000000
(.left true 1624755859375000000000000000
(.left true 1413116455078125000000000000
(.left false 562500000000000000000000000
(.right false 166000000000000000000000000
(.left true 1314563751220703125000000000
(.left false 531250000000000000000000000
(.left true 1267054080963134765625000000
(.right false 83000000000000000000000000
(.stop 159 t07798 t02011)
(.right true 6875000000000000000000000
(.stop 95 t07798 t01964)
(.stop 63 t07798 t02012)))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t07799 t01957)
(.stop 63 t07799 t01960))
(.right true 6875000000000000000000000
(.stop 95 t07799 t01964)
(.stop 63 t07799 t02012))))
(.right false 83000000000000000000000000
(.left true 1267054080963134765625000000
(.stop 95 t07800 t02011)
(.stop 95 t07801 t02011))
(.left true 1267054080963134765625000000
(.stop 95 t07800 t02016)
(.stop 95 t07801 t02016))))
(.left false 531250000000000000000000000
(.left true 1363246440887451171875000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t07802 t01957)
(.stop 63 t07802 t01960))
(.right true 6875000000000000000000000
(.stop 95 t07802 t01964)
(.stop 63 t07802 t02012)))
(.right false 83000000000000000000000000
(.stop 127 t07803 t02011)
(.right true 6875000000000000000000000
(.stop 95 t07803 t01964)
(.stop 47 t07803 t02012))))
(.left true 1363246440887451171875000000
(.right false 83000000000000000000000000
(.stop 95 t07804 t02011)
(.stop 95 t07804 t02016))
(.right false 83000000000000000000000000
(.stop 95 t07805 t02011)
(.stop 95 t07805 t02016)))))
(.left true 1314563751220703125000000000
(.left false 531250000000000000000000000
(.right false 249000000000000000000000000
(.left true 1267054080963134765625000000
(.right true 6875000000000000000000000
(.stop 95 t07798 t01972)
(.stop 63 t07798 t01979))
(.right true 6875000000000000000000000
(.stop 95 t07799 t01972)
(.stop 63 t07799 t01979)))
(.left true 1267054080963134765625000000
(.stop 127 t07798 t01984)
(.right true 6875000000000000000000000
(.stop 95 t07799 t01981)
(.stop 63 t07799 t01985))))
(.right false 249000000000000000000000000
(.left true 1267054080963134765625000000
(.stop 95 t07800 t01976)
(.stop 95 t07801 t01976))
(.left true 1267054080963134765625000000
(.stop 95 t07800 t01984)
(.stop 95 t07801 t01984))))
(.left false 531250000000000000000000000
(.left true 1363246440887451171875000000
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t07802 t01972)
(.stop 63 t07802 t01979))
(.left false 515625000000000000000000000
(.stop 95 t07806 t01984)
(.stop 95 t07807 t01984)))
(.right false 249000000000000000000000000
(.stop 127 t07803 t01976)
(.stop 127 t07803 t01984)))
(.right false 249000000000000000000000000
(.left true 1363246440887451171875000000
(.stop 95 t07804 t01976)
(.stop 95 t07805 t01976))
(.left true 1363246440887451171875000000
(.stop 95 t07804 t01984)
(.stop 95 t07805 t01984))))))
(.right false 166000000000000000000000000
(.left true 1314563751220703125000000000
(.left false 593750000000000000000000000
(.right false 83000000000000000000000000
(.left true 1267054080963134765625000000
(.stop 95 t07808 t02011)
(.stop 95 t07809 t02011))
(.left true 1267054080963134765625000000
(.stop 95 t07808 t02016)
(.stop 95 t07809 t02016)))
(.right false 83000000000000000000000000
(.stop 95 t07810 t02011)
(.stop 95 t07810 t02016)))
(.left false 593750000000000000000000000
(.left true 1363246440887451171875000000
(.stop 127 t07811 t01989)
(.stop 95 t07812 t01989))
(.right false 83000000000000000000000000
(.stop 95 t07813 t02011)
(.stop 95 t07813 t02016))))
(.left true 1314563751220703125000000000
(.left false 593750000000000000000000000
(.right false 249000000000000000000000000
(.left true 1267054080963134765625000000
(.stop 95 t07808 t01976)
(.stop 95 t07809 t01976))
(.stop 127 t07814 t01984))
(.right false 249000000000000000000000000
(.stop 95 t07810 t01976)
(.stop 95 t07810 t01984)))
(.left false 593750000000000000000000000
(.right false 249000000000000000000000000
(.stop 127 t07815 t01976)
(.stop 127 t07815 t01984))
(.right false 249000000000000000000000000
(.stop 95 t07813 t01976)
(.stop 95 t07813 t01984))))))
(.left false 562500000000000000000000000
(.left true 1516475677490234375000000000
(.right false 166000000000000000000000000
(.left false 531250000000000000000000000
(.left true 1464188098907470703125000000
(.stop 95 t07816 t01989)
(.stop 63 t07817 t01989))
(.left true 1464188098907470703125000000
(.stop 95 t07818 t01989)
(.stop 63 t07819 t01989)))
(.left false 531250000000000000000000000
(.left true 1464188098907470703125000000
(.right false 249000000000000000000000000
(.stop 63 t07816 t01976)
(.stop 63 t07816 t01984))
(.stop 63 t07817 t01991))
(.left true 1464188098907470703125000000
(.stop 95 t07818 t01991)
(.stop 63 t07819 t01991))))
(.right false 166000000000000000000000000
(.left false 531250000000000000000000000
(.stop 63 t07820 t01989)
(.stop 63 t07821 t01989))
(.left false 531250000000000000000000000
(.stop 63 t07820 t01991)
(.stop 63 t07821 t01991))))
(.left true 1516475677490234375000000000
(.right false 166000000000000000000000000
(.left false 593750000000000000000000000
(.left true 1464188098907470703125000000
(.stop 95 t07822 t01989)
(.stop 63 t07823 t01989))
(.stop 95 t07824 t01989))
(.left false 593750000000000000000000000
(.left true 1464188098907470703125000000
(.stop 95 t07822 t01991)
(.stop 63 t07823 t01991))
(.left true 1464188098907470703125000000
(.stop 95 t07825 t01991)
(.stop 63 t07826 t01991))))
(.right false 166000000000000000000000000
(.left false 593750000000000000000000000
(.stop 63 t07827 t01989)
(.stop 63 t07828 t01989))
(.left false 593750000000000000000000000
(.stop 63 t07827 t01991)
(.stop 63 t07828 t01991))))))
(.left true 1856536865234375000000000000
(.left false 562500000000000000000000000
(.left true 1738071441650390625000000000
(.stop 47 t07829 t01998)
(.stop 47 t07830 t01998))
(.left true 1738071441650390625000000000
(.stop 63 t07831 t01998)
(.stop 47 t07832 t01998)))
(.left false 562500000000000000000000000
(.stop 47 t07833 t01998)
(.stop 47 t07834 t01998))))
(.left true 1624755859375000000000000000
(.left true 1413116455078125000000000000
(.left false 687500000000000000000000000
(.right false 166000000000000000000000000
(.left true 1314563751220703125000000000
(.left false 656250000000000000000000000
(.stop 255 t07835 t01989)
(.stop 95 t07836 t01989))
(.left false 656250000000000000000000000
(.stop 95 t07837 t01989)
(.stop 95 t07838 t01989)))
(.left true 1314563751220703125000000000
(.left false 656250000000000000000000000
(.right false 249000000000000000000000000
(.stop 95 t07835 t01976)
(.stop 95 t07835 t01984))
(.stop 159 t07836 t01991))
(.left false 656250000000000000000000000
(.right false 249000000000000000000000000
(.stop 95 t07837 t01976)
(.stop 95 t07837 t01984))
(.stop 95 t07838 t01991))))
(.right false 166000000000000000000000000
(.left true 1314563751220703125000000000
(.right false 83000000000000000000000000
(.stop 191 t07839 t02011)
(.left false 718750000000000000000000000
(.stop 95 t07840 t02016)
(.stop 95 t07841 t02016)))
(.left false 718750000000000000000000000
(.stop 95 t07842 t01989)
(.stop 95 t07843 t01989)))
(.left true 1314563751220703125000000000
(.right false 249000000000000000000000000
(.stop 127 t07839 t01976)
(.stop 127 t07839 t01984))
(.left false 718750000000000000000000000
(.stop 95 t07842 t01991)
(.stop 95 t07843 t01991)))))
(.left false 687500000000000000000000000
(.left true 1516475677490234375000000000
(.right false 166000000000000000000000000
(.left false 656250000000000000000000000
(.stop 95 t07844 t01989)
(.stop 95 t07845 t01989))
(.left false 656250000000000000000000000
(.stop 95 t07844 t01991)
(.stop 95 t07845 t01991)))
(.right false 166000000000000000000000000
(.left false 656250000000000000000000000
(.stop 63 t07846 t01989)
(.stop 63 t07847 t01989))
(.left false 656250000000000000000000000
(.stop 63 t07846 t01991)
(.stop 63 t07847 t01991))))
(.right false 166000000000000000000000000
(.left true 1516475677490234375000000000
(.left false 718750000000000000000000000
(.stop 95 t07848 t01989)
(.stop 63 t07849 t01989))
(.stop 95 t07850 t01989))
(.left true 1516475677490234375000000000
(.left false 718750000000000000000000000
(.stop 95 t07848 t01991)
(.stop 95 t07849 t01991))
(.stop 95 t07850 t01991)))))
(.left true 1856536865234375000000000000
(.left false 687500000000000000000000000
(.left true 1738071441650390625000000000
(.stop 63 t07851 t01998)
(.stop 47 t07852 t01998))
(.left true 1738071441650390625000000000
(.stop 95 t07853 t01998)
(.stop 47 t07854 t01998)))
(.left false 687500000000000000000000000
(.stop 47 t07855 t01998)
(.stop 47 t07856 t01998))))))
(.left true 3349609375000000000000000000
(.left false 625000000000000000000000000
(.left true 2681884765625000000000000000
(.left true 2384185791015625000000000000
(.stop 31 t07857 t01998)
(.stop 23 t07858 t01998))
(.stop 23 t07859 t01998))
(.left true 2681884765625000000000000000
(.left true 2384185791015625000000000000
(.stop 47 t07860 t01998)
(.stop 31 t07861 t01998))
(.stop 31 t07862 t01998)))
(.left false 625000000000000000000000000
(.left true 4119873046875000000000000000
(.stop 23 t07863 t01998)
(.stop 15 t07864 t01998))
(.left true 4119873046875000000000000000
(.stop 23 t07865 t01998)
(.stop 15 t07866 t01998)))))
(.left true 2109375000000000000000000000
(.left true 1220703125000000000000000000
(.left false 875000000000000000000000000
(.left true 889892578125000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.left true 749664306640625000000000000
(.stop 95 t07867 t02011)
(.right true 6875000000000000000000000
(.stop 95 t07868 t01957)
(.stop 95 t07868 t01960)))
(.left true 749664306640625000000000000
(.stop 95 t07867 t02016)
(.right true 6875000000000000000000000
(.stop 95 t07868 t01964)
(.stop 95 t07868 t02012))))
(.right false 249000000000000000000000000
(.left true 749664306640625000000000000
(.stop 95 t07867 t01976)
(.stop 95 t07868 t01976))
(.left true 749664306640625000000000000
(.stop 95 t07867 t01984)
(.stop 95 t07868 t01984))))
(.right false 166000000000000000000000000
(.left true 1046600341796875000000000000
(.left false 812500000000000000000000000
(.right false 83000000000000000000000000
(.stop 95 t07869 t02011)
(.stop 95 t07869 t02016))
(.right false 83000000000000000000000000
(.stop 95 t07870 t02011)
(.stop 95 t07870 t02016)))
(.left false 812500000000000000000000000
(.right false 83000000000000000000000000
(.left true 1131420135498046875000000000
(.stop 95 t07871 t02011)
(.stop 95 t07872 t02011))
(.left true 1131420135498046875000000000
(.stop 95 t07871 t02016)
(.stop 95 t07872 t02016)))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t07873 t01957)
(.stop 95 t07873 t01960))
(.right true 6875000000000000000000000
(.stop 95 t07873 t01964)
(.stop 95 t07873 t02012)))))
(.left true 1046600341796875000000000000
(.left false 812500000000000000000000000
(.right false 249000000000000000000000000
(.stop 95 t07869 t01976)
(.stop 95 t07869 t01984))
(.right false 249000000000000000000000000
(.stop 95 t07870 t01976)
(.stop 95 t07870 t01984)))
(.left false 812500000000000000000000000
(.right false 249000000000000000000000000
(.left true 1131420135498046875000000000
(.stop 95 t07871 t01976)
(.stop 95 t07872 t01976))
(.stop 127 t07874 t01984))
(.right false 249000000000000000000000000
(.stop 127 t07873 t01976)
(.stop 127 t07873 t01984))))))
(.left true 889892578125000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 749664306640625000000000000
(.stop 63 t07875 t01957)
(.stop 95 t07876 t01957))
(.left true 749664306640625000000000000
(.stop 95 t07875 t01960)
(.stop 95 t07876 t01960)))
(.right true 6875000000000000000000000
(.left true 749664306640625000000000000
(.stop 63 t07875 t01964)
(.stop 95 t07876 t01964))
(.left true 749664306640625000000000000
(.stop 95 t07875 t02012)
(.stop 95 t07876 t02012))))
(.right false 249000000000000000000000000
(.left true 749664306640625000000000000
(.stop 95 t07875 t01976)
(.stop 95 t07876 t01976))
(.left true 749664306640625000000000000
(.stop 95 t07875 t01984)
(.stop 95 t07876 t01984))))
(.right false 166000000000000000000000000
(.left true 1046600341796875000000000000
(.right false 83000000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t07877 t02011)
(.stop 63 t07878 t02011))
(.left false 937500000000000000000000000
(.stop 95 t07877 t02016)
(.stop 63 t07878 t02016)))
(.left false 937500000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t07879 t01957)
(.stop 95 t07879 t01960))
(.right true 6875000000000000000000000
(.stop 95 t07879 t01964)
(.stop 95 t07879 t02012)))
(.right false 83000000000000000000000000
(.stop 95 t07880 t02011)
(.stop 95 t07880 t02016))))
(.left true 1046600341796875000000000000
(.right false 249000000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t07877 t01976)
(.stop 63 t07878 t01976))
(.left false 937500000000000000000000000
(.stop 95 t07877 t01984)
(.stop 63 t07878 t01984)))
(.left false 937500000000000000000000000
(.right false 249000000000000000000000000
(.stop 95 t07879 t01976)
(.stop 95 t07879 t01984))
(.right false 249000000000000000000000000
(.stop 95 t07880 t01976)
(.stop 95 t07880 t01984)))))))
(.left false 875000000000000000000000000
(.left true 1624755859375000000000000000
(.left true 1413116455078125000000000000
(.left false 812500000000000000000000000
(.right false 166000000000000000000000000
(.left true 1314563751220703125000000000
(.right false 83000000000000000000000000
(.stop 95 t07881 t02011)
(.stop 95 t07881 t02016))
(.right false 83000000000000000000000000
(.stop 95 t07882 t02011)
(.stop 95 t07882 t02016)))
(.left true 1314563751220703125000000000
(.right false 249000000000000000000000000
(.stop 95 t07881 t01976)
(.stop 95 t07881 t01984))
(.right false 249000000000000000000000000
(.stop 95 t07882 t01976)
(.stop 95 t07882 t01984))))
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.left true 1314563751220703125000000000
(.stop 95 t07883 t02011)
(.stop 95 t07884 t02011))
(.left true 1314563751220703125000000000
(.stop 95 t07883 t02016)
(.stop 95 t07884 t02016)))
(.right false 249000000000000000000000000
(.left true 1314563751220703125000000000
(.stop 95 t07883 t01976)
(.stop 95 t07884 t01976))
(.left true 1314563751220703125000000000
(.stop 95 t07883 t01984)
(.stop 95 t07884 t01984)))))
(.left false 812500000000000000000000000
(.right false 166000000000000000000000000
(.left true 1516475677490234375000000000
(.stop 127 t07885 t01989)
(.stop 95 t07886 t01989))
(.left true 1516475677490234375000000000
(.left false 781250000000000000000000000
(.stop 63 t07887 t01991)
(.stop 63 t07888 t01991))
(.stop 95 t07886 t01991)))
(.right false 166000000000000000000000000
(.left true 1516475677490234375000000000
(.stop 95 t07889 t01989)
(.stop 95 t07890 t01989))
(.left true 1516475677490234375000000000
(.stop 95 t07889 t01991)
(.stop 95 t07890 t01991)))))
(.left true 1856536865234375000000000000
(.left false 812500000000000000000000000
(.left true 1738071441650390625000000000
(.stop 95 t07891 t01998)
(.stop 47 t07892 t01998))
(.right false 166000000000000000000000000
(.left true 1738071441650390625000000000
(.stop 63 t07893 t01989)
(.stop 47 t07894 t01989))
(.left true 1738071441650390625000000000
(.stop 63 t07893 t01991)
(.stop 47 t07894 t01991))))
(.left false 812500000000000000000000000
(.stop 47 t07895 t01998)
(.stop 47 t07896 t01998))))
(.left true 1624755859375000000000000000
(.left true 1413116455078125000000000000
(.right false 166000000000000000000000000
(.left false 937500000000000000000000000
(.right false 83000000000000000000000000
(.left true 1314563751220703125000000000
(.stop 95 t07897 t02011)
(.stop 95 t07898 t02011))
(.left true 1314563751220703125000000000
(.stop 95 t07897 t02016)
(.stop 95 t07898 t02016)))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t07899 t01957)
(.stop 95 t07899 t01960))
(.right true 6875000000000000000000000
(.stop 95 t07899 t01964)
(.stop 95 t07899 t02012))))
(.left false 937500000000000000000000000
(.right false 249000000000000000000000000
(.left true 1314563751220703125000000000
(.stop 95 t07897 t01976)
(.stop 95 t07898 t01976))
(.stop 127 t07900 t01984))
(.right false 249000000000000000000000000
(.stop 127 t07899 t01976)
(.stop 127 t07899 t01984))))
(.left false 937500000000000000000000000
(.right false 166000000000000000000000000
(.left true 1516475677490234375000000000
(.stop 95 t07901 t01989)
(.stop 63 t07902 t01989))
(.left true 1516475677490234375000000000
(.stop 95 t07901 t01991)
(.stop 95 t07902 t01991)))
(.right false 166000000000000000000000000
(.left true 1516475677490234375000000000
(.stop 95 t07903 t01989)
(.stop 63 t07904 t01989))
(.left true 1516475677490234375000000000
(.stop 95 t07903 t01991)
(.stop 63 t07904 t01991)))))
(.left false 937500000000000000000000000
(.left true 1856536865234375000000000000
(.right false 166000000000000000000000000
(.left true 1738071441650390625000000000
(.stop 63 t07905 t01989)
(.stop 47 t07906 t01989))
(.left true 1738071441650390625000000000
(.stop 63 t07905 t01991)
(.stop 47 t07906 t01991)))
(.stop 47 t07907 t01998))
(.left true 1856536865234375000000000000
(.right false 166000000000000000000000000
(.stop 127 t07908 t01989)
(.left true 1738071441650390625000000000
(.stop 63 t07909 t01991)
(.stop 47 t07910 t01991)))
(.stop 63 t07911 t01998))))))
(.left true 3349609375000000000000000000
(.left false 875000000000000000000000000
(.left true 2681884765625000000000000000
(.left true 2384185791015625000000000000
(.left false 812500000000000000000000000
(.stop 31 t07912 t01998)
(.stop 31 t07913 t01998))
(.stop 31 t07914 t01998))
(.left true 3003387451171875000000000000
(.stop 23 t07915 t01998)
(.stop 23 t07916 t01998)))
(.left true 2681884765625000000000000000
(.left false 937500000000000000000000000
(.left true 2384185791015625000000000000
(.stop 31 t07917 t01998)
(.stop 31 t07918 t01998))
(.left true 2384185791015625000000000000
(.stop 47 t07919 t01998)
(.stop 31 t07920 t01998)))
(.left false 937500000000000000000000000
(.stop 31 t07921 t01998)
(.stop 47 t07922 t01998))))
(.left false 875000000000000000000000000
(.left true 4119873046875000000000000000
(.left true 3721466064453125000000000000
(.stop 23 t07923 t01998)
(.stop 15 t07924 t01998))
(.left true 4545745849609375000000000000
(.stop 15 t07925 t01998)
(.stop 15 t07926 t01998)))
(.left true 4119873046875000000000000000
(.left false 937500000000000000000000000
(.stop 23 t07927 t01998)
(.stop 23 t07928 t01998))
(.left false 937500000000000000000000000
(.stop 15 t07929 t01998)
(.stop 23 t07930 t01998)))))))))

theorem tree00_ok : Route.test 92 359 57781846699965 tree00 x0 y0 = true := by
  decide +kernel

theorem proved (h : row ∈ pairs) : Packed.Proved (valid_wide row.band) (valid_narrow row.band)
    (pairForm row h) 92 359 row.intermediate := by
  intro i j hi hj
  have ha : i = false := hi.resolve_right (by norm_num [wide,row,Band.L])
  have hb : j = false := hj.resolve_right (by norm_num [narrow,row,Band.L])
  subst i j
  exact Route.sound (gx_ok h) (gy_ok h) x0_ok y0_ok tree00_ok

end Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R020
