import Subthree.CheckedTree
import Subthree.Sides.Part054
import Subthree.Sides.Part055
import Subthree.Sides.Part084
import Subthree.Sides.Part085
import Subthree.Sides.Part086
import Subthree.Sides.Part087

/-! All 1186 leaves for one intermediate bound. -/
noncomputable section
namespace Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R015
open Curve Tables Kernel

set_option maxHeartbeats 1500000000
set_option maxRecDepth 100000

def row : PairRow := ⟨.b0,12,0,-34,79473213,55924305879426⟩
theorem member : row ∈ pairs := by decide +kernel
def gx : Grid := ⟨240,92,0,340⟩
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

def t05392 : Card gx false := ⟨Group084.side05392,Group084.side05392_sound⟩
def t01957 : Card gy true := ⟨Group054.side01957,Group054.side01957_sound⟩
def t05393 : Card gx false := ⟨Group084.side05393,Group084.side05393_sound⟩
def t05394 : Card gx false := ⟨Group084.side05394,Group084.side05394_sound⟩
def t01962 : Card gy true := ⟨Group054.side01962,Group054.side01962_sound⟩
def t05395 : Card gx false := ⟨Group084.side05395,Group084.side05395_sound⟩
def t05396 : Card gx false := ⟨Group084.side05396,Group084.side05396_sound⟩
def t01963 : Card gy true := ⟨Group054.side01963,Group054.side01963_sound⟩
def t01964 : Card gy true := ⟨Group054.side01964,Group054.side01964_sound⟩
def t01965 : Card gy true := ⟨Group054.side01965,Group054.side01965_sound⟩
def t01966 : Card gy true := ⟨Group054.side01966,Group054.side01966_sound⟩
def t05397 : Card gx false := ⟨Group084.side05397,Group084.side05397_sound⟩
def t05398 : Card gx false := ⟨Group084.side05398,Group084.side05398_sound⟩
def t05399 : Card gx false := ⟨Group084.side05399,Group084.side05399_sound⟩
def t05400 : Card gx false := ⟨Group084.side05400,Group084.side05400_sound⟩
def t01960 : Card gy true := ⟨Group054.side01960,Group054.side01960_sound⟩
def t05401 : Card gx false := ⟨Group084.side05401,Group084.side05401_sound⟩
def t05402 : Card gx false := ⟨Group084.side05402,Group084.side05402_sound⟩
def t01972 : Card gy true := ⟨Group054.side01972,Group054.side01972_sound⟩
def t01973 : Card gy true := ⟨Group055.side01973,Group055.side01973_sound⟩
def t01974 : Card gy true := ⟨Group055.side01974,Group055.side01974_sound⟩
def t05403 : Card gx false := ⟨Group084.side05403,Group084.side05403_sound⟩
def t01979 : Card gy true := ⟨Group055.side01979,Group055.side01979_sound⟩
def t05404 : Card gx false := ⟨Group084.side05404,Group084.side05404_sound⟩
def t05405 : Card gx false := ⟨Group084.side05405,Group084.side05405_sound⟩
def t05406 : Card gx false := ⟨Group084.side05406,Group084.side05406_sound⟩
def t01976 : Card gy true := ⟨Group055.side01976,Group055.side01976_sound⟩
def t01981 : Card gy true := ⟨Group055.side01981,Group055.side01981_sound⟩
def t01982 : Card gy true := ⟨Group055.side01982,Group055.side01982_sound⟩
def t01983 : Card gy true := ⟨Group055.side01983,Group055.side01983_sound⟩
def t01984 : Card gy true := ⟨Group055.side01984,Group055.side01984_sound⟩
def t01985 : Card gy true := ⟨Group055.side01985,Group055.side01985_sound⟩
def t05407 : Card gx false := ⟨Group084.side05407,Group084.side05407_sound⟩
def t05408 : Card gx false := ⟨Group084.side05408,Group084.side05408_sound⟩
def t05409 : Card gx false := ⟨Group084.side05409,Group084.side05409_sound⟩
def t01989 : Card gy true := ⟨Group055.side01989,Group055.side01989_sound⟩
def t05410 : Card gx false := ⟨Group084.side05410,Group084.side05410_sound⟩
def t01991 : Card gy true := ⟨Group055.side01991,Group055.side01991_sound⟩
def t05411 : Card gx false := ⟨Group084.side05411,Group084.side05411_sound⟩
def t02011 : Card gy true := ⟨Group055.side02011,Group055.side02011_sound⟩
def t02016 : Card gy true := ⟨Group055.side02016,Group055.side02016_sound⟩
def t05412 : Card gx false := ⟨Group084.side05412,Group084.side05412_sound⟩
def t05413 : Card gx false := ⟨Group084.side05413,Group084.side05413_sound⟩
def t01998 : Card gy true := ⟨Group055.side01998,Group055.side01998_sound⟩
def t05414 : Card gx false := ⟨Group084.side05414,Group084.side05414_sound⟩
def t05415 : Card gx false := ⟨Group084.side05415,Group084.side05415_sound⟩
def t05416 : Card gx false := ⟨Group084.side05416,Group084.side05416_sound⟩
def t05417 : Card gx false := ⟨Group084.side05417,Group084.side05417_sound⟩
def t05418 : Card gx false := ⟨Group084.side05418,Group084.side05418_sound⟩
def t05419 : Card gx false := ⟨Group084.side05419,Group084.side05419_sound⟩
def t05420 : Card gx false := ⟨Group084.side05420,Group084.side05420_sound⟩
def t05421 : Card gx false := ⟨Group084.side05421,Group084.side05421_sound⟩
def t05422 : Card gx false := ⟨Group084.side05422,Group084.side05422_sound⟩
def t05423 : Card gx false := ⟨Group084.side05423,Group084.side05423_sound⟩
def t05424 : Card gx false := ⟨Group084.side05424,Group084.side05424_sound⟩
def t02008 : Card gy true := ⟨Group055.side02008,Group055.side02008_sound⟩
def t02009 : Card gy true := ⟨Group055.side02009,Group055.side02009_sound⟩
def t05425 : Card gx false := ⟨Group084.side05425,Group084.side05425_sound⟩
def t02012 : Card gy true := ⟨Group055.side02012,Group055.side02012_sound⟩
def t05426 : Card gx false := ⟨Group084.side05426,Group084.side05426_sound⟩
def t05427 : Card gx false := ⟨Group084.side05427,Group084.side05427_sound⟩
def t05428 : Card gx false := ⟨Group084.side05428,Group084.side05428_sound⟩
def t05429 : Card gx false := ⟨Group084.side05429,Group084.side05429_sound⟩
def t05430 : Card gx false := ⟨Group084.side05430,Group084.side05430_sound⟩
def t05431 : Card gx false := ⟨Group084.side05431,Group084.side05431_sound⟩
def t05432 : Card gx false := ⟨Group084.side05432,Group084.side05432_sound⟩
def t05433 : Card gx false := ⟨Group084.side05433,Group084.side05433_sound⟩
def t05434 : Card gx false := ⟨Group084.side05434,Group084.side05434_sound⟩
def t05435 : Card gx false := ⟨Group084.side05435,Group084.side05435_sound⟩
def t05436 : Card gx false := ⟨Group084.side05436,Group084.side05436_sound⟩
def t05437 : Card gx false := ⟨Group084.side05437,Group084.side05437_sound⟩
def t05438 : Card gx false := ⟨Group084.side05438,Group084.side05438_sound⟩
def t05439 : Card gx false := ⟨Group084.side05439,Group084.side05439_sound⟩
def t05440 : Card gx false := ⟨Group084.side05440,Group084.side05440_sound⟩
def t05441 : Card gx false := ⟨Group085.side05441,Group085.side05441_sound⟩
def t05442 : Card gx false := ⟨Group085.side05442,Group085.side05442_sound⟩
def t05443 : Card gx false := ⟨Group085.side05443,Group085.side05443_sound⟩
def t05444 : Card gx false := ⟨Group085.side05444,Group085.side05444_sound⟩
def t05445 : Card gx false := ⟨Group085.side05445,Group085.side05445_sound⟩
def t05446 : Card gx false := ⟨Group085.side05446,Group085.side05446_sound⟩
def t05447 : Card gx false := ⟨Group085.side05447,Group085.side05447_sound⟩
def t05448 : Card gx false := ⟨Group085.side05448,Group085.side05448_sound⟩
def t05449 : Card gx false := ⟨Group085.side05449,Group085.side05449_sound⟩
def t05450 : Card gx false := ⟨Group085.side05450,Group085.side05450_sound⟩
def t05451 : Card gx false := ⟨Group085.side05451,Group085.side05451_sound⟩
def t05452 : Card gx false := ⟨Group085.side05452,Group085.side05452_sound⟩
def t05453 : Card gx false := ⟨Group085.side05453,Group085.side05453_sound⟩
def t05454 : Card gx false := ⟨Group085.side05454,Group085.side05454_sound⟩
def t05455 : Card gx false := ⟨Group085.side05455,Group085.side05455_sound⟩
def t05456 : Card gx false := ⟨Group085.side05456,Group085.side05456_sound⟩
def t05457 : Card gx false := ⟨Group085.side05457,Group085.side05457_sound⟩
def t05458 : Card gx false := ⟨Group085.side05458,Group085.side05458_sound⟩
def t05459 : Card gx false := ⟨Group085.side05459,Group085.side05459_sound⟩
def t05460 : Card gx false := ⟨Group085.side05460,Group085.side05460_sound⟩
def t05461 : Card gx false := ⟨Group085.side05461,Group085.side05461_sound⟩
def t05462 : Card gx false := ⟨Group085.side05462,Group085.side05462_sound⟩
def t05463 : Card gx false := ⟨Group085.side05463,Group085.side05463_sound⟩
def t05464 : Card gx false := ⟨Group085.side05464,Group085.side05464_sound⟩
def t05465 : Card gx false := ⟨Group085.side05465,Group085.side05465_sound⟩
def t05466 : Card gx false := ⟨Group085.side05466,Group085.side05466_sound⟩
def t05467 : Card gx false := ⟨Group085.side05467,Group085.side05467_sound⟩
def t05468 : Card gx false := ⟨Group085.side05468,Group085.side05468_sound⟩
def t05469 : Card gx false := ⟨Group085.side05469,Group085.side05469_sound⟩
def t05470 : Card gx false := ⟨Group085.side05470,Group085.side05470_sound⟩
def t05471 : Card gx false := ⟨Group085.side05471,Group085.side05471_sound⟩
def t05472 : Card gx false := ⟨Group085.side05472,Group085.side05472_sound⟩
def t05473 : Card gx false := ⟨Group085.side05473,Group085.side05473_sound⟩
def t05474 : Card gx false := ⟨Group085.side05474,Group085.side05474_sound⟩
def t05475 : Card gx false := ⟨Group085.side05475,Group085.side05475_sound⟩
def t05476 : Card gx false := ⟨Group085.side05476,Group085.side05476_sound⟩
def t05477 : Card gx false := ⟨Group085.side05477,Group085.side05477_sound⟩
def t05478 : Card gx false := ⟨Group085.side05478,Group085.side05478_sound⟩
def t05479 : Card gx false := ⟨Group085.side05479,Group085.side05479_sound⟩
def t05480 : Card gx false := ⟨Group085.side05480,Group085.side05480_sound⟩
def t05481 : Card gx false := ⟨Group085.side05481,Group085.side05481_sound⟩
def t05482 : Card gx false := ⟨Group085.side05482,Group085.side05482_sound⟩
def t05483 : Card gx false := ⟨Group085.side05483,Group085.side05483_sound⟩
def t05484 : Card gx false := ⟨Group085.side05484,Group085.side05484_sound⟩
def t05485 : Card gx false := ⟨Group085.side05485,Group085.side05485_sound⟩
def t05486 : Card gx false := ⟨Group085.side05486,Group085.side05486_sound⟩
def t05487 : Card gx false := ⟨Group085.side05487,Group085.side05487_sound⟩
def t05488 : Card gx false := ⟨Group085.side05488,Group085.side05488_sound⟩
def t05489 : Card gx false := ⟨Group085.side05489,Group085.side05489_sound⟩
def t05490 : Card gx false := ⟨Group085.side05490,Group085.side05490_sound⟩
def t05491 : Card gx false := ⟨Group085.side05491,Group085.side05491_sound⟩
def t05492 : Card gx false := ⟨Group085.side05492,Group085.side05492_sound⟩
def t05493 : Card gx false := ⟨Group085.side05493,Group085.side05493_sound⟩
def t05494 : Card gx false := ⟨Group085.side05494,Group085.side05494_sound⟩
def t05495 : Card gx false := ⟨Group085.side05495,Group085.side05495_sound⟩
def t05496 : Card gx false := ⟨Group085.side05496,Group085.side05496_sound⟩
def t05497 : Card gx false := ⟨Group085.side05497,Group085.side05497_sound⟩
def t05498 : Card gx false := ⟨Group085.side05498,Group085.side05498_sound⟩
def t05499 : Card gx false := ⟨Group085.side05499,Group085.side05499_sound⟩
def t05500 : Card gx false := ⟨Group085.side05500,Group085.side05500_sound⟩
def t05501 : Card gx false := ⟨Group085.side05501,Group085.side05501_sound⟩
def t05502 : Card gx false := ⟨Group085.side05502,Group085.side05502_sound⟩
def t05503 : Card gx false := ⟨Group085.side05503,Group085.side05503_sound⟩
def t05504 : Card gx false := ⟨Group085.side05504,Group085.side05504_sound⟩
def t05505 : Card gx false := ⟨Group085.side05505,Group085.side05505_sound⟩
def t05506 : Card gx false := ⟨Group085.side05506,Group085.side05506_sound⟩
def t05507 : Card gx false := ⟨Group085.side05507,Group085.side05507_sound⟩
def t05508 : Card gx false := ⟨Group085.side05508,Group085.side05508_sound⟩
def t05509 : Card gx false := ⟨Group085.side05509,Group085.side05509_sound⟩
def t05510 : Card gx false := ⟨Group085.side05510,Group085.side05510_sound⟩
def t05511 : Card gx false := ⟨Group085.side05511,Group085.side05511_sound⟩
def t05512 : Card gx false := ⟨Group085.side05512,Group085.side05512_sound⟩
def t05513 : Card gx false := ⟨Group085.side05513,Group085.side05513_sound⟩
def t05514 : Card gx false := ⟨Group085.side05514,Group085.side05514_sound⟩
def t05515 : Card gx false := ⟨Group085.side05515,Group085.side05515_sound⟩
def t05516 : Card gx false := ⟨Group085.side05516,Group085.side05516_sound⟩
def t05517 : Card gx false := ⟨Group085.side05517,Group085.side05517_sound⟩
def t05518 : Card gx false := ⟨Group085.side05518,Group085.side05518_sound⟩
def t05519 : Card gx false := ⟨Group085.side05519,Group085.side05519_sound⟩
def t05520 : Card gx false := ⟨Group085.side05520,Group085.side05520_sound⟩
def t05521 : Card gx false := ⟨Group085.side05521,Group085.side05521_sound⟩
def t05522 : Card gx false := ⟨Group085.side05522,Group085.side05522_sound⟩
def t05523 : Card gx false := ⟨Group085.side05523,Group085.side05523_sound⟩
def t05524 : Card gx false := ⟨Group085.side05524,Group085.side05524_sound⟩
def t05525 : Card gx false := ⟨Group085.side05525,Group085.side05525_sound⟩
def t05526 : Card gx false := ⟨Group085.side05526,Group085.side05526_sound⟩
def t05527 : Card gx false := ⟨Group085.side05527,Group085.side05527_sound⟩
def t05528 : Card gx false := ⟨Group085.side05528,Group085.side05528_sound⟩
def t05529 : Card gx false := ⟨Group085.side05529,Group085.side05529_sound⟩
def t05530 : Card gx false := ⟨Group085.side05530,Group085.side05530_sound⟩
def t05531 : Card gx false := ⟨Group085.side05531,Group085.side05531_sound⟩
def t05532 : Card gx false := ⟨Group085.side05532,Group085.side05532_sound⟩
def t05533 : Card gx false := ⟨Group085.side05533,Group085.side05533_sound⟩
def t05534 : Card gx false := ⟨Group085.side05534,Group085.side05534_sound⟩
def t05535 : Card gx false := ⟨Group085.side05535,Group085.side05535_sound⟩
def t05536 : Card gx false := ⟨Group085.side05536,Group085.side05536_sound⟩
def t05537 : Card gx false := ⟨Group085.side05537,Group085.side05537_sound⟩
def t05538 : Card gx false := ⟨Group085.side05538,Group085.side05538_sound⟩
def t05539 : Card gx false := ⟨Group085.side05539,Group085.side05539_sound⟩
def t05540 : Card gx false := ⟨Group085.side05540,Group085.side05540_sound⟩
def t05541 : Card gx false := ⟨Group085.side05541,Group085.side05541_sound⟩
def t05542 : Card gx false := ⟨Group085.side05542,Group085.side05542_sound⟩
def t05543 : Card gx false := ⟨Group085.side05543,Group085.side05543_sound⟩
def t05544 : Card gx false := ⟨Group085.side05544,Group085.side05544_sound⟩
def t05545 : Card gx false := ⟨Group085.side05545,Group085.side05545_sound⟩
def t05546 : Card gx false := ⟨Group085.side05546,Group085.side05546_sound⟩
def t05547 : Card gx false := ⟨Group085.side05547,Group085.side05547_sound⟩
def t05548 : Card gx false := ⟨Group085.side05548,Group085.side05548_sound⟩
def t05549 : Card gx false := ⟨Group085.side05549,Group085.side05549_sound⟩
def t05550 : Card gx false := ⟨Group085.side05550,Group085.side05550_sound⟩
def t05551 : Card gx false := ⟨Group085.side05551,Group085.side05551_sound⟩
def t05552 : Card gx false := ⟨Group085.side05552,Group085.side05552_sound⟩
def t05553 : Card gx false := ⟨Group085.side05553,Group085.side05553_sound⟩
def t05554 : Card gx false := ⟨Group085.side05554,Group085.side05554_sound⟩
def t05555 : Card gx false := ⟨Group085.side05555,Group085.side05555_sound⟩
def t05556 : Card gx false := ⟨Group085.side05556,Group085.side05556_sound⟩
def t05557 : Card gx false := ⟨Group085.side05557,Group085.side05557_sound⟩
def t05558 : Card gx false := ⟨Group085.side05558,Group085.side05558_sound⟩
def t05559 : Card gx false := ⟨Group085.side05559,Group085.side05559_sound⟩
def t05560 : Card gx false := ⟨Group085.side05560,Group085.side05560_sound⟩
def t05561 : Card gx false := ⟨Group085.side05561,Group085.side05561_sound⟩
def t05562 : Card gx false := ⟨Group085.side05562,Group085.side05562_sound⟩
def t05563 : Card gx false := ⟨Group085.side05563,Group085.side05563_sound⟩
def t05564 : Card gx false := ⟨Group085.side05564,Group085.side05564_sound⟩
def t05565 : Card gx false := ⟨Group085.side05565,Group085.side05565_sound⟩
def t05566 : Card gx false := ⟨Group085.side05566,Group085.side05566_sound⟩
def t05567 : Card gx false := ⟨Group085.side05567,Group085.side05567_sound⟩
def t05568 : Card gx false := ⟨Group085.side05568,Group085.side05568_sound⟩
def t05569 : Card gx false := ⟨Group085.side05569,Group085.side05569_sound⟩
def t05570 : Card gx false := ⟨Group085.side05570,Group085.side05570_sound⟩
def t05571 : Card gx false := ⟨Group085.side05571,Group085.side05571_sound⟩
def t05572 : Card gx false := ⟨Group085.side05572,Group085.side05572_sound⟩
def t05573 : Card gx false := ⟨Group085.side05573,Group085.side05573_sound⟩
def t05574 : Card gx false := ⟨Group085.side05574,Group085.side05574_sound⟩
def t05575 : Card gx false := ⟨Group085.side05575,Group085.side05575_sound⟩
def t05576 : Card gx false := ⟨Group085.side05576,Group085.side05576_sound⟩
def t05577 : Card gx false := ⟨Group085.side05577,Group085.side05577_sound⟩
def t05578 : Card gx false := ⟨Group085.side05578,Group085.side05578_sound⟩
def t05579 : Card gx false := ⟨Group085.side05579,Group085.side05579_sound⟩
def t05580 : Card gx false := ⟨Group085.side05580,Group085.side05580_sound⟩
def t05581 : Card gx false := ⟨Group085.side05581,Group085.side05581_sound⟩
def t05582 : Card gx false := ⟨Group085.side05582,Group085.side05582_sound⟩
def t05583 : Card gx false := ⟨Group085.side05583,Group085.side05583_sound⟩
def t05584 : Card gx false := ⟨Group085.side05584,Group085.side05584_sound⟩
def t05585 : Card gx false := ⟨Group085.side05585,Group085.side05585_sound⟩
def t05586 : Card gx false := ⟨Group085.side05586,Group085.side05586_sound⟩
def t05587 : Card gx false := ⟨Group085.side05587,Group085.side05587_sound⟩
def t05588 : Card gx false := ⟨Group085.side05588,Group085.side05588_sound⟩
def t05589 : Card gx false := ⟨Group085.side05589,Group085.side05589_sound⟩
def t05590 : Card gx false := ⟨Group085.side05590,Group085.side05590_sound⟩
def t05591 : Card gx false := ⟨Group085.side05591,Group085.side05591_sound⟩
def t05592 : Card gx false := ⟨Group085.side05592,Group085.side05592_sound⟩
def t05593 : Card gx false := ⟨Group085.side05593,Group085.side05593_sound⟩
def t05594 : Card gx false := ⟨Group085.side05594,Group085.side05594_sound⟩
def t05595 : Card gx false := ⟨Group085.side05595,Group085.side05595_sound⟩
def t05596 : Card gx false := ⟨Group085.side05596,Group085.side05596_sound⟩
def t05597 : Card gx false := ⟨Group085.side05597,Group085.side05597_sound⟩
def t05598 : Card gx false := ⟨Group085.side05598,Group085.side05598_sound⟩
def t05599 : Card gx false := ⟨Group085.side05599,Group085.side05599_sound⟩
def t05600 : Card gx false := ⟨Group085.side05600,Group085.side05600_sound⟩
def t05601 : Card gx false := ⟨Group085.side05601,Group085.side05601_sound⟩
def t05602 : Card gx false := ⟨Group085.side05602,Group085.side05602_sound⟩
def t05603 : Card gx false := ⟨Group085.side05603,Group085.side05603_sound⟩
def t05604 : Card gx false := ⟨Group085.side05604,Group085.side05604_sound⟩
def t05605 : Card gx false := ⟨Group085.side05605,Group085.side05605_sound⟩
def t05606 : Card gx false := ⟨Group085.side05606,Group085.side05606_sound⟩
def t05607 : Card gx false := ⟨Group085.side05607,Group085.side05607_sound⟩
def t05608 : Card gx false := ⟨Group085.side05608,Group085.side05608_sound⟩
def t05609 : Card gx false := ⟨Group085.side05609,Group085.side05609_sound⟩
def t05610 : Card gx false := ⟨Group085.side05610,Group085.side05610_sound⟩
def t05611 : Card gx false := ⟨Group085.side05611,Group085.side05611_sound⟩
def t05612 : Card gx false := ⟨Group085.side05612,Group085.side05612_sound⟩
def t05613 : Card gx false := ⟨Group085.side05613,Group085.side05613_sound⟩
def t05614 : Card gx false := ⟨Group085.side05614,Group085.side05614_sound⟩
def t05615 : Card gx false := ⟨Group085.side05615,Group085.side05615_sound⟩
def t05616 : Card gx false := ⟨Group085.side05616,Group085.side05616_sound⟩
def t05617 : Card gx false := ⟨Group085.side05617,Group085.side05617_sound⟩
def t05618 : Card gx false := ⟨Group085.side05618,Group085.side05618_sound⟩
def t05619 : Card gx false := ⟨Group085.side05619,Group085.side05619_sound⟩
def t05620 : Card gx false := ⟨Group085.side05620,Group085.side05620_sound⟩
def t05621 : Card gx false := ⟨Group085.side05621,Group085.side05621_sound⟩
def t05622 : Card gx false := ⟨Group085.side05622,Group085.side05622_sound⟩
def t05623 : Card gx false := ⟨Group085.side05623,Group085.side05623_sound⟩
def t05624 : Card gx false := ⟨Group085.side05624,Group085.side05624_sound⟩
def t05625 : Card gx false := ⟨Group085.side05625,Group085.side05625_sound⟩
def t05626 : Card gx false := ⟨Group085.side05626,Group085.side05626_sound⟩
def t05627 : Card gx false := ⟨Group085.side05627,Group085.side05627_sound⟩
def t05628 : Card gx false := ⟨Group085.side05628,Group085.side05628_sound⟩
def t05629 : Card gx false := ⟨Group085.side05629,Group085.side05629_sound⟩
def t05630 : Card gx false := ⟨Group085.side05630,Group085.side05630_sound⟩
def t05631 : Card gx false := ⟨Group085.side05631,Group085.side05631_sound⟩
def t05632 : Card gx false := ⟨Group085.side05632,Group085.side05632_sound⟩
def t05633 : Card gx false := ⟨Group085.side05633,Group085.side05633_sound⟩
def t05634 : Card gx false := ⟨Group085.side05634,Group085.side05634_sound⟩
def t05635 : Card gx false := ⟨Group085.side05635,Group085.side05635_sound⟩
def t05636 : Card gx false := ⟨Group085.side05636,Group085.side05636_sound⟩
def t05637 : Card gx false := ⟨Group085.side05637,Group085.side05637_sound⟩
def t05638 : Card gx false := ⟨Group085.side05638,Group085.side05638_sound⟩
def t05639 : Card gx false := ⟨Group085.side05639,Group085.side05639_sound⟩
def t05640 : Card gx false := ⟨Group085.side05640,Group085.side05640_sound⟩
def t05641 : Card gx false := ⟨Group085.side05641,Group085.side05641_sound⟩
def t05642 : Card gx false := ⟨Group085.side05642,Group085.side05642_sound⟩
def t05643 : Card gx false := ⟨Group085.side05643,Group085.side05643_sound⟩
def t05644 : Card gx false := ⟨Group085.side05644,Group085.side05644_sound⟩
def t05645 : Card gx false := ⟨Group085.side05645,Group085.side05645_sound⟩
def t05646 : Card gx false := ⟨Group085.side05646,Group085.side05646_sound⟩
def t05647 : Card gx false := ⟨Group085.side05647,Group085.side05647_sound⟩
def t05648 : Card gx false := ⟨Group085.side05648,Group085.side05648_sound⟩
def t05649 : Card gx false := ⟨Group085.side05649,Group085.side05649_sound⟩
def t05650 : Card gx false := ⟨Group085.side05650,Group085.side05650_sound⟩
def t05651 : Card gy true := ⟨Group085.side05651,Group085.side05651_sound⟩
def t05652 : Card gy true := ⟨Group086.side05652,Group086.side05652_sound⟩
def t05653 : Card gx false := ⟨Group086.side05653,Group086.side05653_sound⟩
def t05654 : Card gx false := ⟨Group086.side05654,Group086.side05654_sound⟩
def t05655 : Card gx false := ⟨Group086.side05655,Group086.side05655_sound⟩
def t05656 : Card gx false := ⟨Group086.side05656,Group086.side05656_sound⟩
def t05657 : Card gx false := ⟨Group086.side05657,Group086.side05657_sound⟩
def t05658 : Card gx false := ⟨Group086.side05658,Group086.side05658_sound⟩
def t05659 : Card gx false := ⟨Group086.side05659,Group086.side05659_sound⟩
def t05660 : Card gx false := ⟨Group086.side05660,Group086.side05660_sound⟩
def t05661 : Card gx false := ⟨Group086.side05661,Group086.side05661_sound⟩
def t05662 : Card gx false := ⟨Group086.side05662,Group086.side05662_sound⟩
def t05663 : Card gx false := ⟨Group086.side05663,Group086.side05663_sound⟩
def t05664 : Card gx false := ⟨Group086.side05664,Group086.side05664_sound⟩
def t05665 : Card gx false := ⟨Group086.side05665,Group086.side05665_sound⟩
def t05666 : Card gx false := ⟨Group086.side05666,Group086.side05666_sound⟩
def t05667 : Card gx false := ⟨Group086.side05667,Group086.side05667_sound⟩
def t05668 : Card gx false := ⟨Group086.side05668,Group086.side05668_sound⟩
def t05669 : Card gx false := ⟨Group086.side05669,Group086.side05669_sound⟩
def t05670 : Card gx false := ⟨Group086.side05670,Group086.side05670_sound⟩
def t05671 : Card gx false := ⟨Group086.side05671,Group086.side05671_sound⟩
def t05672 : Card gx false := ⟨Group086.side05672,Group086.side05672_sound⟩
def t05673 : Card gx false := ⟨Group086.side05673,Group086.side05673_sound⟩
def t05674 : Card gx false := ⟨Group086.side05674,Group086.side05674_sound⟩
def t05675 : Card gx false := ⟨Group086.side05675,Group086.side05675_sound⟩
def t05676 : Card gx false := ⟨Group086.side05676,Group086.side05676_sound⟩
def t05677 : Card gx false := ⟨Group086.side05677,Group086.side05677_sound⟩
def t05678 : Card gx false := ⟨Group086.side05678,Group086.side05678_sound⟩
def t05679 : Card gx false := ⟨Group086.side05679,Group086.side05679_sound⟩
def t05680 : Card gx false := ⟨Group086.side05680,Group086.side05680_sound⟩
def t05681 : Card gx false := ⟨Group086.side05681,Group086.side05681_sound⟩
def t05682 : Card gx false := ⟨Group086.side05682,Group086.side05682_sound⟩
def t05683 : Card gx false := ⟨Group086.side05683,Group086.side05683_sound⟩
def t05684 : Card gx false := ⟨Group086.side05684,Group086.side05684_sound⟩
def t05685 : Card gx false := ⟨Group086.side05685,Group086.side05685_sound⟩
def t05686 : Card gx false := ⟨Group086.side05686,Group086.side05686_sound⟩
def t05687 : Card gx false := ⟨Group086.side05687,Group086.side05687_sound⟩
def t05688 : Card gx false := ⟨Group086.side05688,Group086.side05688_sound⟩
def t05689 : Card gx false := ⟨Group086.side05689,Group086.side05689_sound⟩
def t05690 : Card gx false := ⟨Group086.side05690,Group086.side05690_sound⟩
def t05691 : Card gx false := ⟨Group086.side05691,Group086.side05691_sound⟩
def t05692 : Card gx false := ⟨Group086.side05692,Group086.side05692_sound⟩
def t05693 : Card gx false := ⟨Group086.side05693,Group086.side05693_sound⟩
def t05694 : Card gx false := ⟨Group086.side05694,Group086.side05694_sound⟩
def t05695 : Card gx false := ⟨Group086.side05695,Group086.side05695_sound⟩
def t05696 : Card gx false := ⟨Group086.side05696,Group086.side05696_sound⟩
def t05697 : Card gx false := ⟨Group086.side05697,Group086.side05697_sound⟩
def t05698 : Card gx false := ⟨Group086.side05698,Group086.side05698_sound⟩
def t05699 : Card gx false := ⟨Group086.side05699,Group086.side05699_sound⟩
def t05700 : Card gx false := ⟨Group086.side05700,Group086.side05700_sound⟩
def t05701 : Card gx false := ⟨Group086.side05701,Group086.side05701_sound⟩
def t05702 : Card gx false := ⟨Group086.side05702,Group086.side05702_sound⟩
def t05703 : Card gx false := ⟨Group086.side05703,Group086.side05703_sound⟩
def t05704 : Card gx false := ⟨Group086.side05704,Group086.side05704_sound⟩
def t05705 : Card gx false := ⟨Group086.side05705,Group086.side05705_sound⟩
def t05706 : Card gx false := ⟨Group086.side05706,Group086.side05706_sound⟩
def t05707 : Card gx false := ⟨Group086.side05707,Group086.side05707_sound⟩
def t05708 : Card gx false := ⟨Group086.side05708,Group086.side05708_sound⟩
def t05709 : Card gx false := ⟨Group086.side05709,Group086.side05709_sound⟩
def t05710 : Card gx false := ⟨Group086.side05710,Group086.side05710_sound⟩
def t05711 : Card gx false := ⟨Group086.side05711,Group086.side05711_sound⟩
def t05712 : Card gx false := ⟨Group086.side05712,Group086.side05712_sound⟩
def t05713 : Card gx false := ⟨Group086.side05713,Group086.side05713_sound⟩
def t05714 : Card gx false := ⟨Group086.side05714,Group086.side05714_sound⟩
def t05715 : Card gx false := ⟨Group086.side05715,Group086.side05715_sound⟩
def t05716 : Card gx false := ⟨Group086.side05716,Group086.side05716_sound⟩
def t05717 : Card gx false := ⟨Group086.side05717,Group086.side05717_sound⟩
def t05718 : Card gx false := ⟨Group086.side05718,Group086.side05718_sound⟩
def t05719 : Card gx false := ⟨Group086.side05719,Group086.side05719_sound⟩
def t05720 : Card gx false := ⟨Group086.side05720,Group086.side05720_sound⟩
def t05721 : Card gx false := ⟨Group086.side05721,Group086.side05721_sound⟩
def t05722 : Card gx false := ⟨Group086.side05722,Group086.side05722_sound⟩
def t05723 : Card gx false := ⟨Group086.side05723,Group086.side05723_sound⟩
def t05724 : Card gx false := ⟨Group086.side05724,Group086.side05724_sound⟩
def t05725 : Card gx false := ⟨Group086.side05725,Group086.side05725_sound⟩
def t05726 : Card gx false := ⟨Group086.side05726,Group086.side05726_sound⟩
def t05727 : Card gx false := ⟨Group086.side05727,Group086.side05727_sound⟩
def t05728 : Card gx false := ⟨Group086.side05728,Group086.side05728_sound⟩
def t05729 : Card gx false := ⟨Group086.side05729,Group086.side05729_sound⟩
def t05730 : Card gx false := ⟨Group086.side05730,Group086.side05730_sound⟩
def t05731 : Card gx false := ⟨Group086.side05731,Group086.side05731_sound⟩
def t05732 : Card gx false := ⟨Group086.side05732,Group086.side05732_sound⟩
def t05733 : Card gx false := ⟨Group086.side05733,Group086.side05733_sound⟩
def t05734 : Card gx false := ⟨Group086.side05734,Group086.side05734_sound⟩
def t05735 : Card gx false := ⟨Group086.side05735,Group086.side05735_sound⟩
def t05736 : Card gx false := ⟨Group086.side05736,Group086.side05736_sound⟩
def t05737 : Card gx false := ⟨Group086.side05737,Group086.side05737_sound⟩
def t05738 : Card gx false := ⟨Group086.side05738,Group086.side05738_sound⟩
def t05739 : Card gx false := ⟨Group086.side05739,Group086.side05739_sound⟩
def t05740 : Card gx false := ⟨Group086.side05740,Group086.side05740_sound⟩
def t05741 : Card gx false := ⟨Group086.side05741,Group086.side05741_sound⟩
def t05742 : Card gx false := ⟨Group086.side05742,Group086.side05742_sound⟩
def t05743 : Card gx false := ⟨Group086.side05743,Group086.side05743_sound⟩
def t05744 : Card gx false := ⟨Group086.side05744,Group086.side05744_sound⟩
def t05745 : Card gx false := ⟨Group086.side05745,Group086.side05745_sound⟩
def t05746 : Card gx false := ⟨Group086.side05746,Group086.side05746_sound⟩
def t05747 : Card gx false := ⟨Group086.side05747,Group086.side05747_sound⟩
def t05748 : Card gx false := ⟨Group086.side05748,Group086.side05748_sound⟩
def t05749 : Card gx false := ⟨Group086.side05749,Group086.side05749_sound⟩
def t05750 : Card gx false := ⟨Group086.side05750,Group086.side05750_sound⟩
def t05751 : Card gx false := ⟨Group086.side05751,Group086.side05751_sound⟩
def t05752 : Card gx false := ⟨Group086.side05752,Group086.side05752_sound⟩
def t05753 : Card gx false := ⟨Group086.side05753,Group086.side05753_sound⟩
def t05754 : Card gx false := ⟨Group086.side05754,Group086.side05754_sound⟩
def t05755 : Card gx false := ⟨Group086.side05755,Group086.side05755_sound⟩
def t05756 : Card gx false := ⟨Group086.side05756,Group086.side05756_sound⟩
def t05757 : Card gx false := ⟨Group086.side05757,Group086.side05757_sound⟩
def t05758 : Card gx false := ⟨Group086.side05758,Group086.side05758_sound⟩
def t05759 : Card gx false := ⟨Group086.side05759,Group086.side05759_sound⟩
def t05760 : Card gx false := ⟨Group086.side05760,Group086.side05760_sound⟩
def t05761 : Card gx false := ⟨Group086.side05761,Group086.side05761_sound⟩
def t05762 : Card gx false := ⟨Group086.side05762,Group086.side05762_sound⟩
def t05763 : Card gx false := ⟨Group086.side05763,Group086.side05763_sound⟩
def t05764 : Card gx false := ⟨Group086.side05764,Group086.side05764_sound⟩
def t05765 : Card gx false := ⟨Group086.side05765,Group086.side05765_sound⟩
def t05766 : Card gx false := ⟨Group086.side05766,Group086.side05766_sound⟩
def t05767 : Card gx false := ⟨Group086.side05767,Group086.side05767_sound⟩
def t05768 : Card gx false := ⟨Group086.side05768,Group086.side05768_sound⟩
def t05769 : Card gx false := ⟨Group086.side05769,Group086.side05769_sound⟩
def t05770 : Card gx false := ⟨Group086.side05770,Group086.side05770_sound⟩
def t05771 : Card gx false := ⟨Group086.side05771,Group086.side05771_sound⟩
def t05772 : Card gx false := ⟨Group086.side05772,Group086.side05772_sound⟩
def t05773 : Card gx false := ⟨Group086.side05773,Group086.side05773_sound⟩
def t05774 : Card gx false := ⟨Group086.side05774,Group086.side05774_sound⟩
def t05775 : Card gx false := ⟨Group086.side05775,Group086.side05775_sound⟩
def t05776 : Card gx false := ⟨Group086.side05776,Group086.side05776_sound⟩
def t05777 : Card gx false := ⟨Group086.side05777,Group086.side05777_sound⟩
def t05778 : Card gx false := ⟨Group086.side05778,Group086.side05778_sound⟩
def t05779 : Card gx false := ⟨Group086.side05779,Group086.side05779_sound⟩
def t05780 : Card gx false := ⟨Group086.side05780,Group086.side05780_sound⟩
def t05781 : Card gx false := ⟨Group086.side05781,Group086.side05781_sound⟩
def t05782 : Card gx false := ⟨Group086.side05782,Group086.side05782_sound⟩
def t05783 : Card gx false := ⟨Group086.side05783,Group086.side05783_sound⟩
def t05784 : Card gx false := ⟨Group086.side05784,Group086.side05784_sound⟩
def t05785 : Card gx false := ⟨Group086.side05785,Group086.side05785_sound⟩
def t05786 : Card gx false := ⟨Group086.side05786,Group086.side05786_sound⟩
def t05787 : Card gx false := ⟨Group086.side05787,Group086.side05787_sound⟩
def t05788 : Card gx false := ⟨Group086.side05788,Group086.side05788_sound⟩
def t05789 : Card gx false := ⟨Group086.side05789,Group086.side05789_sound⟩
def t05790 : Card gx false := ⟨Group086.side05790,Group086.side05790_sound⟩
def t05791 : Card gx false := ⟨Group086.side05791,Group086.side05791_sound⟩
def t05792 : Card gx false := ⟨Group086.side05792,Group086.side05792_sound⟩
def t05793 : Card gx false := ⟨Group086.side05793,Group086.side05793_sound⟩
def t05794 : Card gx false := ⟨Group086.side05794,Group086.side05794_sound⟩
def t05795 : Card gx false := ⟨Group086.side05795,Group086.side05795_sound⟩
def t05796 : Card gx false := ⟨Group086.side05796,Group086.side05796_sound⟩
def t05797 : Card gx false := ⟨Group086.side05797,Group086.side05797_sound⟩
def t05798 : Card gx false := ⟨Group086.side05798,Group086.side05798_sound⟩
def t05799 : Card gx false := ⟨Group086.side05799,Group086.side05799_sound⟩
def t05800 : Card gx false := ⟨Group086.side05800,Group086.side05800_sound⟩
def t05801 : Card gx false := ⟨Group086.side05801,Group086.side05801_sound⟩
def t05802 : Card gx false := ⟨Group086.side05802,Group086.side05802_sound⟩
def t05803 : Card gx false := ⟨Group086.side05803,Group086.side05803_sound⟩
def t05804 : Card gx false := ⟨Group086.side05804,Group086.side05804_sound⟩
def t05805 : Card gx false := ⟨Group086.side05805,Group086.side05805_sound⟩
def t05806 : Card gx false := ⟨Group086.side05806,Group086.side05806_sound⟩
def t05807 : Card gx false := ⟨Group086.side05807,Group086.side05807_sound⟩
def t05808 : Card gx false := ⟨Group086.side05808,Group086.side05808_sound⟩
def t05809 : Card gx false := ⟨Group086.side05809,Group086.side05809_sound⟩
def t05810 : Card gx false := ⟨Group086.side05810,Group086.side05810_sound⟩
def t05811 : Card gx false := ⟨Group087.side05811,Group087.side05811_sound⟩
def t05812 : Card gx false := ⟨Group087.side05812,Group087.side05812_sound⟩
def t05813 : Card gx false := ⟨Group087.side05813,Group087.side05813_sound⟩
def t05814 : Card gx false := ⟨Group087.side05814,Group087.side05814_sound⟩
def t05815 : Card gx false := ⟨Group087.side05815,Group087.side05815_sound⟩
def t05816 : Card gx false := ⟨Group087.side05816,Group087.side05816_sound⟩
def t05817 : Card gx false := ⟨Group087.side05817,Group087.side05817_sound⟩
def t05818 : Card gx false := ⟨Group087.side05818,Group087.side05818_sound⟩
def t05819 : Card gx false := ⟨Group087.side05819,Group087.side05819_sound⟩
def t05820 : Card gx false := ⟨Group087.side05820,Group087.side05820_sound⟩
def t05821 : Card gx false := ⟨Group087.side05821,Group087.side05821_sound⟩
def t05822 : Card gx false := ⟨Group087.side05822,Group087.side05822_sound⟩
def t05823 : Card gx false := ⟨Group087.side05823,Group087.side05823_sound⟩
def t05824 : Card gx false := ⟨Group087.side05824,Group087.side05824_sound⟩
def t05825 : Card gx false := ⟨Group087.side05825,Group087.side05825_sound⟩
def t05826 : Card gx false := ⟨Group087.side05826,Group087.side05826_sound⟩
def t05827 : Card gx false := ⟨Group087.side05827,Group087.side05827_sound⟩
def t05828 : Card gx false := ⟨Group087.side05828,Group087.side05828_sound⟩
def t05829 : Card gx false := ⟨Group087.side05829,Group087.side05829_sound⟩
def t05830 : Card gx false := ⟨Group087.side05830,Group087.side05830_sound⟩
def t05831 : Card gx false := ⟨Group087.side05831,Group087.side05831_sound⟩
def t05832 : Card gx false := ⟨Group087.side05832,Group087.side05832_sound⟩
def t05833 : Card gx false := ⟨Group087.side05833,Group087.side05833_sound⟩
def t05834 : Card gx false := ⟨Group087.side05834,Group087.side05834_sound⟩
def t05835 : Card gx false := ⟨Group087.side05835,Group087.side05835_sound⟩
def t05836 : Card gx false := ⟨Group087.side05836,Group087.side05836_sound⟩
def t05837 : Card gx false := ⟨Group087.side05837,Group087.side05837_sound⟩
def t05838 : Card gx false := ⟨Group087.side05838,Group087.side05838_sound⟩
def t05839 : Card gx false := ⟨Group087.side05839,Group087.side05839_sound⟩
def t05840 : Card gx false := ⟨Group087.side05840,Group087.side05840_sound⟩
def t05841 : Card gx false := ⟨Group087.side05841,Group087.side05841_sound⟩
def t05842 : Card gx false := ⟨Group087.side05842,Group087.side05842_sound⟩
def t05843 : Card gx false := ⟨Group087.side05843,Group087.side05843_sound⟩
def t05844 : Card gx false := ⟨Group087.side05844,Group087.side05844_sound⟩
def t05845 : Card gx false := ⟨Group087.side05845,Group087.side05845_sound⟩
def t05846 : Card gx false := ⟨Group087.side05846,Group087.side05846_sound⟩
def t05847 : Card gx false := ⟨Group087.side05847,Group087.side05847_sound⟩
def t05848 : Card gx false := ⟨Group087.side05848,Group087.side05848_sound⟩
def t05849 : Card gx false := ⟨Group087.side05849,Group087.side05849_sound⟩
def t05850 : Card gx false := ⟨Group087.side05850,Group087.side05850_sound⟩
def t05851 : Card gx false := ⟨Group087.side05851,Group087.side05851_sound⟩
def t05852 : Card gx false := ⟨Group087.side05852,Group087.side05852_sound⟩
def t05853 : Card gx false := ⟨Group087.side05853,Group087.side05853_sound⟩
def t05854 : Card gx false := ⟨Group087.side05854,Group087.side05854_sound⟩
def t05855 : Card gx false := ⟨Group087.side05855,Group087.side05855_sound⟩
def t05856 : Card gx false := ⟨Group087.side05856,Group087.side05856_sound⟩
def t05857 : Card gx false := ⟨Group087.side05857,Group087.side05857_sound⟩
def t05858 : Card gx false := ⟨Group087.side05858,Group087.side05858_sound⟩
def t05859 : Card gx false := ⟨Group087.side05859,Group087.side05859_sound⟩
def t05860 : Card gx false := ⟨Group087.side05860,Group087.side05860_sound⟩
def t05861 : Card gx false := ⟨Group087.side05861,Group087.side05861_sound⟩
def t05862 : Card gx false := ⟨Group087.side05862,Group087.side05862_sound⟩
def t05863 : Card gx false := ⟨Group087.side05863,Group087.side05863_sound⟩
def t05864 : Card gx false := ⟨Group087.side05864,Group087.side05864_sound⟩
def t05865 : Card gx false := ⟨Group087.side05865,Group087.side05865_sound⟩
def t05866 : Card gx false := ⟨Group087.side05866,Group087.side05866_sound⟩
def t05867 : Card gx false := ⟨Group087.side05867,Group087.side05867_sound⟩
def t05868 : Card gx false := ⟨Group087.side05868,Group087.side05868_sound⟩
def t05869 : Card gx false := ⟨Group087.side05869,Group087.side05869_sound⟩
def t05870 : Card gx false := ⟨Group087.side05870,Group087.side05870_sound⟩
def t05871 : Card gx false := ⟨Group087.side05871,Group087.side05871_sound⟩
def t05872 : Card gx false := ⟨Group087.side05872,Group087.side05872_sound⟩
def t05873 : Card gx false := ⟨Group087.side05873,Group087.side05873_sound⟩
def t05874 : Card gx false := ⟨Group087.side05874,Group087.side05874_sound⟩
def t05875 : Card gx false := ⟨Group087.side05875,Group087.side05875_sound⟩
def t05876 : Card gx false := ⟨Group087.side05876,Group087.side05876_sound⟩
def t05877 : Card gx false := ⟨Group087.side05877,Group087.side05877_sound⟩
def t05878 : Card gx false := ⟨Group087.side05878,Group087.side05878_sound⟩
def t05879 : Card gx false := ⟨Group087.side05879,Group087.side05879_sound⟩
def t05880 : Card gx false := ⟨Group087.side05880,Group087.side05880_sound⟩
def t05881 : Card gx false := ⟨Group087.side05881,Group087.side05881_sound⟩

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
(.stop 63 t05392 t01957)
(.left false 62500000000000000000000000
(.stop 63 t05393 t01957)
(.stop 63 t05394 t01957)))
(.right true 23203125000000000000000000
(.left true 9765625000000000000000000
(.stop 63 t05392 t01962)
(.stop 63 t05395 t01962))
(.stop 63 t05396 t01963)))
(.right true 6875000000000000000000000
(.left true 9765625000000000000000000
(.stop 63 t05392 t01964)
(.left false 62500000000000000000000000
(.stop 63 t05393 t01964)
(.stop 63 t05394 t01964)))
(.right true 23203125000000000000000000
(.left true 9765625000000000000000000
(.stop 63 t05392 t01965)
(.left false 62500000000000000000000000
(.stop 63 t05393 t01965)
(.stop 63 t05394 t01965)))
(.left true 9765625000000000000000000
(.stop 63 t05392 t01966)
(.stop 63 t05395 t01966)))))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 9765625000000000000000000
(.stop 63 t05397 t01957)
(.left false 187500000000000000000000000
(.left true 32958984375000000000000000
(.stop 63 t05398 t01957)
(.stop 63 t05399 t01957))
(.stop 63 t05400 t01957)))
(.left true 9765625000000000000000000
(.stop 63 t05397 t01960)
(.left false 187500000000000000000000000
(.right true 23203125000000000000000000
(.stop 63 t05401 t01962)
(.stop 63 t05401 t01963))
(.stop 63 t05400 t01960))))
(.right true 6875000000000000000000000
(.left true 9765625000000000000000000
(.stop 63 t05397 t01964)
(.left false 187500000000000000000000000
(.stop 63 t05401 t01964)
(.stop 63 t05400 t01964)))
(.left true 9765625000000000000000000
(.right true 23203125000000000000000000
(.stop 63 t05397 t01965)
(.stop 63 t05397 t01966))
(.right true 23203125000000000000000000
(.left false 187500000000000000000000000
(.left true 32958984375000000000000000
(.stop 63 t05398 t01965)
(.stop 63 t05399 t01965))
(.stop 63 t05400 t01965))
(.stop 63 t05402 t01966))))))
(.left false 125000000000000000000000000
(.right false 249000000000000000000000000
(.left true 9765625000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05392 t01972)
(.right true 23203125000000000000000000
(.stop 63 t05392 t01973)
(.stop 63 t05392 t01974)))
(.left false 62500000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05393 t01972)
(.left true 32958984375000000000000000
(.stop 95 t05403 t01979)
(.stop 63 t05404 t01979)))
(.left true 32958984375000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05405 t01972)
(.stop 95 t05405 t01979))
(.stop 63 t05406 t01976))))
(.left true 9765625000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05392 t01981)
(.right true 23203125000000000000000000
(.stop 63 t05392 t01982)
(.stop 63 t05392 t01983)))
(.left false 62500000000000000000000000
(.left true 32958984375000000000000000
(.stop 95 t05403 t01984)
(.stop 95 t05404 t01984))
(.left true 32958984375000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05405 t01981)
(.stop 95 t05405 t01985))
(.stop 95 t05406 t01984)))))
(.right false 249000000000000000000000000
(.left true 9765625000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05397 t01972)
(.right true 23203125000000000000000000
(.stop 63 t05397 t01973)
(.stop 63 t05397 t01974)))
(.left false 187500000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05401 t01972)
(.left true 32958984375000000000000000
(.right true 23203125000000000000000000
(.stop 63 t05398 t01973)
(.stop 63 t05398 t01974))
(.stop 63 t05399 t01979)))
(.right true 6875000000000000000000000
(.stop 63 t05400 t01972)
(.right true 23203125000000000000000000
(.stop 63 t05400 t01973)
(.stop 63 t05400 t01974)))))
(.left true 9765625000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05397 t01981)
(.right true 23203125000000000000000000
(.stop 63 t05397 t01982)
(.stop 63 t05397 t01983)))
(.left false 187500000000000000000000000
(.left true 32958984375000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05398 t01981)
(.stop 95 t05398 t01985))
(.stop 95 t05399 t01984))
(.left true 32958984375000000000000000
(.stop 95 t05407 t01984)
(.stop 95 t05408 t01984)))))))
(.left true 263671875000000000000000000
(.left false 125000000000000000000000000
(.right false 166000000000000000000000000
(.left true 152587890625000000000000000
(.stop 63 t05409 t01989)
(.stop 63 t05410 t01989))
(.left true 152587890625000000000000000
(.stop 63 t05409 t01991)
(.stop 63 t05410 t01991)))
(.right false 166000000000000000000000000
(.left true 152587890625000000000000000
(.right false 83000000000000000000000000
(.stop 63 t05411 t02011)
(.stop 63 t05411 t02016))
(.stop 63 t05412 t01989))
(.left true 152587890625000000000000000
(.right false 249000000000000000000000000
(.stop 63 t05411 t01976)
(.stop 63 t05411 t01984))
(.stop 63 t05412 t01991))))
(.left false 125000000000000000000000000
(.left true 418701171875000000000000000
(.stop 63 t05413 t01998)
(.stop 63 t05414 t01998))
(.left true 418701171875000000000000000
(.stop 63 t05415 t01998)
(.stop 63 t05416 t01998)))))
(.left true 78125000000000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.left false 375000000000000000000000000
(.right true 6875000000000000000000000
(.left true 9765625000000000000000000
(.stop 63 t05417 t01957)
(.left true 32958984375000000000000000
(.stop 63 t05418 t01957)
(.stop 63 t05419 t01957)))
(.right true 23203125000000000000000000
(.stop 63 t05420 t01962)
(.stop 63 t05420 t01963)))
(.right true 6875000000000000000000000
(.left true 9765625000000000000000000
(.stop 63 t05421 t01957)
(.stop 63 t05422 t01957))
(.right true 23203125000000000000000000
(.stop 63 t05423 t01962)
(.stop 63 t05423 t01963))))
(.left false 375000000000000000000000000
(.right true 6875000000000000000000000
(.left true 9765625000000000000000000
(.stop 63 t05417 t01964)
(.left true 32958984375000000000000000
(.stop 63 t05418 t01964)
(.stop 63 t05419 t01964)))
(.right true 23203125000000000000000000
(.left true 9765625000000000000000000
(.stop 63 t05417 t01965)
(.right false 124500000000000000000000000
(.stop 63 t05424 t02008)
(.stop 63 t05424 t02009)))
(.stop 63 t05420 t01966)))
(.right true 6875000000000000000000000
(.stop 63 t05423 t01964)
(.right true 23203125000000000000000000
(.right false 124500000000000000000000000
(.stop 63 t05423 t02008)
(.stop 63 t05423 t02009))
(.stop 63 t05423 t01966)))))
(.right false 249000000000000000000000000
(.left false 375000000000000000000000000
(.right true 6875000000000000000000000
(.left true 9765625000000000000000000
(.stop 63 t05417 t01972)
(.stop 63 t05424 t01972))
(.right true 23203125000000000000000000
(.left true 9765625000000000000000000
(.stop 63 t05417 t01973)
(.stop 63 t05424 t01973))
(.left true 9765625000000000000000000
(.stop 63 t05417 t01974)
(.stop 63 t05424 t01974))))
(.right true 6875000000000000000000000
(.stop 63 t05423 t01972)
(.right true 23203125000000000000000000
(.stop 63 t05423 t01973)
(.stop 63 t05423 t01974))))
(.left false 375000000000000000000000000
(.left true 9765625000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05417 t01981)
(.stop 95 t05417 t01985))
(.right true 6875000000000000000000000
(.stop 63 t05424 t01981)
(.left true 32958984375000000000000000
(.stop 95 t05418 t01985)
(.stop 95 t05419 t01985))))
(.right true 6875000000000000000000000
(.stop 63 t05423 t01981)
(.right true 23203125000000000000000000
(.stop 63 t05423 t01982)
(.stop 95 t05423 t01983))))))
(.left true 263671875000000000000000000
(.left false 375000000000000000000000000
(.right false 166000000000000000000000000
(.left true 152587890625000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05425 t01957)
(.stop 63 t05425 t01960))
(.right true 6875000000000000000000000
(.stop 63 t05425 t01964)
(.stop 63 t05425 t02012)))
(.right false 83000000000000000000000000
(.stop 63 t05426 t02011)
(.stop 63 t05426 t02016)))
(.left true 152587890625000000000000000
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05425 t01972)
(.stop 63 t05425 t01979))
(.left false 312500000000000000000000000
(.stop 63 t05427 t01984)
(.stop 63 t05428 t01984)))
(.right false 249000000000000000000000000
(.stop 63 t05426 t01976)
(.stop 63 t05426 t01984))))
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.left true 152587890625000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05429 t01957)
(.stop 63 t05429 t01960))
(.stop 63 t05430 t02011))
(.left true 152587890625000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05429 t01964)
(.stop 63 t05429 t02012))
(.right true 6875000000000000000000000
(.stop 63 t05430 t01964)
(.stop 63 t05430 t02012))))
(.right false 249000000000000000000000000
(.left true 152587890625000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05429 t01972)
(.stop 63 t05429 t01979))
(.stop 63 t05430 t01976))
(.left true 152587890625000000000000000
(.stop 95 t05429 t01984)
(.stop 63 t05430 t01984)))))
(.left false 375000000000000000000000000
(.left true 418701171875000000000000000
(.right false 166000000000000000000000000
(.stop 63 t05431 t01989)
(.stop 63 t05431 t01991))
(.left false 312500000000000000000000000
(.stop 63 t05432 t01998)
(.stop 63 t05433 t01998)))
(.left true 418701171875000000000000000
(.right false 166000000000000000000000000
(.stop 63 t05434 t01989)
(.right false 249000000000000000000000000
(.stop 63 t05434 t01976)
(.stop 63 t05434 t01984)))
(.right false 166000000000000000000000000
(.stop 63 t05435 t01989)
(.stop 63 t05435 t01991)))))))
(.left true 2109375000000000000000000000
(.left false 250000000000000000000000000
(.left true 1220703125000000000000000000
(.left false 125000000000000000000000000
(.left true 889892578125000000000000000
(.left true 749664306640625000000000000
(.stop 47 t05436 t01998)
(.stop 47 t05437 t01998))
(.left true 1046600341796875000000000000
(.stop 63 t05438 t01998)
(.left false 62500000000000000000000000
(.stop 63 t05439 t01998)
(.right false 166000000000000000000000000
(.stop 47 t05440 t01989)
(.stop 47 t05440 t01991)))))
(.left true 889892578125000000000000000
(.left true 749664306640625000000000000
(.stop 47 t05441 t01998)
(.stop 47 t05442 t01998))
(.left true 1046600341796875000000000000
(.left false 187500000000000000000000000
(.stop 47 t05443 t01998)
(.stop 47 t05444 t01998))
(.left false 187500000000000000000000000
(.right false 166000000000000000000000000
(.stop 47 t05445 t01989)
(.stop 47 t05445 t01991))
(.right false 166000000000000000000000000
(.stop 63 t05446 t01989)
(.stop 63 t05446 t01991))))))
(.left true 1624755859375000000000000000
(.left false 125000000000000000000000000
(.left true 1413116455078125000000000000
(.left false 62500000000000000000000000
(.left true 1314563751220703125000000000
(.stop 47 t05447 t01998)
(.stop 47 t05448 t01998))
(.left true 1314563751220703125000000000
(.stop 47 t05449 t01998)
(.right false 166000000000000000000000000
(.stop 47 t05450 t01989)
(.stop 47 t05450 t01991))))
(.left false 62500000000000000000000000
(.left true 1516475677490234375000000000
(.stop 47 t05451 t01998)
(.stop 47 t05452 t01998))
(.left true 1516475677490234375000000000
(.right false 166000000000000000000000000
(.stop 47 t05453 t01989)
(.stop 47 t05453 t01991))
(.right false 166000000000000000000000000
(.stop 47 t05454 t01989)
(.stop 47 t05454 t01991)))))
(.left true 1413116455078125000000000000
(.left false 187500000000000000000000000
(.left true 1314563751220703125000000000
(.right false 166000000000000000000000000
(.stop 47 t05455 t01989)
(.stop 47 t05455 t01991))
(.right false 166000000000000000000000000
(.stop 47 t05456 t01989)
(.stop 63 t05456 t01991)))
(.left true 1314563751220703125000000000
(.right false 166000000000000000000000000
(.stop 47 t05457 t01989)
(.stop 47 t05457 t01991))
(.right false 166000000000000000000000000
(.left false 218750000000000000000000000
(.stop 47 t05458 t01989)
(.stop 47 t05459 t01989))
(.left false 218750000000000000000000000
(.stop 47 t05458 t01991)
(.stop 47 t05459 t01991)))))
(.left false 187500000000000000000000000
(.left true 1516475677490234375000000000
(.right false 166000000000000000000000000
(.stop 63 t05460 t01989)
(.left false 156250000000000000000000000
(.stop 47 t05461 t01991)
(.stop 47 t05462 t01991)))
(.right false 166000000000000000000000000
(.stop 47 t05463 t01989)
(.left false 156250000000000000000000000
(.stop 47 t05464 t01991)
(.stop 47 t05465 t01991))))
(.left true 1516475677490234375000000000
(.right false 166000000000000000000000000
(.left false 218750000000000000000000000
(.stop 47 t05466 t01989)
(.stop 63 t05467 t01989))
(.left false 218750000000000000000000000
(.stop 47 t05466 t01991)
(.stop 63 t05467 t01991)))
(.right false 166000000000000000000000000
(.left false 218750000000000000000000000
(.stop 47 t05468 t01989)
(.stop 47 t05469 t01989))
(.left false 218750000000000000000000000
(.stop 47 t05468 t01991)
(.stop 63 t05469 t01991)))))))
(.left false 125000000000000000000000000
(.left true 1856536865234375000000000000
(.left false 62500000000000000000000000
(.left true 1738071441650390625000000000
(.stop 47 t05470 t01998)
(.stop 47 t05471 t01998))
(.left true 1738071441650390625000000000
(.stop 47 t05472 t01998)
(.stop 47 t05473 t01998)))
(.left false 62500000000000000000000000
(.stop 47 t05474 t01998)
(.stop 47 t05475 t01998)))
(.left true 1856536865234375000000000000
(.left false 187500000000000000000000000
(.left true 1738071441650390625000000000
(.right false 166000000000000000000000000
(.stop 47 t05476 t01989)
(.stop 47 t05476 t01991))
(.stop 47 t05477 t01998))
(.left true 1738071441650390625000000000
(.right false 166000000000000000000000000
(.left false 218750000000000000000000000
(.stop 47 t05478 t01989)
(.stop 47 t05479 t01989))
(.left false 218750000000000000000000000
(.stop 47 t05478 t01991)
(.stop 47 t05479 t01991)))
(.left false 218750000000000000000000000
(.stop 47 t05480 t01998)
(.stop 47 t05481 t01998))))
(.left false 187500000000000000000000000
(.stop 47 t05482 t01998)
(.left true 1980266571044921875000000000
(.stop 47 t05483 t01998)
(.stop 31 t05484 t01998)))))))
(.left true 1220703125000000000000000000
(.left false 375000000000000000000000000
(.left true 889892578125000000000000000
(.left false 312500000000000000000000000
(.stop 63 t05485 t01998)
(.stop 63 t05486 t01998))
(.left true 1046600341796875000000000000
(.left false 312500000000000000000000000
(.stop 47 t05487 t01998)
(.stop 47 t05488 t01998))
(.left false 312500000000000000000000000
(.right false 166000000000000000000000000
(.stop 63 t05489 t01989)
(.stop 63 t05489 t01991))
(.right false 166000000000000000000000000
(.stop 63 t05490 t01989)
(.stop 63 t05490 t01991)))))
(.left true 889892578125000000000000000
(.left false 437500000000000000000000000
(.stop 95 t05491 t01998)
(.right false 166000000000000000000000000
(.stop 63 t05492 t01989)
(.stop 63 t05492 t01991)))
(.left true 1046600341796875000000000000
(.left false 437500000000000000000000000
(.stop 63 t05493 t01998)
(.stop 63 t05494 t01998))
(.left false 437500000000000000000000000
(.right false 166000000000000000000000000
(.stop 63 t05495 t01989)
(.stop 63 t05495 t01991))
(.right false 166000000000000000000000000
(.stop 63 t05496 t01989)
(.stop 63 t05496 t01991))))))
(.left false 375000000000000000000000000
(.left true 1624755859375000000000000000
(.left true 1413116455078125000000000000
(.left false 312500000000000000000000000
(.left true 1314563751220703125000000000
(.right false 166000000000000000000000000
(.stop 63 t05497 t01989)
(.stop 63 t05497 t01991))
(.right false 166000000000000000000000000
(.left false 281250000000000000000000000
(.stop 63 t05498 t01989)
(.stop 63 t05499 t01989))
(.left false 281250000000000000000000000
(.stop 63 t05498 t01991)
(.left true 1363246440887451171875000000
(.stop 47 t05500 t01991)
(.stop 47 t05501 t01991)))))
(.left true 1314563751220703125000000000
(.right false 166000000000000000000000000
(.stop 63 t05502 t01989)
(.stop 63 t05502 t01991))
(.right false 166000000000000000000000000
(.left false 343750000000000000000000000
(.left true 1363246440887451171875000000
(.stop 47 t05503 t01989)
(.stop 63 t05504 t01989))
(.left true 1363246440887451171875000000
(.stop 47 t05505 t01989)
(.stop 63 t05506 t01989)))
(.left false 343750000000000000000000000
(.left true 1363246440887451171875000000
(.stop 47 t05503 t01991)
(.stop 63 t05504 t01991))
(.left true 1363246440887451171875000000
(.stop 47 t05505 t01991)
(.stop 63 t05506 t01991))))))
(.left false 312500000000000000000000000
(.left true 1516475677490234375000000000
(.right false 166000000000000000000000000
(.left false 281250000000000000000000000
(.left true 1464188098907470703125000000
(.stop 47 t05507 t01989)
(.stop 47 t05508 t01989))
(.left true 1464188098907470703125000000
(.stop 63 t05509 t01989)
(.left false 296875000000000000000000000
(.stop 47 t05510 t01989)
(.stop 63 t05511 t01989))))
(.left false 281250000000000000000000000
(.left true 1464188098907470703125000000
(.stop 47 t05507 t01991)
(.stop 63 t05508 t01991))
(.left true 1464188098907470703125000000
(.stop 63 t05509 t01991)
(.right false 249000000000000000000000000
(.stop 63 t05512 t01976)
(.stop 63 t05512 t01984)))))
(.right false 166000000000000000000000000
(.left false 281250000000000000000000000
(.left true 1569993495941162109375000000
(.stop 47 t05513 t01989)
(.stop 47 t05514 t01989))
(.left true 1569993495941162109375000000
(.left false 296875000000000000000000000
(.stop 47 t05515 t01989)
(.stop 47 t05516 t01989))
(.stop 63 t05517 t01989)))
(.left false 281250000000000000000000000
(.left true 1569993495941162109375000000
(.stop 47 t05513 t01991)
(.stop 47 t05514 t01991))
(.left true 1569993495941162109375000000
(.right false 249000000000000000000000000
(.stop 63 t05518 t01976)
(.stop 63 t05518 t01984))
(.right false 249000000000000000000000000
(.stop 47 t05517 t01976)
(.stop 47 t05517 t01984))))))
(.left true 1516475677490234375000000000
(.right false 166000000000000000000000000
(.left false 343750000000000000000000000
(.left true 1464188098907470703125000000
(.left false 328125000000000000000000000
(.stop 63 t05519 t01989)
(.stop 63 t05520 t01989))
(.left false 328125000000000000000000000
(.stop 63 t05521 t01989)
(.right false 83000000000000000000000000
(.stop 63 t05522 t02011)
(.stop 63 t05522 t02016))))
(.left true 1464188098907470703125000000
(.left false 359375000000000000000000000
(.stop 63 t05523 t01989)
(.stop 63 t05524 t01989))
(.left false 359375000000000000000000000
(.right false 83000000000000000000000000
(.stop 63 t05525 t02011)
(.stop 63 t05525 t02016))
(.right false 83000000000000000000000000
(.stop 63 t05526 t02011)
(.stop 63 t05526 t02016)))))
(.left false 343750000000000000000000000
(.left true 1464188098907470703125000000
(.right false 249000000000000000000000000
(.stop 63 t05527 t01976)
(.stop 63 t05527 t01984))
(.right false 249000000000000000000000000
(.left false 328125000000000000000000000
(.stop 63 t05521 t01976)
(.stop 63 t05522 t01976))
(.left false 328125000000000000000000000
(.stop 63 t05521 t01984)
(.stop 63 t05522 t01984))))
(.left true 1464188098907470703125000000
(.right false 249000000000000000000000000
(.stop 63 t05528 t01976)
(.stop 63 t05528 t01984))
(.right false 249000000000000000000000000
(.left false 359375000000000000000000000
(.stop 63 t05525 t01976)
(.stop 63 t05526 t01976))
(.left false 359375000000000000000000000
(.stop 63 t05525 t01984)
(.stop 63 t05526 t01984))))))
(.right false 166000000000000000000000000
(.left false 343750000000000000000000000
(.left true 1569993495941162109375000000
(.left false 328125000000000000000000000
(.stop 63 t05529 t01989)
(.stop 95 t05530 t01989))
(.left false 328125000000000000000000000
(.stop 63 t05531 t01989)
(.stop 63 t05532 t01989)))
(.left true 1569993495941162109375000000
(.left false 359375000000000000000000000
(.right false 83000000000000000000000000
(.stop 63 t05533 t02011)
(.stop 63 t05533 t02016))
(.right false 83000000000000000000000000
(.stop 63 t05534 t02011)
(.stop 95 t05534 t02016)))
(.left false 359375000000000000000000000
(.right false 83000000000000000000000000
(.stop 63 t05535 t02011)
(.stop 63 t05535 t02016))
(.right false 83000000000000000000000000
(.stop 63 t05536 t02011)
(.stop 95 t05536 t02016)))))
(.left false 343750000000000000000000000
(.left true 1569993495941162109375000000
(.right false 249000000000000000000000000
(.left false 328125000000000000000000000
(.stop 47 t05529 t01976)
(.stop 63 t05530 t01976))
(.left false 328125000000000000000000000
(.stop 47 t05529 t01984)
(.stop 63 t05530 t01984)))
(.right false 249000000000000000000000000
(.left false 328125000000000000000000000
(.stop 47 t05531 t01976)
(.stop 63 t05532 t01976))
(.left false 328125000000000000000000000
(.stop 47 t05531 t01984)
(.stop 63 t05532 t01984))))
(.left true 1569993495941162109375000000
(.right false 249000000000000000000000000
(.left false 359375000000000000000000000
(.stop 63 t05533 t01976)
(.right true 6875000000000000000000000
(.stop 63 t05534 t01972)
(.stop 47 t05534 t01979)))
(.left false 359375000000000000000000000
(.stop 63 t05533 t01984)
(.right true 6875000000000000000000000
(.stop 63 t05534 t01981)
(.stop 47 t05534 t01985))))
(.right false 249000000000000000000000000
(.left false 359375000000000000000000000
(.stop 63 t05535 t01976)
(.stop 95 t05536 t01976))
(.left false 359375000000000000000000000
(.stop 63 t05535 t01984)
(.stop 95 t05536 t01984)))))))))
(.left true 1856536865234375000000000000
(.left false 312500000000000000000000000
(.left true 1738071441650390625000000000
(.left false 281250000000000000000000000
(.right false 166000000000000000000000000
(.stop 47 t05537 t01989)
(.stop 47 t05537 t01991))
(.right false 166000000000000000000000000
(.left true 1680777072906494140625000000
(.stop 47 t05538 t01989)
(.stop 47 t05539 t01989))
(.left true 1680777072906494140625000000
(.stop 47 t05538 t01991)
(.stop 47 t05539 t01991))))
(.left false 281250000000000000000000000
(.stop 47 t05540 t01998)
(.stop 47 t05541 t01998)))
(.left true 1738071441650390625000000000
(.left false 343750000000000000000000000
(.right false 166000000000000000000000000
(.left true 1680777072906494140625000000
(.stop 63 t05542 t01989)
(.stop 47 t05543 t01989))
(.left true 1680777072906494140625000000
(.right false 249000000000000000000000000
(.stop 47 t05542 t01976)
(.stop 47 t05542 t01984))
(.stop 47 t05543 t01991)))
(.right false 166000000000000000000000000
(.left true 1680777072906494140625000000
(.left false 359375000000000000000000000
(.stop 63 t05544 t01989)
(.stop 63 t05545 t01989))
(.stop 47 t05546 t01989))
(.left true 1680777072906494140625000000
(.left false 359375000000000000000000000
(.stop 63 t05544 t01991)
(.right false 249000000000000000000000000
(.stop 63 t05545 t01976)
(.stop 63 t05545 t01984)))
(.stop 63 t05546 t01991))))
(.left false 343750000000000000000000000
(.right false 166000000000000000000000000
(.stop 47 t05547 t01989)
(.stop 47 t05547 t01991))
(.right false 166000000000000000000000000
(.stop 47 t05548 t01989)
(.stop 47 t05548 t01991)))))
(.left false 312500000000000000000000000
(.left true 1980266571044921875000000000
(.stop 47 t05549 t01998)
(.stop 31 t05550 t01998))
(.left true 1980266571044921875000000000
(.stop 47 t05551 t01998)
(.stop 31 t05552 t01998)))))
(.left true 1624755859375000000000000000
(.left true 1413116455078125000000000000
(.left false 437500000000000000000000000
(.left true 1314563751220703125000000000
(.right false 166000000000000000000000000
(.stop 63 t05553 t01989)
(.stop 63 t05553 t01991))
(.right false 166000000000000000000000000
(.left false 406250000000000000000000000
(.left true 1363246440887451171875000000
(.stop 47 t05554 t01989)
(.stop 63 t05555 t01989))
(.left true 1363246440887451171875000000
(.stop 63 t05556 t01989)
(.stop 63 t05557 t01989)))
(.left false 406250000000000000000000000
(.left true 1363246440887451171875000000
(.stop 63 t05554 t01991)
(.stop 63 t05555 t01991))
(.left true 1363246440887451171875000000
(.stop 63 t05556 t01991)
(.stop 63 t05557 t01991)))))
(.left true 1314563751220703125000000000
(.right false 166000000000000000000000000
(.stop 63 t05558 t01989)
(.stop 63 t05558 t01991))
(.right false 166000000000000000000000000
(.left false 468750000000000000000000000
(.left true 1363246440887451171875000000
(.stop 63 t05559 t01989)
(.stop 63 t05560 t01989))
(.stop 95 t05561 t01989))
(.left false 468750000000000000000000000
(.left true 1363246440887451171875000000
(.stop 63 t05559 t01991)
(.stop 63 t05560 t01991))
(.stop 191 t05561 t01991)))))
(.left false 437500000000000000000000000
(.left true 1516475677490234375000000000
(.right false 166000000000000000000000000
(.left false 406250000000000000000000000
(.left true 1464188098907470703125000000
(.left false 390625000000000000000000000
(.stop 63 t05562 t01989)
(.stop 63 t05563 t01989))
(.left false 390625000000000000000000000
(.right false 83000000000000000000000000
(.stop 95 t05564 t02011)
(.stop 127 t05564 t02016))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05565 t01957)
(.stop 47 t05565 t01960))
(.right true 6875000000000000000000000
(.stop 63 t05565 t01964)
(.stop 47 t05565 t02012)))))
(.left true 1464188098907470703125000000
(.left false 421875000000000000000000000
(.stop 95 t05566 t01989)
(.stop 95 t05567 t01989))
(.left false 421875000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05568 t01957)
(.stop 47 t05568 t01960))
(.right true 6875000000000000000000000
(.stop 63 t05568 t01964)
(.stop 47 t05568 t02012)))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05569 t01957)
(.stop 47 t05569 t01960))
(.right true 6875000000000000000000000
(.stop 63 t05569 t01964)
(.stop 47 t05569 t02012))))))
(.left false 406250000000000000000000000
(.left true 1464188098907470703125000000
(.right false 249000000000000000000000000
(.stop 63 t05570 t01976)
(.stop 63 t05570 t01984))
(.right false 249000000000000000000000000
(.left false 390625000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05564 t01972)
(.stop 47 t05564 t01979))
(.right true 6875000000000000000000000
(.stop 63 t05565 t01972)
(.stop 47 t05565 t01979)))
(.left false 390625000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05564 t01981)
(.stop 47 t05564 t01985))
(.right true 6875000000000000000000000
(.stop 63 t05565 t01981)
(.stop 47 t05565 t01985)))))
(.left true 1464188098907470703125000000
(.right false 249000000000000000000000000
(.stop 95 t05571 t01976)
(.stop 95 t05571 t01984))
(.right false 249000000000000000000000000
(.left false 421875000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05568 t01972)
(.stop 47 t05568 t01979))
(.right true 6875000000000000000000000
(.stop 63 t05569 t01972)
(.stop 47 t05569 t01979)))
(.left false 421875000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05568 t01981)
(.stop 47 t05568 t01985))
(.right true 6875000000000000000000000
(.stop 63 t05569 t01981)
(.stop 47 t05569 t01985)))))))
(.left false 406250000000000000000000000
(.right false 166000000000000000000000000
(.left true 1569993495941162109375000000
(.left false 390625000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05572 t01957)
(.stop 47 t05572 t01960))
(.right true 6875000000000000000000000
(.stop 63 t05572 t01964)
(.stop 47 t05572 t02012)))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05573 t01957)
(.stop 47 t05573 t01960))
(.right true 6875000000000000000000000
(.stop 63 t05573 t01964)
(.stop 47 t05573 t02012))))
(.left false 390625000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05574 t01957)
(.stop 47 t05574 t01960))
(.right true 6875000000000000000000000
(.stop 63 t05574 t01964)
(.stop 47 t05574 t02012)))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05575 t01957)
(.stop 47 t05575 t01960))
(.right true 6875000000000000000000000
(.stop 63 t05575 t01964)
(.stop 47 t05575 t02012)))))
(.left true 1569993495941162109375000000
(.right false 249000000000000000000000000
(.left false 390625000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05572 t01972)
(.stop 47 t05572 t01979))
(.right true 6875000000000000000000000
(.stop 63 t05573 t01972)
(.stop 47 t05573 t01979)))
(.left false 390625000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05572 t01981)
(.stop 47 t05572 t01985))
(.right true 6875000000000000000000000
(.stop 63 t05573 t01981)
(.stop 47 t05573 t01985))))
(.right false 249000000000000000000000000
(.left false 390625000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05574 t01972)
(.stop 47 t05574 t01979))
(.right true 6875000000000000000000000
(.stop 63 t05575 t01972)
(.stop 47 t05575 t01979)))
(.left false 390625000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05574 t01981)
(.stop 47 t05574 t01985))
(.right true 6875000000000000000000000
(.stop 63 t05575 t01981)
(.stop 47 t05575 t01985))))))
(.right false 166000000000000000000000000
(.left true 1569993495941162109375000000
(.left false 421875000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05576 t01957)
(.stop 47 t05576 t01960))
(.right true 6875000000000000000000000
(.stop 63 t05576 t01964)
(.stop 47 t05576 t02012)))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05577 t01957)
(.stop 47 t05577 t01960))
(.right true 6875000000000000000000000
(.stop 63 t05577 t01964)
(.stop 47 t05577 t02012))))
(.left false 421875000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05578 t01957)
(.stop 47 t05578 t01960))
(.right true 6875000000000000000000000
(.stop 63 t05578 t01964)
(.stop 47 t05578 t02012)))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05579 t01957)
(.stop 47 t05579 t01960))
(.right true 6875000000000000000000000
(.stop 63 t05579 t01964)
(.stop 47 t05579 t02012)))))
(.left true 1569993495941162109375000000
(.right false 249000000000000000000000000
(.left false 421875000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05576 t01972)
(.stop 47 t05576 t01979))
(.right true 6875000000000000000000000
(.stop 63 t05577 t01972)
(.stop 47 t05577 t01979)))
(.left false 421875000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05576 t01981)
(.stop 47 t05576 t01985))
(.right true 6875000000000000000000000
(.stop 63 t05577 t01981)
(.stop 47 t05577 t01985))))
(.right false 249000000000000000000000000
(.left false 421875000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05578 t01972)
(.stop 47 t05578 t01979))
(.right true 6875000000000000000000000
(.stop 63 t05579 t01972)
(.stop 47 t05579 t01979)))
(.left false 421875000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05578 t01981)
(.stop 47 t05578 t01985))
(.right true 6875000000000000000000000
(.stop 63 t05579 t01981)
(.stop 47 t05579 t01985))))))))
(.left true 1516475677490234375000000000
(.right false 166000000000000000000000000
(.left false 468750000000000000000000000
(.left true 1464188098907470703125000000
(.left false 453125000000000000000000000
(.stop 63 t05580 t01989)
(.stop 63 t05581 t01989))
(.left false 453125000000000000000000000
(.right false 83000000000000000000000000
(.stop 127 t05582 t02011)
(.right true 6875000000000000000000000
(.stop 63 t05582 t01964)
(.stop 47 t05582 t02012)))
(.right false 83000000000000000000000000
(.stop 95 t05583 t02011)
(.stop 95 t05583 t02016))))
(.left true 1464188098907470703125000000
(.stop 127 t05584 t01989)
(.left false 484375000000000000000000000
(.right false 83000000000000000000000000
(.stop 95 t05585 t02011)
(.stop 95 t05585 t02016))
(.right false 83000000000000000000000000
(.stop 95 t05586 t02011)
(.stop 95 t05586 t02016)))))
(.left false 468750000000000000000000000
(.left true 1464188098907470703125000000
(.right false 249000000000000000000000000
(.stop 95 t05587 t01976)
(.stop 95 t05587 t01984))
(.right false 249000000000000000000000000
(.left false 453125000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05582 t01972)
(.stop 47 t05582 t01979))
(.stop 127 t05583 t01976))
(.left false 453125000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05582 t01981)
(.stop 47 t05582 t01985))
(.stop 95 t05583 t01984))))
(.left true 1464188098907470703125000000
(.right false 249000000000000000000000000
(.stop 63 t05584 t01976)
(.stop 63 t05584 t01984))
(.right false 249000000000000000000000000
(.left false 484375000000000000000000000
(.stop 95 t05585 t01976)
(.stop 95 t05586 t01976))
(.left false 484375000000000000000000000
(.stop 95 t05585 t01984)
(.stop 95 t05586 t01984))))))
(.left false 468750000000000000000000000
(.right false 166000000000000000000000000
(.left true 1569993495941162109375000000
(.left false 453125000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05588 t01957)
(.stop 47 t05588 t01960))
(.right true 6875000000000000000000000
(.stop 63 t05588 t01964)
(.stop 47 t05588 t02012)))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05589 t01957)
(.stop 47 t05589 t01960))
(.right true 6875000000000000000000000
(.stop 95 t05589 t01964)
(.stop 47 t05589 t02012))))
(.left false 453125000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05590 t01957)
(.stop 47 t05590 t01960))
(.right true 6875000000000000000000000
(.stop 63 t05590 t01964)
(.stop 47 t05590 t02012)))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05591 t01957)
(.stop 47 t05591 t01960))
(.right true 6875000000000000000000000
(.stop 63 t05591 t01964)
(.stop 47 t05591 t02012)))))
(.left true 1569993495941162109375000000
(.right false 249000000000000000000000000
(.left false 453125000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05588 t01972)
(.stop 47 t05588 t01979))
(.right true 6875000000000000000000000
(.stop 95 t05589 t01972)
(.stop 47 t05589 t01979)))
(.left false 453125000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05588 t01981)
(.stop 47 t05588 t01985))
(.right true 6875000000000000000000000
(.stop 95 t05589 t01981)
(.stop 47 t05589 t01985))))
(.right false 249000000000000000000000000
(.left false 453125000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05590 t01972)
(.stop 47 t05590 t01979))
(.right true 6875000000000000000000000
(.stop 63 t05591 t01972)
(.stop 47 t05591 t01979)))
(.left false 453125000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05590 t01981)
(.stop 47 t05590 t01985))
(.right true 6875000000000000000000000
(.stop 63 t05591 t01981)
(.stop 47 t05591 t01985))))))
(.right false 166000000000000000000000000
(.left true 1569993495941162109375000000
(.left false 484375000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05592 t01957)
(.stop 47 t05592 t01960))
(.right true 6875000000000000000000000
(.stop 95 t05592 t01964)
(.stop 47 t05592 t02012)))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05593 t01957)
(.stop 47 t05593 t01960))
(.right true 6875000000000000000000000
(.stop 63 t05593 t01964)
(.stop 47 t05593 t02012))))
(.left false 484375000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05594 t01957)
(.stop 47 t05594 t01960))
(.right true 6875000000000000000000000
(.stop 63 t05594 t01964)
(.stop 47 t05594 t02012)))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05595 t01957)
(.stop 47 t05595 t01960))
(.right true 6875000000000000000000000
(.stop 63 t05595 t01964)
(.stop 47 t05595 t02012)))))
(.left true 1569993495941162109375000000
(.right false 249000000000000000000000000
(.left false 484375000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t05592 t01972)
(.stop 47 t05592 t01979))
(.right true 6875000000000000000000000
(.stop 63 t05593 t01972)
(.stop 47 t05593 t01979)))
(.left false 484375000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t05592 t01981)
(.stop 47 t05592 t01985))
(.right true 6875000000000000000000000
(.stop 63 t05593 t01981)
(.stop 47 t05593 t01985))))
(.right false 249000000000000000000000000
(.left false 484375000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05594 t01972)
(.stop 47 t05594 t01979))
(.right true 6875000000000000000000000
(.stop 63 t05595 t01972)
(.stop 47 t05595 t01979)))
(.left false 484375000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05594 t01981)
(.stop 47 t05594 t01985))
(.right true 6875000000000000000000000
(.stop 63 t05595 t01981)
(.stop 47 t05595 t01985))))))))))
(.left true 1856536865234375000000000000
(.left false 437500000000000000000000000
(.left true 1738071441650390625000000000
(.left false 406250000000000000000000000
(.right false 166000000000000000000000000
(.left true 1680777072906494140625000000
(.left false 390625000000000000000000000
(.right false 83000000000000000000000000
(.stop 63 t05596 t02011)
(.stop 63 t05596 t02016))
(.right false 83000000000000000000000000
(.stop 63 t05597 t02011)
(.stop 63 t05597 t02016)))
(.left false 390625000000000000000000000
(.stop 47 t05598 t01989)
(.stop 47 t05599 t01989)))
(.left true 1680777072906494140625000000
(.left false 390625000000000000000000000
(.right false 249000000000000000000000000
(.stop 63 t05596 t01976)
(.stop 63 t05596 t01984))
(.right false 249000000000000000000000000
(.stop 95 t05597 t01976)
(.stop 95 t05597 t01984)))
(.left false 390625000000000000000000000
(.stop 47 t05598 t01991)
(.stop 63 t05599 t01991))))
(.right false 166000000000000000000000000
(.left true 1680777072906494140625000000
(.left false 421875000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05600 t01957)
(.stop 47 t05600 t01960))
(.right true 6875000000000000000000000
(.stop 63 t05600 t01964)
(.stop 47 t05600 t02012)))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05601 t01957)
(.stop 47 t05601 t01960))
(.right true 6875000000000000000000000
(.stop 63 t05601 t01964)
(.stop 47 t05601 t02012))))
(.left false 421875000000000000000000000
(.stop 63 t05602 t01989)
(.stop 63 t05603 t01989)))
(.left true 1680777072906494140625000000
(.left false 421875000000000000000000000
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05600 t01972)
(.stop 47 t05600 t01979))
(.right true 6875000000000000000000000
(.stop 63 t05600 t01981)
(.stop 47 t05600 t01985)))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05601 t01972)
(.stop 47 t05601 t01979))
(.right true 6875000000000000000000000
(.stop 63 t05601 t01981)
(.stop 47 t05601 t01985))))
(.left false 421875000000000000000000000
(.stop 63 t05602 t01991)
(.right false 249000000000000000000000000
(.stop 63 t05603 t01976)
(.stop 63 t05603 t01984))))))
(.left false 406250000000000000000000000
(.right false 166000000000000000000000000
(.stop 63 t05604 t01989)
(.left true 1796653270721435546875000000
(.stop 47 t05605 t01991)
(.stop 47 t05606 t01991)))
(.right false 166000000000000000000000000
(.left true 1796653270721435546875000000
(.stop 47 t05607 t01989)
(.stop 47 t05608 t01989))
(.left true 1796653270721435546875000000
(.stop 47 t05607 t01991)
(.stop 47 t05608 t01991)))))
(.left true 1738071441650390625000000000
(.left false 468750000000000000000000000
(.right false 166000000000000000000000000
(.left true 1680777072906494140625000000
(.left false 453125000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05609 t01957)
(.stop 47 t05609 t01960))
(.right true 6875000000000000000000000
(.stop 63 t05609 t01964)
(.stop 47 t05609 t02012)))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05610 t01957)
(.stop 47 t05610 t01960))
(.right true 6875000000000000000000000
(.stop 63 t05610 t01964)
(.stop 47 t05610 t02012))))
(.left false 453125000000000000000000000
(.stop 95 t05611 t01989)
(.stop 95 t05612 t01989)))
(.left true 1680777072906494140625000000
(.left false 453125000000000000000000000
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05609 t01972)
(.stop 47 t05609 t01979))
(.right true 6875000000000000000000000
(.stop 63 t05609 t01981)
(.stop 47 t05609 t01985)))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05610 t01972)
(.stop 47 t05610 t01979))
(.right true 6875000000000000000000000
(.stop 63 t05610 t01981)
(.stop 47 t05610 t01985))))
(.left false 453125000000000000000000000
(.right false 249000000000000000000000000
(.stop 63 t05611 t01976)
(.stop 63 t05611 t01984))
(.right false 249000000000000000000000000
(.stop 63 t05612 t01976)
(.stop 63 t05612 t01984)))))
(.right false 166000000000000000000000000
(.left true 1680777072906494140625000000
(.left false 484375000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05613 t01957)
(.stop 47 t05613 t01960))
(.right true 6875000000000000000000000
(.stop 63 t05613 t01964)
(.stop 47 t05613 t02012)))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05614 t01957)
(.stop 47 t05614 t01960))
(.right true 6875000000000000000000000
(.stop 63 t05614 t01964)
(.stop 47 t05614 t02012))))
(.left false 484375000000000000000000000
(.right false 83000000000000000000000000
(.stop 63 t05615 t02011)
(.stop 63 t05615 t02016))
(.right false 83000000000000000000000000
(.stop 63 t05616 t02011)
(.stop 63 t05616 t02016))))
(.left true 1680777072906494140625000000
(.left false 484375000000000000000000000
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05613 t01972)
(.stop 47 t05613 t01979))
(.right true 6875000000000000000000000
(.stop 63 t05613 t01981)
(.stop 47 t05613 t01985)))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05614 t01972)
(.stop 47 t05614 t01979))
(.right true 6875000000000000000000000
(.stop 63 t05614 t01981)
(.stop 47 t05614 t01985))))
(.left false 484375000000000000000000000
(.right false 249000000000000000000000000
(.stop 63 t05615 t01976)
(.stop 63 t05615 t01984))
(.right false 249000000000000000000000000
(.stop 63 t05616 t01976)
(.stop 63 t05616 t01984))))))
(.left false 468750000000000000000000000
(.right false 166000000000000000000000000
(.left true 1796653270721435546875000000
(.stop 63 t05617 t01989)
(.stop 47 t05618 t01989))
(.left true 1796653270721435546875000000
(.stop 63 t05617 t01991)
(.stop 47 t05618 t01991)))
(.right false 166000000000000000000000000
(.left true 1796653270721435546875000000
(.stop 63 t05619 t01989)
(.stop 47 t05620 t01989))
(.left true 1796653270721435546875000000
(.stop 63 t05619 t01991)
(.stop 47 t05620 t01991))))))
(.left false 437500000000000000000000000
(.left true 1980266571044921875000000000
(.left false 406250000000000000000000000
(.stop 47 t05621 t01998)
(.stop 47 t05622 t01998))
(.stop 47 t05623 t01998))
(.left true 1980266571044921875000000000
(.left false 468750000000000000000000000
(.stop 47 t05624 t01998)
(.stop 47 t05625 t01998))
(.stop 47 t05626 t01998))))))))
(.left true 3349609375000000000000000000
(.left false 250000000000000000000000000
(.left true 2681884765625000000000000000
(.left false 125000000000000000000000000
(.left true 2384185791015625000000000000
(.stop 31 t05627 t01998)
(.stop 31 t05628 t01998))
(.left true 2384185791015625000000000000
(.stop 47 t05629 t01998)
(.stop 31 t05630 t01998)))
(.left false 125000000000000000000000000
(.stop 31 t05631 t01998)
(.stop 31 t05632 t01998)))
(.left true 2681884765625000000000000000
(.left false 375000000000000000000000000
(.left true 2384185791015625000000000000
(.left false 312500000000000000000000000
(.stop 31 t05633 t01998)
(.stop 31 t05634 t01998))
(.stop 31 t05635 t01998))
(.left true 2384185791015625000000000000
(.left false 437500000000000000000000000
(.stop 31 t05636 t01998)
(.stop 47 t05637 t01998))
(.stop 31 t05638 t01998)))
(.left false 375000000000000000000000000
(.left true 3003387451171875000000000000
(.stop 23 t05639 t01998)
(.stop 23 t05640 t01998))
(.left true 3003387451171875000000000000
(.stop 23 t05641 t01998)
(.stop 23 t05642 t01998)))))
(.left false 250000000000000000000000000
(.left true 4119873046875000000000000000
(.left false 125000000000000000000000000
(.stop 23 t05643 t01998)
(.stop 23 t05644 t01998))
(.stop 31 t05645 t01998))
(.left true 4119873046875000000000000000
(.left false 375000000000000000000000000
(.stop 23 t05646 t01998)
(.stop 23 t05647 t01998))
(.left false 375000000000000000000000000
(.stop 23 t05648 t01998)
(.stop 23 t05649 t01998)))))))
(.left true 625000000000000000000000000
(.left false 750000000000000000000000000
(.left true 78125000000000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.right false 41500000000000000000000000
(.stop 63 t05650 t05651)
(.stop 63 t05650 t05652))
(.right true 23203125000000000000000000
(.stop 63 t05650 t01962)
(.stop 63 t05650 t01963)))
(.right true 6875000000000000000000000
(.stop 63 t05650 t01964)
(.right true 23203125000000000000000000
(.right false 124500000000000000000000000
(.stop 63 t05650 t02008)
(.stop 63 t05650 t02009))
(.stop 63 t05650 t01966))))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05650 t01972)
(.right true 23203125000000000000000000
(.stop 63 t05650 t01973)
(.stop 63 t05650 t01974)))
(.right true 6875000000000000000000000
(.stop 63 t05650 t01981)
(.right true 23203125000000000000000000
(.stop 95 t05650 t01982)
(.stop 95 t05650 t01983)))))
(.left true 263671875000000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.left false 625000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t05653 t01957)
(.left true 152587890625000000000000000
(.stop 63 t05654 t01960)
(.stop 63 t05655 t01960)))
(.right true 6875000000000000000000000
(.stop 63 t05656 t01957)
(.right true 23203125000000000000000000
(.stop 63 t05656 t01962)
(.stop 63 t05656 t01963))))
(.left false 625000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t05653 t01964)
(.right true 23203125000000000000000000
(.left true 152587890625000000000000000
(.stop 63 t05654 t01965)
(.stop 63 t05655 t01965))
(.stop 63 t05653 t01966)))
(.right true 6875000000000000000000000
(.stop 63 t05656 t01964)
(.right true 23203125000000000000000000
(.stop 63 t05656 t01965)
(.stop 63 t05656 t01966)))))
(.right false 249000000000000000000000000
(.left false 625000000000000000000000000
(.left true 152587890625000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05654 t01972)
(.stop 63 t05654 t01979))
(.stop 63 t05655 t01976))
(.right true 6875000000000000000000000
(.stop 63 t05656 t01972)
(.left true 152587890625000000000000000
(.stop 63 t05657 t01979)
(.stop 63 t05658 t01979))))
(.left false 625000000000000000000000000
(.left true 152587890625000000000000000
(.stop 95 t05654 t01984)
(.stop 63 t05655 t01984))
(.left true 152587890625000000000000000
(.stop 95 t05657 t01984)
(.stop 63 t05658 t01984)))))
(.left false 625000000000000000000000000
(.right false 166000000000000000000000000
(.left true 418701171875000000000000000
(.right false 83000000000000000000000000
(.stop 63 t05659 t02011)
(.stop 63 t05659 t02016))
(.stop 63 t05660 t01989))
(.left true 418701171875000000000000000
(.right false 249000000000000000000000000
(.stop 63 t05659 t01976)
(.stop 63 t05659 t01984))
(.right false 249000000000000000000000000
(.stop 63 t05660 t01976)
(.stop 63 t05660 t01984))))
(.right false 166000000000000000000000000
(.left true 418701171875000000000000000
(.right false 83000000000000000000000000
(.stop 63 t05661 t02011)
(.right true 6875000000000000000000000
(.stop 63 t05661 t01964)
(.stop 63 t05661 t02012)))
(.right false 83000000000000000000000000
(.stop 63 t05662 t02011)
(.stop 63 t05662 t02016)))
(.left true 418701171875000000000000000
(.right false 249000000000000000000000000
(.stop 63 t05661 t01976)
(.stop 63 t05661 t01984))
(.right false 249000000000000000000000000
(.stop 63 t05662 t01976)
(.stop 63 t05662 t01984)))))))
(.left true 78125000000000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05663 t01957)
(.stop 63 t05663 t01960))
(.right true 6875000000000000000000000
(.stop 63 t05663 t01964)
(.right true 23203125000000000000000000
(.stop 63 t05663 t01965)
(.stop 63 t05663 t01966))))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05663 t01972)
(.right true 23203125000000000000000000
(.stop 63 t05663 t01973)
(.stop 63 t05663 t01974)))
(.right true 6875000000000000000000000
(.stop 63 t05663 t01981)
(.right true 23203125000000000000000000
(.stop 63 t05663 t01982)
(.stop 95 t05663 t01983)))))
(.left true 263671875000000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 152587890625000000000000000
(.stop 63 t05664 t01957)
(.stop 63 t05665 t01957))
(.right true 23203125000000000000000000
(.stop 95 t05666 t01962)
(.stop 63 t05666 t01963)))
(.right true 6875000000000000000000000
(.left true 152587890625000000000000000
(.stop 63 t05664 t01964)
(.stop 63 t05665 t01964))
(.right true 23203125000000000000000000
(.left true 152587890625000000000000000
(.stop 63 t05664 t01965)
(.stop 63 t05665 t01965))
(.stop 95 t05666 t01966))))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t05666 t01972)
(.right true 23203125000000000000000000
(.left true 152587890625000000000000000
(.stop 63 t05664 t01973)
(.stop 63 t05665 t01973))
(.left true 152587890625000000000000000
(.stop 63 t05664 t01974)
(.stop 63 t05665 t01974))))
(.left true 152587890625000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05664 t01981)
(.stop 95 t05664 t01985))
(.right true 6875000000000000000000000
(.stop 63 t05665 t01981)
(.right true 23203125000000000000000000
(.stop 63 t05665 t01982)
(.stop 63 t05665 t01983))))))
(.right false 166000000000000000000000000
(.left true 418701171875000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t05667 t01957)
(.left false 875000000000000000000000000
(.stop 63 t05668 t01960)
(.stop 63 t05669 t01960)))
(.right true 6875000000000000000000000
(.stop 95 t05667 t01964)
(.left false 875000000000000000000000000
(.stop 63 t05668 t02012)
(.stop 63 t05669 t02012))))
(.left false 875000000000000000000000000
(.right false 83000000000000000000000000
(.stop 63 t05670 t02011)
(.right true 6875000000000000000000000
(.stop 63 t05670 t01964)
(.stop 63 t05670 t02012)))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05671 t01957)
(.stop 63 t05671 t01960))
(.right true 6875000000000000000000000
(.stop 63 t05671 t01964)
(.stop 63 t05671 t02012)))))
(.left true 418701171875000000000000000
(.right false 249000000000000000000000000
(.left false 875000000000000000000000000
(.stop 63 t05668 t01976)
(.stop 63 t05669 t01976))
(.left false 875000000000000000000000000
(.stop 63 t05668 t01984)
(.stop 63 t05669 t01984)))
(.left false 875000000000000000000000000
(.right false 249000000000000000000000000
(.stop 63 t05670 t01976)
(.stop 63 t05670 t01984))
(.right false 249000000000000000000000000
(.stop 63 t05671 t01976)
(.stop 63 t05671 t01984))))))))
(.left false 750000000000000000000000000
(.left true 2109375000000000000000000000
(.left true 1220703125000000000000000000
(.left false 625000000000000000000000000
(.left true 889892578125000000000000000
(.right false 166000000000000000000000000
(.left true 749664306640625000000000000
(.stop 63 t05672 t01989)
(.stop 63 t05673 t01989))
(.left true 749664306640625000000000000
(.stop 63 t05672 t01991)
(.stop 63 t05673 t01991)))
(.left true 1046600341796875000000000000
(.left false 562500000000000000000000000
(.stop 63 t05674 t01998)
(.stop 63 t05675 t01998))
(.left false 562500000000000000000000000
(.right false 166000000000000000000000000
(.stop 63 t05676 t01989)
(.stop 63 t05676 t01991))
(.right false 166000000000000000000000000
(.stop 63 t05677 t01989)
(.stop 63 t05677 t01991)))))
(.left true 889892578125000000000000000
(.right false 166000000000000000000000000
(.left true 749664306640625000000000000
(.stop 63 t05678 t01989)
(.stop 63 t05679 t01989))
(.left true 749664306640625000000000000
(.stop 63 t05678 t01991)
(.stop 63 t05679 t01991)))
(.left true 1046600341796875000000000000
(.right false 166000000000000000000000000
(.stop 95 t05680 t01989)
(.stop 95 t05680 t01991))
(.right false 166000000000000000000000000
(.left false 687500000000000000000000000
(.stop 63 t05681 t01989)
(.stop 63 t05682 t01989))
(.left false 687500000000000000000000000
(.stop 63 t05681 t01991)
(.stop 63 t05682 t01991))))))
(.left false 625000000000000000000000000
(.left true 1624755859375000000000000000
(.left true 1413116455078125000000000000
(.left false 562500000000000000000000000
(.right false 166000000000000000000000000
(.left true 1314563751220703125000000000
(.stop 63 t05683 t01989)
(.left false 531250000000000000000000000
(.stop 95 t05684 t01989)
(.stop 63 t05685 t01989)))
(.left true 1314563751220703125000000000
(.stop 63 t05683 t01991)
(.left false 531250000000000000000000000
(.stop 95 t05684 t01991)
(.stop 95 t05685 t01991))))
(.right false 166000000000000000000000000
(.left true 1314563751220703125000000000
(.stop 63 t05686 t01989)
(.left false 593750000000000000000000000
(.stop 63 t05687 t01989)
(.stop 63 t05688 t01989)))
(.left true 1314563751220703125000000000
(.stop 63 t05686 t01991)
(.left false 593750000000000000000000000
(.stop 63 t05687 t01991)
(.stop 63 t05688 t01991)))))
(.left false 562500000000000000000000000
(.left true 1516475677490234375000000000
(.right false 166000000000000000000000000
(.left false 531250000000000000000000000
(.left true 1464188098907470703125000000
(.stop 95 t05689 t01989)
(.left false 515625000000000000000000000
(.right false 83000000000000000000000000
(.stop 63 t05690 t02011)
(.stop 95 t05690 t02016))
(.stop 95 t05691 t01989)))
(.left true 1464188098907470703125000000
(.stop 63 t05692 t01989)
(.right false 83000000000000000000000000
(.stop 95 t05693 t02011)
(.stop 95 t05693 t02016))))
(.left false 531250000000000000000000000
(.left true 1464188098907470703125000000
(.stop 95 t05689 t01991)
(.right false 249000000000000000000000000
(.left false 515625000000000000000000000
(.stop 95 t05690 t01976)
(.stop 63 t05691 t01976))
(.left false 515625000000000000000000000
(.stop 95 t05690 t01984)
(.stop 63 t05691 t01984))))
(.left true 1464188098907470703125000000
(.stop 95 t05692 t01991)
(.right false 249000000000000000000000000
(.stop 95 t05693 t01976)
(.stop 95 t05693 t01984)))))
(.right false 166000000000000000000000000
(.left false 531250000000000000000000000
(.left true 1569993495941162109375000000
(.left false 515625000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05694 t01957)
(.stop 47 t05694 t01960))
(.right true 6875000000000000000000000
(.stop 63 t05694 t01964)
(.stop 47 t05694 t02012)))
(.right false 83000000000000000000000000
(.stop 95 t05695 t02011)
(.stop 95 t05695 t02016)))
(.left false 515625000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05696 t01957)
(.stop 47 t05696 t01960))
(.right true 6875000000000000000000000
(.stop 63 t05696 t01964)
(.stop 47 t05696 t02012)))
(.right false 83000000000000000000000000
(.stop 127 t05697 t02011)
(.right true 6875000000000000000000000
(.stop 63 t05697 t01964)
(.stop 47 t05697 t02012)))))
(.left true 1569993495941162109375000000
(.left false 546875000000000000000000000
(.right false 83000000000000000000000000
(.stop 95 t05698 t02011)
(.stop 95 t05698 t02016))
(.stop 127 t05699 t01989))
(.left false 546875000000000000000000000
(.right false 83000000000000000000000000
(.stop 95 t05700 t02011)
(.stop 95 t05700 t02016))
(.right false 83000000000000000000000000
(.stop 95 t05701 t02011)
(.stop 95 t05701 t02016)))))
(.left false 531250000000000000000000000
(.left true 1569993495941162109375000000
(.right false 249000000000000000000000000
(.left false 515625000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05694 t01972)
(.stop 47 t05694 t01979))
(.stop 95 t05695 t01976))
(.left false 515625000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05694 t01981)
(.stop 47 t05694 t01985))
(.stop 95 t05695 t01984)))
(.right false 249000000000000000000000000
(.left false 515625000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05696 t01972)
(.stop 47 t05696 t01979))
(.right true 6875000000000000000000000
(.stop 63 t05697 t01972)
(.stop 47 t05697 t01979)))
(.left false 515625000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05696 t01981)
(.stop 47 t05696 t01985))
(.right true 6875000000000000000000000
(.stop 63 t05697 t01981)
(.stop 47 t05697 t01985)))))
(.left true 1569993495941162109375000000
(.right false 249000000000000000000000000
(.left false 546875000000000000000000000
(.stop 95 t05698 t01976)
(.stop 95 t05699 t01976))
(.left false 546875000000000000000000000
(.stop 95 t05698 t01984)
(.stop 95 t05699 t01984)))
(.right false 249000000000000000000000000
(.left false 546875000000000000000000000
(.stop 95 t05700 t01976)
(.stop 95 t05701 t01976))
(.left false 546875000000000000000000000
(.stop 95 t05700 t01984)
(.stop 95 t05701 t01984)))))))
(.left true 1516475677490234375000000000
(.right false 166000000000000000000000000
(.left false 593750000000000000000000000
(.left true 1464188098907470703125000000
(.stop 63 t05702 t01989)
(.stop 95 t05703 t01989))
(.left true 1464188098907470703125000000
(.stop 63 t05704 t01989)
(.stop 95 t05705 t01989)))
(.left false 593750000000000000000000000
(.left true 1464188098907470703125000000
(.stop 63 t05702 t01991)
(.stop 127 t05703 t01991))
(.left true 1464188098907470703125000000
(.stop 63 t05704 t01991)
(.stop 95 t05705 t01991))))
(.right false 166000000000000000000000000
(.left false 593750000000000000000000000
(.left true 1569993495941162109375000000
(.right false 83000000000000000000000000
(.stop 95 t05706 t02011)
(.stop 95 t05706 t02016))
(.left false 578125000000000000000000000
(.stop 127 t05707 t01989)
(.stop 95 t05708 t01989)))
(.left true 1569993495941162109375000000
(.stop 95 t05709 t01989)
(.left false 609375000000000000000000000
(.stop 95 t05710 t01989)
(.stop 95 t05711 t01989))))
(.left false 593750000000000000000000000
(.left true 1569993495941162109375000000
(.right false 249000000000000000000000000
(.stop 95 t05706 t01976)
(.stop 95 t05706 t01984))
(.right false 249000000000000000000000000
(.left false 578125000000000000000000000
(.stop 95 t05707 t01976)
(.stop 95 t05708 t01976))
(.left false 578125000000000000000000000
(.stop 95 t05707 t01984)
(.stop 95 t05708 t01984))))
(.left true 1569993495941162109375000000
(.right false 249000000000000000000000000
(.stop 95 t05709 t01976)
(.stop 95 t05709 t01984))
(.right false 249000000000000000000000000
(.stop 95 t05712 t01976)
(.stop 95 t05712 t01984))))))))
(.left true 1856536865234375000000000000
(.left false 562500000000000000000000000
(.left true 1738071441650390625000000000
(.left false 531250000000000000000000000
(.right false 166000000000000000000000000
(.left true 1680777072906494140625000000
(.left false 515625000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05713 t01957)
(.stop 47 t05713 t01960))
(.right true 6875000000000000000000000
(.stop 63 t05713 t01964)
(.stop 47 t05713 t02012)))
(.right false 83000000000000000000000000
(.stop 95 t05714 t02011)
(.right true 6875000000000000000000000
(.stop 63 t05714 t01964)
(.stop 47 t05714 t02012))))
(.left false 515625000000000000000000000
(.right false 83000000000000000000000000
(.stop 63 t05715 t02011)
(.stop 63 t05715 t02016))
(.stop 159 t05716 t01989)))
(.left true 1680777072906494140625000000
(.left false 515625000000000000000000000
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05713 t01972)
(.stop 47 t05713 t01979))
(.right true 6875000000000000000000000
(.stop 63 t05713 t01981)
(.stop 47 t05713 t01985)))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05714 t01972)
(.stop 47 t05714 t01979))
(.right true 6875000000000000000000000
(.stop 63 t05714 t01981)
(.stop 47 t05714 t01985))))
(.left false 515625000000000000000000000
(.right false 249000000000000000000000000
(.stop 63 t05715 t01976)
(.stop 63 t05715 t01984))
(.right false 249000000000000000000000000
(.stop 63 t05716 t01976)
(.stop 63 t05716 t01984)))))
(.right false 166000000000000000000000000
(.left true 1680777072906494140625000000
(.left false 546875000000000000000000000
(.right false 83000000000000000000000000
(.stop 95 t05717 t02011)
(.stop 95 t05717 t02016))
(.right false 83000000000000000000000000
(.stop 95 t05718 t02011)
(.stop 95 t05718 t02016)))
(.left false 546875000000000000000000000
(.stop 95 t05719 t01989)
(.stop 95 t05720 t01989)))
(.left true 1680777072906494140625000000
(.left false 546875000000000000000000000
(.right false 249000000000000000000000000
(.stop 95 t05717 t01976)
(.stop 95 t05717 t01984))
(.right false 249000000000000000000000000
(.stop 95 t05718 t01976)
(.stop 95 t05718 t01984)))
(.left false 546875000000000000000000000
(.right false 249000000000000000000000000
(.stop 63 t05719 t01976)
(.stop 63 t05719 t01984))
(.right false 249000000000000000000000000
(.stop 63 t05720 t01976)
(.stop 63 t05720 t01984))))))
(.left false 531250000000000000000000000
(.right false 166000000000000000000000000
(.left true 1796653270721435546875000000
(.stop 63 t05721 t01989)
(.stop 47 t05722 t01989))
(.left true 1796653270721435546875000000
(.stop 95 t05721 t01991)
(.stop 47 t05722 t01991)))
(.right false 166000000000000000000000000
(.left true 1796653270721435546875000000
(.stop 63 t05723 t01989)
(.stop 47 t05724 t01989))
(.left true 1796653270721435546875000000
(.stop 95 t05723 t01991)
(.stop 47 t05724 t01991)))))
(.left true 1738071441650390625000000000
(.left false 593750000000000000000000000
(.right false 166000000000000000000000000
(.left true 1680777072906494140625000000
(.left false 578125000000000000000000000
(.stop 95 t05725 t01989)
(.stop 95 t05726 t01989))
(.left false 578125000000000000000000000
(.stop 95 t05727 t01989)
(.stop 63 t05728 t01989)))
(.left true 1680777072906494140625000000
(.right false 249000000000000000000000000
(.left false 578125000000000000000000000
(.stop 95 t05725 t01976)
(.stop 63 t05726 t01976))
(.left false 578125000000000000000000000
(.stop 63 t05725 t01984)
(.stop 63 t05726 t01984)))
(.left false 578125000000000000000000000
(.stop 95 t05727 t01991)
(.stop 95 t05728 t01991))))
(.right false 166000000000000000000000000
(.left true 1680777072906494140625000000
(.left false 609375000000000000000000000
(.stop 95 t05729 t01989)
(.stop 63 t05730 t01989))
(.stop 95 t05731 t01989))
(.left true 1680777072906494140625000000
(.right false 249000000000000000000000000
(.stop 95 t05732 t01976)
(.stop 95 t05732 t01984))
(.left false 609375000000000000000000000
(.stop 95 t05733 t01991)
(.stop 63 t05734 t01991)))))
(.left false 593750000000000000000000000
(.right false 166000000000000000000000000
(.left true 1796653270721435546875000000
(.stop 63 t05735 t01989)
(.stop 47 t05736 t01989))
(.left true 1796653270721435546875000000
(.stop 95 t05735 t01991)
(.stop 63 t05736 t01991)))
(.right false 166000000000000000000000000
(.left true 1796653270721435546875000000
(.stop 63 t05737 t01989)
(.stop 63 t05738 t01989))
(.left true 1796653270721435546875000000
(.stop 95 t05737 t01991)
(.stop 63 t05738 t01991))))))
(.left false 562500000000000000000000000
(.left true 1980266571044921875000000000
(.left false 531250000000000000000000000
(.stop 63 t05739 t01998)
(.stop 63 t05740 t01998))
(.stop 47 t05741 t01998))
(.left true 1980266571044921875000000000
(.left false 593750000000000000000000000
(.stop 95 t05742 t01998)
(.stop 95 t05743 t01998))
(.stop 47 t05744 t01998)))))
(.left true 1624755859375000000000000000
(.left true 1413116455078125000000000000
(.left false 687500000000000000000000000
(.right false 166000000000000000000000000
(.left true 1314563751220703125000000000
(.stop 63 t05745 t01989)
(.stop 95 t05746 t01989))
(.left true 1314563751220703125000000000
(.stop 63 t05745 t01991)
(.stop 127 t05746 t01991)))
(.right false 166000000000000000000000000
(.left true 1314563751220703125000000000
(.stop 63 t05747 t01989)
(.stop 95 t05748 t01989))
(.left true 1314563751220703125000000000
(.stop 63 t05747 t01991)
(.stop 95 t05748 t01991))))
(.left false 687500000000000000000000000
(.left true 1516475677490234375000000000
(.right false 166000000000000000000000000
(.left false 656250000000000000000000000
(.stop 95 t05749 t01989)
(.stop 95 t05750 t01989))
(.left false 656250000000000000000000000
(.stop 127 t05749 t01991)
(.stop 95 t05750 t01991)))
(.right false 166000000000000000000000000
(.left false 656250000000000000000000000
(.left true 1569993495941162109375000000
(.stop 95 t05751 t01989)
(.stop 95 t05752 t01989))
(.left true 1569993495941162109375000000
(.stop 95 t05753 t01989)
(.stop 95 t05754 t01989)))
(.left false 656250000000000000000000000
(.left true 1569993495941162109375000000
(.stop 95 t05751 t01991)
(.stop 95 t05752 t01991))
(.left true 1569993495941162109375000000
(.stop 95 t05753 t01991)
(.stop 95 t05754 t01991)))))
(.right false 166000000000000000000000000
(.left true 1516475677490234375000000000
(.left false 718750000000000000000000000
(.stop 95 t05755 t01989)
(.stop 63 t05756 t01989))
(.left false 718750000000000000000000000
(.stop 95 t05757 t01989)
(.stop 95 t05758 t01989)))
(.left true 1516475677490234375000000000
(.left false 718750000000000000000000000
(.stop 95 t05755 t01991)
(.stop 95 t05756 t01991))
(.left false 718750000000000000000000000
(.stop 127 t05757 t01991)
(.stop 95 t05758 t01991))))))
(.left true 1856536865234375000000000000
(.left false 687500000000000000000000000
(.left true 1738071441650390625000000000
(.right false 166000000000000000000000000
(.left false 656250000000000000000000000
(.left true 1680777072906494140625000000
(.stop 95 t05759 t01989)
(.stop 95 t05760 t01989))
(.stop 127 t05761 t01989))
(.left false 656250000000000000000000000
(.left true 1680777072906494140625000000
(.stop 95 t05759 t01991)
(.stop 95 t05760 t01991))
(.left true 1680777072906494140625000000
(.stop 95 t05762 t01991)
(.stop 95 t05763 t01991))))
(.left false 656250000000000000000000000
(.right false 166000000000000000000000000
(.left true 1796653270721435546875000000
(.stop 63 t05764 t01989)
(.stop 63 t05765 t01989))
(.left true 1796653270721435546875000000
(.stop 63 t05764 t01991)
(.stop 63 t05765 t01991)))
(.right false 166000000000000000000000000
(.stop 95 t05766 t01989)
(.left true 1796653270721435546875000000
(.stop 63 t05767 t01991)
(.stop 63 t05768 t01991)))))
(.left true 1738071441650390625000000000
(.right false 166000000000000000000000000
(.left false 718750000000000000000000000
(.stop 95 t05769 t01989)
(.stop 95 t05770 t01989))
(.left false 718750000000000000000000000
(.stop 95 t05769 t01991)
(.stop 95 t05770 t01991)))
(.left false 718750000000000000000000000
(.right false 166000000000000000000000000
(.stop 95 t05771 t01989)
(.stop 95 t05771 t01991))
(.right false 166000000000000000000000000
(.stop 63 t05772 t01989)
(.stop 95 t05772 t01991)))))
(.left false 687500000000000000000000000
(.left true 1980266571044921875000000000
(.left false 656250000000000000000000000
(.stop 95 t05773 t01998)
(.stop 95 t05774 t01998))
(.stop 63 t05775 t01998))
(.left true 1980266571044921875000000000
(.left false 718750000000000000000000000
(.stop 95 t05776 t01998)
(.stop 95 t05777 t01998))
(.stop 95 t05778 t01998)))))))
(.left true 3349609375000000000000000000
(.left false 625000000000000000000000000
(.left true 2681884765625000000000000000
(.left true 2384185791015625000000000000
(.left false 562500000000000000000000000
(.stop 47 t05779 t01998)
(.stop 47 t05780 t01998))
(.left false 562500000000000000000000000
(.stop 31 t05781 t01998)
(.stop 31 t05782 t01998)))
(.left true 3003387451171875000000000000
(.stop 31 t05783 t01998)
(.stop 23 t05784 t01998)))
(.left true 2681884765625000000000000000
(.left true 2384185791015625000000000000
(.left false 687500000000000000000000000
(.stop 95 t05785 t01998)
(.left true 2243976593017578125000000000
(.stop 47 t05786 t01998)
(.stop 31 t05787 t01998)))
(.left false 687500000000000000000000000
(.stop 31 t05788 t01998)
(.stop 31 t05789 t01998)))
(.left true 3003387451171875000000000000
(.stop 31 t05790 t01998)
(.stop 23 t05791 t01998))))
(.left true 4119873046875000000000000000
(.left false 625000000000000000000000000
(.stop 23 t05792 t01998)
(.left true 3721466064453125000000000000
(.stop 23 t05793 t01998)
(.stop 15 t05794 t01998)))
(.left false 625000000000000000000000000
(.stop 23 t05795 t01998)
(.stop 31 t05796 t01998)))))
(.left true 2109375000000000000000000000
(.left true 1220703125000000000000000000
(.left false 875000000000000000000000000
(.left true 889892578125000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.left true 749664306640625000000000000
(.stop 63 t05797 t02011)
(.stop 63 t05798 t02011))
(.left true 749664306640625000000000000
(.stop 63 t05797 t02016)
(.stop 63 t05798 t02016)))
(.right false 249000000000000000000000000
(.left true 749664306640625000000000000
(.stop 63 t05797 t01976)
(.stop 63 t05798 t01976))
(.stop 95 t05799 t01984)))
(.right false 166000000000000000000000000
(.left true 1046600341796875000000000000
(.stop 95 t05800 t01989)
(.left false 812500000000000000000000000
(.stop 63 t05801 t01989)
(.stop 63 t05802 t01989)))
(.left true 1046600341796875000000000000
(.right false 249000000000000000000000000
(.stop 63 t05800 t01976)
(.stop 63 t05800 t01984))
(.left false 812500000000000000000000000
(.stop 63 t05801 t01991)
(.stop 63 t05802 t01991)))))
(.left true 889892578125000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.left true 749664306640625000000000000
(.stop 63 t05803 t02011)
(.stop 63 t05804 t02011))
(.right true 6875000000000000000000000
(.stop 95 t05805 t01964)
(.stop 95 t05805 t02012)))
(.right false 249000000000000000000000000
(.left true 749664306640625000000000000
(.stop 63 t05803 t01976)
(.stop 63 t05804 t01976))
(.stop 95 t05805 t01984)))
(.right false 166000000000000000000000000
(.left true 1046600341796875000000000000
(.stop 63 t05806 t01989)
(.left false 937500000000000000000000000
(.stop 63 t05807 t01989)
(.stop 63 t05808 t01989)))
(.left true 1046600341796875000000000000
(.right false 249000000000000000000000000
(.stop 63 t05806 t01976)
(.stop 63 t05806 t01984))
(.left false 937500000000000000000000000
(.stop 63 t05807 t01991)
(.stop 63 t05808 t01991))))))
(.left false 875000000000000000000000000
(.left true 1624755859375000000000000000
(.left true 1413116455078125000000000000
(.left false 812500000000000000000000000
(.right false 166000000000000000000000000
(.left true 1314563751220703125000000000
(.stop 63 t05809 t01989)
(.stop 95 t05810 t01989))
(.left true 1314563751220703125000000000
(.stop 63 t05809 t01991)
(.stop 95 t05810 t01991)))
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.stop 95 t05811 t02011)
(.stop 95 t05811 t02016))
(.right false 249000000000000000000000000
(.stop 95 t05811 t01976)
(.stop 95 t05811 t01984))))
(.left false 812500000000000000000000000
(.right false 166000000000000000000000000
(.left true 1516475677490234375000000000
(.stop 95 t05812 t01989)
(.left false 781250000000000000000000000
(.stop 95 t05813 t01989)
(.stop 95 t05814 t01989)))
(.left true 1516475677490234375000000000
(.left false 781250000000000000000000000
(.stop 63 t05815 t01991)
(.stop 63 t05816 t01991))
(.left false 781250000000000000000000000
(.stop 95 t05813 t01991)
(.stop 95 t05814 t01991))))
(.right false 166000000000000000000000000
(.left true 1516475677490234375000000000
(.stop 95 t05817 t01989)
(.left false 843750000000000000000000000
(.stop 63 t05818 t01989)
(.stop 63 t05819 t01989)))
(.left true 1516475677490234375000000000
(.stop 95 t05817 t01991)
(.left false 843750000000000000000000000
(.stop 63 t05818 t01991)
(.stop 63 t05819 t01991))))))
(.left true 1856536865234375000000000000
(.left false 812500000000000000000000000
(.left true 1738071441650390625000000000
(.right false 166000000000000000000000000
(.left false 781250000000000000000000000
(.stop 95 t05820 t01989)
(.stop 63 t05821 t01989))
(.left false 781250000000000000000000000
(.stop 95 t05820 t01991)
(.stop 95 t05821 t01991)))
(.right false 166000000000000000000000000
(.left false 781250000000000000000000000
(.stop 63 t05822 t01989)
(.stop 63 t05823 t01989))
(.left false 781250000000000000000000000
(.stop 63 t05822 t01991)
(.stop 63 t05823 t01991))))
(.right false 166000000000000000000000000
(.left true 1738071441650390625000000000
(.left false 843750000000000000000000000
(.stop 63 t05824 t01989)
(.stop 63 t05825 t01989))
(.left false 843750000000000000000000000
(.stop 63 t05826 t01989)
(.stop 63 t05827 t01989)))
(.left true 1738071441650390625000000000
(.left false 843750000000000000000000000
(.stop 63 t05824 t01991)
(.stop 63 t05825 t01991))
(.left false 843750000000000000000000000
(.stop 63 t05826 t01991)
(.stop 63 t05827 t01991)))))
(.left false 812500000000000000000000000
(.left true 1980266571044921875000000000
(.left false 781250000000000000000000000
(.stop 63 t05828 t01998)
(.stop 63 t05829 t01998))
(.stop 95 t05830 t01998))
(.left true 1980266571044921875000000000
(.left false 843750000000000000000000000
(.stop 63 t05831 t01998)
(.stop 63 t05832 t01998))
(.stop 159 t05833 t01998)))))
(.left true 1624755859375000000000000000
(.left true 1413116455078125000000000000
(.right false 166000000000000000000000000
(.left false 937500000000000000000000000
(.right false 83000000000000000000000000
(.stop 95 t05834 t02011)
(.stop 95 t05834 t02016))
(.stop 95 t05835 t01989))
(.left false 937500000000000000000000000
(.right false 249000000000000000000000000
(.stop 95 t05834 t01976)
(.stop 95 t05834 t01984))
(.right false 249000000000000000000000000
(.stop 95 t05835 t01976)
(.stop 95 t05835 t01984))))
(.left false 937500000000000000000000000
(.right false 166000000000000000000000000
(.left true 1516475677490234375000000000
(.stop 95 t05836 t01989)
(.stop 95 t05837 t01989))
(.left true 1516475677490234375000000000
(.stop 95 t05836 t01991)
(.stop 127 t05837 t01991)))
(.right false 166000000000000000000000000
(.left true 1516475677490234375000000000
(.stop 63 t05838 t01989)
(.stop 95 t05839 t01989))
(.left true 1516475677490234375000000000
(.stop 63 t05838 t01991)
(.stop 95 t05839 t01991)))))
(.left false 937500000000000000000000000
(.left true 1856536865234375000000000000
(.right false 166000000000000000000000000
(.left true 1738071441650390625000000000
(.stop 127 t05840 t01989)
(.stop 95 t05841 t01989))
(.left true 1738071441650390625000000000
(.left false 906250000000000000000000000
(.stop 63 t05842 t01991)
(.stop 63 t05843 t01991))
(.stop 95 t05841 t01991)))
(.left true 1980266571044921875000000000
(.right false 166000000000000000000000000
(.stop 95 t05844 t01989)
(.stop 95 t05844 t01991))
(.left false 906250000000000000000000000
(.stop 47 t05845 t01998)
(.stop 47 t05846 t01998))))
(.left true 1856536865234375000000000000
(.right false 166000000000000000000000000
(.left true 1738071441650390625000000000
(.stop 95 t05847 t01989)
(.stop 95 t05848 t01989))
(.left true 1738071441650390625000000000
(.stop 95 t05847 t01991)
(.stop 95 t05848 t01991)))
(.left true 1980266571044921875000000000
(.right false 166000000000000000000000000
(.stop 95 t05849 t01989)
(.stop 95 t05849 t01991))
(.left false 968750000000000000000000000
(.stop 47 t05850 t01998)
(.stop 47 t05851 t01998))))))))
(.left true 3349609375000000000000000000
(.left false 875000000000000000000000000
(.left true 2681884765625000000000000000
(.left true 2384185791015625000000000000
(.left false 812500000000000000000000000
(.left true 2243976593017578125000000000
(.stop 47 t05852 t01998)
(.stop 47 t05853 t01998))
(.left true 2243976593017578125000000000
(.stop 47 t05854 t01998)
(.stop 47 t05855 t01998)))
(.left false 812500000000000000000000000
(.stop 31 t05856 t01998)
(.stop 47 t05857 t01998)))
(.left true 3003387451171875000000000000
(.left false 812500000000000000000000000
(.stop 23 t05858 t01998)
(.stop 31 t05859 t01998))
(.stop 31 t05860 t01998)))
(.left true 2681884765625000000000000000
(.left false 937500000000000000000000000
(.left true 2384185791015625000000000000
(.left true 2243976593017578125000000000
(.stop 47 t05861 t01998)
(.stop 47 t05862 t01998))
(.stop 47 t05863 t01998))
(.left true 2384185791015625000000000000
(.left true 2243976593017578125000000000
(.stop 63 t05864 t01998)
(.stop 47 t05865 t01998))
(.stop 47 t05866 t01998)))
(.left false 937500000000000000000000000
(.left true 3003387451171875000000000000
(.stop 31 t05867 t01998)
(.stop 23 t05868 t01998))
(.left true 3003387451171875000000000000
(.stop 31 t05869 t01998)
(.stop 23 t05870 t01998)))))
(.left false 875000000000000000000000000
(.left true 4119873046875000000000000000
(.left true 3721466064453125000000000000
(.stop 23 t05871 t01998)
(.stop 23 t05872 t01998))
(.left true 4545745849609375000000000000
(.stop 15 t05873 t01998)
(.stop 15 t05874 t01998)))
(.left true 4119873046875000000000000000
(.left false 937500000000000000000000000
(.left true 3721466064453125000000000000
(.stop 23 t05875 t01998)
(.stop 15 t05876 t01998))
(.left true 3721466064453125000000000000
(.stop 23 t05877 t01998)
(.stop 15 t05878 t01998)))
(.left false 937500000000000000000000000
(.stop 31 t05879 t01998)
(.left true 4545745849609375000000000000
(.stop 15 t05880 t01998)
(.stop 15 t05881 t01998))))))))))

theorem tree00_ok : Route.test 92 359 55924305879426 tree00 x0 y0 = true := by
  decide +kernel

theorem proved (h : row ∈ pairs) : Packed.Proved (valid_wide row.band) (valid_narrow row.band)
    (pairForm row h) 92 359 row.intermediate := by
  intro i j hi hj
  have ha : i = false := hi.resolve_right (by norm_num [wide,row,Band.L])
  have hb : j = false := hj.resolve_right (by norm_num [narrow,row,Band.L])
  subst i j
  exact Route.sound (gx_ok h) (gy_ok h) x0_ok y0_ok tree00_ok

end Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R015
