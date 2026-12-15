import Subthree.CheckedTree
import Subthree.Sides.Part358
import Subthree.Sides.Part359
import Subthree.Sides.Part360
import Subthree.Sides.Part361
import Subthree.Sides.Part362
import Subthree.Sides.Part363
import Subthree.Sides.Part364
import Subthree.Sides.Part365
import Subthree.Sides.Part366

/-! All 2880 leaves for one intermediate bound. -/
noncomputable section
namespace Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R057
open Curve Tables Kernel

set_option maxHeartbeats 1500000000
set_option maxRecDepth 100000

def row : PairRow := ⟨.b4,11,7,0,85431723,60117235315188⟩
theorem member : row ∈ pairs := by decide +kernel
def gx : Grid := ⟨220,92,0,0⟩
def gy : Grid := ⟨140,92,0,0⟩

lemma gx_ok (h : row ∈ pairs) : gx.Matches (pairForm row h) 92 false := by
  norm_num [Grid.Matches,Grid.param,Grid.offset,gx,pairForm,row,PairRow.s,PairRow.t,PairRow.z]

def x0 : Box := ⟨0,285000000000000000000000000,0,5000000000000000000000000000,0,1000000000000000000000000000,false⟩
lemma x0_ok : x0.Matches ((valid_wide row.band).initial false) := by
  constructor <;> norm_num [x0,Cells.Valid.initial,wide,row,Band.L,val,D]

def x1 : Box := ⟨285000000000000000000000000,0,0,285000000000000000000000000,0,1000000000000000000000000000,true⟩
lemma x1_ok : x1.Matches ((valid_wide row.band).initial true) := by
  constructor <;> norm_num [x1,Cells.Valid.initial,wide,row,Band.L,val,D]

lemma gy_ok (h : row ∈ pairs) : gy.Matches (pairForm row h) 92 true := by
  norm_num [Grid.Matches,Grid.param,Grid.offset,gy,pairForm,row,PairRow.s,PairRow.t,PairRow.z]

def y0 : Box := ⟨0,285000000000000000000000000,0,340000000000000000000000000,0,825000000000000000000000000,false⟩
lemma y0_ok : y0.Matches ((valid_narrow row.band).initial false) := by
  constructor <;> norm_num [y0,Cells.Valid.initial,narrow,row,Band.L,Band.U,Band.cap,val,D]

def y1 : Box := ⟨285000000000000000000000000,0,0,285000000000000000000000000,0,825000000000000000000000000,true⟩
lemma y1_ok : y1.Matches ((valid_narrow row.band).initial true) := by
  constructor <;> norm_num [y1,Cells.Valid.initial,narrow,row,Band.L,Band.U,Band.cap,val,D]

def t29384 : Card gx false := ⟨Group358.side29384,Group358.side29384_sound⟩
def t29385 : Card gy true := ⟨Group358.side29385,Group358.side29385_sound⟩
def t29386 : Card gy true := ⟨Group358.side29386,Group358.side29386_sound⟩
def t29387 : Card gx false := ⟨Group358.side29387,Group358.side29387_sound⟩
def t29388 : Card gy true := ⟨Group358.side29388,Group358.side29388_sound⟩
def t29389 : Card gx false := ⟨Group358.side29389,Group358.side29389_sound⟩
def t29390 : Card gx false := ⟨Group358.side29390,Group358.side29390_sound⟩
def t29391 : Card gx false := ⟨Group358.side29391,Group358.side29391_sound⟩
def t29392 : Card gy true := ⟨Group358.side29392,Group358.side29392_sound⟩
def t29393 : Card gy true := ⟨Group358.side29393,Group358.side29393_sound⟩
def t29394 : Card gx false := ⟨Group358.side29394,Group358.side29394_sound⟩
def t29395 : Card gx false := ⟨Group358.side29395,Group358.side29395_sound⟩
def t29396 : Card gy true := ⟨Group358.side29396,Group358.side29396_sound⟩
def t29397 : Card gy true := ⟨Group358.side29397,Group358.side29397_sound⟩
def t29398 : Card gy true := ⟨Group358.side29398,Group358.side29398_sound⟩
def t29399 : Card gy true := ⟨Group358.side29399,Group358.side29399_sound⟩
def t29400 : Card gx false := ⟨Group358.side29400,Group358.side29400_sound⟩
def t29401 : Card gx false := ⟨Group358.side29401,Group358.side29401_sound⟩
def t29402 : Card gy true := ⟨Group358.side29402,Group358.side29402_sound⟩
def t29403 : Card gy true := ⟨Group358.side29403,Group358.side29403_sound⟩
def t29404 : Card gy true := ⟨Group358.side29404,Group358.side29404_sound⟩
def t29405 : Card gy true := ⟨Group358.side29405,Group358.side29405_sound⟩
def t29406 : Card gy true := ⟨Group358.side29406,Group358.side29406_sound⟩
def t29407 : Card gy true := ⟨Group358.side29407,Group358.side29407_sound⟩
def t29408 : Card gy true := ⟨Group358.side29408,Group358.side29408_sound⟩
def t29409 : Card gy true := ⟨Group358.side29409,Group358.side29409_sound⟩
def t29410 : Card gy true := ⟨Group358.side29410,Group358.side29410_sound⟩
def t29411 : Card gy true := ⟨Group358.side29411,Group358.side29411_sound⟩
def t29412 : Card gy true := ⟨Group358.side29412,Group358.side29412_sound⟩
def t29413 : Card gx false := ⟨Group358.side29413,Group358.side29413_sound⟩
def t29414 : Card gy true := ⟨Group358.side29414,Group358.side29414_sound⟩
def t29415 : Card gy true := ⟨Group358.side29415,Group358.side29415_sound⟩
def t29416 : Card gx false := ⟨Group358.side29416,Group358.side29416_sound⟩
def t29417 : Card gx false := ⟨Group358.side29417,Group358.side29417_sound⟩
def t29418 : Card gx false := ⟨Group358.side29418,Group358.side29418_sound⟩
def t29419 : Card gx false := ⟨Group358.side29419,Group358.side29419_sound⟩
def t29420 : Card gx false := ⟨Group358.side29420,Group358.side29420_sound⟩
def t29421 : Card gx false := ⟨Group358.side29421,Group358.side29421_sound⟩
def t29422 : Card gx false := ⟨Group358.side29422,Group358.side29422_sound⟩
def t29423 : Card gx false := ⟨Group358.side29423,Group358.side29423_sound⟩
def t29424 : Card gx false := ⟨Group358.side29424,Group358.side29424_sound⟩
def t29425 : Card gx false := ⟨Group358.side29425,Group358.side29425_sound⟩
def t29426 : Card gx false := ⟨Group358.side29426,Group358.side29426_sound⟩
def t29427 : Card gy true := ⟨Group358.side29427,Group358.side29427_sound⟩
def t29428 : Card gy true := ⟨Group358.side29428,Group358.side29428_sound⟩
def t29429 : Card gy true := ⟨Group358.side29429,Group358.side29429_sound⟩
def t29430 : Card gy true := ⟨Group358.side29430,Group358.side29430_sound⟩
def t29431 : Card gy true := ⟨Group358.side29431,Group358.side29431_sound⟩
def t29432 : Card gy true := ⟨Group358.side29432,Group358.side29432_sound⟩
def t29433 : Card gy true := ⟨Group358.side29433,Group358.side29433_sound⟩
def t29434 : Card gy true := ⟨Group358.side29434,Group358.side29434_sound⟩
def t29435 : Card gy true := ⟨Group358.side29435,Group358.side29435_sound⟩
def t29436 : Card gy true := ⟨Group358.side29436,Group358.side29436_sound⟩
def t29437 : Card gx false := ⟨Group358.side29437,Group358.side29437_sound⟩
def t29438 : Card gx false := ⟨Group358.side29438,Group358.side29438_sound⟩
def t29439 : Card gx false := ⟨Group358.side29439,Group358.side29439_sound⟩
def t29440 : Card gy true := ⟨Group358.side29440,Group358.side29440_sound⟩
def t29441 : Card gy true := ⟨Group358.side29441,Group358.side29441_sound⟩
def t29442 : Card gx false := ⟨Group358.side29442,Group358.side29442_sound⟩
def t29443 : Card gx false := ⟨Group358.side29443,Group358.side29443_sound⟩
def t29444 : Card gx false := ⟨Group358.side29444,Group358.side29444_sound⟩
def t29445 : Card gy true := ⟨Group358.side29445,Group358.side29445_sound⟩
def t29446 : Card gx false := ⟨Group358.side29446,Group358.side29446_sound⟩
def t29447 : Card gx false := ⟨Group358.side29447,Group358.side29447_sound⟩
def t29448 : Card gx false := ⟨Group358.side29448,Group358.side29448_sound⟩
def t29449 : Card gx false := ⟨Group358.side29449,Group358.side29449_sound⟩
def t29450 : Card gy true := ⟨Group358.side29450,Group358.side29450_sound⟩
def t29451 : Card gy true := ⟨Group358.side29451,Group358.side29451_sound⟩
def t29452 : Card gy true := ⟨Group358.side29452,Group358.side29452_sound⟩
def t29453 : Card gy true := ⟨Group358.side29453,Group358.side29453_sound⟩
def t29454 : Card gy true := ⟨Group358.side29454,Group358.side29454_sound⟩
def t29455 : Card gx false := ⟨Group358.side29455,Group358.side29455_sound⟩
def t29456 : Card gx false := ⟨Group358.side29456,Group358.side29456_sound⟩
def t29457 : Card gy true := ⟨Group358.side29457,Group358.side29457_sound⟩
def t29458 : Card gy true := ⟨Group358.side29458,Group358.side29458_sound⟩
def t29459 : Card gx false := ⟨Group358.side29459,Group358.side29459_sound⟩
def t29460 : Card gy true := ⟨Group358.side29460,Group358.side29460_sound⟩
def t29461 : Card gx false := ⟨Group358.side29461,Group358.side29461_sound⟩
def t29462 : Card gy true := ⟨Group358.side29462,Group358.side29462_sound⟩
def t29463 : Card gx false := ⟨Group358.side29463,Group358.side29463_sound⟩
def t29464 : Card gx false := ⟨Group358.side29464,Group358.side29464_sound⟩
def t29465 : Card gy true := ⟨Group358.side29465,Group358.side29465_sound⟩
def t29466 : Card gx false := ⟨Group358.side29466,Group358.side29466_sound⟩
def t29467 : Card gx false := ⟨Group358.side29467,Group358.side29467_sound⟩
def t29468 : Card gx false := ⟨Group358.side29468,Group358.side29468_sound⟩
def t29469 : Card gx false := ⟨Group358.side29469,Group358.side29469_sound⟩
def t29470 : Card gy true := ⟨Group358.side29470,Group358.side29470_sound⟩
def t29471 : Card gx false := ⟨Group359.side29471,Group359.side29471_sound⟩
def t29472 : Card gy true := ⟨Group359.side29472,Group359.side29472_sound⟩
def t29473 : Card gx false := ⟨Group359.side29473,Group359.side29473_sound⟩
def t29474 : Card gy true := ⟨Group359.side29474,Group359.side29474_sound⟩
def t29475 : Card gx false := ⟨Group359.side29475,Group359.side29475_sound⟩
def t29476 : Card gy true := ⟨Group359.side29476,Group359.side29476_sound⟩
def t29477 : Card gy true := ⟨Group359.side29477,Group359.side29477_sound⟩
def t29478 : Card gx false := ⟨Group359.side29478,Group359.side29478_sound⟩
def t29479 : Card gx false := ⟨Group359.side29479,Group359.side29479_sound⟩
def t29480 : Card gx false := ⟨Group359.side29480,Group359.side29480_sound⟩
def t29481 : Card gx false := ⟨Group359.side29481,Group359.side29481_sound⟩
def t29482 : Card gx false := ⟨Group359.side29482,Group359.side29482_sound⟩
def t29483 : Card gx false := ⟨Group359.side29483,Group359.side29483_sound⟩
def t29484 : Card gx false := ⟨Group359.side29484,Group359.side29484_sound⟩
def t29485 : Card gx false := ⟨Group359.side29485,Group359.side29485_sound⟩
def t29486 : Card gx false := ⟨Group359.side29486,Group359.side29486_sound⟩
def t29487 : Card gx false := ⟨Group359.side29487,Group359.side29487_sound⟩
def t29488 : Card gx false := ⟨Group359.side29488,Group359.side29488_sound⟩
def t29489 : Card gy true := ⟨Group359.side29489,Group359.side29489_sound⟩
def t29490 : Card gy true := ⟨Group359.side29490,Group359.side29490_sound⟩
def t29491 : Card gx false := ⟨Group359.side29491,Group359.side29491_sound⟩
def t29492 : Card gy true := ⟨Group359.side29492,Group359.side29492_sound⟩
def t29493 : Card gx false := ⟨Group359.side29493,Group359.side29493_sound⟩
def t29494 : Card gy true := ⟨Group359.side29494,Group359.side29494_sound⟩
def t29495 : Card gy true := ⟨Group359.side29495,Group359.side29495_sound⟩
def t29496 : Card gx false := ⟨Group359.side29496,Group359.side29496_sound⟩
def t29497 : Card gx false := ⟨Group359.side29497,Group359.side29497_sound⟩
def t29498 : Card gx false := ⟨Group359.side29498,Group359.side29498_sound⟩
def t29499 : Card gx false := ⟨Group359.side29499,Group359.side29499_sound⟩
def t29500 : Card gx false := ⟨Group359.side29500,Group359.side29500_sound⟩
def t29501 : Card gx false := ⟨Group359.side29501,Group359.side29501_sound⟩
def t29502 : Card gx false := ⟨Group359.side29502,Group359.side29502_sound⟩
def t29503 : Card gx false := ⟨Group359.side29503,Group359.side29503_sound⟩
def t29504 : Card gy true := ⟨Group359.side29504,Group359.side29504_sound⟩
def t29505 : Card gx false := ⟨Group359.side29505,Group359.side29505_sound⟩
def t29506 : Card gx false := ⟨Group359.side29506,Group359.side29506_sound⟩
def t29507 : Card gx false := ⟨Group359.side29507,Group359.side29507_sound⟩
def t29508 : Card gx false := ⟨Group359.side29508,Group359.side29508_sound⟩
def t29509 : Card gx false := ⟨Group359.side29509,Group359.side29509_sound⟩
def t29510 : Card gx false := ⟨Group359.side29510,Group359.side29510_sound⟩
def t29511 : Card gy true := ⟨Group359.side29511,Group359.side29511_sound⟩
def t29512 : Card gy true := ⟨Group359.side29512,Group359.side29512_sound⟩
def t29513 : Card gx false := ⟨Group359.side29513,Group359.side29513_sound⟩
def t29514 : Card gx false := ⟨Group359.side29514,Group359.side29514_sound⟩
def t29515 : Card gx false := ⟨Group359.side29515,Group359.side29515_sound⟩
def t29516 : Card gx false := ⟨Group359.side29516,Group359.side29516_sound⟩
def t29517 : Card gx false := ⟨Group359.side29517,Group359.side29517_sound⟩
def t29518 : Card gx false := ⟨Group359.side29518,Group359.side29518_sound⟩
def t29519 : Card gx false := ⟨Group359.side29519,Group359.side29519_sound⟩
def t29520 : Card gx false := ⟨Group359.side29520,Group359.side29520_sound⟩
def t29521 : Card gx false := ⟨Group359.side29521,Group359.side29521_sound⟩
def t29522 : Card gx false := ⟨Group359.side29522,Group359.side29522_sound⟩
def t29523 : Card gx false := ⟨Group359.side29523,Group359.side29523_sound⟩
def t29524 : Card gy true := ⟨Group359.side29524,Group359.side29524_sound⟩
def t29525 : Card gy true := ⟨Group359.side29525,Group359.side29525_sound⟩
def t29526 : Card gx false := ⟨Group359.side29526,Group359.side29526_sound⟩
def t29527 : Card gx false := ⟨Group359.side29527,Group359.side29527_sound⟩
def t29528 : Card gx false := ⟨Group359.side29528,Group359.side29528_sound⟩
def t29529 : Card gx false := ⟨Group359.side29529,Group359.side29529_sound⟩
def t29530 : Card gx false := ⟨Group359.side29530,Group359.side29530_sound⟩
def t29531 : Card gx false := ⟨Group359.side29531,Group359.side29531_sound⟩
def t29532 : Card gx false := ⟨Group359.side29532,Group359.side29532_sound⟩
def t29533 : Card gx false := ⟨Group359.side29533,Group359.side29533_sound⟩
def t29534 : Card gx false := ⟨Group359.side29534,Group359.side29534_sound⟩
def t29535 : Card gy true := ⟨Group359.side29535,Group359.side29535_sound⟩
def t29536 : Card gy true := ⟨Group359.side29536,Group359.side29536_sound⟩
def t29537 : Card gx false := ⟨Group359.side29537,Group359.side29537_sound⟩
def t29538 : Card gy true := ⟨Group359.side29538,Group359.side29538_sound⟩
def t29539 : Card gy true := ⟨Group359.side29539,Group359.side29539_sound⟩
def t29540 : Card gx false := ⟨Group359.side29540,Group359.side29540_sound⟩
def t29541 : Card gx false := ⟨Group359.side29541,Group359.side29541_sound⟩
def t29542 : Card gx false := ⟨Group359.side29542,Group359.side29542_sound⟩
def t29543 : Card gx false := ⟨Group359.side29543,Group359.side29543_sound⟩
def t29544 : Card gx false := ⟨Group359.side29544,Group359.side29544_sound⟩
def t29545 : Card gy true := ⟨Group359.side29545,Group359.side29545_sound⟩
def t29546 : Card gy true := ⟨Group360.side29546,Group360.side29546_sound⟩
def t29547 : Card gx false := ⟨Group360.side29547,Group360.side29547_sound⟩
def t29548 : Card gx false := ⟨Group360.side29548,Group360.side29548_sound⟩
def t29549 : Card gy true := ⟨Group360.side29549,Group360.side29549_sound⟩
def t29550 : Card gy true := ⟨Group360.side29550,Group360.side29550_sound⟩
def t29551 : Card gx false := ⟨Group360.side29551,Group360.side29551_sound⟩
def t29552 : Card gx false := ⟨Group360.side29552,Group360.side29552_sound⟩
def t29553 : Card gx false := ⟨Group360.side29553,Group360.side29553_sound⟩
def t29554 : Card gx false := ⟨Group360.side29554,Group360.side29554_sound⟩
def t29555 : Card gx false := ⟨Group360.side29555,Group360.side29555_sound⟩
def t29556 : Card gx false := ⟨Group360.side29556,Group360.side29556_sound⟩
def t29557 : Card gx false := ⟨Group360.side29557,Group360.side29557_sound⟩
def t29558 : Card gx false := ⟨Group360.side29558,Group360.side29558_sound⟩
def t29559 : Card gx false := ⟨Group360.side29559,Group360.side29559_sound⟩
def t29560 : Card gx false := ⟨Group360.side29560,Group360.side29560_sound⟩
def t29561 : Card gx false := ⟨Group360.side29561,Group360.side29561_sound⟩
def t29562 : Card gx false := ⟨Group360.side29562,Group360.side29562_sound⟩
def t29563 : Card gx false := ⟨Group360.side29563,Group360.side29563_sound⟩
def t29564 : Card gx false := ⟨Group360.side29564,Group360.side29564_sound⟩
def t29565 : Card gx false := ⟨Group360.side29565,Group360.side29565_sound⟩
def t29566 : Card gx false := ⟨Group360.side29566,Group360.side29566_sound⟩
def t29567 : Card gx false := ⟨Group360.side29567,Group360.side29567_sound⟩
def t29568 : Card gx false := ⟨Group360.side29568,Group360.side29568_sound⟩
def t29569 : Card gx false := ⟨Group360.side29569,Group360.side29569_sound⟩
def t29570 : Card gx false := ⟨Group360.side29570,Group360.side29570_sound⟩
def t29571 : Card gx false := ⟨Group360.side29571,Group360.side29571_sound⟩
def t29572 : Card gx false := ⟨Group360.side29572,Group360.side29572_sound⟩
def t29573 : Card gx false := ⟨Group360.side29573,Group360.side29573_sound⟩
def t29574 : Card gx false := ⟨Group360.side29574,Group360.side29574_sound⟩
def t29575 : Card gx false := ⟨Group360.side29575,Group360.side29575_sound⟩
def t29576 : Card gx false := ⟨Group360.side29576,Group360.side29576_sound⟩
def t29577 : Card gx false := ⟨Group360.side29577,Group360.side29577_sound⟩
def t29578 : Card gx false := ⟨Group360.side29578,Group360.side29578_sound⟩
def t29579 : Card gx false := ⟨Group360.side29579,Group360.side29579_sound⟩
def t29580 : Card gx false := ⟨Group360.side29580,Group360.side29580_sound⟩
def t29581 : Card gx false := ⟨Group360.side29581,Group360.side29581_sound⟩
def t29582 : Card gx false := ⟨Group360.side29582,Group360.side29582_sound⟩
def t29583 : Card gy true := ⟨Group360.side29583,Group360.side29583_sound⟩
def t29584 : Card gx false := ⟨Group360.side29584,Group360.side29584_sound⟩
def t29585 : Card gx false := ⟨Group360.side29585,Group360.side29585_sound⟩
def t29586 : Card gy true := ⟨Group360.side29586,Group360.side29586_sound⟩
def t29587 : Card gx false := ⟨Group360.side29587,Group360.side29587_sound⟩
def t29588 : Card gx false := ⟨Group360.side29588,Group360.side29588_sound⟩
def t29589 : Card gx false := ⟨Group360.side29589,Group360.side29589_sound⟩
def t29590 : Card gx false := ⟨Group360.side29590,Group360.side29590_sound⟩
def t29591 : Card gx false := ⟨Group360.side29591,Group360.side29591_sound⟩
def t29592 : Card gx false := ⟨Group360.side29592,Group360.side29592_sound⟩
def t29593 : Card gx false := ⟨Group360.side29593,Group360.side29593_sound⟩
def t29594 : Card gx false := ⟨Group360.side29594,Group360.side29594_sound⟩
def t29595 : Card gx false := ⟨Group360.side29595,Group360.side29595_sound⟩
def t29596 : Card gx false := ⟨Group360.side29596,Group360.side29596_sound⟩
def t29597 : Card gx false := ⟨Group360.side29597,Group360.side29597_sound⟩
def t29598 : Card gx false := ⟨Group360.side29598,Group360.side29598_sound⟩
def t29599 : Card gx false := ⟨Group360.side29599,Group360.side29599_sound⟩
def t29600 : Card gx false := ⟨Group360.side29600,Group360.side29600_sound⟩
def t29601 : Card gx false := ⟨Group360.side29601,Group360.side29601_sound⟩
def t29602 : Card gx false := ⟨Group360.side29602,Group360.side29602_sound⟩
def t29603 : Card gx false := ⟨Group360.side29603,Group360.side29603_sound⟩
def t29604 : Card gx false := ⟨Group360.side29604,Group360.side29604_sound⟩
def t29605 : Card gx false := ⟨Group360.side29605,Group360.side29605_sound⟩
def t29606 : Card gy true := ⟨Group360.side29606,Group360.side29606_sound⟩
def t29607 : Card gx false := ⟨Group360.side29607,Group360.side29607_sound⟩
def t29608 : Card gx false := ⟨Group360.side29608,Group360.side29608_sound⟩
def t29609 : Card gx false := ⟨Group360.side29609,Group360.side29609_sound⟩
def t29610 : Card gx false := ⟨Group360.side29610,Group360.side29610_sound⟩
def t29611 : Card gx false := ⟨Group360.side29611,Group360.side29611_sound⟩
def t29612 : Card gx false := ⟨Group360.side29612,Group360.side29612_sound⟩
def t29613 : Card gx false := ⟨Group360.side29613,Group360.side29613_sound⟩
def t29614 : Card gx false := ⟨Group360.side29614,Group360.side29614_sound⟩
def t29615 : Card gx false := ⟨Group360.side29615,Group360.side29615_sound⟩
def t29616 : Card gx false := ⟨Group360.side29616,Group360.side29616_sound⟩
def t29617 : Card gx false := ⟨Group360.side29617,Group360.side29617_sound⟩
def t29618 : Card gy true := ⟨Group360.side29618,Group360.side29618_sound⟩
def t29619 : Card gx false := ⟨Group360.side29619,Group360.side29619_sound⟩
def t29620 : Card gx false := ⟨Group360.side29620,Group360.side29620_sound⟩
def t29621 : Card gy true := ⟨Group360.side29621,Group360.side29621_sound⟩
def t29622 : Card gx false := ⟨Group360.side29622,Group360.side29622_sound⟩
def t29623 : Card gy true := ⟨Group360.side29623,Group360.side29623_sound⟩
def t29624 : Card gy true := ⟨Group360.side29624,Group360.side29624_sound⟩
def t29625 : Card gy true := ⟨Group360.side29625,Group360.side29625_sound⟩
def t29626 : Card gx false := ⟨Group360.side29626,Group360.side29626_sound⟩
def t29627 : Card gx false := ⟨Group360.side29627,Group360.side29627_sound⟩
def t29628 : Card gx false := ⟨Group360.side29628,Group360.side29628_sound⟩
def t29629 : Card gx false := ⟨Group360.side29629,Group360.side29629_sound⟩
def t29630 : Card gx false := ⟨Group360.side29630,Group360.side29630_sound⟩
def t29631 : Card gx false := ⟨Group360.side29631,Group360.side29631_sound⟩
def t29632 : Card gx false := ⟨Group360.side29632,Group360.side29632_sound⟩
def t29633 : Card gx false := ⟨Group360.side29633,Group360.side29633_sound⟩
def t29634 : Card gx false := ⟨Group360.side29634,Group360.side29634_sound⟩
def t29635 : Card gx false := ⟨Group360.side29635,Group360.side29635_sound⟩
def t29636 : Card gx false := ⟨Group360.side29636,Group360.side29636_sound⟩
def t29637 : Card gx false := ⟨Group360.side29637,Group360.side29637_sound⟩
def t29638 : Card gx false := ⟨Group360.side29638,Group360.side29638_sound⟩
def t29639 : Card gx false := ⟨Group360.side29639,Group360.side29639_sound⟩
def t29640 : Card gx false := ⟨Group360.side29640,Group360.side29640_sound⟩
def t29641 : Card gx false := ⟨Group360.side29641,Group360.side29641_sound⟩
def t29642 : Card gx false := ⟨Group360.side29642,Group360.side29642_sound⟩
def t29643 : Card gx false := ⟨Group360.side29643,Group360.side29643_sound⟩
def t29644 : Card gx false := ⟨Group360.side29644,Group360.side29644_sound⟩
def t29645 : Card gx false := ⟨Group360.side29645,Group360.side29645_sound⟩
def t29646 : Card gx false := ⟨Group360.side29646,Group360.side29646_sound⟩
def t29647 : Card gx false := ⟨Group360.side29647,Group360.side29647_sound⟩
def t29648 : Card gx false := ⟨Group360.side29648,Group360.side29648_sound⟩
def t29649 : Card gx false := ⟨Group360.side29649,Group360.side29649_sound⟩
def t29650 : Card gx false := ⟨Group360.side29650,Group360.side29650_sound⟩
def t29651 : Card gx false := ⟨Group360.side29651,Group360.side29651_sound⟩
def t29652 : Card gx false := ⟨Group360.side29652,Group360.side29652_sound⟩
def t29653 : Card gx false := ⟨Group360.side29653,Group360.side29653_sound⟩
def t29654 : Card gx false := ⟨Group360.side29654,Group360.side29654_sound⟩
def t29655 : Card gx false := ⟨Group360.side29655,Group360.side29655_sound⟩
def t29656 : Card gx false := ⟨Group360.side29656,Group360.side29656_sound⟩
def t29657 : Card gx false := ⟨Group360.side29657,Group360.side29657_sound⟩
def t29658 : Card gx false := ⟨Group360.side29658,Group360.side29658_sound⟩
def t29659 : Card gx false := ⟨Group360.side29659,Group360.side29659_sound⟩
def t29660 : Card gx false := ⟨Group360.side29660,Group360.side29660_sound⟩
def t29661 : Card gx false := ⟨Group360.side29661,Group360.side29661_sound⟩
def t29662 : Card gy true := ⟨Group360.side29662,Group360.side29662_sound⟩
def t29663 : Card gx false := ⟨Group360.side29663,Group360.side29663_sound⟩
def t29664 : Card gx false := ⟨Group360.side29664,Group360.side29664_sound⟩
def t29665 : Card gx false := ⟨Group360.side29665,Group360.side29665_sound⟩
def t29666 : Card gx false := ⟨Group360.side29666,Group360.side29666_sound⟩
def t29667 : Card gy true := ⟨Group360.side29667,Group360.side29667_sound⟩
def t29668 : Card gx false := ⟨Group360.side29668,Group360.side29668_sound⟩
def t29669 : Card gx false := ⟨Group360.side29669,Group360.side29669_sound⟩
def t29670 : Card gx false := ⟨Group360.side29670,Group360.side29670_sound⟩
def t29671 : Card gx false := ⟨Group360.side29671,Group360.side29671_sound⟩
def t29672 : Card gx false := ⟨Group361.side29672,Group361.side29672_sound⟩
def t29673 : Card gx false := ⟨Group361.side29673,Group361.side29673_sound⟩
def t29674 : Card gx false := ⟨Group361.side29674,Group361.side29674_sound⟩
def t29675 : Card gx false := ⟨Group361.side29675,Group361.side29675_sound⟩
def t29676 : Card gx false := ⟨Group361.side29676,Group361.side29676_sound⟩
def t29677 : Card gx false := ⟨Group361.side29677,Group361.side29677_sound⟩
def t29678 : Card gx false := ⟨Group361.side29678,Group361.side29678_sound⟩
def t29679 : Card gx false := ⟨Group361.side29679,Group361.side29679_sound⟩
def t29680 : Card gx false := ⟨Group361.side29680,Group361.side29680_sound⟩
def t29681 : Card gx false := ⟨Group361.side29681,Group361.side29681_sound⟩
def t29682 : Card gy true := ⟨Group361.side29682,Group361.side29682_sound⟩
def t29683 : Card gy true := ⟨Group361.side29683,Group361.side29683_sound⟩
def t29684 : Card gy true := ⟨Group361.side29684,Group361.side29684_sound⟩
def t29685 : Card gy true := ⟨Group361.side29685,Group361.side29685_sound⟩
def t29686 : Card gx false := ⟨Group361.side29686,Group361.side29686_sound⟩
def t29687 : Card gx false := ⟨Group361.side29687,Group361.side29687_sound⟩
def t29688 : Card gx false := ⟨Group361.side29688,Group361.side29688_sound⟩
def t29689 : Card gx false := ⟨Group361.side29689,Group361.side29689_sound⟩
def t29690 : Card gx false := ⟨Group361.side29690,Group361.side29690_sound⟩
def t29691 : Card gx false := ⟨Group361.side29691,Group361.side29691_sound⟩
def t29692 : Card gx false := ⟨Group361.side29692,Group361.side29692_sound⟩
def t29693 : Card gx false := ⟨Group361.side29693,Group361.side29693_sound⟩
def t29694 : Card gx false := ⟨Group361.side29694,Group361.side29694_sound⟩
def t29695 : Card gx false := ⟨Group361.side29695,Group361.side29695_sound⟩
def t29696 : Card gx false := ⟨Group361.side29696,Group361.side29696_sound⟩
def t29697 : Card gx false := ⟨Group361.side29697,Group361.side29697_sound⟩
def t29698 : Card gx false := ⟨Group361.side29698,Group361.side29698_sound⟩
def t29699 : Card gx false := ⟨Group361.side29699,Group361.side29699_sound⟩
def t29700 : Card gx false := ⟨Group361.side29700,Group361.side29700_sound⟩
def t29701 : Card gx false := ⟨Group361.side29701,Group361.side29701_sound⟩
def t29702 : Card gx false := ⟨Group361.side29702,Group361.side29702_sound⟩
def t29703 : Card gx false := ⟨Group361.side29703,Group361.side29703_sound⟩
def t29704 : Card gx false := ⟨Group361.side29704,Group361.side29704_sound⟩
def t29705 : Card gx false := ⟨Group361.side29705,Group361.side29705_sound⟩
def t29706 : Card gx false := ⟨Group361.side29706,Group361.side29706_sound⟩
def t29707 : Card gx false := ⟨Group361.side29707,Group361.side29707_sound⟩
def t29708 : Card gx false := ⟨Group361.side29708,Group361.side29708_sound⟩
def t29709 : Card gy true := ⟨Group361.side29709,Group361.side29709_sound⟩
def t29710 : Card gy true := ⟨Group361.side29710,Group361.side29710_sound⟩
def t29711 : Card gx false := ⟨Group361.side29711,Group361.side29711_sound⟩
def t29712 : Card gx false := ⟨Group361.side29712,Group361.side29712_sound⟩
def t29713 : Card gx false := ⟨Group361.side29713,Group361.side29713_sound⟩
def t29714 : Card gx false := ⟨Group361.side29714,Group361.side29714_sound⟩
def t29715 : Card gx false := ⟨Group361.side29715,Group361.side29715_sound⟩
def t29716 : Card gx false := ⟨Group361.side29716,Group361.side29716_sound⟩
def t29717 : Card gx false := ⟨Group361.side29717,Group361.side29717_sound⟩
def t29718 : Card gx false := ⟨Group361.side29718,Group361.side29718_sound⟩
def t29719 : Card gx false := ⟨Group361.side29719,Group361.side29719_sound⟩
def t29720 : Card gx false := ⟨Group361.side29720,Group361.side29720_sound⟩
def t29721 : Card gx false := ⟨Group361.side29721,Group361.side29721_sound⟩
def t29722 : Card gx false := ⟨Group361.side29722,Group361.side29722_sound⟩
def t29723 : Card gx false := ⟨Group361.side29723,Group361.side29723_sound⟩
def t29724 : Card gx false := ⟨Group361.side29724,Group361.side29724_sound⟩
def t29725 : Card gx false := ⟨Group361.side29725,Group361.side29725_sound⟩
def t29726 : Card gx false := ⟨Group361.side29726,Group361.side29726_sound⟩
def t29727 : Card gx false := ⟨Group361.side29727,Group361.side29727_sound⟩
def t29728 : Card gx false := ⟨Group361.side29728,Group361.side29728_sound⟩
def t29729 : Card gx false := ⟨Group361.side29729,Group361.side29729_sound⟩
def t29730 : Card gx false := ⟨Group361.side29730,Group361.side29730_sound⟩
def t29731 : Card gx false := ⟨Group361.side29731,Group361.side29731_sound⟩
def t29732 : Card gx false := ⟨Group361.side29732,Group361.side29732_sound⟩
def t29733 : Card gx false := ⟨Group361.side29733,Group361.side29733_sound⟩
def t29734 : Card gx false := ⟨Group361.side29734,Group361.side29734_sound⟩
def t29735 : Card gy true := ⟨Group361.side29735,Group361.side29735_sound⟩
def t29736 : Card gy true := ⟨Group361.side29736,Group361.side29736_sound⟩
def t29737 : Card gx false := ⟨Group361.side29737,Group361.side29737_sound⟩
def t29738 : Card gx false := ⟨Group361.side29738,Group361.side29738_sound⟩
def t29739 : Card gx false := ⟨Group361.side29739,Group361.side29739_sound⟩
def t29740 : Card gx false := ⟨Group361.side29740,Group361.side29740_sound⟩
def t29741 : Card gy true := ⟨Group361.side29741,Group361.side29741_sound⟩
def t29742 : Card gy true := ⟨Group361.side29742,Group361.side29742_sound⟩
def t29743 : Card gx false := ⟨Group361.side29743,Group361.side29743_sound⟩
def t29744 : Card gx false := ⟨Group361.side29744,Group361.side29744_sound⟩
def t29745 : Card gy true := ⟨Group361.side29745,Group361.side29745_sound⟩
def t29746 : Card gy true := ⟨Group361.side29746,Group361.side29746_sound⟩
def t29747 : Card gy true := ⟨Group361.side29747,Group361.side29747_sound⟩
def t29748 : Card gy true := ⟨Group361.side29748,Group361.side29748_sound⟩
def t29749 : Card gy true := ⟨Group361.side29749,Group361.side29749_sound⟩
def t29750 : Card gy true := ⟨Group361.side29750,Group361.side29750_sound⟩
def t29751 : Card gy true := ⟨Group361.side29751,Group361.side29751_sound⟩
def t29752 : Card gy true := ⟨Group361.side29752,Group361.side29752_sound⟩
def t29753 : Card gx false := ⟨Group361.side29753,Group361.side29753_sound⟩
def t29754 : Card gy true := ⟨Group361.side29754,Group361.side29754_sound⟩
def t29755 : Card gy true := ⟨Group361.side29755,Group361.side29755_sound⟩
def t29756 : Card gx false := ⟨Group361.side29756,Group361.side29756_sound⟩
def t29757 : Card gx false := ⟨Group361.side29757,Group361.side29757_sound⟩
def t29758 : Card gx false := ⟨Group361.side29758,Group361.side29758_sound⟩
def t29759 : Card gx false := ⟨Group361.side29759,Group361.side29759_sound⟩
def t29760 : Card gx false := ⟨Group361.side29760,Group361.side29760_sound⟩
def t29761 : Card gx false := ⟨Group361.side29761,Group361.side29761_sound⟩
def t29762 : Card gx false := ⟨Group362.side29762,Group362.side29762_sound⟩
def t29763 : Card gx false := ⟨Group362.side29763,Group362.side29763_sound⟩
def t29764 : Card gx false := ⟨Group362.side29764,Group362.side29764_sound⟩
def t29765 : Card gx false := ⟨Group362.side29765,Group362.side29765_sound⟩
def t29766 : Card gx false := ⟨Group362.side29766,Group362.side29766_sound⟩
def t29767 : Card gy true := ⟨Group362.side29767,Group362.side29767_sound⟩
def t29768 : Card gy true := ⟨Group362.side29768,Group362.side29768_sound⟩
def t29769 : Card gx false := ⟨Group362.side29769,Group362.side29769_sound⟩
def t29770 : Card gx false := ⟨Group362.side29770,Group362.side29770_sound⟩
def t29771 : Card gx false := ⟨Group362.side29771,Group362.side29771_sound⟩
def t29772 : Card gx false := ⟨Group362.side29772,Group362.side29772_sound⟩
def t29773 : Card gx false := ⟨Group362.side29773,Group362.side29773_sound⟩
def t29774 : Card gx false := ⟨Group362.side29774,Group362.side29774_sound⟩
def t29775 : Card gx false := ⟨Group362.side29775,Group362.side29775_sound⟩
def t29776 : Card gx false := ⟨Group362.side29776,Group362.side29776_sound⟩
def t29777 : Card gx false := ⟨Group362.side29777,Group362.side29777_sound⟩
def t29778 : Card gx false := ⟨Group362.side29778,Group362.side29778_sound⟩
def t29779 : Card gx false := ⟨Group362.side29779,Group362.side29779_sound⟩
def t29780 : Card gx false := ⟨Group362.side29780,Group362.side29780_sound⟩
def t29781 : Card gx false := ⟨Group362.side29781,Group362.side29781_sound⟩
def t29782 : Card gx false := ⟨Group362.side29782,Group362.side29782_sound⟩
def t29783 : Card gx false := ⟨Group362.side29783,Group362.side29783_sound⟩
def t29784 : Card gy true := ⟨Group362.side29784,Group362.side29784_sound⟩
def t29785 : Card gy true := ⟨Group362.side29785,Group362.side29785_sound⟩
def t29786 : Card gy true := ⟨Group362.side29786,Group362.side29786_sound⟩
def t29787 : Card gy true := ⟨Group362.side29787,Group362.side29787_sound⟩
def t29788 : Card gy true := ⟨Group362.side29788,Group362.side29788_sound⟩
def t29789 : Card gy true := ⟨Group362.side29789,Group362.side29789_sound⟩
def t29790 : Card gx false := ⟨Group362.side29790,Group362.side29790_sound⟩
def t29791 : Card gx false := ⟨Group362.side29791,Group362.side29791_sound⟩
def t29792 : Card gx false := ⟨Group362.side29792,Group362.side29792_sound⟩
def t29793 : Card gx false := ⟨Group362.side29793,Group362.side29793_sound⟩
def t29794 : Card gx false := ⟨Group362.side29794,Group362.side29794_sound⟩
def t29795 : Card gx false := ⟨Group362.side29795,Group362.side29795_sound⟩
def t29796 : Card gx false := ⟨Group362.side29796,Group362.side29796_sound⟩
def t29797 : Card gx false := ⟨Group362.side29797,Group362.side29797_sound⟩
def t29798 : Card gx false := ⟨Group362.side29798,Group362.side29798_sound⟩
def t29799 : Card gx false := ⟨Group362.side29799,Group362.side29799_sound⟩
def t29800 : Card gx false := ⟨Group362.side29800,Group362.side29800_sound⟩
def t29801 : Card gx false := ⟨Group362.side29801,Group362.side29801_sound⟩
def t29802 : Card gx false := ⟨Group362.side29802,Group362.side29802_sound⟩
def t29803 : Card gx false := ⟨Group362.side29803,Group362.side29803_sound⟩
def t29804 : Card gx false := ⟨Group362.side29804,Group362.side29804_sound⟩
def t29805 : Card gx false := ⟨Group362.side29805,Group362.side29805_sound⟩
def t29806 : Card gx false := ⟨Group362.side29806,Group362.side29806_sound⟩
def t29807 : Card gx false := ⟨Group362.side29807,Group362.side29807_sound⟩
def t29808 : Card gx false := ⟨Group362.side29808,Group362.side29808_sound⟩
def t29809 : Card gx false := ⟨Group362.side29809,Group362.side29809_sound⟩
def t29810 : Card gx false := ⟨Group362.side29810,Group362.side29810_sound⟩
def t29811 : Card gx false := ⟨Group362.side29811,Group362.side29811_sound⟩
def t29812 : Card gx false := ⟨Group362.side29812,Group362.side29812_sound⟩
def t29813 : Card gx false := ⟨Group362.side29813,Group362.side29813_sound⟩
def t29814 : Card gx false := ⟨Group362.side29814,Group362.side29814_sound⟩
def t29815 : Card gx false := ⟨Group362.side29815,Group362.side29815_sound⟩
def t29816 : Card gx false := ⟨Group362.side29816,Group362.side29816_sound⟩
def t29817 : Card gx false := ⟨Group362.side29817,Group362.side29817_sound⟩
def t29818 : Card gx false := ⟨Group362.side29818,Group362.side29818_sound⟩
def t29819 : Card gx false := ⟨Group362.side29819,Group362.side29819_sound⟩
def t29820 : Card gx false := ⟨Group362.side29820,Group362.side29820_sound⟩
def t29821 : Card gy true := ⟨Group362.side29821,Group362.side29821_sound⟩
def t29822 : Card gy true := ⟨Group362.side29822,Group362.side29822_sound⟩
def t29823 : Card gx false := ⟨Group362.side29823,Group362.side29823_sound⟩
def t29824 : Card gx false := ⟨Group362.side29824,Group362.side29824_sound⟩
def t29825 : Card gx false := ⟨Group362.side29825,Group362.side29825_sound⟩
def t29826 : Card gx false := ⟨Group362.side29826,Group362.side29826_sound⟩
def t29827 : Card gx false := ⟨Group362.side29827,Group362.side29827_sound⟩
def t29828 : Card gx false := ⟨Group362.side29828,Group362.side29828_sound⟩
def t29829 : Card gx false := ⟨Group362.side29829,Group362.side29829_sound⟩
def t29830 : Card gx false := ⟨Group362.side29830,Group362.side29830_sound⟩
def t29831 : Card gx false := ⟨Group362.side29831,Group362.side29831_sound⟩
def t29832 : Card gx false := ⟨Group362.side29832,Group362.side29832_sound⟩
def t29833 : Card gx false := ⟨Group362.side29833,Group362.side29833_sound⟩
def t29834 : Card gx false := ⟨Group362.side29834,Group362.side29834_sound⟩
def t29835 : Card gx false := ⟨Group362.side29835,Group362.side29835_sound⟩
def t29836 : Card gx false := ⟨Group362.side29836,Group362.side29836_sound⟩
def t29837 : Card gx false := ⟨Group362.side29837,Group362.side29837_sound⟩
def t29838 : Card gx false := ⟨Group362.side29838,Group362.side29838_sound⟩
def t29839 : Card gx false := ⟨Group362.side29839,Group362.side29839_sound⟩
def t29840 : Card gx false := ⟨Group362.side29840,Group362.side29840_sound⟩
def t29841 : Card gx false := ⟨Group362.side29841,Group362.side29841_sound⟩
def t29842 : Card gx false := ⟨Group362.side29842,Group362.side29842_sound⟩
def t29843 : Card gx false := ⟨Group362.side29843,Group362.side29843_sound⟩
def t29844 : Card gx false := ⟨Group362.side29844,Group362.side29844_sound⟩
def t29845 : Card gx false := ⟨Group362.side29845,Group362.side29845_sound⟩
def t29846 : Card gx false := ⟨Group362.side29846,Group362.side29846_sound⟩
def t29847 : Card gx false := ⟨Group362.side29847,Group362.side29847_sound⟩
def t29848 : Card gx false := ⟨Group362.side29848,Group362.side29848_sound⟩
def t29849 : Card gx false := ⟨Group362.side29849,Group362.side29849_sound⟩
def t29850 : Card gx false := ⟨Group362.side29850,Group362.side29850_sound⟩
def t29851 : Card gx false := ⟨Group362.side29851,Group362.side29851_sound⟩
def t29852 : Card gx false := ⟨Group362.side29852,Group362.side29852_sound⟩
def t29853 : Card gx false := ⟨Group362.side29853,Group362.side29853_sound⟩
def t29854 : Card gx false := ⟨Group362.side29854,Group362.side29854_sound⟩
def t29855 : Card gx false := ⟨Group362.side29855,Group362.side29855_sound⟩
def t29856 : Card gx false := ⟨Group362.side29856,Group362.side29856_sound⟩
def t29857 : Card gx false := ⟨Group362.side29857,Group362.side29857_sound⟩
def t29858 : Card gx false := ⟨Group362.side29858,Group362.side29858_sound⟩
def t29859 : Card gx false := ⟨Group362.side29859,Group362.side29859_sound⟩
def t29860 : Card gx false := ⟨Group362.side29860,Group362.side29860_sound⟩
def t29861 : Card gy true := ⟨Group362.side29861,Group362.side29861_sound⟩
def t29862 : Card gy true := ⟨Group362.side29862,Group362.side29862_sound⟩
def t29863 : Card gy true := ⟨Group362.side29863,Group362.side29863_sound⟩
def t29864 : Card gy true := ⟨Group362.side29864,Group362.side29864_sound⟩
def t29865 : Card gx false := ⟨Group362.side29865,Group362.side29865_sound⟩
def t29866 : Card gy true := ⟨Group362.side29866,Group362.side29866_sound⟩
def t29867 : Card gy true := ⟨Group362.side29867,Group362.side29867_sound⟩
def t29868 : Card gx false := ⟨Group362.side29868,Group362.side29868_sound⟩
def t29869 : Card gx false := ⟨Group362.side29869,Group362.side29869_sound⟩
def t29870 : Card gx false := ⟨Group362.side29870,Group362.side29870_sound⟩
def t29871 : Card gy true := ⟨Group362.side29871,Group362.side29871_sound⟩
def t29872 : Card gy true := ⟨Group362.side29872,Group362.side29872_sound⟩
def t29873 : Card gy true := ⟨Group362.side29873,Group362.side29873_sound⟩
def t29874 : Card gy true := ⟨Group362.side29874,Group362.side29874_sound⟩
def t29875 : Card gy true := ⟨Group362.side29875,Group362.side29875_sound⟩
def t29876 : Card gy true := ⟨Group362.side29876,Group362.side29876_sound⟩
def t29877 : Card gx false := ⟨Group362.side29877,Group362.side29877_sound⟩
def t29878 : Card gx false := ⟨Group362.side29878,Group362.side29878_sound⟩
def t29879 : Card gx false := ⟨Group362.side29879,Group362.side29879_sound⟩
def t29880 : Card gx false := ⟨Group363.side29880,Group363.side29880_sound⟩
def t29881 : Card gx false := ⟨Group363.side29881,Group363.side29881_sound⟩
def t29882 : Card gx false := ⟨Group363.side29882,Group363.side29882_sound⟩
def t29883 : Card gx false := ⟨Group363.side29883,Group363.side29883_sound⟩
def t29884 : Card gx false := ⟨Group363.side29884,Group363.side29884_sound⟩
def t29885 : Card gx false := ⟨Group363.side29885,Group363.side29885_sound⟩
def t29886 : Card gx false := ⟨Group363.side29886,Group363.side29886_sound⟩
def t29887 : Card gx false := ⟨Group363.side29887,Group363.side29887_sound⟩
def t29888 : Card gx false := ⟨Group363.side29888,Group363.side29888_sound⟩
def t29889 : Card gx false := ⟨Group363.side29889,Group363.side29889_sound⟩
def t29890 : Card gx false := ⟨Group363.side29890,Group363.side29890_sound⟩
def t29891 : Card gx false := ⟨Group363.side29891,Group363.side29891_sound⟩
def t29892 : Card gx false := ⟨Group363.side29892,Group363.side29892_sound⟩
def t29893 : Card gx false := ⟨Group363.side29893,Group363.side29893_sound⟩
def t29894 : Card gx false := ⟨Group363.side29894,Group363.side29894_sound⟩
def t29895 : Card gx false := ⟨Group363.side29895,Group363.side29895_sound⟩
def t29896 : Card gx false := ⟨Group363.side29896,Group363.side29896_sound⟩
def t29897 : Card gx false := ⟨Group363.side29897,Group363.side29897_sound⟩
def t29898 : Card gx false := ⟨Group363.side29898,Group363.side29898_sound⟩
def t29899 : Card gx false := ⟨Group363.side29899,Group363.side29899_sound⟩
def t29900 : Card gx false := ⟨Group363.side29900,Group363.side29900_sound⟩
def t29901 : Card gx false := ⟨Group363.side29901,Group363.side29901_sound⟩
def t29902 : Card gx false := ⟨Group363.side29902,Group363.side29902_sound⟩
def t29903 : Card gx false := ⟨Group363.side29903,Group363.side29903_sound⟩
def t29904 : Card gx false := ⟨Group363.side29904,Group363.side29904_sound⟩
def t29905 : Card gx false := ⟨Group363.side29905,Group363.side29905_sound⟩
def t29906 : Card gx false := ⟨Group363.side29906,Group363.side29906_sound⟩
def t29907 : Card gx false := ⟨Group363.side29907,Group363.side29907_sound⟩
def t29908 : Card gx false := ⟨Group363.side29908,Group363.side29908_sound⟩
def t29909 : Card gx false := ⟨Group363.side29909,Group363.side29909_sound⟩
def t29910 : Card gx false := ⟨Group363.side29910,Group363.side29910_sound⟩
def t29911 : Card gx false := ⟨Group363.side29911,Group363.side29911_sound⟩
def t29912 : Card gx false := ⟨Group363.side29912,Group363.side29912_sound⟩
def t29913 : Card gy true := ⟨Group363.side29913,Group363.side29913_sound⟩
def t29914 : Card gy true := ⟨Group363.side29914,Group363.side29914_sound⟩
def t29915 : Card gx false := ⟨Group363.side29915,Group363.side29915_sound⟩
def t29916 : Card gx false := ⟨Group363.side29916,Group363.side29916_sound⟩
def t29917 : Card gx false := ⟨Group363.side29917,Group363.side29917_sound⟩
def t29918 : Card gx false := ⟨Group363.side29918,Group363.side29918_sound⟩
def t29919 : Card gx false := ⟨Group363.side29919,Group363.side29919_sound⟩
def t29920 : Card gx false := ⟨Group363.side29920,Group363.side29920_sound⟩
def t29921 : Card gx false := ⟨Group363.side29921,Group363.side29921_sound⟩
def t29922 : Card gx false := ⟨Group363.side29922,Group363.side29922_sound⟩
def t29923 : Card gx false := ⟨Group363.side29923,Group363.side29923_sound⟩
def t29924 : Card gx false := ⟨Group363.side29924,Group363.side29924_sound⟩
def t29925 : Card gx false := ⟨Group363.side29925,Group363.side29925_sound⟩
def t29926 : Card gx false := ⟨Group363.side29926,Group363.side29926_sound⟩
def t29927 : Card gx false := ⟨Group363.side29927,Group363.side29927_sound⟩
def t29928 : Card gx false := ⟨Group363.side29928,Group363.side29928_sound⟩
def t29929 : Card gx false := ⟨Group363.side29929,Group363.side29929_sound⟩
def t29930 : Card gx false := ⟨Group363.side29930,Group363.side29930_sound⟩
def t29931 : Card gx false := ⟨Group363.side29931,Group363.side29931_sound⟩
def t29932 : Card gx false := ⟨Group363.side29932,Group363.side29932_sound⟩
def t29933 : Card gx false := ⟨Group363.side29933,Group363.side29933_sound⟩
def t29934 : Card gx false := ⟨Group363.side29934,Group363.side29934_sound⟩
def t29935 : Card gx false := ⟨Group363.side29935,Group363.side29935_sound⟩
def t29936 : Card gx false := ⟨Group363.side29936,Group363.side29936_sound⟩
def t29937 : Card gx false := ⟨Group363.side29937,Group363.side29937_sound⟩
def t29938 : Card gx false := ⟨Group363.side29938,Group363.side29938_sound⟩
def t29939 : Card gx false := ⟨Group363.side29939,Group363.side29939_sound⟩
def t29940 : Card gx false := ⟨Group363.side29940,Group363.side29940_sound⟩
def t29941 : Card gx false := ⟨Group363.side29941,Group363.side29941_sound⟩
def t29942 : Card gx false := ⟨Group363.side29942,Group363.side29942_sound⟩
def t29943 : Card gx false := ⟨Group363.side29943,Group363.side29943_sound⟩
def t29944 : Card gx false := ⟨Group363.side29944,Group363.side29944_sound⟩
def t29945 : Card gx false := ⟨Group363.side29945,Group363.side29945_sound⟩
def t29946 : Card gx false := ⟨Group363.side29946,Group363.side29946_sound⟩
def t29947 : Card gx false := ⟨Group363.side29947,Group363.side29947_sound⟩
def t29948 : Card gx false := ⟨Group363.side29948,Group363.side29948_sound⟩
def t29949 : Card gx false := ⟨Group363.side29949,Group363.side29949_sound⟩
def t29950 : Card gx false := ⟨Group363.side29950,Group363.side29950_sound⟩
def t29951 : Card gx false := ⟨Group363.side29951,Group363.side29951_sound⟩
def t29952 : Card gx false := ⟨Group363.side29952,Group363.side29952_sound⟩
def t29953 : Card gx false := ⟨Group363.side29953,Group363.side29953_sound⟩
def t29954 : Card gx false := ⟨Group363.side29954,Group363.side29954_sound⟩
def t29955 : Card gx false := ⟨Group363.side29955,Group363.side29955_sound⟩
def t29956 : Card gx false := ⟨Group363.side29956,Group363.side29956_sound⟩
def t29957 : Card gx false := ⟨Group363.side29957,Group363.side29957_sound⟩
def t29958 : Card gx false := ⟨Group363.side29958,Group363.side29958_sound⟩
def t29959 : Card gx false := ⟨Group363.side29959,Group363.side29959_sound⟩
def t29960 : Card gx false := ⟨Group363.side29960,Group363.side29960_sound⟩
def t29961 : Card gx false := ⟨Group363.side29961,Group363.side29961_sound⟩
def t29962 : Card gx false := ⟨Group363.side29962,Group363.side29962_sound⟩
def t29963 : Card gx false := ⟨Group364.side29963,Group364.side29963_sound⟩
def t29964 : Card gx false := ⟨Group364.side29964,Group364.side29964_sound⟩
def t29965 : Card gx false := ⟨Group364.side29965,Group364.side29965_sound⟩
def t29966 : Card gx false := ⟨Group364.side29966,Group364.side29966_sound⟩
def t29967 : Card gx false := ⟨Group364.side29967,Group364.side29967_sound⟩
def t29968 : Card gx false := ⟨Group364.side29968,Group364.side29968_sound⟩
def t29969 : Card gx false := ⟨Group364.side29969,Group364.side29969_sound⟩
def t29970 : Card gx false := ⟨Group364.side29970,Group364.side29970_sound⟩
def t29971 : Card gx false := ⟨Group364.side29971,Group364.side29971_sound⟩
def t29972 : Card gx false := ⟨Group364.side29972,Group364.side29972_sound⟩
def t29973 : Card gx false := ⟨Group364.side29973,Group364.side29973_sound⟩
def t29974 : Card gx false := ⟨Group364.side29974,Group364.side29974_sound⟩
def t29975 : Card gx false := ⟨Group364.side29975,Group364.side29975_sound⟩
def t29976 : Card gx false := ⟨Group364.side29976,Group364.side29976_sound⟩
def t29977 : Card gx false := ⟨Group364.side29977,Group364.side29977_sound⟩
def t29978 : Card gx false := ⟨Group364.side29978,Group364.side29978_sound⟩
def t29979 : Card gx false := ⟨Group364.side29979,Group364.side29979_sound⟩
def t29980 : Card gx false := ⟨Group364.side29980,Group364.side29980_sound⟩
def t29981 : Card gx false := ⟨Group364.side29981,Group364.side29981_sound⟩
def t29982 : Card gx false := ⟨Group364.side29982,Group364.side29982_sound⟩
def t29983 : Card gx false := ⟨Group364.side29983,Group364.side29983_sound⟩
def t29984 : Card gx false := ⟨Group364.side29984,Group364.side29984_sound⟩
def t29985 : Card gx false := ⟨Group364.side29985,Group364.side29985_sound⟩
def t29986 : Card gx false := ⟨Group364.side29986,Group364.side29986_sound⟩
def t29987 : Card gx false := ⟨Group364.side29987,Group364.side29987_sound⟩
def t29988 : Card gx false := ⟨Group364.side29988,Group364.side29988_sound⟩
def t29989 : Card gx false := ⟨Group364.side29989,Group364.side29989_sound⟩
def t29990 : Card gx false := ⟨Group364.side29990,Group364.side29990_sound⟩
def t29991 : Card gx false := ⟨Group364.side29991,Group364.side29991_sound⟩
def t29992 : Card gx false := ⟨Group364.side29992,Group364.side29992_sound⟩
def t29993 : Card gx false := ⟨Group364.side29993,Group364.side29993_sound⟩
def t29994 : Card gx false := ⟨Group364.side29994,Group364.side29994_sound⟩
def t29995 : Card gx false := ⟨Group364.side29995,Group364.side29995_sound⟩
def t29996 : Card gx false := ⟨Group364.side29996,Group364.side29996_sound⟩
def t29997 : Card gx false := ⟨Group364.side29997,Group364.side29997_sound⟩
def t29998 : Card gx false := ⟨Group364.side29998,Group364.side29998_sound⟩
def t29999 : Card gx false := ⟨Group364.side29999,Group364.side29999_sound⟩
def t30000 : Card gx false := ⟨Group364.side30000,Group364.side30000_sound⟩
def t30001 : Card gx false := ⟨Group364.side30001,Group364.side30001_sound⟩
def t30002 : Card gx false := ⟨Group364.side30002,Group364.side30002_sound⟩
def t30003 : Card gx false := ⟨Group364.side30003,Group364.side30003_sound⟩
def t30004 : Card gx false := ⟨Group364.side30004,Group364.side30004_sound⟩
def t30005 : Card gx false := ⟨Group364.side30005,Group364.side30005_sound⟩
def t30006 : Card gx false := ⟨Group364.side30006,Group364.side30006_sound⟩
def t30007 : Card gx false := ⟨Group364.side30007,Group364.side30007_sound⟩
def t30008 : Card gx false := ⟨Group364.side30008,Group364.side30008_sound⟩
def t30009 : Card gx false := ⟨Group364.side30009,Group364.side30009_sound⟩
def t30010 : Card gx false := ⟨Group364.side30010,Group364.side30010_sound⟩
def t30011 : Card gx false := ⟨Group364.side30011,Group364.side30011_sound⟩
def t30012 : Card gx false := ⟨Group364.side30012,Group364.side30012_sound⟩
def t30013 : Card gx false := ⟨Group364.side30013,Group364.side30013_sound⟩
def t30014 : Card gx false := ⟨Group364.side30014,Group364.side30014_sound⟩
def t30015 : Card gx false := ⟨Group364.side30015,Group364.side30015_sound⟩
def t30016 : Card gx false := ⟨Group364.side30016,Group364.side30016_sound⟩
def t30017 : Card gx false := ⟨Group364.side30017,Group364.side30017_sound⟩
def t30018 : Card gx false := ⟨Group364.side30018,Group364.side30018_sound⟩
def t30019 : Card gx false := ⟨Group364.side30019,Group364.side30019_sound⟩
def t30020 : Card gx false := ⟨Group364.side30020,Group364.side30020_sound⟩
def t30021 : Card gx false := ⟨Group364.side30021,Group364.side30021_sound⟩
def t30022 : Card gx false := ⟨Group364.side30022,Group364.side30022_sound⟩
def t30023 : Card gx false := ⟨Group364.side30023,Group364.side30023_sound⟩
def t30024 : Card gx false := ⟨Group364.side30024,Group364.side30024_sound⟩
def t30025 : Card gx false := ⟨Group364.side30025,Group364.side30025_sound⟩
def t30026 : Card gx false := ⟨Group364.side30026,Group364.side30026_sound⟩
def t30027 : Card gx false := ⟨Group364.side30027,Group364.side30027_sound⟩
def t30028 : Card gx false := ⟨Group364.side30028,Group364.side30028_sound⟩
def t30029 : Card gx false := ⟨Group364.side30029,Group364.side30029_sound⟩
def t30030 : Card gx false := ⟨Group364.side30030,Group364.side30030_sound⟩
def t30031 : Card gx false := ⟨Group364.side30031,Group364.side30031_sound⟩
def t30032 : Card gx false := ⟨Group364.side30032,Group364.side30032_sound⟩
def t30033 : Card gx false := ⟨Group364.side30033,Group364.side30033_sound⟩
def t30034 : Card gx false := ⟨Group364.side30034,Group364.side30034_sound⟩
def t30035 : Card gx false := ⟨Group365.side30035,Group365.side30035_sound⟩
def t30036 : Card gx false := ⟨Group365.side30036,Group365.side30036_sound⟩
def t30037 : Card gx false := ⟨Group365.side30037,Group365.side30037_sound⟩
def t30038 : Card gx false := ⟨Group365.side30038,Group365.side30038_sound⟩
def t30039 : Card gx false := ⟨Group365.side30039,Group365.side30039_sound⟩
def t30040 : Card gx false := ⟨Group365.side30040,Group365.side30040_sound⟩
def t30041 : Card gx false := ⟨Group365.side30041,Group365.side30041_sound⟩
def t30042 : Card gx false := ⟨Group365.side30042,Group365.side30042_sound⟩
def t30043 : Card gx false := ⟨Group365.side30043,Group365.side30043_sound⟩
def t30044 : Card gx false := ⟨Group365.side30044,Group365.side30044_sound⟩
def t30045 : Card gx false := ⟨Group365.side30045,Group365.side30045_sound⟩
def t30046 : Card gx false := ⟨Group365.side30046,Group365.side30046_sound⟩
def t30047 : Card gx false := ⟨Group365.side30047,Group365.side30047_sound⟩
def t30048 : Card gy true := ⟨Group365.side30048,Group365.side30048_sound⟩
def t30049 : Card gy true := ⟨Group365.side30049,Group365.side30049_sound⟩
def t30050 : Card gx false := ⟨Group365.side30050,Group365.side30050_sound⟩
def t30051 : Card gx false := ⟨Group365.side30051,Group365.side30051_sound⟩
def t30052 : Card gx false := ⟨Group365.side30052,Group365.side30052_sound⟩
def t30053 : Card gx false := ⟨Group365.side30053,Group365.side30053_sound⟩
def t30054 : Card gx false := ⟨Group365.side30054,Group365.side30054_sound⟩
def t30055 : Card gx false := ⟨Group365.side30055,Group365.side30055_sound⟩
def t30056 : Card gx false := ⟨Group365.side30056,Group365.side30056_sound⟩
def t30057 : Card gx false := ⟨Group365.side30057,Group365.side30057_sound⟩
def t30058 : Card gx false := ⟨Group365.side30058,Group365.side30058_sound⟩
def t30059 : Card gx false := ⟨Group365.side30059,Group365.side30059_sound⟩
def t30060 : Card gx false := ⟨Group365.side30060,Group365.side30060_sound⟩
def t30061 : Card gx false := ⟨Group365.side30061,Group365.side30061_sound⟩
def t30062 : Card gx false := ⟨Group365.side30062,Group365.side30062_sound⟩
def t30063 : Card gx false := ⟨Group365.side30063,Group365.side30063_sound⟩
def t30064 : Card gx false := ⟨Group365.side30064,Group365.side30064_sound⟩
def t30065 : Card gx false := ⟨Group365.side30065,Group365.side30065_sound⟩
def t30066 : Card gx false := ⟨Group365.side30066,Group365.side30066_sound⟩
def t30067 : Card gx false := ⟨Group365.side30067,Group365.side30067_sound⟩
def t30068 : Card gy true := ⟨Group365.side30068,Group365.side30068_sound⟩
def t30069 : Card gy true := ⟨Group365.side30069,Group365.side30069_sound⟩
def t30070 : Card gx false := ⟨Group365.side30070,Group365.side30070_sound⟩
def t30071 : Card gx false := ⟨Group365.side30071,Group365.side30071_sound⟩
def t30072 : Card gx false := ⟨Group365.side30072,Group365.side30072_sound⟩
def t30073 : Card gx false := ⟨Group365.side30073,Group365.side30073_sound⟩
def t30074 : Card gx false := ⟨Group365.side30074,Group365.side30074_sound⟩
def t30075 : Card gx false := ⟨Group365.side30075,Group365.side30075_sound⟩
def t30076 : Card gx false := ⟨Group365.side30076,Group365.side30076_sound⟩
def t30077 : Card gx false := ⟨Group365.side30077,Group365.side30077_sound⟩
def t30078 : Card gx false := ⟨Group365.side30078,Group365.side30078_sound⟩
def t30079 : Card gx false := ⟨Group365.side30079,Group365.side30079_sound⟩
def t30080 : Card gx false := ⟨Group365.side30080,Group365.side30080_sound⟩
def t30081 : Card gx false := ⟨Group365.side30081,Group365.side30081_sound⟩
def t30082 : Card gx false := ⟨Group365.side30082,Group365.side30082_sound⟩
def t30083 : Card gx false := ⟨Group365.side30083,Group365.side30083_sound⟩
def t30084 : Card gy true := ⟨Group365.side30084,Group365.side30084_sound⟩
def t30085 : Card gy true := ⟨Group365.side30085,Group365.side30085_sound⟩
def t30086 : Card gx false := ⟨Group365.side30086,Group365.side30086_sound⟩
def t30087 : Card gx false := ⟨Group365.side30087,Group365.side30087_sound⟩
def t30088 : Card gy true := ⟨Group365.side30088,Group365.side30088_sound⟩
def t30089 : Card gy true := ⟨Group365.side30089,Group365.side30089_sound⟩
def t30090 : Card gx false := ⟨Group365.side30090,Group365.side30090_sound⟩
def t30091 : Card gx false := ⟨Group365.side30091,Group365.side30091_sound⟩
def t30092 : Card gx false := ⟨Group365.side30092,Group365.side30092_sound⟩
def t30093 : Card gx false := ⟨Group365.side30093,Group365.side30093_sound⟩
def t30094 : Card gx false := ⟨Group365.side30094,Group365.side30094_sound⟩
def t30095 : Card gx false := ⟨Group365.side30095,Group365.side30095_sound⟩
def t30096 : Card gx false := ⟨Group365.side30096,Group365.side30096_sound⟩
def t30097 : Card gx false := ⟨Group365.side30097,Group365.side30097_sound⟩
def t30098 : Card gx false := ⟨Group365.side30098,Group365.side30098_sound⟩
def t30099 : Card gx false := ⟨Group365.side30099,Group365.side30099_sound⟩
def t30100 : Card gy true := ⟨Group365.side30100,Group365.side30100_sound⟩
def t30101 : Card gy true := ⟨Group365.side30101,Group365.side30101_sound⟩
def t30102 : Card gx false := ⟨Group365.side30102,Group365.side30102_sound⟩
def t30103 : Card gx false := ⟨Group365.side30103,Group365.side30103_sound⟩
def t30104 : Card gx false := ⟨Group365.side30104,Group365.side30104_sound⟩
def t30105 : Card gx false := ⟨Group366.side30105,Group366.side30105_sound⟩
def t30106 : Card gx false := ⟨Group366.side30106,Group366.side30106_sound⟩
def t30107 : Card gx false := ⟨Group366.side30107,Group366.side30107_sound⟩
def t30108 : Card gx false := ⟨Group366.side30108,Group366.side30108_sound⟩
def t30109 : Card gx false := ⟨Group366.side30109,Group366.side30109_sound⟩
def t30110 : Card gy true := ⟨Group366.side30110,Group366.side30110_sound⟩
def t30111 : Card gy true := ⟨Group366.side30111,Group366.side30111_sound⟩
def t30112 : Card gy true := ⟨Group366.side30112,Group366.side30112_sound⟩
def t30113 : Card gy true := ⟨Group366.side30113,Group366.side30113_sound⟩
def t30114 : Card gy true := ⟨Group366.side30114,Group366.side30114_sound⟩
def t30115 : Card gy true := ⟨Group366.side30115,Group366.side30115_sound⟩
def t30116 : Card gx false := ⟨Group366.side30116,Group366.side30116_sound⟩
def t30117 : Card gx false := ⟨Group366.side30117,Group366.side30117_sound⟩
def t30118 : Card gx false := ⟨Group366.side30118,Group366.side30118_sound⟩
def t30119 : Card gx false := ⟨Group366.side30119,Group366.side30119_sound⟩
def t30120 : Card gx false := ⟨Group366.side30120,Group366.side30120_sound⟩
def t30121 : Card gx false := ⟨Group366.side30121,Group366.side30121_sound⟩
def t30122 : Card gy true := ⟨Group366.side30122,Group366.side30122_sound⟩
def t30123 : Card gy true := ⟨Group366.side30123,Group366.side30123_sound⟩
def t30124 : Card gx false := ⟨Group366.side30124,Group366.side30124_sound⟩
def t30125 : Card gx false := ⟨Group366.side30125,Group366.side30125_sound⟩
def t30126 : Card gy true := ⟨Group366.side30126,Group366.side30126_sound⟩
def t30127 : Card gy true := ⟨Group366.side30127,Group366.side30127_sound⟩
def t30128 : Card gx false := ⟨Group366.side30128,Group366.side30128_sound⟩
def t30129 : Card gx false := ⟨Group366.side30129,Group366.side30129_sound⟩
def t30130 : Card gx false := ⟨Group366.side30130,Group366.side30130_sound⟩
def t30131 : Card gx false := ⟨Group366.side30131,Group366.side30131_sound⟩
def t30132 : Card gx false := ⟨Group366.side30132,Group366.side30132_sound⟩
def t30133 : Card gx false := ⟨Group366.side30133,Group366.side30133_sound⟩

def tree11 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 412500000000000000000000000
(.left false 250000000000000000000000000
(.right false 206250000000000000000000000
(.stop 47 t29384 t29385)
(.right false 309375000000000000000000000
(.stop 63 t29384 t29386)
(.left false 125000000000000000000000000
(.stop 47 t29387 t29388)
(.stop 63 t29389 t29388))))
(.right false 206250000000000000000000000
(.left false 375000000000000000000000000
(.stop 63 t29390 t29385)
(.stop 63 t29391 t29385))
(.left false 375000000000000000000000000
(.right false 309375000000000000000000000
(.stop 63 t29390 t29386)
(.right true 213750000000000000000000000
(.stop 63 t29390 t29393)
(.stop 63 t29390 t29392)))
(.right false 309375000000000000000000000
(.left true 213750000000000000000000000
(.stop 63 t29395 t29386)
(.stop 63 t29394 t29386))
(.right true 213750000000000000000000000
(.stop 63 t29391 t29393)
(.stop 127 t29391 t29392))))))
(.right false 618750000000000000000000000
(.left false 250000000000000000000000000
(.left false 125000000000000000000000000
(.right true 213750000000000000000000000
(.stop 63 t29387 t29397)
(.stop 95 t29387 t29396))
(.right true 213750000000000000000000000
(.stop 63 t29389 t29397)
(.right false 515625000000000000000000000
(.stop 63 t29389 t29398)
(.stop 63 t29389 t29399))))
(.left false 375000000000000000000000000
(.right true 213750000000000000000000000
(.right false 515625000000000000000000000
(.stop 63 t29390 t29402)
(.stop 63 t29390 t29403))
(.right false 515625000000000000000000000
(.stop 95 t29390 t29398)
(.left true 213750000000000000000000000
(.stop 63 t29401 t29399)
(.stop 95 t29400 t29399))))
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.stop 63 t29391 t29406)
(.right false 515625000000000000000000000
(.stop 63 t29391 t29404)
(.stop 63 t29391 t29405)))
(.right false 515625000000000000000000000
(.left true 213750000000000000000000000
(.stop 63 t29395 t29398)
(.stop 95 t29394 t29398))
(.left true 213750000000000000000000000
(.stop 95 t29395 t29399)
(.stop 95 t29394 t29399))))))
(.left false 250000000000000000000000000
(.left false 125000000000000000000000000
(.right true 213750000000000000000000000
(.stop 63 t29387 t29408)
(.stop 95 t29387 t29407))
(.right true 213750000000000000000000000
(.stop 63 t29389 t29408)
(.right false 721875000000000000000000000
(.stop 95 t29389 t29409)
(.stop 95 t29389 t29410))))
(.left false 375000000000000000000000000
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.stop 47 t29390 t29412)
(.stop 95 t29390 t29411))
(.left true 213750000000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t29401 t29409)
(.stop 95 t29401 t29410))
(.right false 721875000000000000000000000
(.stop 95 t29400 t29409)
(.stop 95 t29400 t29410))))
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.stop 63 t29391 t29412)
(.stop 95 t29391 t29411))
(.left true 213750000000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t29395 t29409)
(.stop 95 t29395 t29410))
(.right false 721875000000000000000000000
(.stop 95 t29394 t29409)
(.stop 95 t29394 t29410))))))))
(.right false 412500000000000000000000000
(.left false 750000000000000000000000000
(.right false 206250000000000000000000000
(.left false 625000000000000000000000000
(.right false 103125000000000000000000000
(.stop 63 t29413 t29414)
(.stop 63 t29413 t29415))
(.right false 103125000000000000000000000
(.stop 63 t29416 t29414)
(.stop 127 t29416 t29415)))
(.right false 309375000000000000000000000
(.left false 625000000000000000000000000
(.left true 213750000000000000000000000
(.stop 63 t29418 t29386)
(.stop 95 t29417 t29386))
(.left true 213750000000000000000000000
(.stop 63 t29420 t29386)
(.stop 127 t29419 t29386)))
(.left true 213750000000000000000000000
(.left false 625000000000000000000000000
(.stop 95 t29418 t29388)
(.right true 213750000000000000000000000
(.stop 63 t29420 t29393)
(.stop 63 t29420 t29392)))
(.left false 625000000000000000000000000
(.right true 213750000000000000000000000
(.stop 63 t29417 t29393)
(.stop 95 t29417 t29392))
(.right true 213750000000000000000000000
(.stop 63 t29419 t29393)
(.stop 95 t29419 t29392))))))
(.right false 206250000000000000000000000
(.left false 875000000000000000000000000
(.right false 103125000000000000000000000
(.stop 63 t29421 t29414)
(.left true 213750000000000000000000000
(.stop 63 t29423 t29415)
(.stop 63 t29422 t29415)))
(.right false 103125000000000000000000000
(.stop 63 t29424 t29414)
(.left true 213750000000000000000000000
(.stop 63 t29426 t29415)
(.stop 63 t29425 t29415))))
(.right false 309375000000000000000000000
(.left true 213750000000000000000000000
(.left false 875000000000000000000000000
(.stop 63 t29423 t29386)
(.stop 63 t29426 t29386))
(.left false 875000000000000000000000000
(.right true 213750000000000000000000000
(.stop 63 t29422 t29428)
(.stop 95 t29422 t29427))
(.right true 213750000000000000000000000
(.stop 63 t29425 t29428)
(.stop 95 t29425 t29427))))
(.left true 213750000000000000000000000
(.left false 875000000000000000000000000
(.right true 213750000000000000000000000
(.stop 63 t29423 t29393)
(.stop 63 t29423 t29392))
(.right true 213750000000000000000000000
(.stop 63 t29426 t29393)
(.stop 95 t29426 t29392)))
(.right true 213750000000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t29422 t29393)
(.stop 95 t29425 t29393))
(.left false 875000000000000000000000000
(.stop 95 t29422 t29392)
(.stop 95 t29425 t29392)))))))
(.left false 750000000000000000000000000
(.right false 618750000000000000000000000
(.right true 213750000000000000000000000
(.left false 625000000000000000000000000
(.right true 124687500000000000000000000
(.stop 63 t29413 t29406)
(.left true 213750000000000000000000000
(.stop 63 t29418 t29431)
(.stop 95 t29417 t29431)))
(.left true 213750000000000000000000000
(.stop 95 t29420 t29397)
(.right true 124687500000000000000000000
(.stop 63 t29419 t29406)
(.stop 95 t29419 t29431))))
(.left true 213750000000000000000000000
(.right false 515625000000000000000000000
(.left false 625000000000000000000000000
(.stop 95 t29418 t29398)
(.stop 95 t29420 t29398))
(.left false 625000000000000000000000000
(.stop 95 t29418 t29399)
(.stop 95 t29420 t29399)))
(.left false 625000000000000000000000000
(.right false 515625000000000000000000000
(.stop 95 t29417 t29398)
(.stop 95 t29417 t29399))
(.right false 515625000000000000000000000
(.stop 95 t29419 t29398)
(.right true 267187500000000000000000000
(.stop 95 t29419 t29430)
(.stop 95 t29419 t29429))))))
(.right true 213750000000000000000000000
(.left true 213750000000000000000000000
(.left false 625000000000000000000000000
(.stop 95 t29418 t29408)
(.stop 95 t29420 t29408))
(.left false 625000000000000000000000000
(.right true 124687500000000000000000000
(.stop 63 t29417 t29412)
(.stop 95 t29417 t29411))
(.right true 124687500000000000000000000
(.stop 63 t29419 t29412)
(.stop 95 t29419 t29411))))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t29439 t29409)
(.stop 95 t29439 t29410))
(.left false 625000000000000000000000000
(.stop 95 t29437 t29407)
(.stop 95 t29438 t29407)))
(.left false 625000000000000000000000000
(.right false 721875000000000000000000000
(.right true 267187500000000000000000000
(.stop 95 t29417 t29433)
(.stop 95 t29417 t29432))
(.right true 267187500000000000000000000
(.stop 95 t29417 t29435)
(.stop 95 t29417 t29434)))
(.right true 267187500000000000000000000
(.stop 127 t29419 t29436)
(.right false 721875000000000000000000000
(.stop 95 t29419 t29432)
(.stop 95 t29419 t29434)))))))
(.right false 618750000000000000000000000
(.right true 213750000000000000000000000
(.left true 213750000000000000000000000
(.left false 875000000000000000000000000
(.right true 124687500000000000000000000
(.stop 63 t29423 t29406)
(.stop 95 t29423 t29431))
(.right true 124687500000000000000000000
(.stop 63 t29426 t29406)
(.stop 95 t29426 t29431)))
(.right true 124687500000000000000000000
(.left false 875000000000000000000000000
(.stop 63 t29422 t29406)
(.stop 63 t29425 t29406))
(.left false 875000000000000000000000000
(.stop 95 t29422 t29431)
(.stop 95 t29425 t29431))))
(.left true 213750000000000000000000000
(.right false 515625000000000000000000000
(.left true 124687500000000000000000000
(.stop 63 t29443 t29398)
(.stop 95 t29442 t29398))
(.left true 124687500000000000000000000
(.stop 63 t29443 t29399)
(.stop 95 t29442 t29399)))
(.right false 515625000000000000000000000
(.left false 875000000000000000000000000
(.right true 267187500000000000000000000
(.stop 95 t29422 t29441)
(.stop 95 t29422 t29440))
(.right true 267187500000000000000000000
(.stop 95 t29425 t29441)
(.stop 95 t29425 t29440)))
(.left false 875000000000000000000000000
(.right true 267187500000000000000000000
(.stop 95 t29422 t29430)
(.stop 95 t29422 t29429))
(.right true 267187500000000000000000000
(.stop 95 t29425 t29430)
(.stop 95 t29425 t29429))))))
(.right true 213750000000000000000000000
(.left true 213750000000000000000000000
(.right true 124687500000000000000000000
(.stop 63 t29449 t29412)
(.left false 875000000000000000000000000
(.stop 63 t29423 t29411)
(.stop 63 t29426 t29411)))
(.right true 124687500000000000000000000
(.left false 875000000000000000000000000
(.stop 63 t29422 t29412)
(.stop 63 t29425 t29412))
(.left false 875000000000000000000000000
(.stop 95 t29422 t29411)
(.stop 95 t29425 t29411))))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t29443 t29409)
(.stop 95 t29443 t29410))
(.left false 875000000000000000000000000
(.stop 95 t29447 t29407)
(.stop 95 t29448 t29407)))
(.right true 267187500000000000000000000
(.left false 875000000000000000000000000
(.stop 127 t29422 t29436)
(.stop 127 t29425 t29436))
(.left false 875000000000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t29422 t29432)
(.stop 95 t29422 t29434))
(.left true 267187500000000000000000000
(.stop 127 t29446 t29445)
(.stop 127 t29444 t29445))))))))))

theorem tree11_ok : Route.test 92 359 60117235315188 tree11 x1 y1 = true := by
  decide +kernel

def tree10 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 412500000000000000000000000
(.left false 250000000000000000000000000
(.right false 206250000000000000000000000
(.stop 63 t29384 t29450)
(.right false 309375000000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t29387 t29451)
(.stop 63 t29389 t29451))
(.left false 125000000000000000000000000
(.stop 63 t29387 t29452)
(.stop 159 t29389 t29452))))
(.right false 206250000000000000000000000
(.left false 375000000000000000000000000
(.right false 103125000000000000000000000
(.stop 47 t29390 t29453)
(.stop 63 t29390 t29454))
(.right false 103125000000000000000000000
(.stop 63 t29391 t29453)
(.stop 95 t29391 t29454)))
(.left false 375000000000000000000000000
(.right false 309375000000000000000000000
(.left true 213750000000000000000000000
(.stop 63 t29401 t29451)
(.stop 95 t29400 t29451))
(.left true 213750000000000000000000000
(.stop 95 t29401 t29452)
(.left false 312500000000000000000000000
(.stop 95 t29455 t29452)
(.stop 95 t29456 t29452))))
(.right false 309375000000000000000000000
(.left true 213750000000000000000000000
(.stop 63 t29395 t29451)
(.right false 257812500000000000000000000
(.stop 63 t29394 t29457)
(.stop 95 t29394 t29458)))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 63 t29464 t29452)
(.stop 95 t29463 t29452))
(.right false 360937500000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t29459 t29460)
(.stop 95 t29461 t29460))
(.left false 437500000000000000000000000
(.stop 95 t29459 t29462)
(.stop 127 t29461 t29462))))))))
(.right false 618750000000000000000000000
(.left false 250000000000000000000000000
(.right false 515625000000000000000000000
(.left false 125000000000000000000000000
(.stop 95 t29387 t29465)
(.left false 187500000000000000000000000
(.stop 95 t29466 t29465)
(.left true 213750000000000000000000000
(.stop 95 t29468 t29465)
(.stop 95 t29467 t29465))))
(.left false 125000000000000000000000000
(.left false 62500000000000000000000000
(.stop 95 t29469 t29470)
(.stop 95 t29471 t29470))
(.left false 187500000000000000000000000
(.right false 567187500000000000000000000
(.stop 95 t29466 t29472)
(.left true 213750000000000000000000000
(.stop 95 t29475 t29474)
(.stop 95 t29473 t29474)))
(.left true 213750000000000000000000000
(.right false 567187500000000000000000000
(.stop 95 t29468 t29472)
(.stop 95 t29468 t29474))
(.right false 567187500000000000000000000
(.stop 95 t29467 t29472)
(.stop 127 t29467 t29474))))))
(.left false 375000000000000000000000000
(.right false 515625000000000000000000000
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t29480 t29465)
(.left false 312500000000000000000000000
(.stop 95 t29478 t29465)
(.stop 95 t29479 t29465)))
(.left false 312500000000000000000000000
(.right false 464062500000000000000000000
(.stop 95 t29455 t29476)
(.stop 95 t29455 t29477))
(.right false 464062500000000000000000000
(.stop 95 t29456 t29476)
(.stop 127 t29456 t29477))))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t29480 t29470)
(.left false 312500000000000000000000000
(.stop 95 t29478 t29470)
(.stop 127 t29479 t29470)))
(.left false 312500000000000000000000000
(.right false 567187500000000000000000000
(.stop 127 t29455 t29472)
(.stop 127 t29455 t29474))
(.right false 567187500000000000000000000
(.stop 127 t29456 t29472)
(.left true 267187500000000000000000000
(.stop 127 t29482 t29474)
(.stop 127 t29481 t29474))))))
(.right false 515625000000000000000000000
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t29464 t29465)
(.right false 464062500000000000000000000
(.stop 95 t29463 t29476)
(.stop 95 t29463 t29477)))
(.left false 437500000000000000000000000
(.right false 464062500000000000000000000
(.stop 127 t29459 t29476)
(.stop 127 t29459 t29477))
(.right false 464062500000000000000000000
(.stop 127 t29461 t29476)
(.left true 267187500000000000000000000
(.stop 127 t29484 t29477)
(.stop 127 t29483 t29477)))))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t29464 t29470)
(.left false 437500000000000000000000000
(.stop 127 t29487 t29470)
(.stop 127 t29488 t29470)))
(.left false 437500000000000000000000000
(.right false 567187500000000000000000000
(.stop 191 t29459 t29472)
(.left true 267187500000000000000000000
(.stop 127 t29486 t29474)
(.stop 127 t29485 t29474)))
(.left true 267187500000000000000000000
(.right false 567187500000000000000000000
(.stop 127 t29484 t29472)
(.stop 127 t29484 t29474))
(.right false 567187500000000000000000000
(.stop 127 t29483 t29472)
(.stop 159 t29483 t29474))))))))
(.left false 250000000000000000000000000
(.left false 125000000000000000000000000
(.right false 721875000000000000000000000
(.left false 62500000000000000000000000
(.stop 95 t29469 t29489)
(.right false 670312500000000000000000000
(.stop 95 t29471 t29490)
(.left true 213750000000000000000000000
(.stop 95 t29493 t29492)
(.stop 95 t29491 t29492))))
(.left false 62500000000000000000000000
(.right false 773437500000000000000000000
(.stop 95 t29469 t29494)
(.stop 95 t29469 t29495))
(.right false 773437500000000000000000000
(.left true 213750000000000000000000000
(.stop 95 t29493 t29494)
(.stop 95 t29491 t29494))
(.left true 213750000000000000000000000
(.stop 95 t29493 t29495)
(.stop 127 t29491 t29495)))))
(.right false 721875000000000000000000000
(.left false 187500000000000000000000000
(.left true 213750000000000000000000000
(.right false 670312500000000000000000000
(.stop 95 t29475 t29490)
(.stop 95 t29475 t29492))
(.right false 670312500000000000000000000
(.stop 95 t29473 t29490)
(.left false 156250000000000000000000000
(.stop 95 t29496 t29492)
(.stop 95 t29497 t29492))))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t29501 t29489)
(.right false 670312500000000000000000000
(.stop 95 t29500 t29490)
(.stop 95 t29500 t29492)))
(.right false 670312500000000000000000000
(.stop 159 t29467 t29490)
(.left false 218750000000000000000000000
(.stop 127 t29498 t29492)
(.stop 127 t29499 t29492)))))
(.left false 187500000000000000000000000
(.left true 213750000000000000000000000
(.right false 773437500000000000000000000
(.stop 127 t29475 t29494)
(.left true 124687500000000000000000000
(.stop 95 t29503 t29495)
(.stop 95 t29502 t29495)))
(.right false 773437500000000000000000000
(.left false 156250000000000000000000000
(.stop 95 t29496 t29494)
(.stop 127 t29497 t29494))
(.left false 156250000000000000000000000
(.stop 95 t29496 t29495)
(.stop 127 t29497 t29495))))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t29501 t29504)
(.right false 773437500000000000000000000
(.stop 95 t29500 t29494)
(.stop 95 t29500 t29495)))
(.right false 773437500000000000000000000
(.left false 218750000000000000000000000
(.stop 127 t29498 t29494)
(.stop 127 t29499 t29494))
(.left false 218750000000000000000000000
(.stop 127 t29498 t29495)
(.stop 127 t29499 t29495)))))))
(.left false 375000000000000000000000000
(.left true 213750000000000000000000000
(.right false 721875000000000000000000000
(.left true 124687500000000000000000000
(.right false 670312500000000000000000000
(.stop 95 t29480 t29490)
(.stop 127 t29480 t29492))
(.left false 312500000000000000000000000
(.right false 670312500000000000000000000
(.stop 95 t29478 t29490)
(.stop 95 t29478 t29492))
(.stop 159 t29479 t29489)))
(.left true 124687500000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t29507 t29504)
(.stop 127 t29508 t29504))
(.left false 312500000000000000000000000
(.right false 773437500000000000000000000
(.stop 95 t29478 t29494)
(.stop 95 t29478 t29495))
(.stop 159 t29479 t29504))))
(.right false 721875000000000000000000000
(.left false 312500000000000000000000000
(.right false 670312500000000000000000000
(.left false 281250000000000000000000000
(.stop 127 t29505 t29490)
(.stop 127 t29506 t29490))
(.left false 281250000000000000000000000
(.stop 127 t29505 t29492)
(.stop 127 t29506 t29492)))
(.right false 670312500000000000000000000
(.left true 267187500000000000000000000
(.stop 127 t29482 t29490)
(.stop 159 t29481 t29490))
(.left true 267187500000000000000000000
(.stop 127 t29482 t29492)
(.stop 159 t29481 t29492))))
(.left false 312500000000000000000000000
(.right false 773437500000000000000000000
(.left false 281250000000000000000000000
(.stop 127 t29505 t29494)
(.stop 127 t29506 t29494))
(.left false 281250000000000000000000000
(.stop 127 t29505 t29495)
(.stop 127 t29506 t29495)))
(.left true 267187500000000000000000000
(.right false 773437500000000000000000000
(.stop 127 t29482 t29494)
(.stop 127 t29482 t29495))
(.right false 773437500000000000000000000
(.stop 159 t29481 t29494)
(.stop 127 t29481 t29495))))))
(.left true 213750000000000000000000000
(.right false 721875000000000000000000000
(.left true 124687500000000000000000000
(.left true 66796875000000000000000000
(.stop 95 t29510 t29489)
(.stop 95 t29509 t29489))
(.left false 437500000000000000000000000
(.stop 127 t29487 t29489)
(.stop 127 t29488 t29489)))
(.left true 124687500000000000000000000
(.left true 66796875000000000000000000
(.stop 95 t29510 t29504)
(.stop 127 t29509 t29504))
(.left false 437500000000000000000000000
(.stop 127 t29487 t29504)
(.stop 127 t29488 t29504))))
(.right false 721875000000000000000000000
(.left false 437500000000000000000000000
(.left true 267187500000000000000000000
(.right false 670312500000000000000000000
(.stop 127 t29486 t29490)
(.stop 127 t29486 t29492))
(.right false 670312500000000000000000000
(.stop 159 t29485 t29490)
(.stop 127 t29485 t29492)))
(.left true 267187500000000000000000000
(.stop 191 t29484 t29489)
(.stop 255 t29483 t29489)))
(.left false 437500000000000000000000000
(.left true 267187500000000000000000000
(.stop 159 t29486 t29504)
(.stop 191 t29485 t29504))
(.left true 267187500000000000000000000
(.stop 159 t29484 t29504)
(.stop 159 t29483 t29504)))))))))
(.right false 412500000000000000000000000
(.left false 750000000000000000000000000
(.right false 206250000000000000000000000
(.left false 625000000000000000000000000
(.right false 103125000000000000000000000
(.stop 63 t29413 t29453)
(.left true 213750000000000000000000000
(.stop 63 t29418 t29454)
(.stop 95 t29417 t29454)))
(.right false 103125000000000000000000000
(.left true 213750000000000000000000000
(.stop 47 t29420 t29453)
(.stop 63 t29419 t29453))
(.left true 213750000000000000000000000
(.stop 63 t29420 t29454)
(.right false 154687500000000000000000000
(.stop 63 t29419 t29511)
(.stop 95 t29419 t29512)))))
(.right false 309375000000000000000000000
(.left false 625000000000000000000000000
(.left true 213750000000000000000000000
(.stop 95 t29418 t29451)
(.right false 257812500000000000000000000
(.stop 95 t29417 t29457)
(.left false 562500000000000000000000000
(.stop 95 t29513 t29458)
(.stop 95 t29514 t29458))))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 63 t29519 t29451)
(.stop 95 t29438 t29451))
(.right false 257812500000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t29515 t29457)
(.stop 95 t29516 t29457))
(.left false 687500000000000000000000000
(.stop 127 t29515 t29458)
(.left true 267187500000000000000000000
(.stop 95 t29518 t29458)
(.stop 127 t29517 t29458))))))
(.left true 213750000000000000000000000
(.left false 625000000000000000000000000
(.left true 124687500000000000000000000
(.stop 63 t29526 t29452)
(.stop 95 t29437 t29452))
(.left true 124687500000000000000000000
(.stop 63 t29519 t29452)
(.stop 159 t29438 t29452)))
(.left false 625000000000000000000000000
(.right false 360937500000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t29513 t29460)
(.stop 159 t29514 t29460))
(.left false 562500000000000000000000000
(.stop 159 t29513 t29462)
(.left true 267187500000000000000000000
(.stop 127 t29521 t29462)
(.stop 127 t29520 t29462))))
(.right false 360937500000000000000000000
(.left false 687500000000000000000000000
(.left true 267187500000000000000000000
(.stop 95 t29523 t29460)
(.stop 127 t29522 t29460))
(.left true 267187500000000000000000000
(.stop 127 t29518 t29460)
(.stop 191 t29517 t29460)))
(.left true 267187500000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t29523 t29462)
(.stop 127 t29518 t29462))
(.left false 687500000000000000000000000
(.stop 159 t29522 t29462)
(.right true 298750000000000000000000000
(.stop 95 t29517 t29524)
(.stop 159 t29517 t29525)))))))))
(.right false 206250000000000000000000000
(.right false 103125000000000000000000000
(.left false 875000000000000000000000000
(.left true 213750000000000000000000000
(.stop 63 t29423 t29453)
(.stop 95 t29422 t29453))
(.left true 213750000000000000000000000
(.stop 63 t29426 t29453)
(.stop 95 t29425 t29453)))
(.left false 875000000000000000000000000
(.left true 213750000000000000000000000
(.stop 63 t29423 t29454)
(.right false 154687500000000000000000000
(.stop 95 t29422 t29511)
(.stop 159 t29422 t29512)))
(.left true 213750000000000000000000000
(.stop 63 t29426 t29454)
(.right false 154687500000000000000000000
(.stop 95 t29425 t29511)
(.left false 937500000000000000000000000
(.stop 95 t29527 t29512)
(.stop 95 t29528 t29512))))))
(.right false 309375000000000000000000000
(.left true 213750000000000000000000000
(.left false 875000000000000000000000000
(.left true 124687500000000000000000000
(.stop 63 t29543 t29451)
(.stop 95 t29447 t29451))
(.left true 124687500000000000000000000
(.stop 63 t29544 t29451)
(.stop 95 t29448 t29451)))
(.left false 875000000000000000000000000
(.right false 257812500000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t29529 t29457)
(.stop 159 t29530 t29457))
(.left false 812500000000000000000000000
(.left true 267187500000000000000000000
(.stop 95 t29532 t29458)
(.stop 159 t29531 t29458))
(.left true 267187500000000000000000000
(.stop 95 t29534 t29458)
(.stop 191 t29533 t29458))))
(.right false 257812500000000000000000000
(.left false 937500000000000000000000000
(.right false 232031250000000000000000000
(.stop 95 t29527 t29535)
(.stop 127 t29527 t29536))
(.right false 232031250000000000000000000
(.stop 95 t29528 t29535)
(.stop 127 t29528 t29536)))
(.left false 937500000000000000000000000
(.left true 267187500000000000000000000
(.stop 95 t29540 t29458)
(.right false 283593750000000000000000000
(.stop 127 t29537 t29538)
(.stop 127 t29537 t29539)))
(.left true 267187500000000000000000000
(.stop 95 t29542 t29458)
(.right false 283593750000000000000000000
(.stop 127 t29541 t29538)
(.stop 127 t29541 t29539)))))))
(.left true 213750000000000000000000000
(.left false 875000000000000000000000000
(.left true 124687500000000000000000000
(.stop 63 t29543 t29452)
(.right false 360937500000000000000000000
(.stop 95 t29447 t29460)
(.stop 95 t29447 t29462)))
(.left true 124687500000000000000000000
(.stop 63 t29544 t29452)
(.right false 360937500000000000000000000
(.stop 95 t29448 t29460)
(.stop 95 t29448 t29462))))
(.left false 875000000000000000000000000
(.right false 360937500000000000000000000
(.left false 812500000000000000000000000
(.left true 267187500000000000000000000
(.stop 127 t29532 t29460)
(.right true 298750000000000000000000000
(.stop 95 t29531 t29545)
(.stop 159 t29531 t29546)))
(.left true 267187500000000000000000000
(.stop 127 t29534 t29460)
(.right true 298750000000000000000000000
(.stop 95 t29533 t29545)
(.stop 159 t29533 t29546))))
(.left true 267187500000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t29532 t29462)
(.stop 127 t29534 t29462))
(.left false 812500000000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t29531 t29524)
(.stop 191 t29531 t29525))
(.right true 298750000000000000000000000
(.stop 95 t29533 t29524)
(.stop 191 t29533 t29525)))))
(.right false 360937500000000000000000000
(.left true 267187500000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t29540 t29460)
(.stop 127 t29542 t29460))
(.left false 937500000000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t29537 t29545)
(.stop 191 t29537 t29546))
(.right true 298750000000000000000000000
(.stop 95 t29541 t29545)
(.stop 191 t29541 t29546))))
(.left true 267187500000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t29540 t29462)
(.stop 159 t29542 t29462))
(.left false 937500000000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t29537 t29524)
(.stop 255 t29537 t29525))
(.right true 298750000000000000000000000
(.stop 95 t29541 t29524)
(.stop 255 t29541 t29525))))))))))
(.left false 750000000000000000000000000
(.right false 618750000000000000000000000
(.left true 213750000000000000000000000
(.right false 515625000000000000000000000
(.left false 625000000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t29526 t29465)
(.right false 464062500000000000000000000
(.stop 95 t29437 t29476)
(.stop 95 t29437 t29477)))
(.left true 124687500000000000000000000
(.stop 95 t29519 t29465)
(.right false 464062500000000000000000000
(.stop 95 t29438 t29476)
(.stop 95 t29438 t29477))))
(.left false 625000000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t29526 t29470)
(.right false 567187500000000000000000000
(.stop 127 t29437 t29472)
(.stop 127 t29437 t29474)))
(.left true 124687500000000000000000000
(.stop 95 t29519 t29470)
(.right false 567187500000000000000000000
(.stop 127 t29438 t29472)
(.stop 127 t29438 t29474)))))
(.right false 515625000000000000000000000
(.left false 625000000000000000000000000
(.right false 464062500000000000000000000
(.left false 562500000000000000000000000
(.left true 267187500000000000000000000
(.stop 127 t29548 t29476)
(.stop 127 t29547 t29476))
(.left true 267187500000000000000000000
(.stop 127 t29521 t29476)
(.stop 159 t29520 t29476)))
(.left true 267187500000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t29548 t29477)
(.stop 127 t29521 t29477))
(.left false 562500000000000000000000000
(.stop 159 t29547 t29477)
(.stop 159 t29520 t29477))))
(.right false 464062500000000000000000000
(.left true 267187500000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t29523 t29476)
(.stop 127 t29518 t29476))
(.left false 687500000000000000000000000
(.stop 191 t29522 t29476)
(.right true 298750000000000000000000000
(.stop 95 t29517 t29549)
(.stop 159 t29517 t29550))))
(.left true 267187500000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t29523 t29477)
(.stop 159 t29518 t29477))
(.left false 687500000000000000000000000
(.stop 191 t29522 t29477)
(.stop 191 t29517 t29477)))))
(.left false 625000000000000000000000000
(.left true 267187500000000000000000000
(.left false 562500000000000000000000000
(.right false 567187500000000000000000000
(.stop 127 t29548 t29472)
(.stop 127 t29548 t29474))
(.right false 567187500000000000000000000
(.stop 127 t29521 t29472)
(.stop 127 t29521 t29474)))
(.left false 562500000000000000000000000
(.right false 567187500000000000000000000
(.stop 159 t29547 t29472)
(.stop 159 t29547 t29474))
(.right false 567187500000000000000000000
(.stop 159 t29520 t29472)
(.stop 159 t29520 t29474))))
(.left true 267187500000000000000000000
(.right false 567187500000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t29523 t29472)
(.stop 127 t29518 t29472))
(.stop 255 t29551 t29474))
(.right false 567187500000000000000000000
(.left false 687500000000000000000000000
(.stop 159 t29522 t29472)
(.stop 159 t29517 t29472))
(.left false 687500000000000000000000000
(.stop 159 t29522 t29474)
(.stop 159 t29517 t29474)))))))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.right false 721875000000000000000000000
(.left false 625000000000000000000000000
(.left true 66796875000000000000000000
(.stop 95 t29560 t29489)
(.stop 95 t29559 t29489))
(.left true 66796875000000000000000000
(.stop 95 t29562 t29489)
(.stop 95 t29561 t29489)))
(.left false 625000000000000000000000000
(.left true 66796875000000000000000000
(.stop 95 t29560 t29504)
(.stop 95 t29559 t29504))
(.left true 66796875000000000000000000
(.stop 95 t29562 t29504)
(.stop 95 t29561 t29504))))
(.left false 625000000000000000000000000
(.right false 721875000000000000000000000
(.left true 173671875000000000000000000
(.stop 127 t29556 t29489)
(.stop 127 t29555 t29489))
(.left true 173671875000000000000000000
(.stop 127 t29556 t29504)
(.stop 127 t29555 t29504)))
(.right false 721875000000000000000000000
(.left true 173671875000000000000000000
(.stop 95 t29558 t29489)
(.stop 127 t29557 t29489))
(.left true 173671875000000000000000000
(.stop 95 t29558 t29504)
(.stop 127 t29557 t29504)))))
(.left false 625000000000000000000000000
(.right false 721875000000000000000000000
(.left true 267187500000000000000000000
(.left false 562500000000000000000000000
(.stop 191 t29548 t29489)
(.stop 191 t29521 t29489))
(.left false 562500000000000000000000000
(.stop 191 t29547 t29489)
(.stop 191 t29520 t29489)))
(.left true 267187500000000000000000000
(.left false 562500000000000000000000000
(.stop 159 t29548 t29504)
(.stop 159 t29521 t29504))
(.left false 562500000000000000000000000
(.stop 159 t29547 t29504)
(.stop 127 t29520 t29504))))
(.right false 721875000000000000000000000
(.left true 267187500000000000000000000
(.left true 244921875000000000000000000
(.stop 159 t29553 t29489)
(.stop 191 t29552 t29489))
(.left false 687500000000000000000000000
(.stop 191 t29522 t29489)
(.stop 191 t29517 t29489)))
(.left true 267187500000000000000000000
(.left true 244921875000000000000000000
(.stop 127 t29553 t29504)
(.stop 127 t29552 t29504))
(.stop 191 t29554 t29504))))))
(.right false 618750000000000000000000000
(.left true 213750000000000000000000000
(.right false 515625000000000000000000000
(.left true 124687500000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t29543 t29465)
(.stop 95 t29544 t29465))
(.left false 875000000000000000000000000
(.right false 464062500000000000000000000
(.stop 95 t29447 t29476)
(.stop 95 t29447 t29477))
(.right false 464062500000000000000000000
(.stop 95 t29448 t29476)
(.stop 127 t29448 t29477))))
(.left true 124687500000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t29543 t29470)
(.stop 95 t29544 t29470))
(.left false 875000000000000000000000000
(.left true 173671875000000000000000000
(.stop 95 t29568 t29470)
(.stop 127 t29567 t29470))
(.left true 173671875000000000000000000
(.stop 95 t29570 t29470)
(.stop 127 t29569 t29470)))))
(.right false 515625000000000000000000000
(.left false 875000000000000000000000000
(.left true 267187500000000000000000000
(.right false 464062500000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t29532 t29476)
(.stop 159 t29534 t29476))
(.left false 812500000000000000000000000
(.stop 159 t29532 t29477)
(.stop 159 t29534 t29477)))
(.right false 464062500000000000000000000
(.left false 812500000000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t29531 t29549)
(.stop 191 t29531 t29550))
(.right true 298750000000000000000000000
(.stop 95 t29533 t29549)
(.stop 191 t29533 t29550)))
(.left false 812500000000000000000000000
(.stop 255 t29531 t29477)
(.stop 255 t29533 t29477))))
(.left true 267187500000000000000000000
(.right false 464062500000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t29540 t29476)
(.stop 159 t29542 t29476))
(.left false 937500000000000000000000000
(.stop 159 t29540 t29477)
(.stop 159 t29542 t29477)))
(.right false 464062500000000000000000000
(.left false 937500000000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t29537 t29549)
(.stop 191 t29537 t29550))
(.right true 298750000000000000000000000
(.stop 95 t29541 t29549)
(.stop 191 t29541 t29550)))
(.left false 937500000000000000000000000
(.stop 191 t29537 t29477)
(.stop 191 t29541 t29477)))))
(.left false 875000000000000000000000000
(.left true 267187500000000000000000000
(.right false 567187500000000000000000000
(.left true 244921875000000000000000000
(.stop 127 t29565 t29472)
(.stop 159 t29564 t29472))
(.stop 191 t29566 t29474))
(.right false 567187500000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t29531 t29472)
(.stop 159 t29533 t29472))
(.stop 255 t29563 t29474)))
(.left true 267187500000000000000000000
(.right false 567187500000000000000000000
(.stop 191 t29446 t29472)
(.stop 191 t29446 t29474))
(.right false 567187500000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t29537 t29472)
(.stop 159 t29541 t29472))
(.stop 191 t29444 t29474))))))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.right false 721875000000000000000000000
(.left false 875000000000000000000000000
(.left true 66796875000000000000000000
(.stop 95 t29574 t29489)
(.stop 95 t29573 t29489))
(.left true 66796875000000000000000000
(.stop 95 t29576 t29489)
(.stop 95 t29575 t29489)))
(.left false 875000000000000000000000000
(.left true 66796875000000000000000000
(.stop 95 t29574 t29504)
(.stop 95 t29573 t29504))
(.left true 66796875000000000000000000
(.stop 95 t29576 t29504)
(.stop 95 t29575 t29504))))
(.left false 875000000000000000000000000
(.right false 721875000000000000000000000
(.left true 173671875000000000000000000
(.stop 95 t29568 t29489)
(.stop 127 t29567 t29489))
(.left true 173671875000000000000000000
(.stop 95 t29568 t29504)
(.stop 127 t29567 t29504)))
(.right false 721875000000000000000000000
(.left true 173671875000000000000000000
(.stop 95 t29570 t29489)
(.stop 127 t29569 t29489))
(.stop 159 t29448 t29504))))
(.right false 721875000000000000000000000
(.left false 875000000000000000000000000
(.left true 267187500000000000000000000
(.left true 244921875000000000000000000
(.stop 127 t29565 t29489)
(.stop 159 t29564 t29489))
(.right false 670312500000000000000000000
(.stop 159 t29563 t29490)
(.stop 159 t29563 t29492)))
(.left true 267187500000000000000000000
(.left true 244921875000000000000000000
(.stop 127 t29572 t29489)
(.stop 159 t29571 t29489))
(.right false 670312500000000000000000000
(.stop 159 t29444 t29490)
(.stop 159 t29444 t29492))))
(.left false 875000000000000000000000000
(.left true 267187500000000000000000000
(.stop 191 t29566 t29504)
(.stop 159 t29563 t29504))
(.left true 267187500000000000000000000
(.stop 159 t29446 t29504)
(.stop 159 t29444 t29504)))))))))

theorem tree10_ok : Route.test 92 359 60117235315188 tree10 x1 y0 = true := by
  decide +kernel

def tree01 : Route gx gy :=
(.left false 500000000000000000000000000
(.left true 1463750000000000000000000000
(.right false 412500000000000000000000000
(.left false 250000000000000000000000000
(.left true 579687500000000000000000000
(.right false 206250000000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t29577 t29385)
(.stop 63 t29578 t29385))
(.left false 125000000000000000000000000
(.right false 309375000000000000000000000
(.stop 47 t29577 t29386)
(.stop 95 t29577 t29388))
(.left true 358671875000000000000000000
(.right false 309375000000000000000000000
(.stop 47 t29579 t29386)
(.stop 63 t29579 t29388))
(.right false 309375000000000000000000000
(.stop 47 t29580 t29386)
(.stop 63 t29580 t29388)))))
(.left true 948046875000000000000000000
(.right false 206250000000000000000000000
(.stop 47 t29581 t29385)
(.left false 125000000000000000000000000
(.stop 47 t29582 t29583)
(.stop 63 t29584 t29583)))
(.left false 125000000000000000000000000
(.stop 31 t29585 t29586)
(.stop 31 t29587 t29586))))
(.left true 579687500000000000000000000
(.right false 206250000000000000000000000
(.left false 375000000000000000000000000
(.left true 358671875000000000000000000
(.stop 47 t29588 t29385)
(.stop 63 t29589 t29385))
(.left true 358671875000000000000000000
(.stop 63 t29590 t29385)
(.right false 103125000000000000000000000
(.stop 47 t29591 t29414)
(.stop 63 t29591 t29415))))
(.left false 375000000000000000000000000
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.stop 63 t29588 t29386)
(.stop 95 t29589 t29386))
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.stop 63 t29588 t29393)
(.stop 63 t29588 t29392))
(.left true 450761718750000000000000000
(.stop 95 t29592 t29388)
(.stop 63 t29593 t29388))))
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.stop 95 t29590 t29386)
(.left true 450761718750000000000000000
(.stop 63 t29594 t29386)
(.stop 63 t29595 t29386)))
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.stop 63 t29590 t29393)
(.stop 95 t29590 t29392))
(.right true 213750000000000000000000000
(.stop 95 t29591 t29393)
(.left true 450761718750000000000000000
(.stop 95 t29594 t29392)
(.stop 95 t29595 t29392)))))))
(.left true 948046875000000000000000000
(.left false 375000000000000000000000000
(.right false 206250000000000000000000000
(.stop 47 t29596 t29385)
(.left true 745449218750000000000000000
(.stop 63 t29597 t29583)
(.stop 47 t29598 t29583)))
(.right false 206250000000000000000000000
(.left true 745449218750000000000000000
(.stop 47 t29599 t29385)
(.stop 47 t29600 t29385))
(.left true 745449218750000000000000000
(.right false 309375000000000000000000000
(.stop 47 t29599 t29386)
(.stop 95 t29599 t29388))
(.stop 47 t29600 t29583))))
(.left false 375000000000000000000000000
(.stop 47 t29601 t29586)
(.left true 1187480468750000000000000000
(.stop 47 t29602 t29586)
(.stop 31 t29603 t29586))))))
(.left false 250000000000000000000000000
(.left true 579687500000000000000000000
(.right false 618750000000000000000000000
(.left false 125000000000000000000000000
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.stop 63 t29604 t29397)
(.stop 95 t29604 t29396))
(.right false 515625000000000000000000000
(.stop 63 t29605 t29606)
(.right true 213750000000000000000000000
(.stop 47 t29605 t29403)
(.stop 63 t29605 t29399))))
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.stop 63 t29579 t29397)
(.right false 515625000000000000000000000
(.stop 63 t29579 t29398)
(.stop 95 t29579 t29399)))
(.right false 515625000000000000000000000
(.left true 450761718750000000000000000
(.stop 63 t29607 t29606)
(.stop 63 t29608 t29606))
(.left true 450761718750000000000000000
(.right true 213750000000000000000000000
(.stop 47 t29607 t29403)
(.stop 63 t29607 t29399))
(.right true 213750000000000000000000000
(.stop 47 t29608 t29403)
(.stop 63 t29608 t29399))))))
(.left false 125000000000000000000000000
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.stop 63 t29604 t29408)
(.right false 721875000000000000000000000
(.stop 63 t29604 t29409)
(.stop 63 t29604 t29410)))
(.right true 213750000000000000000000000
(.stop 63 t29605 t29408)
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.stop 63 t29609 t29409)
(.stop 63 t29609 t29410))
(.right false 721875000000000000000000000
(.stop 63 t29610 t29409)
(.stop 63 t29610 t29410)))))
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.stop 63 t29579 t29408)
(.right false 721875000000000000000000000
(.stop 95 t29579 t29409)
(.left false 187500000000000000000000000
(.stop 63 t29611 t29410)
(.stop 95 t29612 t29410))))
(.right true 213750000000000000000000000
(.left true 450761718750000000000000000
(.stop 63 t29607 t29408)
(.stop 63 t29608 t29408))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.stop 95 t29607 t29409)
(.left false 187500000000000000000000000
(.stop 63 t29613 t29410)
(.stop 95 t29614 t29410)))
(.right false 721875000000000000000000000
(.stop 95 t29608 t29409)
(.left false 187500000000000000000000000
(.stop 63 t29615 t29410)
(.stop 63 t29616 t29410))))))))
(.left true 948046875000000000000000000
(.right false 618750000000000000000000000
(.left false 125000000000000000000000000
(.left true 745449218750000000000000000
(.stop 47 t29617 t29618)
(.stop 47 t29619 t29618))
(.left true 745449218750000000000000000
(.right false 515625000000000000000000000
(.stop 47 t29620 t29606)
(.stop 47 t29620 t29621))
(.stop 47 t29622 t29618)))
(.left false 125000000000000000000000000
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.stop 47 t29617 t29623)
(.stop 63 t29617 t29624))
(.stop 47 t29619 t29625))
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.stop 63 t29620 t29623)
(.left false 187500000000000000000000000
(.stop 63 t29626 t29624)
(.stop 63 t29627 t29624)))
(.stop 63 t29622 t29625))))
(.right false 618750000000000000000000000
(.left false 125000000000000000000000000
(.stop 31 t29585 t29618)
(.stop 47 t29587 t29618))
(.left false 125000000000000000000000000
(.stop 47 t29585 t29625)
(.stop 47 t29587 t29625)))))
(.left true 579687500000000000000000000
(.right false 618750000000000000000000000
(.left false 375000000000000000000000000
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.right false 515625000000000000000000000
(.stop 63 t29588 t29402)
(.stop 63 t29588 t29403))
(.right false 515625000000000000000000000
(.stop 95 t29588 t29398)
(.left false 312500000000000000000000000
(.stop 95 t29628 t29399)
(.stop 95 t29629 t29399))))
(.right true 213750000000000000000000000
(.left true 450761718750000000000000000
(.right false 515625000000000000000000000
(.stop 63 t29592 t29402)
(.stop 63 t29592 t29403))
(.stop 95 t29593 t29397))
(.right false 515625000000000000000000000
(.left false 312500000000000000000000000
(.stop 63 t29630 t29398)
(.stop 95 t29631 t29398))
(.left false 312500000000000000000000000
(.stop 95 t29630 t29399)
(.stop 127 t29631 t29399)))))
(.right true 213750000000000000000000000
(.left true 358671875000000000000000000
(.right true 124687500000000000000000000
(.stop 63 t29590 t29406)
(.stop 95 t29590 t29431))
(.right true 124687500000000000000000000
(.stop 63 t29591 t29406)
(.right false 515625000000000000000000000
(.stop 95 t29591 t29404)
(.left true 450761718750000000000000000
(.stop 63 t29594 t29405)
(.stop 63 t29595 t29405)))))
(.left true 358671875000000000000000000
(.right false 515625000000000000000000000
(.stop 95 t29590 t29398)
(.left false 437500000000000000000000000
(.stop 95 t29632 t29399)
(.stop 95 t29633 t29399)))
(.right false 515625000000000000000000000
(.left true 450761718750000000000000000
(.left false 437500000000000000000000000
(.stop 95 t29634 t29398)
(.stop 95 t29635 t29398))
(.left false 437500000000000000000000000
(.stop 63 t29636 t29398)
(.stop 95 t29637 t29398)))
(.left true 450761718750000000000000000
(.left false 437500000000000000000000000
(.stop 95 t29634 t29399)
(.stop 95 t29635 t29399))
(.left false 437500000000000000000000000
(.stop 95 t29636 t29399)
(.stop 95 t29637 t29399)))))))
(.left false 375000000000000000000000000
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.stop 47 t29588 t29412)
(.stop 95 t29588 t29411))
(.left false 312500000000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t29628 t29409)
(.stop 95 t29628 t29410))
(.right false 721875000000000000000000000
(.stop 95 t29629 t29409)
(.stop 95 t29629 t29410))))
(.right true 213750000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t29630 t29408)
(.right true 124687500000000000000000000
(.stop 47 t29631 t29412)
(.stop 95 t29631 t29411)))
(.left false 312500000000000000000000000
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.stop 95 t29638 t29409)
(.stop 95 t29638 t29410))
(.right false 721875000000000000000000000
(.stop 63 t29639 t29409)
(.stop 95 t29639 t29410)))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.stop 95 t29640 t29409)
(.stop 95 t29640 t29410))
(.right false 721875000000000000000000000
(.stop 95 t29641 t29409)
(.stop 95 t29641 t29410))))))
(.right true 213750000000000000000000000
(.left true 358671875000000000000000000
(.right true 124687500000000000000000000
(.stop 63 t29590 t29412)
(.stop 95 t29590 t29411))
(.right true 124687500000000000000000000
(.stop 63 t29591 t29412)
(.left true 450761718750000000000000000
(.stop 127 t29594 t29411)
(.left false 437500000000000000000000000
(.stop 63 t29636 t29411)
(.stop 95 t29637 t29411)))))
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t29632 t29409)
(.stop 95 t29633 t29409))
(.left false 437500000000000000000000000
(.stop 95 t29632 t29410)
(.stop 127 t29633 t29410)))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t29634 t29409)
(.stop 127 t29635 t29409))
(.left false 437500000000000000000000000
(.stop 159 t29634 t29410)
(.right true 267187500000000000000000000
(.stop 95 t29635 t29435)
(.stop 127 t29635 t29434))))
(.left false 437500000000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t29636 t29409)
(.left true 510620117187500000000000000
(.stop 95 t29642 t29410)
(.stop 95 t29643 t29410)))
(.right false 721875000000000000000000000
(.left true 510620117187500000000000000
(.stop 95 t29644 t29409)
(.stop 95 t29645 t29409))
(.left true 510620117187500000000000000
(.stop 127 t29644 t29410)
(.stop 127 t29645 t29410)))))))))
(.left true 948046875000000000000000000
(.right false 618750000000000000000000000
(.left false 375000000000000000000000000
(.left true 745449218750000000000000000
(.right false 515625000000000000000000000
(.stop 63 t29597 t29606)
(.left false 312500000000000000000000000
(.stop 47 t29646 t29621)
(.stop 63 t29647 t29621)))
(.stop 63 t29598 t29618))
(.left true 745449218750000000000000000
(.right true 213750000000000000000000000
(.left false 437500000000000000000000000
(.stop 63 t29648 t29397)
(.stop 63 t29649 t29397))
(.right false 515625000000000000000000000
(.stop 127 t29599 t29398)
(.left false 437500000000000000000000000
(.stop 63 t29648 t29399)
(.stop 95 t29649 t29399))))
(.left false 437500000000000000000000000
(.stop 63 t29650 t29618)
(.right false 515625000000000000000000000
(.stop 47 t29651 t29606)
(.stop 47 t29651 t29621)))))
(.left false 375000000000000000000000000
(.left true 745449218750000000000000000
(.right true 213750000000000000000000000
(.stop 95 t29597 t29408)
(.left false 312500000000000000000000000
(.right false 721875000000000000000000000
(.stop 63 t29646 t29409)
(.stop 63 t29646 t29410))
(.right false 721875000000000000000000000
(.stop 63 t29647 t29409)
(.stop 95 t29647 t29410))))
(.left false 312500000000000000000000000
(.stop 47 t29652 t29625)
(.right false 721875000000000000000000000
(.stop 47 t29653 t29623)
(.stop 47 t29653 t29624))))
(.left true 745449218750000000000000000
(.right true 213750000000000000000000000
(.left false 437500000000000000000000000
(.stop 63 t29648 t29408)
(.right true 124687500000000000000000000
(.stop 47 t29649 t29412)
(.stop 63 t29649 t29411)))
(.left false 437500000000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t29648 t29409)
(.left true 657963867187500000000000000
(.stop 95 t29654 t29410)
(.stop 63 t29655 t29410)))
(.right false 721875000000000000000000000
(.stop 95 t29649 t29409)
(.left true 657963867187500000000000000
(.stop 95 t29656 t29410)
(.stop 63 t29657 t29410)))))
(.left false 437500000000000000000000000
(.right true 213750000000000000000000000
(.stop 47 t29650 t29408)
(.stop 63 t29650 t29407))
(.right true 213750000000000000000000000
(.stop 47 t29651 t29408)
(.right false 721875000000000000000000000
(.stop 63 t29651 t29409)
(.stop 63 t29651 t29410)))))))
(.left false 375000000000000000000000000
(.right false 618750000000000000000000000
(.stop 47 t29601 t29618)
(.left true 1187480468750000000000000000
(.stop 47 t29658 t29625)
(.stop 31 t29659 t29625)))
(.right false 618750000000000000000000000
(.left true 1187480468750000000000000000
(.stop 47 t29602 t29618)
(.stop 31 t29603 t29618))
(.left true 1187480468750000000000000000
(.stop 47 t29602 t29625)
(.stop 31 t29603 t29625))))))))
(.left true 2937187500000000000000000000
(.left false 250000000000000000000000000
(.right false 412500000000000000000000000
(.left true 2126796875000000000000000000
(.stop 31 t29660 t29586)
(.stop 23 t29661 t29586))
(.left true 2126796875000000000000000000
(.right false 618750000000000000000000000
(.stop 31 t29660 t29618)
(.stop 31 t29660 t29625))
(.stop 23 t29661 t29662)))
(.left true 2126796875000000000000000000
(.right false 412500000000000000000000000
(.left false 375000000000000000000000000
(.stop 23 t29663 t29586)
(.stop 23 t29664 t29586))
(.left false 375000000000000000000000000
(.stop 31 t29663 t29662)
(.stop 31 t29664 t29662)))
(.right false 412500000000000000000000000
(.stop 23 t29665 t29586)
(.stop 23 t29665 t29662))))
(.left false 250000000000000000000000000
(.left true 3894921875000000000000000000
(.stop 23 t29666 t29667)
(.stop 15 t29668 t29667))
(.left true 3894921875000000000000000000
(.stop 23 t29669 t29667)
(.stop 15 t29670 t29667)))))
(.left true 1463750000000000000000000000
(.left false 750000000000000000000000000
(.right false 412500000000000000000000000
(.left true 579687500000000000000000000
(.right false 206250000000000000000000000
(.left false 625000000000000000000000000
(.left true 358671875000000000000000000
(.right false 103125000000000000000000000
(.stop 63 t29671 t29414)
(.stop 63 t29671 t29415))
(.right false 103125000000000000000000000
(.stop 63 t29672 t29414)
(.left true 450761718750000000000000000
(.stop 63 t29673 t29415)
(.stop 63 t29674 t29415))))
(.left true 358671875000000000000000000
(.right false 103125000000000000000000000
(.stop 63 t29675 t29414)
(.stop 95 t29675 t29415))
(.right false 103125000000000000000000000
(.left true 450761718750000000000000000
(.stop 63 t29676 t29414)
(.stop 63 t29677 t29414))
(.left true 450761718750000000000000000
(.stop 95 t29676 t29415)
(.left false 687500000000000000000000000
(.stop 63 t29678 t29415)
(.stop 63 t29679 t29415))))))
(.left false 625000000000000000000000000
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.stop 63 t29671 t29428)
(.stop 95 t29671 t29427))
(.left true 450761718750000000000000000
(.right true 213750000000000000000000000
(.stop 63 t29673 t29428)
(.stop 95 t29673 t29427))
(.right true 213750000000000000000000000
(.stop 63 t29674 t29428)
(.stop 95 t29674 t29427))))
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.stop 95 t29671 t29393)
(.stop 95 t29671 t29392))
(.right true 213750000000000000000000000
(.left true 450761718750000000000000000
(.stop 95 t29673 t29393)
(.stop 95 t29674 t29393))
(.left true 450761718750000000000000000
(.stop 95 t29673 t29392)
(.left false 562500000000000000000000000
(.stop 63 t29680 t29392)
(.stop 95 t29681 t29392))))))
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.stop 63 t29675 t29428)
(.stop 95 t29675 t29427))
(.right true 213750000000000000000000000
(.left true 450761718750000000000000000
(.stop 95 t29676 t29428)
(.left false 687500000000000000000000000
(.stop 63 t29678 t29428)
(.stop 63 t29679 t29428)))
(.left true 450761718750000000000000000
(.stop 127 t29676 t29427)
(.left false 687500000000000000000000000
(.stop 95 t29678 t29427)
(.stop 95 t29679 t29427)))))
(.right true 213750000000000000000000000
(.left true 358671875000000000000000000
(.stop 95 t29675 t29393)
(.left true 450761718750000000000000000
(.stop 127 t29676 t29393)
(.right true 124687500000000000000000000
(.stop 63 t29677 t29685)
(.stop 95 t29677 t29684))))
(.left true 358671875000000000000000000
(.stop 95 t29675 t29392)
(.left true 450761718750000000000000000
(.right false 360937500000000000000000000
(.stop 95 t29676 t29682)
(.stop 95 t29676 t29683))
(.left false 687500000000000000000000000
(.stop 95 t29678 t29392)
(.stop 95 t29679 t29392))))))))
(.left true 948046875000000000000000000
(.left false 625000000000000000000000000
(.right false 206250000000000000000000000
(.left true 745449218750000000000000000
(.stop 95 t29686 t29385)
(.stop 47 t29687 t29385))
(.left true 745449218750000000000000000
(.right false 309375000000000000000000000
(.left false 562500000000000000000000000
(.stop 63 t29688 t29386)
(.stop 63 t29689 t29386))
(.left false 562500000000000000000000000
(.stop 63 t29688 t29388)
(.right true 213750000000000000000000000
(.stop 63 t29689 t29393)
(.stop 63 t29689 t29392))))
(.right false 309375000000000000000000000
(.stop 47 t29687 t29386)
(.stop 63 t29687 t29388))))
(.right false 206250000000000000000000000
(.left true 745449218750000000000000000
(.right false 103125000000000000000000000
(.stop 63 t29690 t29414)
(.left false 687500000000000000000000000
(.stop 63 t29691 t29415)
(.stop 63 t29692 t29415)))
(.left false 687500000000000000000000000
(.stop 47 t29693 t29385)
(.stop 63 t29694 t29385)))
(.left true 745449218750000000000000000
(.right false 309375000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t29691 t29386)
(.right true 213750000000000000000000000
(.stop 63 t29692 t29428)
(.stop 95 t29692 t29427)))
(.right true 213750000000000000000000000
(.left false 687500000000000000000000000
(.stop 63 t29691 t29393)
(.stop 95 t29692 t29393))
(.left false 687500000000000000000000000
(.stop 95 t29691 t29392)
(.stop 95 t29692 t29392))))
(.right false 309375000000000000000000000
(.left false 687500000000000000000000000
(.stop 47 t29693 t29386)
(.stop 63 t29694 t29386))
(.left false 687500000000000000000000000
(.stop 63 t29693 t29388)
(.right true 213750000000000000000000000
(.stop 63 t29694 t29393)
(.stop 63 t29694 t29392)))))))
(.left false 625000000000000000000000000
(.left true 1187480468750000000000000000
(.right false 206250000000000000000000000
(.stop 47 t29695 t29385)
(.stop 47 t29695 t29583))
(.stop 31 t29696 t29586))
(.right false 206250000000000000000000000
(.left true 1187480468750000000000000000
(.stop 47 t29697 t29385)
(.stop 31 t29698 t29385))
(.left true 1187480468750000000000000000
(.left false 687500000000000000000000000
(.stop 47 t29699 t29583)
(.stop 47 t29700 t29583))
(.stop 31 t29698 t29583))))))
(.left true 579687500000000000000000000
(.right false 618750000000000000000000000
(.left false 625000000000000000000000000
(.right true 213750000000000000000000000
(.left true 358671875000000000000000000
(.right true 124687500000000000000000000
(.stop 63 t29671 t29406)
(.stop 127 t29671 t29431))
(.right true 124687500000000000000000000
(.left true 450761718750000000000000000
(.stop 63 t29673 t29406)
(.stop 63 t29674 t29406))
(.right false 515625000000000000000000000
(.left true 450761718750000000000000000
(.stop 95 t29673 t29404)
(.stop 95 t29674 t29404))
(.left true 450761718750000000000000000
(.stop 95 t29673 t29405)
(.stop 95 t29674 t29405)))))
(.left true 358671875000000000000000000
(.right false 515625000000000000000000000
(.stop 127 t29671 t29398)
(.right true 267187500000000000000000000
(.stop 95 t29671 t29430)
(.stop 127 t29671 t29429)))
(.right false 515625000000000000000000000
(.left true 450761718750000000000000000
(.left false 562500000000000000000000000
(.stop 95 t29701 t29398)
(.stop 95 t29702 t29398))
(.left false 562500000000000000000000000
(.stop 95 t29680 t29398)
(.stop 95 t29681 t29398)))
(.left true 450761718750000000000000000
(.left false 562500000000000000000000000
(.stop 95 t29701 t29399)
(.stop 127 t29702 t29399))
(.left false 562500000000000000000000000
(.stop 127 t29680 t29399)
(.left true 510620117187500000000000000
(.stop 95 t29703 t29399)
(.stop 95 t29704 t29399)))))))
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.left true 358671875000000000000000000
(.stop 63 t29675 t29406)
(.left true 450761718750000000000000000
(.stop 95 t29676 t29406)
(.left false 687500000000000000000000000
(.stop 63 t29678 t29406)
(.stop 95 t29679 t29406))))
(.left true 358671875000000000000000000
(.right false 515625000000000000000000000
(.stop 95 t29675 t29404)
(.stop 95 t29675 t29405))
(.right false 515625000000000000000000000
(.left true 450761718750000000000000000
(.stop 95 t29676 t29404)
(.stop 95 t29677 t29404))
(.left true 450761718750000000000000000
(.stop 95 t29676 t29405)
(.stop 127 t29677 t29405)))))
(.right false 515625000000000000000000000
(.left true 358671875000000000000000000
(.stop 127 t29675 t29398)
(.left true 450761718750000000000000000
(.left false 687500000000000000000000000
(.stop 95 t29705 t29398)
(.stop 127 t29706 t29398))
(.left false 687500000000000000000000000
(.stop 127 t29678 t29398)
(.stop 159 t29679 t29398))))
(.left true 358671875000000000000000000
(.right true 267187500000000000000000000
(.stop 95 t29675 t29430)
(.stop 127 t29675 t29429))
(.left true 450761718750000000000000000
(.right true 267187500000000000000000000
(.stop 127 t29676 t29430)
(.stop 159 t29676 t29429))
(.left false 687500000000000000000000000
(.right true 267187500000000000000000000
(.stop 95 t29678 t29430)
(.stop 127 t29678 t29429))
(.right true 267187500000000000000000000
(.stop 127 t29679 t29430)
(.stop 127 t29679 t29429))))))))
(.left false 625000000000000000000000000
(.right true 213750000000000000000000000
(.left true 358671875000000000000000000
(.right true 124687500000000000000000000
(.stop 63 t29671 t29412)
(.stop 95 t29671 t29411))
(.right true 124687500000000000000000000
(.left true 450761718750000000000000000
(.stop 63 t29673 t29412)
(.stop 63 t29674 t29412))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.stop 95 t29673 t29709)
(.stop 95 t29673 t29710))
(.right false 721875000000000000000000000
(.stop 95 t29674 t29709)
(.stop 127 t29674 t29710)))))
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.right true 267187500000000000000000000
(.stop 95 t29671 t29433)
(.stop 127 t29671 t29432))
(.right true 267187500000000000000000000
(.stop 95 t29671 t29435)
(.stop 127 t29671 t29434)))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.left false 562500000000000000000000000
(.right true 267187500000000000000000000
(.stop 95 t29701 t29433)
(.stop 127 t29701 t29432))
(.right true 267187500000000000000000000
(.stop 95 t29702 t29433)
(.stop 127 t29702 t29432)))
(.right true 267187500000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t29701 t29435)
(.stop 95 t29702 t29435))
(.left false 562500000000000000000000000
(.stop 127 t29701 t29434)
(.stop 127 t29702 t29434))))
(.right false 721875000000000000000000000
(.left false 562500000000000000000000000
(.left true 510620117187500000000000000
(.stop 95 t29707 t29409)
(.stop 95 t29708 t29409))
(.right true 267187500000000000000000000
(.stop 127 t29681 t29433)
(.stop 191 t29681 t29432)))
(.left false 562500000000000000000000000
(.left true 510620117187500000000000000
(.right true 267187500000000000000000000
(.stop 95 t29707 t29435)
(.stop 127 t29707 t29434))
(.right true 267187500000000000000000000
(.stop 95 t29708 t29435)
(.stop 127 t29708 t29434)))
(.right true 267187500000000000000000000
(.stop 159 t29681 t29435)
(.left true 510620117187500000000000000
(.stop 127 t29703 t29434)
(.stop 127 t29704 t29434))))))))
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.left true 358671875000000000000000000
(.stop 63 t29675 t29412)
(.left true 450761718750000000000000000
(.stop 95 t29676 t29412)
(.stop 127 t29677 t29412)))
(.left true 358671875000000000000000000
(.stop 95 t29675 t29411)
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.stop 95 t29676 t29709)
(.stop 95 t29676 t29710))
(.right false 721875000000000000000000000
(.stop 127 t29677 t29709)
(.left false 687500000000000000000000000
(.stop 95 t29678 t29710)
(.stop 95 t29679 t29710))))))
(.left true 358671875000000000000000000
(.right true 267187500000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t29675 t29433)
(.stop 95 t29675 t29435))
(.right false 721875000000000000000000000
(.stop 127 t29675 t29432)
(.stop 127 t29675 t29434)))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t29676 t29433)
(.left false 687500000000000000000000000
(.stop 127 t29705 t29432)
(.stop 127 t29706 t29432)))
(.right true 267187500000000000000000000
(.stop 127 t29676 t29435)
(.left false 687500000000000000000000000
(.stop 127 t29705 t29434)
(.stop 127 t29706 t29434))))
(.right false 721875000000000000000000000
(.left false 687500000000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t29678 t29433)
(.left true 510620117187500000000000000
(.stop 95 t29711 t29432)
(.stop 127 t29712 t29432)))
(.right true 267187500000000000000000000
(.stop 127 t29679 t29433)
(.stop 191 t29679 t29432)))
(.right true 267187500000000000000000000
(.left false 687500000000000000000000000
(.stop 159 t29678 t29435)
(.stop 159 t29679 t29435))
(.left false 687500000000000000000000000
(.left true 510620117187500000000000000
(.stop 127 t29711 t29434)
(.stop 127 t29712 t29434))
(.left true 510620117187500000000000000
(.stop 127 t29713 t29434)
(.stop 127 t29714 t29434))))))))))
(.left true 948046875000000000000000000
(.right false 618750000000000000000000000
(.left false 625000000000000000000000000
(.left true 745449218750000000000000000
(.right true 213750000000000000000000000
(.right false 515625000000000000000000000
(.left false 562500000000000000000000000
(.stop 63 t29688 t29402)
(.stop 63 t29689 t29402))
(.left false 562500000000000000000000000
(.stop 63 t29688 t29403)
(.stop 95 t29689 t29403)))
(.right false 515625000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t29688 t29398)
(.stop 95 t29689 t29398))
(.left false 562500000000000000000000000
(.stop 95 t29688 t29399)
(.stop 127 t29689 t29399))))
(.right true 213750000000000000000000000
(.left false 562500000000000000000000000
(.stop 47 t29715 t29397)
(.stop 63 t29716 t29397))
(.right false 515625000000000000000000000
(.stop 95 t29687 t29398)
(.left false 562500000000000000000000000
(.stop 63 t29715 t29399)
(.stop 63 t29716 t29399)))))
(.left true 745449218750000000000000000
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.left false 687500000000000000000000000
(.stop 63 t29691 t29406)
(.stop 63 t29692 t29406))
(.right false 515625000000000000000000000
(.left false 687500000000000000000000000
(.stop 63 t29691 t29404)
(.stop 95 t29692 t29404))
(.left false 687500000000000000000000000
(.stop 63 t29691 t29405)
(.stop 95 t29692 t29405))))
(.right false 515625000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t29691 t29398)
(.stop 127 t29692 t29398))
(.left false 687500000000000000000000000
(.left true 657963867187500000000000000
(.stop 95 t29717 t29399)
(.stop 95 t29718 t29399))
(.left true 657963867187500000000000000
(.stop 95 t29719 t29399)
(.stop 95 t29720 t29399)))))
(.right true 213750000000000000000000000
(.left false 687500000000000000000000000
(.right false 515625000000000000000000000
(.stop 63 t29693 t29402)
(.stop 63 t29693 t29403))
(.right false 515625000000000000000000000
(.stop 63 t29694 t29402)
(.stop 95 t29694 t29403)))
(.right false 515625000000000000000000000
(.left false 687500000000000000000000000
(.stop 63 t29693 t29398)
(.stop 95 t29694 t29398))
(.left false 687500000000000000000000000
(.stop 95 t29693 t29399)
(.stop 95 t29694 t29399))))))
(.left false 625000000000000000000000000
(.left true 745449218750000000000000000
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.stop 63 t29686 t29412)
(.left false 562500000000000000000000000
(.stop 95 t29688 t29411)
(.stop 127 t29689 t29411)))
(.left false 562500000000000000000000000
(.right false 721875000000000000000000000
(.left true 657963867187500000000000000
(.stop 95 t29721 t29409)
(.stop 63 t29722 t29409))
(.left true 657963867187500000000000000
(.stop 127 t29721 t29410)
(.stop 95 t29722 t29410)))
(.right false 721875000000000000000000000
(.left true 657963867187500000000000000
(.stop 95 t29723 t29409)
(.stop 95 t29724 t29409))
(.left true 657963867187500000000000000
(.right true 267187500000000000000000000
(.stop 95 t29723 t29435)
(.stop 127 t29723 t29434))
(.stop 95 t29724 t29410)))))
(.right true 213750000000000000000000000
(.left false 562500000000000000000000000
(.stop 63 t29715 t29408)
(.right true 124687500000000000000000000
(.stop 47 t29716 t29412)
(.stop 63 t29716 t29411)))
(.left false 562500000000000000000000000
(.right false 721875000000000000000000000
(.stop 63 t29715 t29409)
(.stop 95 t29715 t29410))
(.right false 721875000000000000000000000
(.stop 95 t29716 t29409)
(.stop 127 t29716 t29410)))))
(.right true 213750000000000000000000000
(.left true 745449218750000000000000000
(.right true 124687500000000000000000000
(.left false 687500000000000000000000000
(.stop 63 t29691 t29412)
(.stop 63 t29692 t29412))
(.left false 687500000000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t29691 t29709)
(.stop 95 t29691 t29710))
(.right false 721875000000000000000000000
(.stop 95 t29692 t29709)
(.stop 95 t29692 t29710))))
(.left false 687500000000000000000000000
(.right true 124687500000000000000000000
(.stop 47 t29693 t29412)
(.stop 95 t29693 t29411))
(.right true 124687500000000000000000000
(.stop 63 t29694 t29412)
(.right false 721875000000000000000000000
(.stop 63 t29694 t29709)
(.stop 63 t29694 t29710)))))
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.left false 687500000000000000000000000
(.left true 657963867187500000000000000
(.stop 127 t29717 t29409)
(.stop 95 t29718 t29409))
(.left true 657963867187500000000000000
(.stop 191 t29719 t29409)
(.stop 95 t29720 t29409)))
(.left false 687500000000000000000000000
(.left true 657963867187500000000000000
(.right true 267187500000000000000000000
(.stop 95 t29717 t29435)
(.stop 127 t29717 t29434))
(.stop 159 t29718 t29410))
(.left true 657963867187500000000000000
(.right true 267187500000000000000000000
(.stop 95 t29719 t29435)
(.stop 127 t29719 t29434))
(.right true 267187500000000000000000000
(.stop 95 t29720 t29435)
(.stop 127 t29720 t29434)))))
(.left false 687500000000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t29693 t29409)
(.left true 842143554687500000000000000
(.stop 95 t29725 t29410)
(.stop 63 t29726 t29410)))
(.right false 721875000000000000000000000
(.left true 842143554687500000000000000
(.stop 95 t29727 t29409)
(.stop 63 t29728 t29409))
(.left true 842143554687500000000000000
(.stop 95 t29727 t29410)
(.stop 63 t29728 t29410))))))))
(.left false 625000000000000000000000000
(.right false 618750000000000000000000000
(.left true 1187480468750000000000000000
(.stop 63 t29695 t29618)
(.stop 31 t29696 t29618))
(.left true 1187480468750000000000000000
(.left false 562500000000000000000000000
(.stop 47 t29729 t29625)
(.stop 63 t29730 t29625))
(.stop 31 t29696 t29625)))
(.right false 618750000000000000000000000
(.left true 1187480468750000000000000000
(.left false 687500000000000000000000000
(.stop 47 t29699 t29618)
(.right true 213750000000000000000000000
(.stop 47 t29700 t29397)
(.stop 63 t29700 t29396)))
(.stop 47 t29698 t29618))
(.left true 1187480468750000000000000000
(.right true 213750000000000000000000000
(.stop 127 t29697 t29408)
(.left false 687500000000000000000000000
(.stop 63 t29699 t29407)
(.stop 63 t29700 t29407)))
(.stop 47 t29698 t29625)))))))
(.right false 412500000000000000000000000
(.left true 579687500000000000000000000
(.right false 206250000000000000000000000
(.left false 875000000000000000000000000
(.right false 103125000000000000000000000
(.left true 358671875000000000000000000
(.stop 63 t29731 t29414)
(.left true 450761718750000000000000000
(.stop 63 t29732 t29414)
(.left false 812500000000000000000000000
(.stop 63 t29733 t29414)
(.stop 63 t29734 t29414))))
(.left true 358671875000000000000000000
(.stop 95 t29731 t29415)
(.left true 450761718750000000000000000
(.right true 213750000000000000000000000
(.stop 95 t29732 t29736)
(.stop 95 t29732 t29735))
(.left false 812500000000000000000000000
(.stop 95 t29733 t29415)
(.right true 213750000000000000000000000
(.stop 95 t29734 t29736)
(.stop 95 t29734 t29735))))))
(.right false 103125000000000000000000000
(.left true 358671875000000000000000000
(.stop 63 t29737 t29414)
(.left true 450761718750000000000000000
(.stop 95 t29738 t29414)
(.left false 937500000000000000000000000
(.stop 95 t29739 t29414)
(.right false 51562500000000000000000000
(.stop 63 t29740 t29741)
(.stop 95 t29740 t29742)))))
(.left true 358671875000000000000000000
(.stop 95 t29737 t29415)
(.left true 450761718750000000000000000
(.right true 213750000000000000000000000
(.stop 95 t29738 t29736)
(.left false 937500000000000000000000000
(.stop 95 t29743 t29735)
(.stop 95 t29744 t29735)))
(.left false 937500000000000000000000000
(.right true 213750000000000000000000000
(.stop 95 t29739 t29736)
(.right false 154687500000000000000000000
(.stop 95 t29739 t29745)
(.stop 95 t29739 t29746)))
(.right true 213750000000000000000000000
(.right false 154687500000000000000000000
(.stop 95 t29740 t29747)
(.stop 95 t29740 t29748))
(.right false 154687500000000000000000000
(.stop 95 t29740 t29745)
(.stop 95 t29740 t29746))))))))
(.left false 875000000000000000000000000
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.stop 95 t29731 t29428)
(.stop 95 t29731 t29427))
(.right true 213750000000000000000000000
(.left true 450761718750000000000000000
(.right true 124687500000000000000000000
(.stop 63 t29732 t29752)
(.stop 95 t29732 t29751))
(.left false 812500000000000000000000000
(.stop 95 t29733 t29428)
(.right true 124687500000000000000000000
(.stop 63 t29734 t29752)
(.stop 95 t29734 t29751))))
(.left true 450761718750000000000000000
(.right false 257812500000000000000000000
(.stop 95 t29732 t29749)
(.stop 95 t29732 t29750))
(.left false 812500000000000000000000000
(.stop 95 t29733 t29427)
(.right false 257812500000000000000000000
(.stop 95 t29734 t29749)
(.stop 95 t29734 t29750))))))
(.right true 213750000000000000000000000
(.left true 358671875000000000000000000
(.stop 95 t29731 t29393)
(.left true 450761718750000000000000000
(.right true 124687500000000000000000000
(.stop 63 t29732 t29685)
(.stop 95 t29732 t29684))
(.right true 124687500000000000000000000
(.stop 95 t29753 t29685)
(.left false 812500000000000000000000000
(.stop 95 t29733 t29684)
(.stop 95 t29734 t29684)))))
(.left true 358671875000000000000000000
(.stop 127 t29731 t29392)
(.left true 450761718750000000000000000
(.right false 360937500000000000000000000
(.stop 95 t29732 t29682)
(.stop 127 t29732 t29683))
(.left false 812500000000000000000000000
(.right false 360937500000000000000000000
(.stop 95 t29733 t29682)
(.stop 95 t29733 t29683))
(.right false 360937500000000000000000000
(.stop 95 t29734 t29682)
(.stop 95 t29734 t29683)))))))
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.stop 95 t29737 t29428)
(.stop 127 t29737 t29427))
(.right true 213750000000000000000000000
(.left true 450761718750000000000000000
(.right true 124687500000000000000000000
(.stop 95 t29738 t29752)
(.stop 95 t29738 t29751))
(.left false 937500000000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t29739 t29752)
(.stop 95 t29739 t29751))
(.right true 124687500000000000000000000
(.stop 95 t29740 t29752)
(.right false 257812500000000000000000000
(.stop 95 t29740 t29754)
(.stop 95 t29740 t29755)))))
(.left true 450761718750000000000000000
(.right false 257812500000000000000000000
(.stop 95 t29738 t29749)
(.stop 95 t29738 t29750))
(.left false 937500000000000000000000000
(.right false 257812500000000000000000000
(.stop 95 t29739 t29749)
(.stop 95 t29739 t29750))
(.right false 257812500000000000000000000
(.stop 95 t29740 t29749)
(.stop 127 t29740 t29750))))))
(.right true 213750000000000000000000000
(.left true 358671875000000000000000000
(.stop 95 t29737 t29393)
(.right true 124687500000000000000000000
(.left true 450761718750000000000000000
(.stop 95 t29738 t29685)
(.left false 937500000000000000000000000
(.stop 95 t29739 t29685)
(.stop 95 t29740 t29685)))
(.left true 450761718750000000000000000
(.stop 95 t29738 t29684)
(.left false 937500000000000000000000000
(.stop 95 t29739 t29684)
(.stop 127 t29740 t29684)))))
(.left true 358671875000000000000000000
(.right false 360937500000000000000000000
(.stop 95 t29737 t29682)
(.stop 95 t29737 t29683))
(.left true 450761718750000000000000000
(.right false 360937500000000000000000000
(.stop 127 t29738 t29682)
(.stop 127 t29738 t29683))
(.left false 937500000000000000000000000
(.right false 360937500000000000000000000
(.stop 95 t29739 t29682)
(.stop 127 t29739 t29683))
(.right false 360937500000000000000000000
(.stop 127 t29740 t29682)
(.stop 127 t29740 t29683)))))))))
(.left true 948046875000000000000000000
(.left false 875000000000000000000000000
(.right false 206250000000000000000000000
(.left true 745449218750000000000000000
(.right false 103125000000000000000000000
(.left false 812500000000000000000000000
(.stop 63 t29756 t29414)
(.stop 63 t29757 t29414))
(.left false 812500000000000000000000000
(.stop 95 t29756 t29415)
(.left true 657963867187500000000000000
(.stop 95 t29758 t29415)
(.stop 95 t29759 t29415))))
(.left false 812500000000000000000000000
(.right false 103125000000000000000000000
(.stop 47 t29760 t29414)
(.stop 63 t29760 t29415))
(.right false 103125000000000000000000000
(.stop 63 t29761 t29414)
(.stop 95 t29761 t29415))))
(.right false 309375000000000000000000000
(.left true 745449218750000000000000000
(.right true 213750000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t29756 t29428)
(.left true 657963867187500000000000000
(.stop 95 t29758 t29428)
(.stop 63 t29759 t29428)))
(.left false 812500000000000000000000000
(.stop 95 t29756 t29427)
(.right false 257812500000000000000000000
(.stop 95 t29757 t29749)
(.stop 95 t29757 t29750))))
(.left false 812500000000000000000000000
(.stop 95 t29760 t29386)
(.right true 213750000000000000000000000
(.stop 95 t29761 t29428)
(.stop 95 t29761 t29427))))
(.left true 745449218750000000000000000
(.right true 213750000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t29756 t29393)
(.right true 124687500000000000000000000
(.stop 63 t29757 t29685)
(.stop 95 t29757 t29684)))
(.left false 812500000000000000000000000
(.stop 159 t29756 t29392)
(.left true 657963867187500000000000000
(.stop 95 t29758 t29392)
(.stop 95 t29759 t29392))))
(.left false 812500000000000000000000000
(.right true 213750000000000000000000000
(.stop 63 t29760 t29393)
(.stop 95 t29760 t29392))
(.right true 213750000000000000000000000
(.stop 95 t29761 t29393)
(.stop 95 t29761 t29392))))))
(.right false 206250000000000000000000000
(.left true 745449218750000000000000000
(.right false 103125000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t29762 t29414)
(.left true 657963867187500000000000000
(.stop 95 t29763 t29414)
(.stop 95 t29764 t29414)))
(.left false 937500000000000000000000000
(.left true 657963867187500000000000000
(.right true 213750000000000000000000000
(.stop 95 t29765 t29736)
(.stop 95 t29765 t29735))
(.right false 154687500000000000000000000
(.stop 63 t29766 t29767)
(.stop 95 t29766 t29768)))
(.left true 657963867187500000000000000
(.right true 213750000000000000000000000
(.stop 95 t29763 t29736)
(.right false 154687500000000000000000000
(.stop 95 t29763 t29745)
(.stop 95 t29763 t29746)))
(.right true 213750000000000000000000000
(.stop 95 t29764 t29736)
(.right false 154687500000000000000000000
(.stop 95 t29764 t29745)
(.stop 95 t29764 t29746))))))
(.left false 937500000000000000000000000
(.right false 103125000000000000000000000
(.stop 95 t29769 t29414)
(.left true 842143554687500000000000000
(.stop 95 t29770 t29415)
(.stop 63 t29771 t29415)))
(.right false 103125000000000000000000000
(.left true 842143554687500000000000000
(.stop 63 t29772 t29414)
(.stop 63 t29773 t29414))
(.left true 842143554687500000000000000
(.right false 154687500000000000000000000
(.stop 63 t29772 t29767)
(.stop 95 t29772 t29768))
(.stop 63 t29773 t29415)))))
(.right false 309375000000000000000000000
(.left true 745449218750000000000000000
(.right true 213750000000000000000000000
(.left false 937500000000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t29762 t29752)
(.stop 127 t29762 t29751))
(.right true 124687500000000000000000000
(.stop 95 t29774 t29752)
(.left true 657963867187500000000000000
(.stop 95 t29763 t29751)
(.stop 95 t29764 t29751))))
(.left false 937500000000000000000000000
(.right false 257812500000000000000000000
(.stop 95 t29762 t29749)
(.stop 95 t29762 t29750))
(.right false 257812500000000000000000000
(.left true 657963867187500000000000000
(.stop 95 t29763 t29749)
(.stop 95 t29764 t29749))
(.stop 127 t29774 t29750))))
(.left false 937500000000000000000000000
(.right true 213750000000000000000000000
(.left true 842143554687500000000000000
(.stop 95 t29770 t29428)
(.stop 63 t29771 t29428))
(.left true 842143554687500000000000000
(.stop 95 t29770 t29427)
(.stop 63 t29771 t29427)))
(.right true 213750000000000000000000000
(.left true 842143554687500000000000000
(.right true 124687500000000000000000000
(.stop 63 t29772 t29752)
(.stop 95 t29772 t29751))
(.stop 63 t29773 t29428))
(.left true 842143554687500000000000000
(.right false 257812500000000000000000000
(.stop 95 t29772 t29749)
(.stop 95 t29772 t29750))
(.stop 95 t29773 t29427)))))
(.left true 745449218750000000000000000
(.right true 213750000000000000000000000
(.left false 937500000000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t29762 t29685)
(.stop 95 t29762 t29684))
(.right true 124687500000000000000000000
(.stop 95 t29774 t29685)
(.left true 657963867187500000000000000
(.stop 95 t29763 t29684)
(.stop 95 t29764 t29684))))
(.left false 937500000000000000000000000
(.left true 657963867187500000000000000
(.stop 127 t29765 t29392)
(.stop 127 t29766 t29392))
(.left true 657963867187500000000000000
(.right false 360937500000000000000000000
(.stop 95 t29763 t29682)
(.stop 95 t29763 t29683))
(.right false 360937500000000000000000000
(.stop 95 t29764 t29682)
(.stop 95 t29764 t29683)))))
(.right true 213750000000000000000000000
(.left false 937500000000000000000000000
(.left true 842143554687500000000000000
(.stop 95 t29770 t29393)
(.stop 63 t29771 t29393))
(.left true 842143554687500000000000000
(.right true 124687500000000000000000000
(.stop 63 t29772 t29685)
(.stop 95 t29772 t29684))
(.stop 95 t29773 t29393)))
(.left false 937500000000000000000000000
(.left true 842143554687500000000000000
(.stop 95 t29770 t29392)
(.stop 63 t29771 t29392))
(.left true 842143554687500000000000000
(.stop 127 t29772 t29392)
(.stop 95 t29773 t29392))))))))
(.left false 875000000000000000000000000
(.right false 206250000000000000000000000
(.left true 1187480468750000000000000000
(.left false 812500000000000000000000000
(.stop 47 t29775 t29385)
(.stop 47 t29776 t29385))
(.stop 47 t29777 t29385))
(.left true 1187480468750000000000000000
(.right false 309375000000000000000000000
(.stop 95 t29778 t29386)
(.left false 812500000000000000000000000
(.stop 47 t29775 t29388)
(.stop 63 t29776 t29388)))
(.stop 47 t29777 t29583)))
(.right false 206250000000000000000000000
(.left true 1187480468750000000000000000
(.left false 937500000000000000000000000
(.stop 63 t29779 t29385)
(.right false 103125000000000000000000000
(.stop 63 t29780 t29414)
(.stop 63 t29780 t29415)))
(.stop 63 t29781 t29385))
(.left true 1187480468750000000000000000
(.right false 309375000000000000000000000
(.left false 937500000000000000000000000
(.stop 63 t29779 t29386)
(.stop 95 t29780 t29386))
(.left false 937500000000000000000000000
(.stop 63 t29779 t29388)
(.right true 213750000000000000000000000
(.stop 95 t29780 t29393)
(.stop 95 t29780 t29392))))
(.left false 937500000000000000000000000
(.stop 47 t29782 t29583)
(.stop 47 t29783 t29583)))))))
(.left true 579687500000000000000000000
(.right false 618750000000000000000000000
(.right true 213750000000000000000000000
(.left false 875000000000000000000000000
(.right true 124687500000000000000000000
(.left true 358671875000000000000000000
(.stop 95 t29731 t29406)
(.left true 450761718750000000000000000
(.stop 127 t29732 t29406)
(.left false 812500000000000000000000000
(.stop 95 t29733 t29406)
(.right false 515625000000000000000000000
(.stop 95 t29734 t29784)
(.stop 95 t29734 t29785)))))
(.left true 358671875000000000000000000
(.right false 515625000000000000000000000
(.stop 95 t29731 t29404)
(.stop 95 t29731 t29405))
(.right false 515625000000000000000000000
(.left true 450761718750000000000000000
(.stop 95 t29732 t29404)
(.left false 812500000000000000000000000
(.stop 95 t29733 t29404)
(.stop 95 t29734 t29404)))
(.left true 450761718750000000000000000
(.stop 95 t29732 t29405)
(.left false 812500000000000000000000000
(.stop 95 t29733 t29405)
(.stop 95 t29734 t29405))))))
(.right true 124687500000000000000000000
(.left true 358671875000000000000000000
(.stop 95 t29737 t29406)
(.left true 450761718750000000000000000
(.right false 515625000000000000000000000
(.stop 95 t29738 t29784)
(.stop 95 t29738 t29785))
(.left false 937500000000000000000000000
(.right false 515625000000000000000000000
(.stop 95 t29739 t29784)
(.stop 95 t29739 t29785))
(.right false 515625000000000000000000000
(.stop 95 t29740 t29784)
(.stop 95 t29740 t29785)))))
(.left true 358671875000000000000000000
(.right false 515625000000000000000000000
(.stop 95 t29737 t29404)
(.stop 95 t29737 t29405))
(.right false 515625000000000000000000000
(.left true 450761718750000000000000000
(.stop 95 t29738 t29404)
(.left false 937500000000000000000000000
(.stop 95 t29739 t29404)
(.stop 127 t29740 t29404)))
(.left true 450761718750000000000000000
(.stop 95 t29738 t29405)
(.left false 937500000000000000000000000
(.stop 95 t29739 t29405)
(.stop 95 t29740 t29405)))))))
(.left false 875000000000000000000000000
(.right false 515625000000000000000000000
(.left true 358671875000000000000000000
(.right true 267187500000000000000000000
(.stop 95 t29731 t29441)
(.stop 127 t29731 t29440))
(.left true 450761718750000000000000000
(.right true 267187500000000000000000000
(.stop 127 t29732 t29441)
(.stop 159 t29732 t29440))
(.left false 812500000000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t29733 t29441)
(.stop 127 t29733 t29440))
(.right true 267187500000000000000000000
(.stop 127 t29734 t29441)
(.stop 127 t29734 t29440)))))
(.left true 358671875000000000000000000
(.right true 267187500000000000000000000
(.stop 95 t29731 t29430)
(.stop 127 t29731 t29429))
(.left true 450761718750000000000000000
(.right true 267187500000000000000000000
(.stop 127 t29732 t29430)
(.stop 159 t29732 t29429))
(.right true 267187500000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t29733 t29430)
(.stop 127 t29734 t29430))
(.left false 812500000000000000000000000
(.stop 127 t29733 t29429)
(.stop 159 t29734 t29429))))))
(.right false 515625000000000000000000000
(.left true 358671875000000000000000000
(.right true 267187500000000000000000000
(.stop 95 t29737 t29441)
(.stop 127 t29737 t29440))
(.left true 450761718750000000000000000
(.right true 267187500000000000000000000
(.stop 127 t29738 t29441)
(.stop 159 t29738 t29440))
(.left false 937500000000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t29739 t29441)
(.stop 159 t29739 t29440))
(.right true 267187500000000000000000000
(.stop 127 t29740 t29441)
(.stop 159 t29740 t29440)))))
(.left true 358671875000000000000000000
(.right true 267187500000000000000000000
(.stop 95 t29737 t29430)
(.stop 127 t29737 t29429))
(.left true 450761718750000000000000000
(.right true 267187500000000000000000000
(.stop 127 t29738 t29430)
(.stop 127 t29738 t29429))
(.right true 267187500000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t29739 t29430)
(.stop 127 t29740 t29430))
(.left false 937500000000000000000000000
(.stop 127 t29739 t29429)
(.stop 127 t29740 t29429))))))))
(.right true 213750000000000000000000000
(.left false 875000000000000000000000000
(.right true 124687500000000000000000000
(.left true 358671875000000000000000000
(.stop 95 t29731 t29412)
(.left true 450761718750000000000000000
(.stop 95 t29732 t29412)
(.left false 812500000000000000000000000
(.stop 95 t29733 t29412)
(.stop 95 t29734 t29412))))
(.left true 358671875000000000000000000
(.stop 95 t29731 t29411)
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.stop 95 t29732 t29709)
(.stop 95 t29732 t29710))
(.right false 721875000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t29733 t29709)
(.stop 95 t29734 t29709))
(.left false 812500000000000000000000000
(.stop 95 t29733 t29710)
(.stop 95 t29734 t29710))))))
(.right true 124687500000000000000000000
(.left true 358671875000000000000000000
(.stop 95 t29737 t29412)
(.left true 450761718750000000000000000
(.left false 937500000000000000000000000
(.stop 95 t29743 t29412)
(.stop 95 t29744 t29412))
(.left false 937500000000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t29739 t29786)
(.stop 95 t29739 t29787))
(.right true 66796875000000000000000000
(.stop 95 t29740 t29789)
(.stop 95 t29740 t29788)))))
(.left true 358671875000000000000000000
(.stop 95 t29737 t29411)
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.stop 95 t29738 t29709)
(.stop 95 t29738 t29710))
(.right false 721875000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t29739 t29709)
(.stop 95 t29740 t29709))
(.left false 937500000000000000000000000
(.stop 95 t29739 t29710)
(.stop 95 t29740 t29710)))))))
(.left false 875000000000000000000000000
(.left true 358671875000000000000000000
(.right true 267187500000000000000000000
(.stop 255 t29731 t29436)
(.right false 721875000000000000000000000
(.stop 127 t29731 t29432)
(.stop 127 t29731 t29434)))
(.left true 450761718750000000000000000
(.right true 267187500000000000000000000
(.right false 721875000000000000000000000
(.stop 127 t29732 t29433)
(.stop 127 t29732 t29435))
(.right false 721875000000000000000000000
(.stop 159 t29732 t29432)
(.stop 159 t29732 t29434)))
(.right false 721875000000000000000000000
(.right true 267187500000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t29733 t29433)
(.stop 127 t29734 t29433))
(.left false 812500000000000000000000000
(.stop 159 t29733 t29432)
(.stop 159 t29734 t29432)))
(.right true 267187500000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t29733 t29435)
(.stop 127 t29734 t29435))
(.left false 812500000000000000000000000
(.stop 191 t29733 t29434)
(.stop 159 t29734 t29434))))))
(.left true 358671875000000000000000000
(.right true 267187500000000000000000000
(.stop 159 t29737 t29436)
(.right false 721875000000000000000000000
(.stop 95 t29737 t29432)
(.stop 95 t29737 t29434)))
(.right true 267187500000000000000000000
(.right false 721875000000000000000000000
(.left true 450761718750000000000000000
(.stop 127 t29738 t29433)
(.left false 937500000000000000000000000
(.stop 127 t29739 t29433)
(.stop 127 t29740 t29433)))
(.left true 450761718750000000000000000
(.stop 127 t29738 t29435)
(.left false 937500000000000000000000000
(.stop 127 t29739 t29435)
(.stop 127 t29740 t29435))))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.stop 127 t29738 t29432)
(.stop 127 t29738 t29434))
(.right false 721875000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t29739 t29432)
(.stop 127 t29740 t29432))
(.left false 937500000000000000000000000
(.stop 127 t29739 t29434)
(.stop 127 t29740 t29434)))))))))
(.left true 948046875000000000000000000
(.right false 618750000000000000000000000
(.left false 875000000000000000000000000
(.right true 213750000000000000000000000
(.left true 745449218750000000000000000
(.right true 124687500000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t29756 t29406)
(.right false 515625000000000000000000000
(.stop 63 t29757 t29784)
(.stop 95 t29757 t29785)))
(.right false 515625000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t29756 t29404)
(.stop 95 t29757 t29404))
(.left false 812500000000000000000000000
(.stop 95 t29756 t29405)
(.stop 95 t29757 t29405))))
(.left false 812500000000000000000000000
(.right false 515625000000000000000000000
(.stop 95 t29760 t29402)
(.stop 127 t29760 t29403))
(.right true 124687500000000000000000000
(.stop 95 t29761 t29406)
(.right false 515625000000000000000000000
(.stop 95 t29761 t29404)
(.stop 95 t29761 t29405)))))
(.left true 745449218750000000000000000
(.right false 515625000000000000000000000
(.left false 812500000000000000000000000
(.left true 657963867187500000000000000
(.stop 95 t29790 t29398)
(.stop 95 t29791 t29398))
(.left true 657963867187500000000000000
(.stop 127 t29758 t29398)
(.stop 95 t29759 t29398)))
(.left false 812500000000000000000000000
(.left true 657963867187500000000000000
(.stop 95 t29790 t29399)
(.stop 95 t29791 t29399))
(.left true 657963867187500000000000000
(.stop 127 t29758 t29399)
(.stop 127 t29759 t29399))))
(.right false 515625000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t29760 t29398)
(.stop 127 t29761 t29398))
(.left false 812500000000000000000000000
(.stop 127 t29760 t29399)
(.left true 842143554687500000000000000
(.stop 95 t29792 t29399)
(.stop 63 t29793 t29399))))))
(.right true 213750000000000000000000000
(.left true 745449218750000000000000000
(.right true 124687500000000000000000000
(.left false 937500000000000000000000000
(.right false 515625000000000000000000000
(.stop 95 t29762 t29784)
(.stop 95 t29762 t29785))
(.right false 515625000000000000000000000
(.left true 657963867187500000000000000
(.stop 95 t29763 t29784)
(.stop 95 t29764 t29784))
(.left true 657963867187500000000000000
(.stop 95 t29763 t29785)
(.stop 95 t29764 t29785))))
(.right false 515625000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t29762 t29404)
(.left true 657963867187500000000000000
(.stop 95 t29763 t29404)
(.stop 95 t29764 t29404)))
(.left false 937500000000000000000000000
(.stop 95 t29762 t29405)
(.left true 657963867187500000000000000
(.stop 95 t29763 t29405)
(.stop 95 t29764 t29405)))))
(.left false 937500000000000000000000000
(.right true 124687500000000000000000000
(.left true 842143554687500000000000000
(.stop 95 t29770 t29406)
(.stop 63 t29771 t29406))
(.right false 515625000000000000000000000
(.stop 95 t29769 t29404)
(.stop 95 t29769 t29405)))
(.right true 124687500000000000000000000
(.left true 842143554687500000000000000
(.right false 515625000000000000000000000
(.stop 95 t29772 t29784)
(.stop 95 t29772 t29785))
(.stop 95 t29773 t29406))
(.right false 515625000000000000000000000
(.left true 842143554687500000000000000
(.stop 95 t29772 t29404)
(.stop 63 t29773 t29404))
(.left true 842143554687500000000000000
(.stop 95 t29772 t29405)
(.stop 95 t29773 t29405))))))
(.left true 745449218750000000000000000
(.right false 515625000000000000000000000
(.left false 937500000000000000000000000
(.left true 657963867187500000000000000
(.stop 255 t29765 t29398)
(.stop 127 t29766 t29398))
(.left true 657963867187500000000000000
(.right true 267187500000000000000000000
(.stop 127 t29763 t29441)
(.stop 127 t29763 t29440))
(.right true 267187500000000000000000000
(.stop 95 t29764 t29441)
(.stop 127 t29764 t29440))))
(.left false 937500000000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t29762 t29430)
(.stop 159 t29762 t29429))
(.right true 267187500000000000000000000
(.stop 159 t29774 t29430)
(.stop 159 t29774 t29429))))
(.right false 515625000000000000000000000
(.left false 937500000000000000000000000
(.left true 842143554687500000000000000
(.stop 95 t29770 t29398)
(.stop 95 t29771 t29398))
(.left true 842143554687500000000000000
(.stop 127 t29772 t29398)
(.stop 95 t29773 t29398)))
(.left false 937500000000000000000000000
(.left true 842143554687500000000000000
(.stop 95 t29770 t29399)
(.stop 95 t29771 t29399))
(.left true 842143554687500000000000000
(.stop 127 t29772 t29399)
(.stop 95 t29773 t29399)))))))
(.left false 875000000000000000000000000
(.right true 213750000000000000000000000
(.left true 745449218750000000000000000
(.right true 124687500000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t29756 t29412)
(.stop 95 t29757 t29412))
(.left false 812500000000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t29756 t29709)
(.stop 95 t29756 t29710))
(.right false 721875000000000000000000000
(.stop 95 t29757 t29709)
(.stop 95 t29757 t29710))))
(.right true 124687500000000000000000000
(.left false 812500000000000000000000000
(.stop 63 t29760 t29412)
(.stop 95 t29761 t29412))
(.left false 812500000000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t29760 t29709)
(.stop 95 t29760 t29710))
(.right false 721875000000000000000000000
(.stop 95 t29761 t29709)
(.stop 95 t29761 t29710)))))
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.left false 812500000000000000000000000
(.left true 657963867187500000000000000
(.right true 267187500000000000000000000
(.stop 95 t29790 t29433)
(.stop 127 t29790 t29432))
(.stop 127 t29791 t29409))
(.right true 267187500000000000000000000
(.stop 127 t29757 t29433)
(.stop 159 t29757 t29432)))
(.left false 812500000000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t29756 t29435)
(.left true 657963867187500000000000000
(.stop 127 t29790 t29434)
(.stop 95 t29791 t29434)))
(.right true 267187500000000000000000000
(.stop 127 t29757 t29435)
(.left true 657963867187500000000000000
(.stop 127 t29758 t29434)
(.stop 127 t29759 t29434)))))
(.left false 812500000000000000000000000
(.right false 721875000000000000000000000
(.left true 842143554687500000000000000
(.stop 95 t29794 t29409)
(.stop 63 t29795 t29409))
(.left true 842143554687500000000000000
(.stop 95 t29794 t29410)
(.stop 63 t29795 t29410)))
(.right false 721875000000000000000000000
(.left true 842143554687500000000000000
(.stop 95 t29792 t29409)
(.stop 95 t29793 t29409))
(.left true 842143554687500000000000000
(.stop 95 t29792 t29410)
(.stop 95 t29793 t29410))))))
(.right true 213750000000000000000000000
(.left true 745449218750000000000000000
(.right true 124687500000000000000000000
(.left false 937500000000000000000000000
(.left true 657963867187500000000000000
(.stop 95 t29765 t29412)
(.stop 95 t29766 t29412))
(.left true 657963867187500000000000000
(.right false 721875000000000000000000000
(.stop 95 t29763 t29786)
(.stop 95 t29763 t29787))
(.right false 721875000000000000000000000
(.stop 95 t29764 t29786)
(.stop 95 t29764 t29787))))
(.left false 937500000000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t29762 t29709)
(.stop 95 t29762 t29710))
(.right false 721875000000000000000000000
(.stop 159 t29774 t29709)
(.stop 127 t29774 t29710))))
(.right true 124687500000000000000000000
(.left false 937500000000000000000000000
(.left true 842143554687500000000000000
(.stop 95 t29770 t29412)
(.stop 63 t29771 t29412))
(.left true 842143554687500000000000000
(.right false 721875000000000000000000000
(.stop 95 t29772 t29786)
(.stop 95 t29772 t29787))
(.stop 95 t29773 t29412)))
(.left false 937500000000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t29769 t29709)
(.stop 127 t29769 t29710))
(.right false 721875000000000000000000000
(.left true 842143554687500000000000000
(.stop 95 t29772 t29709)
(.stop 95 t29773 t29709))
(.left true 842143554687500000000000000
(.stop 95 t29772 t29710)
(.stop 95 t29773 t29710))))))
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.right true 267187500000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t29762 t29433)
(.stop 159 t29774 t29433))
(.left false 937500000000000000000000000
(.stop 191 t29762 t29432)
(.stop 159 t29774 t29432)))
(.right true 267187500000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t29762 t29435)
(.stop 159 t29774 t29435))
(.left false 937500000000000000000000000
(.left true 657963867187500000000000000
(.stop 127 t29765 t29434)
(.stop 127 t29766 t29434))
(.left true 657963867187500000000000000
(.stop 127 t29763 t29434)
(.stop 127 t29764 t29434)))))
(.left false 937500000000000000000000000
(.right false 721875000000000000000000000
(.left true 842143554687500000000000000
(.stop 127 t29770 t29409)
(.stop 95 t29771 t29409))
(.left true 842143554687500000000000000
(.stop 127 t29770 t29410)
(.stop 95 t29771 t29410)))
(.right false 721875000000000000000000000
(.left true 842143554687500000000000000
(.right true 267187500000000000000000000
(.stop 95 t29772 t29433)
(.stop 95 t29772 t29432))
(.stop 95 t29773 t29409))
(.left true 842143554687500000000000000
(.right true 267187500000000000000000000
(.stop 95 t29772 t29435)
(.stop 95 t29772 t29434))
(.stop 95 t29773 t29410))))))))
(.left false 875000000000000000000000000
(.right false 618750000000000000000000000
(.left true 1187480468750000000000000000
(.right true 213750000000000000000000000
(.left false 812500000000000000000000000
(.stop 63 t29775 t29397)
(.stop 63 t29776 t29397))
(.left false 812500000000000000000000000
(.stop 63 t29775 t29396)
(.stop 95 t29776 t29396)))
(.stop 47 t29777 t29618))
(.left true 1187480468750000000000000000
(.right true 213750000000000000000000000
(.left false 812500000000000000000000000
(.stop 63 t29775 t29408)
(.stop 95 t29776 t29408))
(.left false 812500000000000000000000000
(.stop 95 t29775 t29407)
(.stop 95 t29776 t29407)))
(.stop 47 t29777 t29625)))
(.right false 618750000000000000000000000
(.left true 1187480468750000000000000000
(.right true 213750000000000000000000000
(.left false 937500000000000000000000000
(.left true 1063159179687500000000000000
(.stop 63 t29796 t29397)
(.stop 47 t29797 t29397))
(.right false 515625000000000000000000000
(.stop 95 t29780 t29402)
(.left true 1063159179687500000000000000
(.stop 63 t29798 t29403)
(.stop 47 t29799 t29403))))
(.left false 937500000000000000000000000
(.right false 515625000000000000000000000
(.stop 63 t29779 t29398)
(.stop 63 t29779 t29399))
(.right false 515625000000000000000000000
(.stop 95 t29780 t29398)
(.stop 95 t29780 t29399))))
(.left false 937500000000000000000000000
(.stop 47 t29782 t29618)
(.stop 63 t29783 t29618)))
(.left true 1187480468750000000000000000
(.right true 213750000000000000000000000
(.left false 937500000000000000000000000
(.right true 124687500000000000000000000
(.stop 63 t29779 t29412)
(.stop 95 t29779 t29411))
(.right true 124687500000000000000000000
(.stop 95 t29780 t29412)
(.stop 127 t29780 t29411)))
(.left false 937500000000000000000000000
(.left true 1063159179687500000000000000
(.stop 95 t29796 t29407)
(.stop 63 t29797 t29407))
(.left true 1063159179687500000000000000
(.stop 127 t29798 t29407)
(.stop 63 t29799 t29407))))
(.left false 937500000000000000000000000
(.stop 47 t29782 t29625)
(.right true 213750000000000000000000000
(.stop 47 t29783 t29408)
(.stop 47 t29783 t29407))))))))))
(.left false 750000000000000000000000000
(.left true 2937187500000000000000000000
(.left true 2126796875000000000000000000
(.right false 412500000000000000000000000
(.left false 625000000000000000000000000
(.stop 31 t29800 t29586)
(.stop 31 t29801 t29586))
(.left false 625000000000000000000000000
(.right false 618750000000000000000000000
(.stop 31 t29800 t29618)
(.stop 31 t29800 t29625))
(.right false 618750000000000000000000000
(.stop 31 t29801 t29618)
(.stop 31 t29801 t29625))))
(.left false 625000000000000000000000000
(.right false 412500000000000000000000000
(.stop 23 t29802 t29586)
(.stop 23 t29802 t29662))
(.right false 412500000000000000000000000
(.stop 23 t29803 t29586)
(.stop 23 t29803 t29662))))
(.left true 3894921875000000000000000000
(.left false 625000000000000000000000000
(.stop 23 t29804 t29667)
(.stop 23 t29805 t29667))
(.left false 625000000000000000000000000
(.stop 15 t29806 t29667)
(.stop 15 t29807 t29667))))
(.left true 2937187500000000000000000000
(.left true 2126796875000000000000000000
(.right false 412500000000000000000000000
(.left false 875000000000000000000000000
(.left true 1776855468750000000000000000
(.stop 31 t29808 t29586)
(.stop 23 t29809 t29586))
(.left true 1776855468750000000000000000
(.stop 47 t29810 t29586)
(.stop 31 t29811 t29586)))
(.left false 875000000000000000000000000
(.right false 618750000000000000000000000
(.left true 1776855468750000000000000000
(.stop 31 t29808 t29618)
(.stop 23 t29809 t29618))
(.left true 1776855468750000000000000000
(.stop 31 t29808 t29625)
(.stop 23 t29809 t29625)))
(.right false 618750000000000000000000000
(.left true 1776855468750000000000000000
(.stop 47 t29810 t29618)
(.stop 23 t29811 t29618))
(.left true 1776855468750000000000000000
(.stop 47 t29810 t29625)
(.stop 31 t29811 t29625)))))
(.left false 875000000000000000000000000
(.right false 412500000000000000000000000
(.stop 23 t29812 t29586)
(.stop 23 t29812 t29662))
(.right false 412500000000000000000000000
(.stop 31 t29813 t29586)
(.left true 2513574218750000000000000000
(.stop 23 t29814 t29662)
(.stop 23 t29815 t29662)))))
(.left false 875000000000000000000000000
(.left true 3894921875000000000000000000
(.stop 23 t29816 t29667)
(.stop 15 t29817 t29667))
(.left true 3894921875000000000000000000
(.right false 412500000000000000000000000
(.stop 23 t29818 t29586)
(.stop 23 t29818 t29662))
(.left true 4429042968750000000000000000
(.stop 15 t29819 t29667)
(.stop 11 t29820 t29667))))))))

theorem tree01_ok : Route.test 92 359 60117235315188 tree01 x0 y1 = true := by
  decide +kernel

def tree00 : Route gx gy :=
(.left false 500000000000000000000000000
(.left true 1463750000000000000000000000
(.right false 412500000000000000000000000
(.left false 250000000000000000000000000
(.left true 579687500000000000000000000
(.right false 206250000000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t29577 t29450)
(.left true 358671875000000000000000000
(.stop 47 t29579 t29450)
(.stop 47 t29580 t29450)))
(.left false 125000000000000000000000000
(.right false 309375000000000000000000000
(.stop 63 t29577 t29451)
(.left true 358671875000000000000000000
(.stop 63 t29604 t29452)
(.stop 63 t29605 t29452)))
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.stop 63 t29579 t29451)
(.stop 63 t29580 t29451))
(.left true 358671875000000000000000000
(.stop 95 t29579 t29452)
(.left true 450761718750000000000000000
(.stop 63 t29607 t29452)
(.stop 47 t29608 t29452))))))
(.left true 948046875000000000000000000
(.right false 206250000000000000000000000
(.stop 63 t29581 t29450)
(.left false 125000000000000000000000000
(.stop 47 t29582 t29821)
(.stop 63 t29584 t29821)))
(.left false 125000000000000000000000000
(.stop 31 t29585 t29822)
(.stop 31 t29587 t29822))))
(.left true 579687500000000000000000000
(.right false 206250000000000000000000000
(.left false 375000000000000000000000000
(.left true 358671875000000000000000000
(.stop 63 t29588 t29450)
(.right false 103125000000000000000000000
(.stop 47 t29589 t29453)
(.stop 63 t29589 t29454)))
(.left true 358671875000000000000000000
(.right false 103125000000000000000000000
(.stop 63 t29590 t29453)
(.stop 63 t29590 t29454))
(.right false 103125000000000000000000000
(.stop 63 t29591 t29453)
(.left true 450761718750000000000000000
(.stop 63 t29594 t29454)
(.stop 47 t29595 t29454)))))
(.left false 375000000000000000000000000
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.stop 95 t29588 t29451)
(.left true 450761718750000000000000000
(.stop 63 t29592 t29451)
(.stop 47 t29593 t29451)))
(.left true 358671875000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t29628 t29452)
(.stop 127 t29629 t29452))
(.left true 450761718750000000000000000
(.left false 312500000000000000000000000
(.stop 63 t29638 t29452)
(.stop 95 t29640 t29452))
(.stop 63 t29593 t29452))))
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.right false 257812500000000000000000000
(.stop 95 t29590 t29457)
(.stop 95 t29590 t29458))
(.left true 450761718750000000000000000
(.left false 437500000000000000000000000
(.stop 63 t29634 t29451)
(.stop 95 t29635 t29451))
(.stop 63 t29595 t29451)))
(.left true 358671875000000000000000000
(.left false 437500000000000000000000000
(.right false 360937500000000000000000000
(.stop 95 t29632 t29460)
(.stop 95 t29632 t29462))
(.right false 360937500000000000000000000
(.stop 95 t29633 t29460)
(.stop 127 t29633 t29462)))
(.left true 450761718750000000000000000
(.left false 437500000000000000000000000
(.stop 95 t29634 t29452)
(.right false 360937500000000000000000000
(.stop 95 t29635 t29460)
(.stop 95 t29635 t29462)))
(.left false 437500000000000000000000000
(.stop 63 t29636 t29452)
(.stop 95 t29637 t29452)))))))
(.left true 948046875000000000000000000
(.left false 375000000000000000000000000
(.right false 206250000000000000000000000
(.stop 47 t29596 t29450)
(.left true 745449218750000000000000000
(.stop 63 t29597 t29821)
(.stop 47 t29598 t29821)))
(.right false 206250000000000000000000000
(.left true 745449218750000000000000000
(.stop 47 t29599 t29450)
(.stop 47 t29600 t29450))
(.left true 745449218750000000000000000
(.right false 309375000000000000000000000
(.stop 47 t29599 t29451)
(.stop 63 t29599 t29452))
(.stop 47 t29600 t29821))))
(.left false 375000000000000000000000000
(.stop 47 t29601 t29822)
(.right false 206250000000000000000000000
(.stop 47 t29823 t29450)
(.stop 47 t29823 t29821))))))
(.left false 250000000000000000000000000
(.left true 579687500000000000000000000
(.right false 618750000000000000000000000
(.left false 125000000000000000000000000
(.left true 358671875000000000000000000
(.right false 515625000000000000000000000
(.stop 95 t29604 t29465)
(.left false 62500000000000000000000000
(.stop 95 t29824 t29470)
(.stop 127 t29825 t29470)))
(.right false 515625000000000000000000000
(.left true 450761718750000000000000000
(.stop 63 t29609 t29465)
(.stop 47 t29610 t29465))
(.left true 450761718750000000000000000
(.stop 95 t29609 t29470)
(.stop 63 t29610 t29470))))
(.left true 358671875000000000000000000
(.right false 515625000000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t29611 t29465)
(.stop 127 t29612 t29465))
(.left false 187500000000000000000000000
(.right false 567187500000000000000000000
(.stop 95 t29611 t29472)
(.stop 127 t29611 t29474))
(.right false 567187500000000000000000000
(.stop 127 t29612 t29472)
(.left false 218750000000000000000000000
(.stop 95 t29826 t29474)
(.stop 127 t29827 t29474)))))
(.right false 515625000000000000000000000
(.left true 450761718750000000000000000
(.left false 187500000000000000000000000
(.stop 63 t29613 t29465)
(.stop 95 t29614 t29465))
(.stop 63 t29608 t29465))
(.left true 450761718750000000000000000
(.left false 187500000000000000000000000
(.stop 95 t29613 t29470)
(.right false 567187500000000000000000000
(.stop 95 t29614 t29472)
(.stop 95 t29614 t29474)))
(.left false 187500000000000000000000000
(.stop 63 t29615 t29470)
(.stop 63 t29616 t29470))))))
(.left false 125000000000000000000000000
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.left false 62500000000000000000000000
(.right false 670312500000000000000000000
(.stop 95 t29824 t29490)
(.stop 95 t29824 t29492))
(.right false 670312500000000000000000000
(.stop 95 t29825 t29490)
(.left true 303417968750000000000000000
(.stop 95 t29828 t29492)
(.stop 95 t29829 t29492))))
(.left false 62500000000000000000000000
(.right false 773437500000000000000000000
(.stop 95 t29824 t29494)
(.left true 303417968750000000000000000
(.stop 95 t29830 t29495)
(.stop 95 t29831 t29495)))
(.right false 773437500000000000000000000
(.left true 303417968750000000000000000
(.stop 127 t29828 t29494)
(.left false 93750000000000000000000000
(.stop 95 t29832 t29494)
(.stop 95 t29833 t29494)))
(.left true 303417968750000000000000000
(.left false 93750000000000000000000000
(.stop 95 t29834 t29495)
(.stop 95 t29835 t29495))
(.left false 93750000000000000000000000
(.stop 95 t29832 t29495)
(.left true 326440429687500000000000000
(.stop 95 t29836 t29495)
(.stop 95 t29837 t29495)))))))
(.right false 721875000000000000000000000
(.left true 450761718750000000000000000
(.left false 62500000000000000000000000
(.stop 95 t29838 t29489)
(.right false 670312500000000000000000000
(.stop 63 t29839 t29490)
(.stop 95 t29839 t29492)))
(.stop 95 t29610 t29489))
(.left true 450761718750000000000000000
(.left false 62500000000000000000000000
(.right false 773437500000000000000000000
(.stop 95 t29838 t29494)
(.stop 95 t29838 t29495))
(.right false 773437500000000000000000000
(.left true 400112304687500000000000000
(.stop 95 t29840 t29494)
(.stop 63 t29841 t29494))
(.left true 400112304687500000000000000
(.left false 93750000000000000000000000
(.stop 95 t29842 t29495)
(.stop 95 t29843 t29495))
(.stop 95 t29841 t29495))))
(.left false 62500000000000000000000000
(.stop 63 t29844 t29504)
(.stop 95 t29845 t29504)))))
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.left false 187500000000000000000000000
(.right false 670312500000000000000000000
(.left false 156250000000000000000000000
(.stop 95 t29846 t29490)
(.stop 127 t29847 t29490))
(.left false 156250000000000000000000000
(.left true 303417968750000000000000000
(.stop 95 t29848 t29492)
(.stop 95 t29849 t29492))
(.left true 303417968750000000000000000
(.stop 95 t29850 t29492)
(.stop 127 t29851 t29492))))
(.right false 670312500000000000000000000
(.left false 218750000000000000000000000
(.stop 127 t29826 t29490)
(.stop 191 t29827 t29490))
(.left false 218750000000000000000000000
(.left true 303417968750000000000000000
(.stop 127 t29852 t29492)
(.stop 159 t29853 t29492))
(.left true 303417968750000000000000000
(.stop 127 t29854 t29492)
(.left true 326440429687500000000000000
(.stop 127 t29855 t29492)
(.stop 127 t29856 t29492))))))
(.left false 187500000000000000000000000
(.right false 773437500000000000000000000
(.left false 156250000000000000000000000
(.left true 303417968750000000000000000
(.stop 95 t29848 t29494)
(.left true 326440429687500000000000000
(.stop 95 t29857 t29494)
(.stop 95 t29858 t29494)))
(.left true 303417968750000000000000000
(.stop 127 t29850 t29494)
(.left true 326440429687500000000000000
(.stop 127 t29859 t29494)
(.stop 127 t29860 t29494))))
(.left false 156250000000000000000000000
(.left true 303417968750000000000000000
(.stop 127 t29848 t29495)
(.left true 326440429687500000000000000
(.right true 298750000000000000000000000
(.stop 63 t29857 t29861)
(.stop 127 t29857 t29862))
(.right true 298750000000000000000000000
(.stop 63 t29858 t29861)
(.stop 127 t29858 t29862))))
(.left true 303417968750000000000000000
(.stop 127 t29850 t29495)
(.left true 326440429687500000000000000
(.right true 298750000000000000000000000
(.stop 63 t29859 t29861)
(.right false 799218750000000000000000000
(.stop 127 t29859 t29863)
(.stop 127 t29859 t29864)))
(.right true 298750000000000000000000000
(.stop 63 t29860 t29861)
(.right false 799218750000000000000000000
(.stop 127 t29860 t29863)
(.stop 127 t29860 t29864)))))))
(.left false 218750000000000000000000000
(.right false 773437500000000000000000000
(.left true 303417968750000000000000000
(.stop 127 t29852 t29494)
(.left true 326440429687500000000000000
(.right true 298750000000000000000000000
(.stop 63 t29865 t29866)
(.stop 127 t29865 t29867))
(.right true 298750000000000000000000000
(.stop 63 t29868 t29866)
(.stop 127 t29868 t29867))))
(.left true 303417968750000000000000000
(.stop 159 t29852 t29495)
(.left true 326440429687500000000000000
(.right true 298750000000000000000000000
(.stop 63 t29865 t29861)
(.right false 799218750000000000000000000
(.stop 127 t29865 t29863)
(.stop 127 t29865 t29864)))
(.right true 298750000000000000000000000
(.stop 63 t29868 t29861)
(.right false 799218750000000000000000000
(.stop 159 t29868 t29863)
(.left false 203125000000000000000000000
(.stop 127 t29869 t29864)
(.right true 315937500000000000000000000
(.stop 95 t29870 t29871)
(.stop 127 t29870 t29872))))))))
(.right false 773437500000000000000000000
(.left true 303417968750000000000000000
(.stop 127 t29854 t29494)
(.left true 326440429687500000000000000
(.right true 298750000000000000000000000
(.stop 63 t29855 t29866)
(.stop 159 t29855 t29867))
(.right true 298750000000000000000000000
(.stop 63 t29856 t29866)
(.right false 747656250000000000000000000
(.stop 127 t29856 t29873)
(.stop 127 t29856 t29874)))))
(.left true 303417968750000000000000000
(.stop 159 t29854 t29495)
(.left true 326440429687500000000000000
(.right true 298750000000000000000000000
(.stop 63 t29855 t29861)
(.right false 799218750000000000000000000
(.stop 127 t29855 t29863)
(.stop 159 t29855 t29864)))
(.right true 298750000000000000000000000
(.stop 63 t29856 t29861)
(.right false 799218750000000000000000000
(.right true 315937500000000000000000000
(.stop 95 t29856 t29875)
(.stop 159 t29856 t29876))
(.left false 234375000000000000000000000
(.right true 315937500000000000000000000
(.stop 95 t29877 t29871)
(.stop 159 t29877 t29872))
(.right true 315937500000000000000000000
(.stop 95 t29878 t29871)
(.stop 255 t29878 t29872)))))))))))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.left false 187500000000000000000000000
(.right false 670312500000000000000000000
(.stop 95 t29613 t29490)
(.left true 400112304687500000000000000
(.stop 95 t29879 t29492)
(.stop 95 t29880 t29492)))
(.right false 670312500000000000000000000
(.left true 400112304687500000000000000
(.stop 95 t29881 t29490)
(.stop 95 t29882 t29490))
(.left true 400112304687500000000000000
(.left false 218750000000000000000000000
(.stop 95 t29883 t29492)
(.stop 127 t29884 t29492))
(.stop 95 t29882 t29492))))
(.left false 187500000000000000000000000
(.left true 400112304687500000000000000
(.right false 773437500000000000000000000
(.left false 156250000000000000000000000
(.stop 95 t29885 t29494)
(.stop 95 t29886 t29494))
(.left false 156250000000000000000000000
(.stop 127 t29885 t29495)
(.right true 298750000000000000000000000
(.stop 63 t29886 t29861)
(.right false 799218750000000000000000000
(.stop 95 t29886 t29863)
(.left true 378240966796875000000000000
(.stop 95 t29887 t29864)
(.stop 95 t29888 t29864))))))
(.right false 773437500000000000000000000
(.stop 95 t29880 t29494)
(.left false 156250000000000000000000000
(.stop 95 t29889 t29495)
(.stop 95 t29890 t29495))))
(.left true 400112304687500000000000000
(.right false 773437500000000000000000000
(.left false 218750000000000000000000000
(.right true 298750000000000000000000000
(.stop 63 t29883 t29866)
(.stop 127 t29883 t29867))
(.right true 298750000000000000000000000
(.stop 63 t29884 t29866)
(.right false 747656250000000000000000000
(.stop 127 t29884 t29873)
(.stop 127 t29884 t29874))))
(.left false 218750000000000000000000000
(.right true 298750000000000000000000000
(.stop 63 t29883 t29861)
(.right false 799218750000000000000000000
(.left true 378240966796875000000000000
(.stop 127 t29891 t29863)
(.stop 95 t29892 t29863))
(.left true 378240966796875000000000000
(.right true 315937500000000000000000000
(.stop 63 t29891 t29871)
(.stop 127 t29891 t29872))
(.stop 127 t29892 t29864))))
(.right true 298750000000000000000000000
(.stop 63 t29884 t29861)
(.left true 378240966796875000000000000
(.right false 799218750000000000000000000
(.stop 159 t29893 t29863)
(.right true 315937500000000000000000000
(.stop 95 t29893 t29871)
(.left false 234375000000000000000000000
(.stop 127 t29894 t29872)
(.stop 127 t29895 t29872))))
(.right false 799218750000000000000000000
(.stop 127 t29896 t29863)
(.left false 234375000000000000000000000
(.stop 127 t29897 t29864)
(.right true 315937500000000000000000000
(.stop 95 t29898 t29871)
(.stop 127 t29898 t29872))))))))
(.right false 773437500000000000000000000
(.left false 218750000000000000000000000
(.stop 95 t29899 t29494)
(.stop 127 t29900 t29494))
(.left false 218750000000000000000000000
(.left true 424285888671875000000000000
(.right true 298750000000000000000000000
(.stop 63 t29901 t29861)
(.stop 127 t29901 t29862))
(.stop 95 t29902 t29495))
(.left true 424285888671875000000000000
(.right true 298750000000000000000000000
(.stop 63 t29903 t29861)
(.right false 799218750000000000000000000
(.stop 95 t29903 t29863)
(.left false 234375000000000000000000000
(.stop 95 t29904 t29864)
(.stop 127 t29905 t29864))))
(.stop 127 t29906 t29495)))))))
(.right false 721875000000000000000000000
(.left false 187500000000000000000000000
(.stop 63 t29615 t29489)
(.left true 510620117187500000000000000
(.stop 95 t29907 t29489)
(.stop 63 t29908 t29489)))
(.left false 187500000000000000000000000
(.left true 510620117187500000000000000
(.stop 95 t29909 t29504)
(.stop 63 t29910 t29504))
(.left true 510620117187500000000000000
(.right false 773437500000000000000000000
(.stop 95 t29907 t29494)
(.left false 218750000000000000000000000
(.stop 95 t29911 t29495)
(.stop 95 t29912 t29495)))
(.stop 95 t29908 t29504))))))))
(.left true 948046875000000000000000000
(.right false 618750000000000000000000000
(.left false 125000000000000000000000000
(.left true 745449218750000000000000000
(.stop 47 t29617 t29913)
(.stop 47 t29619 t29913))
(.left true 745449218750000000000000000
(.stop 63 t29620 t29913)
(.stop 47 t29622 t29913)))
(.left false 125000000000000000000000000
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.stop 47 t29617 t29489)
(.stop 47 t29617 t29504))
(.stop 47 t29619 t29914))
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.stop 63 t29620 t29489)
(.left false 187500000000000000000000000
(.stop 47 t29626 t29504)
(.stop 63 t29627 t29504)))
(.stop 47 t29622 t29914))))
(.right false 618750000000000000000000000
(.left false 125000000000000000000000000
(.stop 31 t29585 t29913)
(.stop 31 t29587 t29913))
(.left false 125000000000000000000000000
(.stop 47 t29585 t29914)
(.stop 47 t29587 t29914)))))
(.left true 579687500000000000000000000
(.right false 618750000000000000000000000
(.left false 375000000000000000000000000
(.left true 358671875000000000000000000
(.right false 515625000000000000000000000
(.left false 312500000000000000000000000
(.right false 464062500000000000000000000
(.stop 95 t29628 t29476)
(.stop 95 t29628 t29477))
(.right false 464062500000000000000000000
(.stop 95 t29629 t29476)
(.stop 127 t29629 t29477)))
(.left false 312500000000000000000000000
(.right false 567187500000000000000000000
(.stop 159 t29628 t29472)
(.left true 303417968750000000000000000
(.stop 127 t29915 t29474)
(.stop 159 t29916 t29474)))
(.right false 567187500000000000000000000
(.left true 303417968750000000000000000
(.stop 127 t29917 t29472)
(.stop 127 t29918 t29472))
(.left true 303417968750000000000000000
(.stop 159 t29917 t29474)
(.left false 343750000000000000000000000
(.stop 127 t29919 t29474)
(.stop 127 t29920 t29474))))))
(.right false 515625000000000000000000000
(.left false 312500000000000000000000000
(.left true 450761718750000000000000000
(.stop 95 t29638 t29465)
(.stop 63 t29639 t29465))
(.left true 450761718750000000000000000
(.right false 464062500000000000000000000
(.stop 95 t29640 t29476)
(.stop 95 t29640 t29477))
(.stop 95 t29641 t29465)))
(.left false 312500000000000000000000000
(.left true 450761718750000000000000000
(.right false 567187500000000000000000000
(.stop 95 t29638 t29472)
(.left true 400112304687500000000000000
(.stop 95 t29921 t29474)
(.stop 95 t29922 t29474)))
(.stop 95 t29639 t29470))
(.left true 450761718750000000000000000
(.right false 567187500000000000000000000
(.stop 127 t29640 t29472)
(.left true 400112304687500000000000000
(.stop 127 t29923 t29474)
(.stop 95 t29924 t29474)))
(.left true 510620117187500000000000000
(.stop 95 t29925 t29470)
(.stop 63 t29926 t29470))))))
(.left true 358671875000000000000000000
(.right false 515625000000000000000000000
(.left false 437500000000000000000000000
(.right false 464062500000000000000000000
(.stop 127 t29632 t29476)
(.stop 159 t29632 t29477))
(.right false 464062500000000000000000000
(.stop 159 t29633 t29476)
(.stop 191 t29633 t29477)))
(.left false 437500000000000000000000000
(.right false 567187500000000000000000000
(.stop 255 t29632 t29472)
(.left true 303417968750000000000000000
(.stop 159 t29927 t29474)
(.left false 406250000000000000000000000
(.stop 127 t29928 t29474)
(.stop 159 t29929 t29474))))
(.right false 567187500000000000000000000
(.left true 303417968750000000000000000
(.stop 159 t29930 t29472)
(.stop 159 t29931 t29472))
(.left true 303417968750000000000000000
(.stop 159 t29930 t29474)
(.stop 191 t29931 t29474)))))
(.right false 515625000000000000000000000
(.left true 450761718750000000000000000
(.left false 437500000000000000000000000
(.right false 464062500000000000000000000
(.stop 95 t29634 t29476)
(.stop 127 t29634 t29477))
(.right false 464062500000000000000000000
(.stop 127 t29635 t29476)
(.stop 127 t29635 t29477)))
(.left false 437500000000000000000000000
(.stop 95 t29636 t29465)
(.left true 510620117187500000000000000
(.stop 95 t29644 t29465)
(.stop 95 t29645 t29465))))
(.left true 450761718750000000000000000
(.left false 437500000000000000000000000
(.right false 567187500000000000000000000
(.stop 191 t29634 t29472)
(.left true 400112304687500000000000000
(.stop 159 t29932 t29474)
(.stop 127 t29933 t29474)))
(.right false 567187500000000000000000000
(.left true 400112304687500000000000000
(.stop 127 t29934 t29472)
(.stop 127 t29935 t29472))
(.left true 400112304687500000000000000
(.stop 159 t29934 t29474)
(.stop 127 t29935 t29474))))
(.left false 437500000000000000000000000
(.left true 510620117187500000000000000
(.stop 127 t29642 t29470)
(.stop 95 t29643 t29470))
(.left true 510620117187500000000000000
(.stop 159 t29644 t29470)
(.stop 95 t29645 t29470)))))))
(.left false 375000000000000000000000000
(.left true 358671875000000000000000000
(.left false 312500000000000000000000000
(.right false 721875000000000000000000000
(.right false 670312500000000000000000000
(.left false 281250000000000000000000000
(.left true 303417968750000000000000000
(.stop 127 t29936 t29490)
(.stop 127 t29937 t29490))
(.left true 303417968750000000000000000
(.stop 127 t29938 t29490)
(.stop 127 t29939 t29490)))
(.left false 281250000000000000000000000
(.left true 303417968750000000000000000
(.stop 127 t29936 t29492)
(.left true 326440429687500000000000000
(.stop 127 t29940 t29492)
(.stop 127 t29941 t29492)))
(.left true 303417968750000000000000000
(.stop 127 t29938 t29492)
(.left true 326440429687500000000000000
(.stop 159 t29942 t29492)
(.stop 159 t29943 t29492)))))
(.left false 281250000000000000000000000
(.right false 773437500000000000000000000
(.left true 303417968750000000000000000
(.stop 127 t29936 t29494)
(.left true 326440429687500000000000000
(.right true 298750000000000000000000000
(.stop 63 t29940 t29866)
(.stop 159 t29940 t29867))
(.right true 298750000000000000000000000
(.stop 63 t29941 t29866)
(.right false 747656250000000000000000000
(.stop 127 t29941 t29873)
(.stop 159 t29941 t29874)))))
(.left true 303417968750000000000000000
(.stop 159 t29936 t29495)
(.left true 326440429687500000000000000
(.right true 298750000000000000000000000
(.stop 95 t29940 t29861)
(.stop 255 t29940 t29862))
(.right true 298750000000000000000000000
(.stop 95 t29941 t29861)
(.right false 799218750000000000000000000
(.right true 315937500000000000000000000
(.stop 95 t29941 t29875)
(.stop 191 t29941 t29876))
(.left false 265625000000000000000000000
(.right true 315937500000000000000000000
(.stop 95 t29944 t29871)
(.stop 359 t29944 t29872))
(.right true 315937500000000000000000000
(.stop 95 t29945 t29871)
(.stop 191 t29945 t29872))))))))
(.right false 773437500000000000000000000
(.left true 303417968750000000000000000
(.stop 127 t29938 t29494)
(.left true 326440429687500000000000000
(.stop 191 t29942 t29494)
(.right true 298750000000000000000000000
(.stop 95 t29943 t29866)
(.right false 747656250000000000000000000
(.stop 127 t29943 t29873)
(.stop 191 t29943 t29874)))))
(.left true 303417968750000000000000000
(.stop 127 t29938 t29495)
(.left true 326440429687500000000000000
(.stop 191 t29942 t29495)
(.right true 298750000000000000000000000
(.stop 95 t29943 t29861)
(.right false 799218750000000000000000000
(.right true 315937500000000000000000000
(.stop 95 t29943 t29875)
(.stop 191 t29943 t29876))
(.right true 315937500000000000000000000
(.stop 95 t29943 t29871)
(.left false 296875000000000000000000000
(.stop 191 t29946 t29872)
(.stop 159 t29947 t29872))))))))))
(.right false 721875000000000000000000000
(.right false 670312500000000000000000000
(.left true 303417968750000000000000000
(.stop 191 t29917 t29490)
(.left false 343750000000000000000000000
(.stop 159 t29919 t29490)
(.stop 191 t29920 t29490)))
(.left true 303417968750000000000000000
(.stop 191 t29917 t29492)
(.left false 343750000000000000000000000
(.left true 326440429687500000000000000
(.stop 159 t29948 t29492)
(.stop 159 t29949 t29492))
(.left true 326440429687500000000000000
(.stop 127 t29950 t29492)
(.stop 159 t29951 t29492)))))
(.left true 303417968750000000000000000
(.right false 773437500000000000000000000
(.stop 255 t29917 t29494)
(.stop 191 t29917 t29495))
(.right false 773437500000000000000000000
(.left false 343750000000000000000000000
(.left true 326440429687500000000000000
(.stop 159 t29948 t29494)
(.right true 298750000000000000000000000
(.stop 95 t29949 t29866)
(.stop 319 t29949 t29867)))
(.left true 326440429687500000000000000
(.stop 159 t29950 t29494)
(.stop 255 t29951 t29494)))
(.left false 343750000000000000000000000
(.left true 326440429687500000000000000
(.stop 159 t29948 t29495)
(.right true 298750000000000000000000000
(.stop 95 t29949 t29861)
(.right false 799218750000000000000000000
(.stop 191 t29949 t29863)
(.stop 255 t29949 t29864))))
(.left true 326440429687500000000000000
(.stop 159 t29950 t29495)
(.stop 319 t29951 t29495)))))))
(.left false 312500000000000000000000000
(.right false 721875000000000000000000000
(.left true 450761718750000000000000000
(.left true 400112304687500000000000000
(.right false 670312500000000000000000000
(.left false 281250000000000000000000000
(.stop 95 t29952 t29490)
(.stop 127 t29953 t29490))
(.left false 281250000000000000000000000
(.stop 127 t29952 t29492)
(.stop 159 t29953 t29492)))
(.right false 670312500000000000000000000
(.stop 95 t29922 t29490)
(.left false 281250000000000000000000000
(.stop 95 t29954 t29492)
(.stop 127 t29955 t29492))))
(.left true 510620117187500000000000000
(.right false 670312500000000000000000000
(.stop 95 t29956 t29490)
(.stop 95 t29956 t29492))
(.stop 63 t29957 t29489)))
(.left true 450761718750000000000000000
(.left true 400112304687500000000000000
(.right false 773437500000000000000000000
(.left false 281250000000000000000000000
(.right true 298750000000000000000000000
(.stop 63 t29952 t29866)
(.left true 378240966796875000000000000
(.stop 159 t29958 t29867)
(.stop 159 t29959 t29867)))
(.right true 298750000000000000000000000
(.stop 95 t29953 t29866)
(.left true 378240966796875000000000000
(.stop 191 t29960 t29867)
(.stop 191 t29961 t29867))))
(.left false 281250000000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t29952 t29861)
(.left true 378240966796875000000000000
(.right false 799218750000000000000000000
(.stop 255 t29958 t29863)
(.right true 315937500000000000000000000
(.stop 95 t29958 t29871)
(.left false 265625000000000000000000000
(.stop 159 t29962 t29872)
(.stop 159 t29963 t29872))))
(.right false 799218750000000000000000000
(.stop 255 t29959 t29863)
(.left false 265625000000000000000000000
(.right true 315937500000000000000000000
(.stop 95 t29964 t29871)
(.stop 159 t29964 t29872))
(.right true 315937500000000000000000000
(.stop 95 t29965 t29871)
(.stop 159 t29965 t29872))))))
(.right true 298750000000000000000000000
(.stop 95 t29953 t29861)
(.left true 378240966796875000000000000
(.right false 799218750000000000000000000
(.right true 315937500000000000000000000
(.stop 95 t29960 t29875)
(.stop 159 t29960 t29876))
(.right true 315937500000000000000000000
(.stop 95 t29960 t29871)
(.left false 296875000000000000000000000
(.stop 191 t29966 t29872)
(.stop 159 t29967 t29872))))
(.right false 799218750000000000000000000
(.right true 315937500000000000000000000
(.stop 95 t29961 t29875)
(.stop 159 t29961 t29876))
(.left false 296875000000000000000000000
(.right true 315937500000000000000000000
(.stop 95 t29968 t29871)
(.stop 159 t29968 t29872))
(.right true 315937500000000000000000000
(.stop 95 t29969 t29871)
(.stop 159 t29969 t29872))))))))
(.right false 773437500000000000000000000
(.left false 281250000000000000000000000
(.left true 424285888671875000000000000
(.stop 127 t29970 t29494)
(.stop 95 t29971 t29494))
(.left true 424285888671875000000000000
(.right true 298750000000000000000000000
(.stop 63 t29972 t29866)
(.stop 127 t29972 t29867))
(.stop 127 t29973 t29494)))
(.left false 281250000000000000000000000
(.left true 424285888671875000000000000
(.right true 298750000000000000000000000
(.stop 63 t29970 t29861)
(.right false 799218750000000000000000000
(.stop 127 t29970 t29863)
(.left false 265625000000000000000000000
(.stop 159 t29974 t29864)
(.right true 315937500000000000000000000
(.stop 95 t29975 t29871)
(.stop 127 t29975 t29872)))))
(.right true 298750000000000000000000000
(.stop 63 t29971 t29861)
(.right false 799218750000000000000000000
(.stop 95 t29971 t29863)
(.stop 127 t29971 t29864))))
(.left true 424285888671875000000000000
(.right true 298750000000000000000000000
(.stop 63 t29972 t29861)
(.right false 799218750000000000000000000
(.stop 159 t29972 t29863)
(.left false 296875000000000000000000000
(.right true 315937500000000000000000000
(.stop 95 t29976 t29871)
(.stop 159 t29976 t29872))
(.right true 315937500000000000000000000
(.stop 95 t29977 t29871)
(.stop 159 t29977 t29872)))))
(.right true 298750000000000000000000000
(.stop 63 t29973 t29861)
(.right false 799218750000000000000000000
(.stop 127 t29973 t29863)
(.left false 296875000000000000000000000
(.stop 127 t29978 t29864)
(.stop 159 t29979 t29864))))))))
(.left true 510620117187500000000000000
(.right false 773437500000000000000000000
(.left false 281250000000000000000000000
(.stop 95 t29980 t29494)
(.stop 95 t29981 t29494))
(.left false 281250000000000000000000000
(.stop 159 t29980 t29495)
(.left true 479539794921875000000000000
(.stop 159 t29982 t29495)
(.stop 95 t29983 t29495))))
(.right false 773437500000000000000000000
(.stop 95 t29957 t29494)
(.stop 95 t29957 t29495)))))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.left true 400112304687500000000000000
(.right false 670312500000000000000000000
(.left false 343750000000000000000000000
(.stop 127 t29984 t29490)
(.stop 127 t29985 t29490))
(.left false 343750000000000000000000000
(.stop 159 t29984 t29492)
(.stop 159 t29985 t29492)))
(.right false 670312500000000000000000000
(.stop 127 t29924 t29490)
(.left false 343750000000000000000000000
(.stop 127 t29986 t29492)
(.stop 159 t29987 t29492))))
(.left true 400112304687500000000000000
(.right false 773437500000000000000000000
(.left false 343750000000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t29984 t29866)
(.left true 378240966796875000000000000
(.stop 191 t29988 t29867)
(.stop 191 t29989 t29867)))
(.right true 298750000000000000000000000
(.stop 95 t29985 t29866)
(.left true 378240966796875000000000000
(.stop 159 t29990 t29867)
(.stop 191 t29991 t29867))))
(.left false 343750000000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t29984 t29861)
(.left true 378240966796875000000000000
(.right false 799218750000000000000000000
(.stop 191 t29988 t29863)
(.right true 315937500000000000000000000
(.stop 95 t29988 t29871)
(.stop 255 t29988 t29872)))
(.right false 799218750000000000000000000
(.stop 255 t29989 t29863)
(.right true 315937500000000000000000000
(.stop 95 t29989 t29871)
(.left false 328125000000000000000000000
(.stop 191 t29992 t29872)
(.stop 159 t29993 t29872))))))
(.right true 298750000000000000000000000
(.stop 95 t29985 t29861)
(.left true 378240966796875000000000000
(.stop 359 t29990 t29862)
(.right false 799218750000000000000000000
(.stop 191 t29991 t29863)
(.right true 315937500000000000000000000
(.stop 95 t29991 t29871)
(.stop 191 t29991 t29872)))))))
(.right false 773437500000000000000000000
(.left false 343750000000000000000000000
(.left true 424285888671875000000000000
(.right true 298750000000000000000000000
(.stop 95 t29994 t29866)
(.stop 159 t29994 t29867))
(.stop 127 t29995 t29494))
(.left true 424285888671875000000000000
(.stop 319 t29996 t29494)
(.stop 159 t29997 t29494)))
(.left false 343750000000000000000000000
(.left true 424285888671875000000000000
(.right true 298750000000000000000000000
(.stop 95 t29994 t29861)
(.right false 799218750000000000000000000
(.stop 191 t29994 t29863)
(.left false 328125000000000000000000000
(.right true 315937500000000000000000000
(.stop 95 t29998 t29871)
(.stop 159 t29998 t29872))
(.stop 255 t29999 t29864))))
(.right true 298750000000000000000000000
(.stop 95 t29995 t29861)
(.right false 799218750000000000000000000
(.stop 127 t29995 t29863)
(.left false 328125000000000000000000000
(.stop 159 t30000 t29864)
(.stop 159 t30001 t29864)))))
(.left true 424285888671875000000000000
(.right true 298750000000000000000000000
(.stop 95 t29996 t29861)
(.right false 799218750000000000000000000
(.stop 159 t29996 t29863)
(.right true 315937500000000000000000000
(.stop 95 t29996 t29871)
(.stop 191 t29996 t29872))))
(.right true 298750000000000000000000000
(.stop 95 t29997 t29861)
(.right false 799218750000000000000000000
(.stop 159 t29997 t29863)
(.left false 359375000000000000000000000
(.stop 159 t30002 t29864)
(.stop 159 t30003 t29864)))))))))
(.right false 721875000000000000000000000
(.left true 510620117187500000000000000
(.right false 670312500000000000000000000
(.stop 95 t29925 t29490)
(.stop 127 t29925 t29492))
(.stop 95 t29926 t29489))
(.left true 510620117187500000000000000
(.right false 773437500000000000000000000
(.left false 343750000000000000000000000
(.stop 127 t30004 t29494)
(.stop 159 t30005 t29494))
(.left false 343750000000000000000000000
(.left true 479539794921875000000000000
(.right true 298750000000000000000000000
(.stop 63 t30006 t29861)
(.stop 159 t30006 t29862))
(.stop 95 t30007 t29495))
(.left true 479539794921875000000000000
(.right true 298750000000000000000000000
(.stop 95 t30008 t29861)
(.stop 191 t30008 t29862))
(.stop 127 t30009 t29495))))
(.right false 773437500000000000000000000
(.stop 95 t29926 t29494)
(.left false 343750000000000000000000000
(.stop 95 t30010 t29495)
(.stop 95 t30011 t29495))))))))
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.left false 437500000000000000000000000
(.right false 670312500000000000000000000
(.left true 303417968750000000000000000
(.stop 159 t29927 t29490)
(.left false 406250000000000000000000000
(.stop 159 t29928 t29490)
(.stop 159 t29929 t29490)))
(.left true 303417968750000000000000000
(.stop 159 t29927 t29492)
(.left false 406250000000000000000000000
(.stop 255 t29928 t29492)
(.stop 191 t29929 t29492))))
(.right false 670312500000000000000000000
(.left true 303417968750000000000000000
(.stop 159 t29930 t29490)
(.stop 255 t29931 t29490))
(.left true 303417968750000000000000000
(.stop 159 t29930 t29492)
(.left false 468750000000000000000000000
(.stop 159 t30012 t29492)
(.stop 159 t30013 t29492)))))
(.left false 437500000000000000000000000
(.left true 303417968750000000000000000
(.stop 359 t29927 t29504)
(.right false 773437500000000000000000000
(.left false 406250000000000000000000000
(.left true 326440429687500000000000000
(.stop 127 t30014 t29494)
(.stop 159 t30015 t29494))
(.stop 191 t29929 t29494))
(.left false 406250000000000000000000000
(.left true 326440429687500000000000000
(.stop 127 t30014 t29495)
(.stop 159 t30015 t29495))
(.stop 191 t29929 t29495))))
(.left true 303417968750000000000000000
(.stop 159 t29930 t29504)
(.right false 773437500000000000000000000
(.left false 468750000000000000000000000
(.stop 159 t30012 t29494)
(.stop 159 t30013 t29494))
(.stop 319 t29931 t29495)))))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.left false 437500000000000000000000000
(.left true 400112304687500000000000000
(.right false 670312500000000000000000000
(.stop 255 t29932 t29490)
(.left false 406250000000000000000000000
(.stop 159 t30016 t29492)
(.stop 159 t30017 t29492)))
(.right false 670312500000000000000000000
(.stop 191 t29933 t29490)
(.left false 406250000000000000000000000
(.stop 159 t30018 t29492)
(.stop 159 t30019 t29492))))
(.left true 400112304687500000000000000
(.right false 670312500000000000000000000
(.stop 191 t29934 t29490)
(.stop 319 t29934 t29492))
(.right false 670312500000000000000000000
(.stop 159 t29935 t29490)
(.left false 468750000000000000000000000
(.stop 127 t30020 t29492)
(.stop 127 t30021 t29492)))))
(.left false 437500000000000000000000000
(.left true 400112304687500000000000000
(.right false 773437500000000000000000000
(.left false 406250000000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t30016 t29866)
(.stop 255 t30016 t29867))
(.stop 255 t30017 t29494))
(.left false 406250000000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t30016 t29861)
(.left true 378240966796875000000000000
(.stop 159 t30022 t29862)
(.stop 255 t30023 t29862)))
(.stop 319 t30017 t29495)))
(.right false 773437500000000000000000000
(.left false 406250000000000000000000000
(.left true 424285888671875000000000000
(.stop 191 t30024 t29494)
(.stop 159 t30025 t29494))
(.stop 191 t30019 t29494))
(.left false 406250000000000000000000000
(.left true 424285888671875000000000000
(.right true 298750000000000000000000000
(.stop 95 t30024 t29861)
(.right false 799218750000000000000000000
(.stop 159 t30024 t29863)
(.stop 255 t30024 t29864)))
(.right true 298750000000000000000000000
(.stop 95 t30025 t29861)
(.right false 799218750000000000000000000
(.stop 159 t30025 t29863)
(.stop 191 t30025 t29864))))
(.left true 424285888671875000000000000
(.stop 255 t30026 t29495)
(.stop 319 t30027 t29495)))))
(.left true 400112304687500000000000000
(.right false 773437500000000000000000000
(.left false 468750000000000000000000000
(.stop 159 t30028 t29494)
(.stop 159 t30029 t29494))
(.left false 468750000000000000000000000
(.stop 159 t30028 t29495)
(.stop 159 t30029 t29495)))
(.right false 773437500000000000000000000
(.left false 468750000000000000000000000
(.stop 191 t30020 t29494)
(.stop 159 t30021 t29494))
(.left false 468750000000000000000000000
(.left true 424285888671875000000000000
(.stop 159 t30030 t29495)
(.stop 191 t30031 t29495))
(.stop 191 t30021 t29495))))))
(.right false 721875000000000000000000000
(.left false 437500000000000000000000000
(.left true 510620117187500000000000000
(.right false 670312500000000000000000000
(.stop 127 t29642 t29490)
(.stop 191 t29642 t29492))
(.stop 127 t29643 t29489))
(.left true 510620117187500000000000000
(.right false 670312500000000000000000000
(.stop 127 t29644 t29490)
(.stop 319 t29644 t29492))
(.stop 159 t29645 t29489)))
(.left false 437500000000000000000000000
(.left true 510620117187500000000000000
(.right false 773437500000000000000000000
(.left false 406250000000000000000000000
(.stop 159 t30032 t29494)
(.stop 191 t30033 t29494))
(.left false 406250000000000000000000000
(.left true 479539794921875000000000000
(.right true 298750000000000000000000000
(.stop 95 t30034 t29861)
(.stop 255 t30034 t29862))
(.stop 127 t30035 t29495))
(.left true 479539794921875000000000000
(.stop 255 t30036 t29495)
(.stop 159 t30037 t29495))))
(.right false 773437500000000000000000000
(.stop 127 t29643 t29494)
(.left false 406250000000000000000000000
(.stop 127 t30038 t29495)
(.stop 127 t30039 t29495))))
(.left true 510620117187500000000000000
(.right false 773437500000000000000000000
(.left false 468750000000000000000000000
(.stop 159 t30040 t29494)
(.stop 159 t30041 t29494))
(.left false 468750000000000000000000000
(.left true 479539794921875000000000000
(.stop 159 t30042 t29495)
(.stop 159 t30043 t29495))
(.stop 191 t30041 t29495)))
(.right false 773437500000000000000000000
(.stop 159 t29645 t29494)
(.left false 468750000000000000000000000
(.stop 127 t30044 t29495)
(.stop 127 t30045 t29495))))))))))
(.left true 948046875000000000000000000
(.right false 618750000000000000000000000
(.left false 375000000000000000000000000
(.left true 745449218750000000000000000
(.right false 515625000000000000000000000
(.stop 63 t29597 t29465)
(.stop 95 t29597 t29470))
(.stop 47 t29598 t29913))
(.left true 745449218750000000000000000
(.right false 515625000000000000000000000
(.left false 437500000000000000000000000
(.stop 63 t29648 t29465)
(.stop 63 t29649 t29465))
(.left false 437500000000000000000000000
(.stop 63 t29648 t29470)
(.stop 95 t29649 t29470)))
(.right false 515625000000000000000000000
(.stop 47 t29600 t29465)
(.stop 63 t29600 t29470))))
(.left false 375000000000000000000000000
(.left true 745449218750000000000000000
(.left false 312500000000000000000000000
(.right false 721875000000000000000000000
(.stop 63 t29646 t29489)
(.stop 95 t29646 t29504))
(.right false 721875000000000000000000000
(.stop 63 t29647 t29489)
(.left true 657963867187500000000000000
(.stop 95 t30046 t29504)
(.stop 63 t30047 t29504))))
(.left false 312500000000000000000000000
(.stop 47 t29652 t29914)
(.stop 63 t29653 t29914)))
(.left true 745449218750000000000000000
(.left false 437500000000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t29648 t29489)
(.left true 657963867187500000000000000
(.stop 95 t29654 t29504)
(.stop 63 t29655 t29504)))
(.right false 721875000000000000000000000
(.stop 191 t29649 t29489)
(.left true 657963867187500000000000000
(.stop 127 t29656 t29504)
(.stop 63 t29657 t29504))))
(.left false 437500000000000000000000000
(.stop 95 t29650 t29914)
(.right false 721875000000000000000000000
(.stop 63 t29651 t29489)
(.stop 63 t29651 t29504))))))
(.right false 618750000000000000000000000
(.left false 375000000000000000000000000
(.stop 47 t29601 t29913)
(.left true 1187480468750000000000000000
(.stop 47 t29602 t29913)
(.stop 31 t29603 t29913)))
(.left false 375000000000000000000000000
(.left true 1187480468750000000000000000
(.stop 47 t29658 t29914)
(.stop 31 t29659 t29914))
(.left true 1187480468750000000000000000
(.stop 47 t29602 t29914)
(.stop 31 t29603 t29914))))))))
(.left true 2937187500000000000000000000
(.left false 250000000000000000000000000
(.right false 412500000000000000000000000
(.left true 2126796875000000000000000000
(.stop 31 t29660 t29822)
(.stop 23 t29661 t29822))
(.left true 2126796875000000000000000000
(.right false 618750000000000000000000000
(.stop 31 t29660 t29913)
(.stop 31 t29660 t29914))
(.stop 23 t29661 t30048)))
(.right false 412500000000000000000000000
(.left true 2126796875000000000000000000
(.left false 375000000000000000000000000
(.stop 23 t29663 t29822)
(.stop 23 t29664 t29822))
(.stop 23 t29665 t29822))
(.left true 2126796875000000000000000000
(.left false 375000000000000000000000000
(.stop 31 t29663 t30048)
(.stop 31 t29664 t30048))
(.stop 23 t29665 t30048))))
(.left false 250000000000000000000000000
(.left true 3894921875000000000000000000
(.stop 23 t29666 t30049)
(.stop 23 t29668 t30049))
(.left true 3894921875000000000000000000
(.right false 412500000000000000000000000
(.stop 23 t29669 t29822)
(.stop 15 t29669 t30048))
(.stop 23 t29670 t30049)))))
(.left true 1463750000000000000000000000
(.left false 750000000000000000000000000
(.right false 412500000000000000000000000
(.left true 579687500000000000000000000
(.right false 206250000000000000000000000
(.left false 625000000000000000000000000
(.right false 103125000000000000000000000
(.left true 358671875000000000000000000
(.stop 63 t29671 t29453)
(.stop 95 t29672 t29453))
(.left true 358671875000000000000000000
(.stop 127 t29671 t29454)
(.left true 450761718750000000000000000
(.stop 95 t29673 t29454)
(.stop 63 t29674 t29454))))
(.right false 103125000000000000000000000
(.left true 358671875000000000000000000
(.stop 63 t29675 t29453)
(.left true 450761718750000000000000000
(.stop 63 t29676 t29453)
(.stop 63 t29677 t29453)))
(.left true 358671875000000000000000000
(.right false 154687500000000000000000000
(.stop 95 t29675 t29511)
(.stop 95 t29675 t29512))
(.left true 450761718750000000000000000
(.right false 154687500000000000000000000
(.stop 95 t29676 t29511)
(.left false 687500000000000000000000000
(.stop 63 t29705 t29512)
(.stop 95 t29706 t29512)))
(.left false 687500000000000000000000000
(.stop 63 t29678 t29454)
(.stop 95 t29679 t29454))))))
(.left false 625000000000000000000000000
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.right false 257812500000000000000000000
(.stop 95 t29671 t29457)
(.left false 562500000000000000000000000
(.stop 95 t30050 t29458)
(.stop 95 t30051 t29458)))
(.left true 450761718750000000000000000
(.right false 257812500000000000000000000
(.stop 95 t29673 t29457)
(.left false 562500000000000000000000000
(.stop 95 t29701 t29458)
(.stop 95 t29702 t29458)))
(.left false 562500000000000000000000000
(.stop 63 t29680 t29451)
(.stop 95 t29681 t29451))))
(.left true 358671875000000000000000000
(.right false 360937500000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t30050 t29460)
(.stop 159 t30051 t29460))
(.left false 562500000000000000000000000
(.stop 159 t30050 t29462)
(.left true 303417968750000000000000000
(.stop 127 t30052 t29462)
(.stop 159 t30053 t29462))))
(.left true 450761718750000000000000000
(.left false 562500000000000000000000000
(.right false 360937500000000000000000000
(.stop 95 t29701 t29460)
(.stop 127 t29701 t29462))
(.right false 360937500000000000000000000
(.stop 127 t29702 t29460)
(.stop 159 t29702 t29462)))
(.left false 562500000000000000000000000
(.stop 127 t29680 t29452)
(.right false 360937500000000000000000000
(.stop 95 t29681 t29460)
(.stop 95 t29681 t29462))))))
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.right false 257812500000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t30054 t29457)
(.stop 95 t30055 t29457))
(.left false 687500000000000000000000000
(.stop 127 t30054 t29458)
(.stop 255 t30055 t29458)))
(.left true 450761718750000000000000000
(.right false 257812500000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t29705 t29457)
(.stop 95 t29706 t29457))
(.left false 687500000000000000000000000
(.stop 127 t29705 t29458)
(.left true 400112304687500000000000000
(.stop 127 t30056 t29458)
(.stop 95 t30057 t29458))))
(.right false 257812500000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t29678 t29457)
(.stop 95 t29679 t29457))
(.left false 687500000000000000000000000
(.stop 95 t29678 t29458)
(.stop 95 t29679 t29458)))))
(.left true 358671875000000000000000000
(.right false 360937500000000000000000000
(.left false 687500000000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t30054 t29545)
(.stop 159 t30054 t29546))
(.right true 298750000000000000000000000
(.stop 95 t30055 t29545)
(.stop 255 t30055 t29546)))
(.left false 687500000000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t30054 t29524)
(.stop 255 t30054 t29525))
(.right true 298750000000000000000000000
(.stop 95 t30055 t29524)
(.left true 303417968750000000000000000
(.stop 159 t30058 t29525)
(.stop 191 t30059 t29525)))))
(.left true 450761718750000000000000000
(.right false 360937500000000000000000000
(.left false 687500000000000000000000000
(.stop 159 t29705 t29460)
(.left true 400112304687500000000000000
(.stop 127 t30056 t29460)
(.stop 127 t30057 t29460)))
(.left false 687500000000000000000000000
(.left true 400112304687500000000000000
(.stop 127 t30060 t29462)
(.stop 127 t30061 t29462))
(.left true 400112304687500000000000000
(.stop 159 t30056 t29462)
(.stop 127 t30057 t29462))))
(.left false 687500000000000000000000000
(.right false 360937500000000000000000000
(.stop 95 t29678 t29460)
(.stop 127 t29678 t29462))
(.right false 360937500000000000000000000
(.stop 127 t29679 t29460)
(.stop 191 t29679 t29462))))))))
(.left true 948046875000000000000000000
(.left false 625000000000000000000000000
(.right false 206250000000000000000000000
(.left true 745449218750000000000000000
(.right false 103125000000000000000000000
(.stop 47 t29686 t29453)
(.stop 63 t29686 t29454))
(.stop 47 t29687 t29450))
(.left true 745449218750000000000000000
(.right false 309375000000000000000000000
(.stop 95 t29686 t29451)
(.left false 562500000000000000000000000
(.stop 63 t29688 t29452)
(.stop 63 t29689 t29452)))
(.right false 309375000000000000000000000
(.stop 47 t29687 t29451)
(.stop 63 t29687 t29452))))
(.right false 206250000000000000000000000
(.left true 745449218750000000000000000
(.right false 103125000000000000000000000
(.stop 63 t29690 t29453)
(.left false 687500000000000000000000000
(.stop 63 t29691 t29454)
(.stop 63 t29692 t29454)))
(.right false 103125000000000000000000000
(.stop 63 t30062 t29453)
(.stop 63 t30062 t29454)))
(.right false 309375000000000000000000000
(.left true 745449218750000000000000000
(.left false 687500000000000000000000000
(.stop 63 t29691 t29451)
(.stop 95 t29692 t29451))
(.left false 687500000000000000000000000
(.stop 47 t29693 t29451)
(.stop 63 t29694 t29451)))
(.left true 745449218750000000000000000
(.left false 687500000000000000000000000
(.stop 95 t29691 t29452)
(.stop 95 t29692 t29452))
(.left false 687500000000000000000000000
(.stop 63 t29693 t29452)
(.stop 63 t29694 t29452))))))
(.left false 625000000000000000000000000
(.right false 206250000000000000000000000
(.stop 63 t30063 t29450)
(.left true 1187480468750000000000000000
(.stop 47 t29695 t29821)
(.stop 31 t29696 t29821)))
(.right false 206250000000000000000000000
(.left true 1187480468750000000000000000
(.stop 47 t29697 t29450)
(.stop 31 t29698 t29450))
(.left true 1187480468750000000000000000
(.stop 63 t29697 t29821)
(.stop 31 t29698 t29821))))))
(.left true 579687500000000000000000000
(.right false 618750000000000000000000000
(.left false 625000000000000000000000000
(.right false 515625000000000000000000000
(.left true 358671875000000000000000000
(.left false 562500000000000000000000000
(.right false 464062500000000000000000000
(.stop 255 t30050 t29476)
(.left true 303417968750000000000000000
(.stop 159 t30064 t29477)
(.stop 159 t30065 t29477)))
(.right false 464062500000000000000000000
(.left true 303417968750000000000000000
(.stop 159 t30052 t29476)
(.stop 191 t30053 t29476))
(.left true 303417968750000000000000000
(.stop 159 t30052 t29477)
(.stop 191 t30053 t29477))))
(.left true 450761718750000000000000000
(.left false 562500000000000000000000000
(.right false 464062500000000000000000000
(.stop 127 t29701 t29476)
(.stop 159 t29701 t29477))
(.right false 464062500000000000000000000
(.stop 191 t29702 t29476)
(.stop 191 t29702 t29477)))
(.left false 562500000000000000000000000
(.left true 510620117187500000000000000
(.stop 127 t29707 t29465)
(.stop 95 t29708 t29465))
(.left true 510620117187500000000000000
(.stop 127 t29703 t29465)
(.stop 95 t29704 t29465)))))
(.left true 358671875000000000000000000
(.left false 562500000000000000000000000
(.right false 567187500000000000000000000
(.stop 255 t30050 t29472)
(.stop 255 t30050 t29474))
(.right false 567187500000000000000000000
(.stop 255 t30051 t29472)
(.stop 191 t30051 t29474)))
(.left true 450761718750000000000000000
(.left false 562500000000000000000000000
(.right false 567187500000000000000000000
(.stop 191 t29701 t29472)
(.stop 255 t29701 t29474))
(.right false 567187500000000000000000000
(.stop 191 t29702 t29472)
(.stop 191 t29702 t29474)))
(.left false 562500000000000000000000000
(.left true 510620117187500000000000000
(.stop 191 t29707 t29470)
(.stop 95 t29708 t29470))
(.left true 510620117187500000000000000
(.stop 159 t29703 t29470)
(.stop 127 t29704 t29470))))))
(.right false 515625000000000000000000000
(.left true 358671875000000000000000000
(.right false 464062500000000000000000000
(.left false 687500000000000000000000000
(.left true 303417968750000000000000000
(.stop 191 t30066 t29476)
(.stop 319 t30067 t29476))
(.right true 298750000000000000000000000
(.stop 95 t30055 t29549)
(.left true 303417968750000000000000000
(.stop 159 t30058 t29550)
(.stop 191 t30059 t29550))))
(.left false 687500000000000000000000000
(.left true 303417968750000000000000000
(.stop 191 t30066 t29477)
(.stop 191 t30067 t29477))
(.right true 298750000000000000000000000
(.stop 95 t30055 t30068)
(.stop 255 t30055 t30069))))
(.left true 450761718750000000000000000
(.left false 687500000000000000000000000
(.right false 464062500000000000000000000
(.left true 400112304687500000000000000
(.stop 159 t30060 t29476)
(.stop 127 t30061 t29476))
(.stop 319 t29705 t29477))
(.right false 464062500000000000000000000
(.left true 400112304687500000000000000
(.stop 159 t30056 t29476)
(.stop 159 t30057 t29476))
(.left true 400112304687500000000000000
(.stop 159 t30056 t29477)
(.stop 127 t30057 t29477))))
(.left false 687500000000000000000000000
(.right false 464062500000000000000000000
(.stop 127 t29678 t29476)
(.stop 159 t29678 t29477))
(.right false 464062500000000000000000000
(.stop 255 t29679 t29476)
(.stop 191 t29679 t29477)))))
(.left true 358671875000000000000000000
(.left false 687500000000000000000000000
(.right false 567187500000000000000000000
(.stop 255 t30054 t29472)
(.stop 191 t30054 t29474))
(.right false 567187500000000000000000000
(.stop 191 t30055 t29472)
(.stop 159 t30055 t29474)))
(.left true 450761718750000000000000000
(.left false 687500000000000000000000000
(.right false 567187500000000000000000000
(.stop 191 t29705 t29472)
(.stop 159 t29705 t29474))
(.right false 567187500000000000000000000
(.stop 191 t29706 t29472)
(.stop 159 t29706 t29474)))
(.left false 687500000000000000000000000
(.left true 510620117187500000000000000
(.stop 159 t29711 t29470)
(.stop 127 t29712 t29470))
(.left true 510620117187500000000000000
(.stop 191 t29713 t29470)
(.stop 127 t29714 t29470)))))))
(.left false 625000000000000000000000000
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.left false 562500000000000000000000000
(.right false 670312500000000000000000000
(.stop 255 t30050 t29490)
(.stop 255 t30050 t29492))
(.right false 670312500000000000000000000
(.stop 191 t30051 t29490)
(.stop 159 t30051 t29492)))
(.left false 562500000000000000000000000
(.left true 303417968750000000000000000
(.stop 159 t30064 t29504)
(.right false 773437500000000000000000000
(.stop 159 t30065 t29494)
(.stop 159 t30065 t29495)))
(.stop 255 t30051 t29504)))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.left false 562500000000000000000000000
(.left true 400112304687500000000000000
(.right false 670312500000000000000000000
(.stop 159 t30070 t29490)
(.stop 159 t30070 t29492))
(.right false 670312500000000000000000000
(.stop 159 t30071 t29490)
(.stop 191 t30071 t29492)))
(.left true 400112304687500000000000000
(.stop 255 t30072 t29489)
(.stop 255 t30073 t29489)))
(.left false 562500000000000000000000000
(.left true 400112304687500000000000000
(.right false 773437500000000000000000000
(.stop 159 t30070 t29494)
(.stop 159 t30070 t29495))
(.right false 773437500000000000000000000
(.stop 255 t30071 t29494)
(.left false 531250000000000000000000000
(.stop 159 t30074 t29495)
(.stop 159 t30075 t29495))))
(.left true 400112304687500000000000000
(.stop 191 t30072 t29504)
(.stop 255 t30073 t29504))))
(.right false 721875000000000000000000000
(.left false 562500000000000000000000000
(.left true 510620117187500000000000000
(.right false 670312500000000000000000000
(.stop 127 t29707 t29490)
(.stop 159 t29707 t29492))
(.stop 255 t29708 t29489))
(.left true 510620117187500000000000000
(.stop 255 t29703 t29489)
(.stop 159 t29704 t29489)))
(.left false 562500000000000000000000000
(.left true 510620117187500000000000000
(.right false 773437500000000000000000000
(.stop 255 t29707 t29494)
(.left false 531250000000000000000000000
(.stop 159 t30076 t29495)
(.stop 159 t30077 t29495)))
(.right false 773437500000000000000000000
(.stop 159 t29708 t29494)
(.left false 531250000000000000000000000
(.stop 127 t30078 t29495)
(.stop 127 t30079 t29495))))
(.left true 510620117187500000000000000
(.right false 773437500000000000000000000
(.stop 159 t29703 t29494)
(.stop 191 t29703 t29495))
(.right false 773437500000000000000000000
(.stop 127 t29704 t29494)
(.stop 159 t29704 t29495)))))))
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.left false 687500000000000000000000000
(.stop 319 t30054 t29489)
(.stop 191 t30055 t29489))
(.left false 687500000000000000000000000
(.stop 159 t30054 t29504)
(.stop 159 t30055 t29504)))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.left false 687500000000000000000000000
(.left true 400112304687500000000000000
(.stop 191 t30060 t29489)
(.stop 191 t30061 t29489))
(.stop 255 t29706 t29489))
(.left false 687500000000000000000000000
(.left true 400112304687500000000000000
(.stop 159 t30060 t29504)
(.stop 159 t30061 t29504))
(.stop 191 t29706 t29504)))
(.right false 721875000000000000000000000
(.left false 687500000000000000000000000
(.left true 510620117187500000000000000
(.stop 159 t29711 t29489)
(.stop 127 t29712 t29489))
(.left true 510620117187500000000000000
(.stop 159 t29713 t29489)
(.stop 127 t29714 t29489)))
(.left false 687500000000000000000000000
(.left true 510620117187500000000000000
(.stop 191 t29711 t29504)
(.stop 159 t29712 t29504))
(.left true 510620117187500000000000000
(.stop 159 t29713 t29504)
(.stop 127 t29714 t29504))))))))
(.left true 948046875000000000000000000
(.right false 618750000000000000000000000
(.left false 625000000000000000000000000
(.left true 745449218750000000000000000
(.right false 515625000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t29688 t29465)
(.stop 95 t29689 t29465))
(.left false 562500000000000000000000000
(.stop 95 t29688 t29470)
(.stop 127 t29689 t29470)))
(.right false 515625000000000000000000000
(.stop 95 t29687 t29465)
(.left false 562500000000000000000000000
(.stop 63 t29715 t29470)
(.stop 63 t29716 t29470))))
(.left true 745449218750000000000000000
(.right false 515625000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t29691 t29465)
(.stop 127 t29692 t29465))
(.left false 687500000000000000000000000
(.stop 127 t29691 t29470)
(.stop 159 t29692 t29470)))
(.right false 515625000000000000000000000
(.left false 687500000000000000000000000
(.stop 63 t29693 t29465)
(.stop 95 t29694 t29465))
(.left false 687500000000000000000000000
(.stop 95 t29693 t29470)
(.stop 95 t29694 t29470)))))
(.left false 625000000000000000000000000
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.left false 562500000000000000000000000
(.left true 657963867187500000000000000
(.stop 95 t29721 t29489)
(.stop 95 t29722 t29489))
(.left true 657963867187500000000000000
(.stop 95 t29723 t29489)
(.stop 95 t29724 t29489)))
(.left false 562500000000000000000000000
(.left true 657963867187500000000000000
(.stop 127 t29721 t29504)
(.stop 95 t29722 t29504))
(.left true 657963867187500000000000000
(.stop 159 t29723 t29504)
(.stop 95 t29724 t29504))))
(.left false 562500000000000000000000000
(.right false 721875000000000000000000000
(.stop 63 t29715 t29489)
(.stop 95 t29715 t29504))
(.right false 721875000000000000000000000
(.stop 95 t29716 t29489)
(.stop 127 t29716 t29504))))
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.left false 687500000000000000000000000
(.left true 657963867187500000000000000
(.stop 127 t29717 t29489)
(.stop 95 t29718 t29489))
(.left true 657963867187500000000000000
(.stop 127 t29719 t29489)
(.stop 95 t29720 t29489)))
(.left false 687500000000000000000000000
(.left true 657963867187500000000000000
(.stop 127 t29717 t29504)
(.stop 127 t29718 t29504))
(.left true 657963867187500000000000000
(.stop 127 t29719 t29504)
(.stop 127 t29720 t29504))))
(.right false 721875000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t29693 t29489)
(.stop 127 t29694 t29489))
(.left false 687500000000000000000000000
(.stop 191 t29693 t29504)
(.left true 842143554687500000000000000
(.stop 95 t29727 t29504)
(.stop 63 t29728 t29504)))))))
(.left false 625000000000000000000000000
(.right false 618750000000000000000000000
(.left true 1187480468750000000000000000
(.stop 47 t29695 t29913)
(.stop 31 t29696 t29913))
(.left true 1187480468750000000000000000
(.stop 95 t29695 t29914)
(.stop 31 t29696 t29914)))
(.right false 618750000000000000000000000
(.left true 1187480468750000000000000000
(.right false 515625000000000000000000000
(.stop 47 t29697 t29465)
(.stop 63 t29697 t29470))
(.stop 47 t29698 t29913))
(.left true 1187480468750000000000000000
(.left false 687500000000000000000000000
(.stop 63 t29699 t29914)
(.stop 63 t29700 t29914))
(.stop 47 t29698 t29914)))))))
(.right false 412500000000000000000000000
(.left true 579687500000000000000000000
(.right false 206250000000000000000000000
(.left false 875000000000000000000000000
(.right false 103125000000000000000000000
(.left true 358671875000000000000000000
(.stop 95 t29731 t29453)
(.left true 450761718750000000000000000
(.left false 812500000000000000000000000
(.stop 63 t30080 t29453)
(.stop 95 t30081 t29453))
(.left false 812500000000000000000000000
(.stop 63 t29733 t29453)
(.stop 95 t29734 t29453))))
(.left true 358671875000000000000000000
(.right false 154687500000000000000000000
(.stop 95 t29731 t29511)
(.left false 812500000000000000000000000
(.stop 95 t30082 t29512)
(.stop 95 t30083 t29512)))
(.left true 450761718750000000000000000
(.right false 154687500000000000000000000
(.left false 812500000000000000000000000
(.stop 63 t30080 t29511)
(.stop 95 t30081 t29511))
(.left false 812500000000000000000000000
(.stop 95 t30080 t29512)
(.stop 95 t30081 t29512)))
(.left false 812500000000000000000000000
(.right false 154687500000000000000000000
(.stop 63 t29733 t29511)
(.stop 95 t29733 t29512))
(.right false 154687500000000000000000000
(.stop 95 t29734 t29511)
(.stop 127 t29734 t29512))))))
(.right false 103125000000000000000000000
(.left true 358671875000000000000000000
(.right false 51562500000000000000000000
(.stop 95 t29737 t30084)
(.stop 95 t29737 t30085))
(.left true 450761718750000000000000000
(.left false 937500000000000000000000000
(.stop 95 t29743 t29453)
(.right false 51562500000000000000000000
(.stop 63 t29744 t30084)
(.stop 95 t29744 t30085)))
(.left false 937500000000000000000000000
(.right false 51562500000000000000000000
(.stop 63 t29739 t30084)
(.stop 95 t29739 t30085))
(.right false 51562500000000000000000000
(.stop 95 t29740 t30084)
(.stop 95 t29740 t30085)))))
(.left true 358671875000000000000000000
(.right false 154687500000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t30086 t29511)
(.stop 95 t30087 t29511))
(.left false 937500000000000000000000000
(.stop 159 t30086 t29512)
(.right false 180468750000000000000000000
(.stop 95 t30087 t30088)
(.stop 127 t30087 t30089))))
(.left true 450761718750000000000000000
(.right false 154687500000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t29743 t29511)
(.left true 400112304687500000000000000
(.stop 95 t30090 t29511)
(.stop 95 t30091 t29511)))
(.left false 937500000000000000000000000
(.left true 400112304687500000000000000
(.stop 95 t30092 t29512)
(.stop 95 t30093 t29512))
(.left true 400112304687500000000000000
(.right false 180468750000000000000000000
(.stop 95 t30090 t30088)
(.stop 95 t30090 t30089))
(.right false 180468750000000000000000000
(.stop 95 t30091 t30088)
(.stop 95 t30091 t30089)))))
(.left false 937500000000000000000000000
(.right false 154687500000000000000000000
(.stop 95 t29739 t29511)
(.left true 510620117187500000000000000
(.stop 95 t30094 t29512)
(.stop 95 t30095 t29512)))
(.right false 154687500000000000000000000
(.left true 510620117187500000000000000
(.stop 95 t30096 t29511)
(.stop 95 t30097 t29511))
(.left true 510620117187500000000000000
(.left false 968750000000000000000000000
(.stop 95 t30098 t29512)
(.stop 95 t30099 t29512))
(.stop 127 t30097 t29512))))))))
(.right false 309375000000000000000000000
(.left false 875000000000000000000000000
(.left true 358671875000000000000000000
(.right false 257812500000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t30082 t29457)
(.right false 232031250000000000000000000
(.stop 95 t30083 t29535)
(.stop 127 t30083 t29536)))
(.left false 812500000000000000000000000
(.right false 283593750000000000000000000
(.stop 127 t30082 t29538)
(.stop 159 t30082 t29539))
(.right false 283593750000000000000000000
(.stop 191 t30083 t29538)
(.right true 298750000000000000000000000
(.stop 95 t30083 t30100)
(.stop 159 t30083 t30101)))))
(.left true 450761718750000000000000000
(.right false 257812500000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t30080 t29457)
(.left true 400112304687500000000000000
(.stop 127 t30102 t29457)
(.stop 127 t30103 t29457)))
(.left false 812500000000000000000000000
(.left true 400112304687500000000000000
(.stop 159 t30104 t29458)
(.stop 127 t30105 t29458))
(.left true 400112304687500000000000000
(.right false 283593750000000000000000000
(.stop 127 t30102 t29538)
(.stop 127 t30102 t29539))
(.right false 283593750000000000000000000
(.stop 127 t30103 t29538)
(.stop 127 t30103 t29539)))))
(.right false 257812500000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t29733 t29457)
(.left true 510620117187500000000000000
(.stop 95 t30106 t29457)
(.stop 95 t30107 t29457)))
(.left false 812500000000000000000000000
(.left true 510620117187500000000000000
(.stop 95 t30108 t29458)
(.stop 95 t30109 t29458))
(.left true 510620117187500000000000000
(.stop 127 t30106 t29458)
(.stop 95 t30107 t29458))))))
(.left true 358671875000000000000000000
(.right false 257812500000000000000000000
(.left false 937500000000000000000000000
(.right false 232031250000000000000000000
(.stop 127 t30086 t29535)
(.right true 298750000000000000000000000
(.stop 95 t30086 t30110)
(.stop 127 t30086 t30111)))
(.right false 232031250000000000000000000
(.right true 298750000000000000000000000
(.stop 63 t30087 t30112)
(.stop 127 t30087 t30113))
(.right true 298750000000000000000000000
(.stop 95 t30087 t30110)
(.stop 159 t30087 t30111))))
(.left false 937500000000000000000000000
(.right false 283593750000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t30086 t30114)
(.stop 159 t30086 t30115))
(.right true 298750000000000000000000000
(.stop 95 t30086 t30100)
(.stop 191 t30086 t30101)))
(.right false 283593750000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t30087 t30114)
(.stop 255 t30087 t30115))
(.right true 298750000000000000000000000
(.stop 95 t30087 t30100)
(.left true 303417968750000000000000000
(.stop 127 t30116 t30101)
(.stop 159 t30117 t30101))))))
(.right false 257812500000000000000000000
(.left true 450761718750000000000000000
(.left false 937500000000000000000000000
(.left true 400112304687500000000000000
(.right false 232031250000000000000000000
(.stop 95 t30092 t29535)
(.stop 127 t30092 t29536))
(.right false 232031250000000000000000000
(.stop 95 t30093 t29535)
(.stop 127 t30093 t29536)))
(.left true 400112304687500000000000000
(.right false 232031250000000000000000000
(.stop 127 t30090 t29535)
(.stop 159 t30090 t29536))
(.right false 232031250000000000000000000
(.stop 127 t30091 t29535)
(.left false 968750000000000000000000000
(.stop 127 t30118 t29536)
(.stop 127 t30119 t29536)))))
(.left false 937500000000000000000000000
(.left true 510620117187500000000000000
(.right false 232031250000000000000000000
(.stop 95 t30094 t29535)
(.stop 127 t30094 t29536))
(.stop 95 t30095 t29457))
(.left true 510620117187500000000000000
(.right false 232031250000000000000000000
(.stop 127 t30096 t29535)
(.stop 191 t30096 t29536))
(.stop 159 t30097 t29457))))
(.left true 450761718750000000000000000
(.left false 937500000000000000000000000
(.left true 400112304687500000000000000
(.right false 283593750000000000000000000
(.stop 159 t30092 t29538)
(.stop 159 t30092 t29539))
(.right false 283593750000000000000000000
(.stop 159 t30093 t29538)
(.stop 159 t30093 t29539)))
(.left true 400112304687500000000000000
(.right false 283593750000000000000000000
(.stop 255 t30090 t29538)
(.right true 298750000000000000000000000
(.stop 95 t30090 t30100)
(.stop 159 t30090 t30101)))
(.right false 283593750000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t30091 t30114)
(.stop 127 t30091 t30115))
(.right true 298750000000000000000000000
(.stop 95 t30091 t30100)
(.stop 159 t30091 t30101)))))
(.left false 937500000000000000000000000
(.left true 510620117187500000000000000
(.right false 283593750000000000000000000
(.stop 127 t30094 t29538)
(.stop 127 t30094 t29539))
(.stop 127 t30095 t29458))
(.left true 510620117187500000000000000
(.right false 283593750000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t30098 t29538)
(.stop 127 t30099 t29538))
(.stop 255 t30096 t29539))
(.left false 968750000000000000000000000
(.stop 127 t30120 t29458)
(.stop 127 t30121 t29458))))))))
(.left false 875000000000000000000000000
(.left true 358671875000000000000000000
(.right false 360937500000000000000000000
(.left false 812500000000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t30082 t29545)
(.right false 335156250000000000000000000
(.stop 127 t30082 t30122)
(.stop 159 t30082 t30123)))
(.right true 298750000000000000000000000
(.stop 95 t30083 t29545)
(.right false 335156250000000000000000000
(.stop 159 t30083 t30122)
(.stop 191 t30083 t30123))))
(.left false 812500000000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t30082 t29524)
(.left true 303417968750000000000000000
(.stop 191 t30124 t29525)
(.stop 319 t30125 t29525)))
(.right true 298750000000000000000000000
(.stop 95 t30083 t29524)
(.right false 386718750000000000000000000
(.stop 191 t30083 t30126)
(.stop 191 t30083 t30127)))))
(.left true 450761718750000000000000000
(.right false 360937500000000000000000000
(.left false 812500000000000000000000000
(.left true 400112304687500000000000000
(.stop 255 t30104 t29460)
(.stop 159 t30105 t29460))
(.left true 400112304687500000000000000
(.right true 298750000000000000000000000
(.stop 95 t30102 t29545)
(.stop 191 t30102 t29546))
(.right true 298750000000000000000000000
(.stop 95 t30103 t29545)
(.stop 159 t30103 t29546))))
(.left false 812500000000000000000000000
(.left true 400112304687500000000000000
(.right true 298750000000000000000000000
(.stop 95 t30104 t29524)
(.stop 159 t30104 t29525))
(.stop 191 t30105 t29462))
(.left true 400112304687500000000000000
(.right true 298750000000000000000000000
(.stop 95 t30102 t29524)
(.stop 191 t30102 t29525))
(.right true 298750000000000000000000000
(.stop 95 t30103 t29524)
(.stop 159 t30103 t29525)))))
(.left false 812500000000000000000000000
(.right false 360937500000000000000000000
(.left true 510620117187500000000000000
(.stop 127 t30108 t29460)
(.stop 95 t30109 t29460))
(.left true 510620117187500000000000000
(.stop 127 t30108 t29462)
(.stop 95 t30109 t29462)))
(.right false 360937500000000000000000000
(.left true 510620117187500000000000000
(.stop 159 t30106 t29460)
(.stop 95 t30107 t29460))
(.left true 510620117187500000000000000
(.stop 159 t30106 t29462)
(.stop 127 t30107 t29462))))))
(.left true 358671875000000000000000000
(.right false 360937500000000000000000000
(.left false 937500000000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t30086 t29545)
(.right false 335156250000000000000000000
(.stop 255 t30086 t30122)
(.stop 255 t30086 t30123)))
(.right true 298750000000000000000000000
(.stop 95 t30087 t29545)
(.right false 335156250000000000000000000
(.left true 303417968750000000000000000
(.stop 127 t30116 t30122)
(.stop 191 t30117 t30122))
(.stop 255 t30087 t30123))))
(.left false 937500000000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t30086 t29524)
(.right false 386718750000000000000000000
(.stop 191 t30086 t30126)
(.stop 191 t30086 t30127)))
(.right true 298750000000000000000000000
(.stop 95 t30087 t29524)
(.right false 386718750000000000000000000
(.stop 255 t30087 t30126)
(.stop 191 t30087 t30127)))))
(.left true 450761718750000000000000000
(.right false 360937500000000000000000000
(.left false 937500000000000000000000000
(.left true 400112304687500000000000000
(.right true 298750000000000000000000000
(.stop 95 t30092 t29545)
(.right false 335156250000000000000000000
(.stop 159 t30092 t30122)
(.stop 159 t30092 t30123)))
(.right true 298750000000000000000000000
(.stop 95 t30093 t29545)
(.right false 335156250000000000000000000
(.stop 127 t30093 t30122)
(.stop 127 t30093 t30123))))
(.left true 400112304687500000000000000
(.right true 298750000000000000000000000
(.stop 95 t30090 t29545)
(.right false 335156250000000000000000000
(.stop 159 t30090 t30122)
(.stop 159 t30090 t30123)))
(.right true 298750000000000000000000000
(.stop 95 t30091 t29545)
(.right false 335156250000000000000000000
(.stop 159 t30091 t30122)
(.stop 159 t30091 t30123)))))
(.left false 937500000000000000000000000
(.left true 400112304687500000000000000
(.right true 298750000000000000000000000
(.stop 95 t30092 t29524)
(.stop 255 t30092 t29525))
(.right true 298750000000000000000000000
(.stop 95 t30093 t29524)
(.stop 191 t30093 t29525)))
(.left true 400112304687500000000000000
(.right true 298750000000000000000000000
(.stop 95 t30090 t29524)
(.stop 255 t30090 t29525))
(.right true 298750000000000000000000000
(.stop 95 t30091 t29524)
(.stop 255 t30091 t29525)))))
(.right false 360937500000000000000000000
(.left false 937500000000000000000000000
(.left true 510620117187500000000000000
(.right true 298750000000000000000000000
(.stop 95 t30094 t29545)
(.stop 159 t30094 t29546))
(.stop 127 t30095 t29460))
(.left true 510620117187500000000000000
(.right true 298750000000000000000000000
(.stop 95 t30096 t29545)
(.left false 968750000000000000000000000
(.stop 127 t30098 t29546)
(.stop 159 t30099 t29546)))
(.stop 159 t30097 t29460)))
(.left false 937500000000000000000000000
(.left true 510620117187500000000000000
(.stop 191 t30094 t29462)
(.stop 127 t30095 t29462))
(.left true 510620117187500000000000000
(.stop 255 t30096 t29462)
(.stop 127 t30097 t29462)))))))))
(.left true 948046875000000000000000000
(.right false 206250000000000000000000000
(.left false 875000000000000000000000000
(.left true 745449218750000000000000000
(.right false 103125000000000000000000000
(.left false 812500000000000000000000000
(.stop 63 t29756 t29453)
(.stop 63 t29757 t29453))
(.left false 812500000000000000000000000
(.stop 95 t29756 t29454)
(.right false 154687500000000000000000000
(.stop 63 t29757 t29511)
(.stop 95 t29757 t29512))))
(.right false 103125000000000000000000000
(.left false 812500000000000000000000000
(.stop 47 t29760 t29453)
(.stop 63 t29761 t29453))
(.left false 812500000000000000000000000
(.stop 63 t29760 t29454)
(.stop 95 t29761 t29454))))
(.left true 745449218750000000000000000
(.right false 103125000000000000000000000
(.left false 937500000000000000000000000
(.left true 657963867187500000000000000
(.stop 63 t29765 t29453)
(.stop 63 t29766 t29453))
(.left true 657963867187500000000000000
(.stop 95 t29763 t29453)
(.stop 95 t29764 t29453)))
(.left false 937500000000000000000000000
(.right false 154687500000000000000000000
(.stop 95 t29762 t29511)
(.stop 95 t29762 t29512))
(.right false 154687500000000000000000000
(.left true 657963867187500000000000000
(.stop 95 t29763 t29511)
(.stop 95 t29764 t29511))
(.left true 657963867187500000000000000
(.stop 95 t29763 t29512)
(.stop 95 t29764 t29512)))))
(.right false 103125000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t29769 t29453)
(.left true 842143554687500000000000000
(.stop 95 t29772 t29453)
(.stop 63 t29773 t29453)))
(.left false 937500000000000000000000000
(.left true 842143554687500000000000000
(.stop 63 t29770 t29454)
(.stop 63 t29771 t29454))
(.left true 842143554687500000000000000
(.stop 127 t29772 t29454)
(.stop 63 t29773 t29454))))))
(.left false 875000000000000000000000000
(.right false 309375000000000000000000000
(.left true 745449218750000000000000000
(.left false 812500000000000000000000000
(.right false 257812500000000000000000000
(.stop 95 t29756 t29457)
(.stop 95 t29756 t29458))
(.right false 257812500000000000000000000
(.stop 95 t29757 t29457)
(.stop 95 t29757 t29458)))
(.left false 812500000000000000000000000
(.stop 63 t29760 t29451)
(.stop 95 t29761 t29451)))
(.left true 745449218750000000000000000
(.left false 812500000000000000000000000
(.left true 657963867187500000000000000
(.stop 95 t29790 t29452)
(.stop 95 t29791 t29452))
(.right false 360937500000000000000000000
(.stop 95 t29757 t29460)
(.stop 127 t29757 t29462)))
(.left false 812500000000000000000000000
(.stop 95 t29760 t29452)
(.stop 127 t29761 t29452))))
(.right false 309375000000000000000000000
(.left true 745449218750000000000000000
(.left false 937500000000000000000000000
(.right false 257812500000000000000000000
(.stop 127 t29762 t29457)
(.stop 127 t29762 t29458))
(.right false 257812500000000000000000000
(.left true 657963867187500000000000000
(.stop 95 t29763 t29457)
(.stop 95 t29764 t29457))
(.left true 657963867187500000000000000
(.stop 95 t29763 t29458)
(.stop 95 t29764 t29458))))
(.left false 937500000000000000000000000
(.left true 842143554687500000000000000
(.stop 95 t29770 t29451)
(.stop 63 t29771 t29451))
(.left true 842143554687500000000000000
(.right false 257812500000000000000000000
(.stop 95 t29772 t29457)
(.stop 95 t29772 t29458))
(.stop 95 t29773 t29451))))
(.left true 745449218750000000000000000
(.left false 937500000000000000000000000
(.right false 360937500000000000000000000
(.stop 159 t29762 t29460)
(.stop 127 t29762 t29462))
(.right false 360937500000000000000000000
(.left true 657963867187500000000000000
(.stop 95 t29763 t29460)
(.stop 95 t29764 t29460))
(.stop 191 t29774 t29462)))
(.left false 937500000000000000000000000
(.left true 842143554687500000000000000
(.stop 95 t29770 t29452)
(.stop 63 t29771 t29452))
(.left true 842143554687500000000000000
(.stop 127 t29772 t29452)
(.stop 95 t29773 t29452)))))))
(.left false 875000000000000000000000000
(.right false 206250000000000000000000000
(.left true 1187480468750000000000000000
(.left false 812500000000000000000000000
(.stop 47 t29775 t29450)
(.stop 47 t29776 t29450))
(.stop 47 t29777 t29450))
(.left true 1187480468750000000000000000
(.right false 309375000000000000000000000
(.stop 63 t29778 t29451)
(.stop 95 t29778 t29452))
(.stop 47 t29777 t29821)))
(.right false 206250000000000000000000000
(.left true 1187480468750000000000000000
(.left false 937500000000000000000000000
(.stop 63 t29779 t29450)
(.right false 103125000000000000000000000
(.stop 63 t29780 t29453)
(.stop 63 t29780 t29454)))
(.stop 63 t29781 t29450))
(.left true 1187480468750000000000000000
(.right false 309375000000000000000000000
(.left false 937500000000000000000000000
(.stop 63 t29779 t29451)
(.stop 63 t29780 t29451))
(.left false 937500000000000000000000000
(.stop 63 t29779 t29452)
(.stop 95 t29780 t29452)))
(.left false 937500000000000000000000000
(.stop 47 t29782 t29821)
(.stop 47 t29783 t29821)))))))
(.left true 579687500000000000000000000
(.right false 618750000000000000000000000
(.left false 875000000000000000000000000
(.right false 515625000000000000000000000
(.left true 358671875000000000000000000
(.right false 464062500000000000000000000
(.left false 812500000000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t30082 t29549)
(.left true 303417968750000000000000000
(.stop 191 t30124 t29550)
(.stop 255 t30125 t29550)))
(.right true 298750000000000000000000000
(.stop 95 t30083 t29549)
(.left true 303417968750000000000000000
(.stop 191 t30128 t29550)
(.stop 255 t30129 t29550))))
(.left false 812500000000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t30082 t30068)
(.stop 255 t30082 t30069))
(.right true 298750000000000000000000000
(.stop 95 t30083 t30068)
(.stop 255 t30083 t30069))))
(.left true 450761718750000000000000000
(.right false 464062500000000000000000000
(.left false 812500000000000000000000000
(.left true 400112304687500000000000000
(.stop 191 t30104 t29476)
(.stop 159 t30105 t29476))
(.left true 400112304687500000000000000
(.stop 255 t30102 t29476)
(.stop 159 t30103 t29476)))
(.left false 812500000000000000000000000
(.left true 400112304687500000000000000
(.stop 159 t30104 t29477)
(.stop 159 t30105 t29477))
(.stop 319 t30081 t29477)))
(.left false 812500000000000000000000000
(.right false 464062500000000000000000000
(.left true 510620117187500000000000000
(.stop 127 t30108 t29476)
(.stop 95 t30109 t29476))
(.stop 191 t29733 t29477))
(.right false 464062500000000000000000000
(.left true 510620117187500000000000000
(.stop 127 t30106 t29476)
(.stop 127 t30107 t29476))
(.stop 191 t29734 t29477)))))
(.left true 358671875000000000000000000
(.right false 567187500000000000000000000
(.left false 812500000000000000000000000
(.stop 191 t30082 t29472)
(.stop 191 t30083 t29472))
(.left false 812500000000000000000000000
(.stop 159 t30082 t29474)
(.stop 159 t30083 t29474)))
(.left true 450761718750000000000000000
(.left false 812500000000000000000000000
(.right false 567187500000000000000000000
(.stop 159 t30080 t29472)
(.stop 159 t30080 t29474))
(.right false 567187500000000000000000000
(.stop 159 t30081 t29472)
(.stop 159 t30081 t29474)))
(.left false 812500000000000000000000000
(.left true 510620117187500000000000000
(.stop 159 t30108 t29470)
(.stop 127 t30109 t29470))
(.left true 510620117187500000000000000
(.stop 159 t30106 t29470)
(.stop 127 t30107 t29470))))))
(.right false 515625000000000000000000000
(.left true 358671875000000000000000000
(.right false 464062500000000000000000000
(.left false 937500000000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t30086 t29549)
(.left true 303417968750000000000000000
(.stop 191 t30130 t29550)
(.stop 255 t30131 t29550)))
(.right true 298750000000000000000000000
(.stop 95 t30087 t29549)
(.stop 319 t30087 t29550)))
(.left false 937500000000000000000000000
(.stop 319 t30086 t29477)
(.stop 255 t30087 t29477)))
(.left true 450761718750000000000000000
(.right false 464062500000000000000000000
(.left false 937500000000000000000000000
(.left true 400112304687500000000000000
(.stop 255 t30092 t29476)
(.stop 191 t30093 t29476))
(.left true 400112304687500000000000000
(.stop 255 t30090 t29476)
(.stop 191 t30091 t29476)))
(.left false 937500000000000000000000000
(.stop 255 t29743 t29477)
(.stop 255 t29744 t29477)))
(.left false 937500000000000000000000000
(.right false 464062500000000000000000000
(.left true 510620117187500000000000000
(.stop 159 t30094 t29476)
(.stop 127 t30095 t29476))
(.stop 191 t29739 t29477))
(.right false 464062500000000000000000000
(.left true 510620117187500000000000000
(.stop 159 t30096 t29476)
(.stop 127 t30097 t29476))
(.stop 191 t29740 t29477)))))
(.left true 358671875000000000000000000
(.right false 567187500000000000000000000
(.left false 937500000000000000000000000
(.stop 191 t30086 t29472)
(.stop 159 t30087 t29472))
(.stop 255 t29737 t29474))
(.left true 450761718750000000000000000
(.left false 937500000000000000000000000
(.right false 567187500000000000000000000
(.stop 159 t29743 t29472)
(.stop 127 t29743 t29474))
(.right false 567187500000000000000000000
(.stop 159 t29744 t29472)
(.stop 127 t29744 t29474)))
(.left false 937500000000000000000000000
(.left true 510620117187500000000000000
(.stop 159 t30094 t29470)
(.stop 127 t30095 t29470))
(.right false 567187500000000000000000000
(.stop 127 t29740 t29472)
(.stop 127 t29740 t29474)))))))
(.left false 875000000000000000000000000
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.left false 812500000000000000000000000
(.stop 191 t30082 t29489)
(.stop 159 t30083 t29489))
(.stop 191 t29731 t29504))
(.right false 721875000000000000000000000
(.left true 450761718750000000000000000
(.left false 812500000000000000000000000
(.stop 191 t30080 t29489)
(.stop 159 t30081 t29489))
(.left false 812500000000000000000000000
(.stop 191 t29733 t29489)
(.stop 159 t29734 t29489)))
(.left true 450761718750000000000000000
(.left false 812500000000000000000000000
(.stop 159 t30080 t29504)
(.stop 127 t30081 t29504))
(.left false 812500000000000000000000000
(.stop 191 t29733 t29504)
(.stop 159 t29734 t29504)))))
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t30086 t29489)
(.stop 159 t30087 t29489))
(.stop 159 t29737 t29504))
(.right false 721875000000000000000000000
(.left true 450761718750000000000000000
(.left false 937500000000000000000000000
(.stop 159 t29743 t29489)
(.stop 159 t29744 t29489))
(.left false 937500000000000000000000000
(.stop 159 t29739 t29489)
(.stop 127 t29740 t29489)))
(.left true 450761718750000000000000000
(.stop 159 t29738 t29504)
(.left false 937500000000000000000000000
(.stop 127 t29739 t29504)
(.stop 127 t29740 t29504)))))))
(.left true 948046875000000000000000000
(.right false 618750000000000000000000000
(.left false 875000000000000000000000000
(.left true 745449218750000000000000000
(.right false 515625000000000000000000000
(.left false 812500000000000000000000000
(.left true 657963867187500000000000000
(.stop 95 t29790 t29465)
(.stop 95 t29791 t29465))
(.left true 657963867187500000000000000
(.stop 127 t29758 t29465)
(.stop 95 t29759 t29465)))
(.left false 812500000000000000000000000
(.stop 159 t29756 t29470)
(.stop 159 t29757 t29470)))
(.right false 515625000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t29760 t29465)
(.stop 127 t29761 t29465))
(.left false 812500000000000000000000000
(.stop 95 t29760 t29470)
(.stop 127 t29761 t29470))))
(.right false 515625000000000000000000000
(.left true 745449218750000000000000000
(.left false 937500000000000000000000000
(.left true 657963867187500000000000000
(.stop 127 t29765 t29465)
(.stop 95 t29766 t29465))
(.left true 657963867187500000000000000
(.stop 159 t29763 t29465)
(.stop 127 t29764 t29465)))
(.left false 937500000000000000000000000
(.left true 842143554687500000000000000
(.stop 95 t29770 t29465)
(.stop 95 t29771 t29465))
(.left true 842143554687500000000000000
(.stop 95 t29772 t29465)
(.stop 95 t29773 t29465))))
(.left true 745449218750000000000000000
(.left false 937500000000000000000000000
(.stop 191 t29762 t29470)
(.stop 191 t29774 t29470))
(.left false 937500000000000000000000000
(.stop 191 t29769 t29470)
(.left true 842143554687500000000000000
(.stop 95 t29772 t29470)
(.stop 95 t29773 t29470))))))
(.left false 875000000000000000000000000
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.left false 812500000000000000000000000
(.stop 191 t29756 t29489)
(.left true 657963867187500000000000000
(.stop 127 t29758 t29489)
(.stop 95 t29759 t29489)))
(.left false 812500000000000000000000000
(.left true 657963867187500000000000000
(.stop 127 t29790 t29504)
(.stop 127 t29791 t29504))
(.left true 657963867187500000000000000
(.stop 127 t29758 t29504)
(.stop 127 t29759 t29504))))
(.right false 721875000000000000000000000
(.left false 812500000000000000000000000
(.stop 191 t29760 t29489)
(.left true 842143554687500000000000000
(.stop 95 t29792 t29489)
(.stop 63 t29793 t29489)))
(.left false 812500000000000000000000000
(.left true 842143554687500000000000000
(.stop 95 t29794 t29504)
(.stop 63 t29795 t29504))
(.left true 842143554687500000000000000
(.stop 95 t29792 t29504)
(.stop 95 t29793 t29504)))))
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.left false 937500000000000000000000000
(.stop 255 t29762 t29489)
(.stop 191 t29774 t29489))
(.left false 937500000000000000000000000
(.left true 657963867187500000000000000
(.stop 127 t29765 t29504)
(.stop 127 t29766 t29504))
(.stop 191 t29774 t29504)))
(.right false 721875000000000000000000000
(.left false 937500000000000000000000000
(.left true 842143554687500000000000000
(.stop 95 t29770 t29489)
(.stop 95 t29771 t29489))
(.stop 159 t30132 t29489))
(.left false 937500000000000000000000000
(.left true 842143554687500000000000000
(.stop 95 t29770 t29504)
(.stop 95 t29771 t29504))
(.stop 159 t30132 t29504))))))
(.left false 875000000000000000000000000
(.right false 618750000000000000000000000
(.left true 1187480468750000000000000000
(.right false 515625000000000000000000000
(.stop 95 t29778 t29465)
(.stop 127 t29778 t29470))
(.stop 47 t29777 t29913))
(.left true 1187480468750000000000000000
(.left false 812500000000000000000000000
(.stop 95 t29775 t29914)
(.stop 127 t29776 t29914))
(.stop 47 t29777 t29914)))
(.right false 618750000000000000000000000
(.left true 1187480468750000000000000000
(.right false 515625000000000000000000000
(.left false 937500000000000000000000000
(.stop 63 t29779 t29465)
(.stop 95 t29780 t29465))
(.left false 937500000000000000000000000
(.stop 63 t29779 t29470)
(.stop 95 t29780 t29470)))
(.left false 937500000000000000000000000
(.stop 47 t29782 t29913)
(.stop 47 t29783 t29913)))
(.left true 1187480468750000000000000000
(.left false 937500000000000000000000000
(.right false 721875000000000000000000000
(.stop 63 t29779 t29489)
(.stop 63 t29779 t29504))
(.right false 721875000000000000000000000
(.stop 95 t29780 t29489)
(.stop 95 t29780 t29504)))
(.stop 95 t29781 t29914))))))))
(.left false 750000000000000000000000000
(.left true 2937187500000000000000000000
(.left true 2126796875000000000000000000
(.right false 412500000000000000000000000
(.left false 625000000000000000000000000
(.stop 31 t29800 t29822)
(.stop 31 t29801 t29822))
(.left false 625000000000000000000000000
(.right false 618750000000000000000000000
(.stop 31 t29800 t29913)
(.stop 31 t29800 t29914))
(.right false 618750000000000000000000000
(.stop 31 t29801 t29913)
(.stop 31 t29801 t29914))))
(.right false 412500000000000000000000000
(.left false 625000000000000000000000000
(.stop 23 t29802 t29822)
(.stop 23 t29803 t29822))
(.left false 625000000000000000000000000
(.stop 23 t29802 t30048)
(.stop 23 t29803 t30048))))
(.left true 3894921875000000000000000000
(.left false 625000000000000000000000000
(.stop 23 t29804 t30049)
(.stop 23 t29805 t30049))
(.left false 625000000000000000000000000
(.stop 15 t29806 t30049)
(.stop 15 t29807 t30049))))
(.left true 2937187500000000000000000000
(.left true 2126796875000000000000000000
(.right false 412500000000000000000000000
(.left false 875000000000000000000000000
(.left true 1776855468750000000000000000
(.stop 31 t29808 t29822)
(.stop 23 t29809 t29822))
(.left true 1776855468750000000000000000
(.stop 47 t29810 t29822)
(.stop 31 t29811 t29822)))
(.left false 875000000000000000000000000
(.right false 618750000000000000000000000
(.stop 47 t30133 t29913)
(.stop 47 t30133 t29914))
(.right false 618750000000000000000000000
(.left true 1776855468750000000000000000
(.stop 31 t29810 t29913)
(.stop 23 t29811 t29913))
(.left true 1776855468750000000000000000
(.stop 31 t29810 t29914)
(.stop 23 t29811 t29914)))))
(.left false 875000000000000000000000000
(.right false 412500000000000000000000000
(.stop 23 t29812 t29822)
(.stop 23 t29812 t30048))
(.right false 412500000000000000000000000
(.stop 31 t29813 t29822)
(.stop 47 t29813 t30048))))
(.left false 875000000000000000000000000
(.left true 3894921875000000000000000000
(.right false 412500000000000000000000000
(.stop 15 t29816 t29822)
(.stop 15 t29816 t30048))
(.stop 23 t29817 t30049))
(.left true 3894921875000000000000000000
(.right false 412500000000000000000000000
(.stop 23 t29818 t29822)
(.stop 23 t29818 t30048))
(.left true 4429042968750000000000000000
(.stop 15 t29819 t30049)
(.stop 15 t29820 t30049))))))))

theorem tree00_ok : Route.test 92 359 60117235315188 tree00 x0 y0 = true := by
  decide +kernel

theorem proved (h : row ∈ pairs) : Packed.Proved (valid_wide row.band) (valid_narrow row.band)
    (pairForm row h) 92 359 row.intermediate := by
  intro i j hi hj
  cases i <;> cases j
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y0_ok tree00_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y1_ok tree01_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y0_ok tree10_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y1_ok tree11_ok

end Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R057
