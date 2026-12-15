import Subthree.CheckedTree
import Subthree.Sides.Part002
import Subthree.Sides.Part006
import Subthree.Sides.Part007
import Subthree.Sides.Part008
import Subthree.Sides.Part009
import Subthree.Sides.Part010
import Subthree.Sides.Part011
import Subthree.Sides.Part012
import Subthree.Sides.Part013
import Subthree.Sides.Part014

/-! All 146 leaves for one intermediate bound. -/
noncomputable section
namespace Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R000
open Curve Tables Kernel

set_option maxHeartbeats 1500000000
set_option maxRecDepth 100000

def row : SoloRow := ⟨660,35,99719903,68954349838773⟩
theorem member : row ∈ solo := by decide +kernel
def gx : Grid := ⟨660,145,35,0⟩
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

def t00368 : Card gx false := ⟨Group006.side00368,Group006.side00368_sound⟩
def t00197 : Card gy true := ⟨Group002.side00197,Group002.side00197_sound⟩
def t00369 : Card gx false := ⟨Group006.side00369,Group006.side00369_sound⟩
def t00370 : Card gx false := ⟨Group006.side00370,Group006.side00370_sound⟩
def t00371 : Card gx false := ⟨Group006.side00371,Group006.side00371_sound⟩
def t00372 : Card gx false := ⟨Group007.side00372,Group007.side00372_sound⟩
def t00373 : Card gx false := ⟨Group007.side00373,Group007.side00373_sound⟩
def t00374 : Card gx false := ⟨Group007.side00374,Group007.side00374_sound⟩
def t00375 : Card gx false := ⟨Group007.side00375,Group007.side00375_sound⟩
def t00376 : Card gx false := ⟨Group007.side00376,Group007.side00376_sound⟩
def t00377 : Card gx false := ⟨Group007.side00377,Group007.side00377_sound⟩
def t00378 : Card gx false := ⟨Group007.side00378,Group007.side00378_sound⟩
def t00379 : Card gx false := ⟨Group007.side00379,Group007.side00379_sound⟩
def t00380 : Card gx false := ⟨Group007.side00380,Group007.side00380_sound⟩
def t00381 : Card gx false := ⟨Group007.side00381,Group007.side00381_sound⟩
def t00382 : Card gx false := ⟨Group007.side00382,Group007.side00382_sound⟩
def t00383 : Card gx false := ⟨Group007.side00383,Group007.side00383_sound⟩
def t00384 : Card gx false := ⟨Group007.side00384,Group007.side00384_sound⟩
def t00385 : Card gx false := ⟨Group007.side00385,Group007.side00385_sound⟩
def t00386 : Card gx false := ⟨Group007.side00386,Group007.side00386_sound⟩
def t00387 : Card gx false := ⟨Group008.side00387,Group008.side00387_sound⟩
def t00388 : Card gx false := ⟨Group008.side00388,Group008.side00388_sound⟩
def t00389 : Card gx false := ⟨Group008.side00389,Group008.side00389_sound⟩
def t00390 : Card gx false := ⟨Group008.side00390,Group008.side00390_sound⟩
def t00391 : Card gx false := ⟨Group008.side00391,Group008.side00391_sound⟩
def t00392 : Card gx false := ⟨Group008.side00392,Group008.side00392_sound⟩
def t00393 : Card gx false := ⟨Group008.side00393,Group008.side00393_sound⟩
def t00394 : Card gx false := ⟨Group008.side00394,Group008.side00394_sound⟩
def t00395 : Card gx false := ⟨Group008.side00395,Group008.side00395_sound⟩
def t00396 : Card gx false := ⟨Group008.side00396,Group008.side00396_sound⟩
def t00397 : Card gx false := ⟨Group008.side00397,Group008.side00397_sound⟩
def t00398 : Card gx false := ⟨Group008.side00398,Group008.side00398_sound⟩
def t00399 : Card gx false := ⟨Group008.side00399,Group008.side00399_sound⟩
def t00400 : Card gx false := ⟨Group008.side00400,Group008.side00400_sound⟩
def t00401 : Card gx false := ⟨Group008.side00401,Group008.side00401_sound⟩
def t00402 : Card gx false := ⟨Group008.side00402,Group008.side00402_sound⟩
def t00403 : Card gx false := ⟨Group008.side00403,Group008.side00403_sound⟩
def t00404 : Card gx false := ⟨Group008.side00404,Group008.side00404_sound⟩
def t00405 : Card gx false := ⟨Group008.side00405,Group008.side00405_sound⟩
def t00406 : Card gx false := ⟨Group009.side00406,Group009.side00406_sound⟩
def t00407 : Card gx false := ⟨Group009.side00407,Group009.side00407_sound⟩
def t00408 : Card gx false := ⟨Group009.side00408,Group009.side00408_sound⟩
def t00409 : Card gx false := ⟨Group009.side00409,Group009.side00409_sound⟩
def t00410 : Card gx false := ⟨Group009.side00410,Group009.side00410_sound⟩
def t00411 : Card gx false := ⟨Group009.side00411,Group009.side00411_sound⟩
def t00412 : Card gx false := ⟨Group009.side00412,Group009.side00412_sound⟩
def t00413 : Card gx false := ⟨Group009.side00413,Group009.side00413_sound⟩
def t00414 : Card gx false := ⟨Group009.side00414,Group009.side00414_sound⟩
def t00415 : Card gx false := ⟨Group009.side00415,Group009.side00415_sound⟩
def t00416 : Card gx false := ⟨Group009.side00416,Group009.side00416_sound⟩
def t00417 : Card gx false := ⟨Group010.side00417,Group010.side00417_sound⟩
def t00418 : Card gx false := ⟨Group010.side00418,Group010.side00418_sound⟩
def t00419 : Card gx false := ⟨Group010.side00419,Group010.side00419_sound⟩
def t00420 : Card gx false := ⟨Group010.side00420,Group010.side00420_sound⟩
def t00421 : Card gx false := ⟨Group010.side00421,Group010.side00421_sound⟩
def t00422 : Card gx false := ⟨Group010.side00422,Group010.side00422_sound⟩
def t00423 : Card gx false := ⟨Group010.side00423,Group010.side00423_sound⟩
def t00424 : Card gx false := ⟨Group010.side00424,Group010.side00424_sound⟩
def t00425 : Card gx false := ⟨Group010.side00425,Group010.side00425_sound⟩
def t00426 : Card gx false := ⟨Group010.side00426,Group010.side00426_sound⟩
def t00427 : Card gx false := ⟨Group010.side00427,Group010.side00427_sound⟩
def t00428 : Card gx false := ⟨Group010.side00428,Group010.side00428_sound⟩
def t00429 : Card gx false := ⟨Group010.side00429,Group010.side00429_sound⟩
def t00430 : Card gx false := ⟨Group010.side00430,Group010.side00430_sound⟩
def t00431 : Card gx false := ⟨Group010.side00431,Group010.side00431_sound⟩
def t00432 : Card gx false := ⟨Group010.side00432,Group010.side00432_sound⟩
def t00433 : Card gx false := ⟨Group010.side00433,Group010.side00433_sound⟩
def t00434 : Card gx false := ⟨Group010.side00434,Group010.side00434_sound⟩
def t00435 : Card gx false := ⟨Group010.side00435,Group010.side00435_sound⟩
def t00436 : Card gx false := ⟨Group010.side00436,Group010.side00436_sound⟩
def t00437 : Card gx false := ⟨Group010.side00437,Group010.side00437_sound⟩
def t00438 : Card gx false := ⟨Group010.side00438,Group010.side00438_sound⟩
def t00439 : Card gx false := ⟨Group010.side00439,Group010.side00439_sound⟩
def t00440 : Card gx false := ⟨Group011.side00440,Group011.side00440_sound⟩
def t00441 : Card gx false := ⟨Group011.side00441,Group011.side00441_sound⟩
def t00442 : Card gx false := ⟨Group011.side00442,Group011.side00442_sound⟩
def t00443 : Card gx false := ⟨Group011.side00443,Group011.side00443_sound⟩
def t00444 : Card gx false := ⟨Group011.side00444,Group011.side00444_sound⟩
def t00445 : Card gx false := ⟨Group011.side00445,Group011.side00445_sound⟩
def t00446 : Card gx false := ⟨Group011.side00446,Group011.side00446_sound⟩
def t00447 : Card gx false := ⟨Group011.side00447,Group011.side00447_sound⟩
def t00448 : Card gx false := ⟨Group011.side00448,Group011.side00448_sound⟩
def t00449 : Card gx false := ⟨Group011.side00449,Group011.side00449_sound⟩
def t00450 : Card gx false := ⟨Group012.side00450,Group012.side00450_sound⟩
def t00451 : Card gx false := ⟨Group012.side00451,Group012.side00451_sound⟩
def t00452 : Card gx false := ⟨Group012.side00452,Group012.side00452_sound⟩
def t00453 : Card gx false := ⟨Group012.side00453,Group012.side00453_sound⟩
def t00454 : Card gx false := ⟨Group012.side00454,Group012.side00454_sound⟩
def t00455 : Card gx false := ⟨Group012.side00455,Group012.side00455_sound⟩
def t00456 : Card gx false := ⟨Group012.side00456,Group012.side00456_sound⟩
def t00457 : Card gx false := ⟨Group012.side00457,Group012.side00457_sound⟩
def t00458 : Card gx false := ⟨Group012.side00458,Group012.side00458_sound⟩
def t00459 : Card gx false := ⟨Group012.side00459,Group012.side00459_sound⟩
def t00460 : Card gx false := ⟨Group012.side00460,Group012.side00460_sound⟩
def t00461 : Card gx false := ⟨Group012.side00461,Group012.side00461_sound⟩
def t00462 : Card gx false := ⟨Group012.side00462,Group012.side00462_sound⟩
def t00463 : Card gx false := ⟨Group012.side00463,Group012.side00463_sound⟩
def t00464 : Card gx false := ⟨Group013.side00464,Group013.side00464_sound⟩
def t00465 : Card gx false := ⟨Group013.side00465,Group013.side00465_sound⟩
def t00466 : Card gx false := ⟨Group013.side00466,Group013.side00466_sound⟩
def t00467 : Card gx false := ⟨Group013.side00467,Group013.side00467_sound⟩
def t00468 : Card gx false := ⟨Group013.side00468,Group013.side00468_sound⟩
def t00469 : Card gx false := ⟨Group013.side00469,Group013.side00469_sound⟩
def t00470 : Card gx false := ⟨Group013.side00470,Group013.side00470_sound⟩
def t00471 : Card gx false := ⟨Group013.side00471,Group013.side00471_sound⟩
def t00472 : Card gx false := ⟨Group013.side00472,Group013.side00472_sound⟩
def t00473 : Card gx false := ⟨Group013.side00473,Group013.side00473_sound⟩
def t00474 : Card gx false := ⟨Group013.side00474,Group013.side00474_sound⟩
def t00475 : Card gx false := ⟨Group013.side00475,Group013.side00475_sound⟩
def t00476 : Card gx false := ⟨Group013.side00476,Group013.side00476_sound⟩
def t00477 : Card gx false := ⟨Group013.side00477,Group013.side00477_sound⟩
def t00478 : Card gx false := ⟨Group013.side00478,Group013.side00478_sound⟩
def t00479 : Card gx false := ⟨Group013.side00479,Group013.side00479_sound⟩
def t00480 : Card gx false := ⟨Group013.side00480,Group013.side00480_sound⟩
def t00481 : Card gx false := ⟨Group013.side00481,Group013.side00481_sound⟩
def t00482 : Card gx false := ⟨Group013.side00482,Group013.side00482_sound⟩
def t00483 : Card gx false := ⟨Group014.side00483,Group014.side00483_sound⟩
def t00484 : Card gx false := ⟨Group014.side00484,Group014.side00484_sound⟩
def t00485 : Card gx false := ⟨Group014.side00485,Group014.side00485_sound⟩
def t00486 : Card gx false := ⟨Group014.side00486,Group014.side00486_sound⟩
def t00487 : Card gx false := ⟨Group014.side00487,Group014.side00487_sound⟩
def t00488 : Card gx false := ⟨Group014.side00488,Group014.side00488_sound⟩
def t00489 : Card gx false := ⟨Group014.side00489,Group014.side00489_sound⟩
def t00490 : Card gx false := ⟨Group014.side00490,Group014.side00490_sound⟩
def t00491 : Card gx false := ⟨Group014.side00491,Group014.side00491_sound⟩
def t00492 : Card gx false := ⟨Group014.side00492,Group014.side00492_sound⟩
def t00493 : Card gx false := ⟨Group014.side00493,Group014.side00493_sound⟩
def t00494 : Card gx false := ⟨Group014.side00494,Group014.side00494_sound⟩
def t00495 : Card gx false := ⟨Group014.side00495,Group014.side00495_sound⟩
def t00496 : Card gx false := ⟨Group014.side00496,Group014.side00496_sound⟩
def t00497 : Card gx false := ⟨Group014.side00497,Group014.side00497_sound⟩
def t00498 : Card gx false := ⟨Group014.side00498,Group014.side00498_sound⟩
def t00499 : Card gx false := ⟨Group014.side00499,Group014.side00499_sound⟩
def t00500 : Card gx false := ⟨Group014.side00500,Group014.side00500_sound⟩
def t00501 : Card gx false := ⟨Group014.side00501,Group014.side00501_sound⟩
def t00502 : Card gx false := ⟨Group014.side00502,Group014.side00502_sound⟩
def t00503 : Card gx false := ⟨Group014.side00503,Group014.side00503_sound⟩
def t00504 : Card gx false := ⟨Group014.side00504,Group014.side00504_sound⟩
def t00505 : Card gx false := ⟨Group014.side00505,Group014.side00505_sound⟩
def t00506 : Card gx false := ⟨Group014.side00506,Group014.side00506_sound⟩
def t00507 : Card gx false := ⟨Group014.side00507,Group014.side00507_sound⟩
def t00508 : Card gx false := ⟨Group014.side00508,Group014.side00508_sound⟩
def t00509 : Card gx false := ⟨Group014.side00509,Group014.side00509_sound⟩
def t00510 : Card gx false := ⟨Group014.side00510,Group014.side00510_sound⟩
def t00511 : Card gx false := ⟨Group014.side00511,Group014.side00511_sound⟩
def t00512 : Card gx false := ⟨Group014.side00512,Group014.side00512_sound⟩
def t00513 : Card gx false := ⟨Group014.side00513,Group014.side00513_sound⟩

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
(.stop 999 t00368 t00197)
(.stop 799 t00369 t00197))
(.left true 244140625000000000000000
(.stop 999 t00370 t00197)
(.stop 999 t00371 t00197)))
(.left true 6591796875000000000000000
(.stop 479 t00372 t00197)
(.stop 319 t00373 t00197)))
(.left true 1953125000000000000000000
(.left false 46875000000000000000000000
(.left true 244140625000000000000000
(.stop 999 t00374 t00197)
(.stop 999 t00375 t00197))
(.stop 1199 t00376 t00197))
(.left true 6591796875000000000000000
(.left false 46875000000000000000000000
(.stop 639 t00377 t00197)
(.stop 639 t00378 t00197))
(.stop 639 t00379 t00197))))
(.left false 93750000000000000000000000
(.left true 1953125000000000000000000
(.stop 1199 t00380 t00197)
(.left true 6591796875000000000000000
(.left true 3814697265625000000000000
(.stop 999 t00381 t00197)
(.stop 799 t00382 t00197))
(.left true 10467529296875000000000000
(.stop 639 t00383 t00197)
(.stop 479 t00384 t00197))))
(.left true 1953125000000000000000000
(.stop 1199 t00385 t00197)
(.left true 6591796875000000000000000
(.left true 3814697265625000000000000
(.stop 999 t00386 t00197)
(.stop 999 t00387 t00197))
(.left true 10467529296875000000000000
(.stop 799 t00388 t00197)
(.stop 639 t00389 t00197))))))
(.left true 52734375000000000000000000
(.left false 62500000000000000000000000
(.left true 30517578125000000000000000
(.stop 319 t00390 t00197)
(.stop 255 t00391 t00197))
(.left true 30517578125000000000000000
(.left false 93750000000000000000000000
(.stop 799 t00392 t00197)
(.left true 22247314453125000000000000
(.stop 479 t00393 t00197)
(.stop 319 t00394 t00197)))
(.left false 93750000000000000000000000
(.stop 255 t00395 t00197)
(.stop 319 t00396 t00197))))
(.left false 62500000000000000000000000
(.stop 159 t00397 t00197)
(.left true 83740234375000000000000000
(.stop 191 t00398 t00197)
(.stop 127 t00399 t00197)))))
(.left true 15625000000000000000000000
(.left false 187500000000000000000000000
(.left true 1953125000000000000000000
(.stop 1199 t00400 t00197)
(.left true 6591796875000000000000000
(.left false 156250000000000000000000000
(.left true 3814697265625000000000000
(.stop 999 t00401 t00197)
(.stop 999 t00402 t00197))
(.stop 1399 t00403 t00197))
(.left false 156250000000000000000000000
(.left true 10467529296875000000000000
(.stop 999 t00404 t00197)
(.stop 799 t00405 t00197))
(.left true 10467529296875000000000000
(.stop 999 t00406 t00197)
(.stop 999 t00407 t00197)))))
(.left true 1953125000000000000000000
(.stop 1199 t00408 t00197)
(.left true 6591796875000000000000000
(.left true 3814697265625000000000000
(.stop 1199 t00409 t00197)
(.stop 1199 t00410 t00197))
(.left true 10467529296875000000000000
(.left false 218750000000000000000000000
(.stop 1199 t00411 t00197)
(.stop 1199 t00412 t00197))
(.left false 218750000000000000000000000
(.stop 1199 t00413 t00197)
(.stop 1399 t00414 t00197))))))
(.left true 52734375000000000000000000
(.left false 187500000000000000000000000
(.left true 30517578125000000000000000
(.left false 156250000000000000000000000
(.left true 22247314453125000000000000
(.stop 799 t00415 t00197)
(.stop 639 t00416 t00197))
(.left true 22247314453125000000000000
(.stop 799 t00417 t00197)
(.stop 639 t00418 t00197)))
(.left false 156250000000000000000000000
(.stop 639 t00419 t00197)
(.left true 40618896484375000000000000
(.stop 479 t00420 t00197)
(.stop 255 t00421 t00197))))
(.left true 30517578125000000000000000
(.left true 22247314453125000000000000
(.left false 218750000000000000000000000
(.stop 999 t00422 t00197)
(.stop 1199 t00423 t00197))
(.left false 218750000000000000000000000
(.stop 799 t00424 t00197)
(.stop 999 t00425 t00197)))
(.left true 40618896484375000000000000
(.left false 218750000000000000000000000
(.stop 639 t00426 t00197)
(.stop 639 t00427 t00197))
(.stop 639 t00428 t00197))))
(.left false 187500000000000000000000000
(.left true 83740234375000000000000000
(.stop 255 t00429 t00197)
(.stop 127 t00430 t00197))
(.left true 83740234375000000000000000
(.stop 479 t00431 t00197)
(.stop 127 t00432 t00197))))))
(.left true 421875000000000000000000000
(.left false 125000000000000000000000000
(.left true 244140625000000000000000000
(.stop 95 t00433 t00197)
(.stop 47 t00434 t00197))
(.left true 244140625000000000000000000
(.stop 95 t00435 t00197)
(.stop 47 t00436 t00197)))
(.stop 47 t00437 t00197)))
(.left true 125000000000000000000000000
(.left false 375000000000000000000000000
(.left true 15625000000000000000000000
(.left true 1953125000000000000000000
(.stop 1199 t00438 t00197)
(.left true 6591796875000000000000000
(.left false 312500000000000000000000000
(.stop 1199 t00439 t00197)
(.stop 1199 t00440 t00197))
(.left false 312500000000000000000000000
(.left true 10467529296875000000000000
(.stop 1399 t00441 t00197)
(.left false 281250000000000000000000000
(.stop 1399 t00442 t00197)
(.stop 1199 t00443 t00197)))
(.left true 10467529296875000000000000
(.stop 1199 t00444 t00197)
(.stop 1599 t00445 t00197)))))
(.left true 52734375000000000000000000
(.left false 312500000000000000000000000
(.left true 30517578125000000000000000
(.left true 22247314453125000000000000
(.left false 281250000000000000000000000
(.stop 1399 t00446 t00197)
(.stop 1199 t00447 t00197))
(.left false 281250000000000000000000000
(.stop 999 t00448 t00197)
(.stop 999 t00449 t00197)))
(.left true 40618896484375000000000000
(.left false 281250000000000000000000000
(.stop 799 t00450 t00197)
(.stop 799 t00451 t00197))
(.stop 639 t00452 t00197)))
(.left true 30517578125000000000000000
(.left true 22247314453125000000000000
(.stop 1599 t00453 t00197)
(.stop 1599 t00454 t00197))
(.left true 40618896484375000000000000
(.stop 999 t00455 t00197)
(.stop 639 t00456 t00197))))
(.left false 312500000000000000000000000
(.left true 83740234375000000000000000
(.stop 479 t00457 t00197)
(.stop 127 t00458 t00197))
(.left true 83740234375000000000000000
(.stop 479 t00459 t00197)
(.stop 159 t00460 t00197)))))
(.left true 15625000000000000000000000
(.left true 1953125000000000000000000
(.stop 1199 t00461 t00197)
(.left true 6591796875000000000000000
(.stop 1199 t00462 t00197)
(.left false 437500000000000000000000000
(.stop 1599 t00463 t00197)
(.stop 1199 t00464 t00197))))
(.left true 52734375000000000000000000
(.left true 30517578125000000000000000
(.left false 437500000000000000000000000
(.left true 22247314453125000000000000
(.stop 999 t00465 t00197)
(.stop 999 t00466 t00197))
(.stop 1199 t00467 t00197))
(.left false 437500000000000000000000000
(.left true 40618896484375000000000000
(.stop 799 t00468 t00197)
(.stop 639 t00469 t00197))
(.stop 999 t00470 t00197)))
(.left true 83740234375000000000000000
(.left false 437500000000000000000000000
(.stop 479 t00471 t00197)
(.stop 255 t00472 t00197))
(.stop 159 t00473 t00197)))))
(.left true 421875000000000000000000000
(.left false 375000000000000000000000000
(.left true 244140625000000000000000000
(.stop 127 t00474 t00197)
(.stop 47 t00475 t00197))
(.left true 244140625000000000000000000
(.stop 95 t00476 t00197)
(.stop 47 t00477 t00197)))
(.stop 47 t00478 t00197))))
(.left false 750000000000000000000000000
(.left true 125000000000000000000000000
(.left true 15625000000000000000000000
(.left false 625000000000000000000000000
(.left true 1953125000000000000000000
(.stop 999 t00479 t00197)
(.stop 1199 t00480 t00197))
(.stop 1199 t00481 t00197))
(.left false 625000000000000000000000000
(.left true 52734375000000000000000000
(.left true 30517578125000000000000000
(.stop 1199 t00482 t00197)
(.left true 40618896484375000000000000
(.stop 799 t00483 t00197)
(.stop 639 t00484 t00197)))
(.left true 83740234375000000000000000
(.stop 359 t00485 t00197)
(.stop 159 t00486 t00197)))
(.left true 52734375000000000000000000
(.left true 30517578125000000000000000
(.stop 999 t00487 t00197)
(.stop 479 t00488 t00197))
(.left true 83740234375000000000000000
(.stop 255 t00489 t00197)
(.stop 127 t00490 t00197)))))
(.left true 421875000000000000000000000
(.left false 625000000000000000000000000
(.left true 244140625000000000000000000
(.stop 95 t00491 t00197)
(.stop 47 t00492 t00197))
(.left true 244140625000000000000000000
(.stop 95 t00493 t00197)
(.stop 47 t00494 t00197)))
(.left false 625000000000000000000000000
(.stop 31 t00495 t00197)
(.stop 31 t00496 t00197))))
(.left false 875000000000000000000000000
(.left true 125000000000000000000000000
(.left true 15625000000000000000000000
(.stop 1199 t00497 t00197)
(.left true 52734375000000000000000000
(.left true 30517578125000000000000000
(.stop 479 t00498 t00197)
(.stop 319 t00499 t00197))
(.stop 255 t00500 t00197)))
(.left true 421875000000000000000000000
(.left true 244140625000000000000000000
(.stop 95 t00501 t00197)
(.stop 47 t00502 t00197))
(.stop 47 t00503 t00197)))
(.left true 125000000000000000000000000
(.left true 15625000000000000000000000
(.stop 1399 t00504 t00197)
(.left true 52734375000000000000000000
(.left false 937500000000000000000000000
(.stop 319 t00505 t00197)
(.stop 319 t00506 t00197))
(.left false 937500000000000000000000000
(.stop 159 t00507 t00197)
(.stop 159 t00508 t00197))))
(.left true 421875000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t00509 t00197)
(.left true 244140625000000000000000000
(.stop 95 t00510 t00197)
(.stop 47 t00511 t00197)))
(.left false 937500000000000000000000000
(.stop 31 t00512 t00197)
(.stop 47 t00513 t00197)))))))

theorem tree00_ok : Route.test 145 1599 68954349838773 tree00 x0 y0 = true := by
  decide +kernel

theorem proved (h : row ∈ solo) : Packed.Proved valid_unit valid_null
    (soloForm row h) 145 1599 row.intermediate := by
  intro i j hi hj
  have ha : i = false := hi.resolve_right (by norm_num [unitRange])
  have hb : j = false := hj.resolve_right (by norm_num [nullRange])
  subst i j
  exact Route.sound (gx_ok h) (gy_ok h) x0_ok y0_ok tree00_ok

end Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R000
