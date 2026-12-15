import Subthree.CheckedTree
import Subthree.Sides.Part152
import Subthree.Sides.Part153
import Subthree.Sides.Part154
import Subthree.Sides.Part155
import Subthree.Sides.Part156
import Subthree.Sides.Part157
import Subthree.Sides.Part158
import Subthree.Sides.Part159
import Subthree.Sides.Part160
import Subthree.Sides.Part161
import Subthree.Sides.Part162
import Subthree.Sides.Part163

/-! All 4417 leaves for one intermediate bound. -/
noncomputable section
namespace Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R028
open Curve Tables Kernel

set_option maxHeartbeats 1500000000
set_option maxRecDepth 100000

def row : PairRow := ⟨.b1,13,4,0,86676508,60993174665737⟩
theorem member : row ∈ pairs := by decide +kernel
def gx : Grid := ⟨260,92,0,0⟩
def gy : Grid := ⟨80,92,0,0⟩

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

def t12252 : Card gx false := ⟨Group152.side12252,Group152.side12252_sound⟩
def t12253 : Card gy true := ⟨Group152.side12253,Group152.side12253_sound⟩
def t12254 : Card gx false := ⟨Group152.side12254,Group152.side12254_sound⟩
def t12255 : Card gy true := ⟨Group152.side12255,Group152.side12255_sound⟩
def t12256 : Card gy true := ⟨Group152.side12256,Group152.side12256_sound⟩
def t12257 : Card gx false := ⟨Group152.side12257,Group152.side12257_sound⟩
def t12258 : Card gy true := ⟨Group152.side12258,Group152.side12258_sound⟩
def t12259 : Card gx false := ⟨Group152.side12259,Group152.side12259_sound⟩
def t12260 : Card gx false := ⟨Group152.side12260,Group152.side12260_sound⟩
def t12261 : Card gy true := ⟨Group152.side12261,Group152.side12261_sound⟩
def t12262 : Card gx false := ⟨Group152.side12262,Group152.side12262_sound⟩
def t12263 : Card gy true := ⟨Group152.side12263,Group152.side12263_sound⟩
def t12264 : Card gx false := ⟨Group152.side12264,Group152.side12264_sound⟩
def t12265 : Card gy true := ⟨Group152.side12265,Group152.side12265_sound⟩
def t12266 : Card gy true := ⟨Group152.side12266,Group152.side12266_sound⟩
def t12267 : Card gy true := ⟨Group152.side12267,Group152.side12267_sound⟩
def t12268 : Card gy true := ⟨Group152.side12268,Group152.side12268_sound⟩
def t12269 : Card gy true := ⟨Group152.side12269,Group152.side12269_sound⟩
def t12270 : Card gy true := ⟨Group152.side12270,Group152.side12270_sound⟩
def t12271 : Card gx false := ⟨Group152.side12271,Group152.side12271_sound⟩
def t12272 : Card gy true := ⟨Group152.side12272,Group152.side12272_sound⟩
def t12273 : Card gx false := ⟨Group152.side12273,Group152.side12273_sound⟩
def t12274 : Card gy true := ⟨Group152.side12274,Group152.side12274_sound⟩
def t12275 : Card gy true := ⟨Group152.side12275,Group152.side12275_sound⟩
def t12276 : Card gy true := ⟨Group152.side12276,Group152.side12276_sound⟩
def t12277 : Card gy true := ⟨Group152.side12277,Group152.side12277_sound⟩
def t12278 : Card gy true := ⟨Group152.side12278,Group152.side12278_sound⟩
def t12279 : Card gy true := ⟨Group152.side12279,Group152.side12279_sound⟩
def t12280 : Card gy true := ⟨Group152.side12280,Group152.side12280_sound⟩
def t12281 : Card gy true := ⟨Group152.side12281,Group152.side12281_sound⟩
def t12282 : Card gy true := ⟨Group152.side12282,Group152.side12282_sound⟩
def t12283 : Card gy true := ⟨Group152.side12283,Group152.side12283_sound⟩
def t12284 : Card gy true := ⟨Group152.side12284,Group152.side12284_sound⟩
def t12285 : Card gy true := ⟨Group152.side12285,Group152.side12285_sound⟩
def t12286 : Card gy true := ⟨Group152.side12286,Group152.side12286_sound⟩
def t12287 : Card gx false := ⟨Group152.side12287,Group152.side12287_sound⟩
def t12288 : Card gx false := ⟨Group152.side12288,Group152.side12288_sound⟩
def t12289 : Card gx false := ⟨Group152.side12289,Group152.side12289_sound⟩
def t12290 : Card gy true := ⟨Group152.side12290,Group152.side12290_sound⟩
def t12291 : Card gy true := ⟨Group152.side12291,Group152.side12291_sound⟩
def t12292 : Card gx false := ⟨Group152.side12292,Group152.side12292_sound⟩
def t12293 : Card gx false := ⟨Group152.side12293,Group152.side12293_sound⟩
def t12294 : Card gx false := ⟨Group152.side12294,Group152.side12294_sound⟩
def t12295 : Card gx false := ⟨Group152.side12295,Group152.side12295_sound⟩
def t12296 : Card gx false := ⟨Group152.side12296,Group152.side12296_sound⟩
def t12297 : Card gx false := ⟨Group152.side12297,Group152.side12297_sound⟩
def t12298 : Card gx false := ⟨Group152.side12298,Group152.side12298_sound⟩
def t12299 : Card gy true := ⟨Group152.side12299,Group152.side12299_sound⟩
def t12300 : Card gy true := ⟨Group152.side12300,Group152.side12300_sound⟩
def t12301 : Card gx false := ⟨Group152.side12301,Group152.side12301_sound⟩
def t12302 : Card gx false := ⟨Group152.side12302,Group152.side12302_sound⟩
def t12303 : Card gx false := ⟨Group152.side12303,Group152.side12303_sound⟩
def t12304 : Card gx false := ⟨Group152.side12304,Group152.side12304_sound⟩
def t12305 : Card gx false := ⟨Group152.side12305,Group152.side12305_sound⟩
def t12306 : Card gx false := ⟨Group152.side12306,Group152.side12306_sound⟩
def t12307 : Card gx false := ⟨Group152.side12307,Group152.side12307_sound⟩
def t12308 : Card gx false := ⟨Group152.side12308,Group152.side12308_sound⟩
def t12309 : Card gx false := ⟨Group152.side12309,Group152.side12309_sound⟩
def t12310 : Card gx false := ⟨Group152.side12310,Group152.side12310_sound⟩
def t12311 : Card gx false := ⟨Group153.side12311,Group153.side12311_sound⟩
def t12312 : Card gx false := ⟨Group153.side12312,Group153.side12312_sound⟩
def t12313 : Card gx false := ⟨Group153.side12313,Group153.side12313_sound⟩
def t12314 : Card gy true := ⟨Group153.side12314,Group153.side12314_sound⟩
def t12315 : Card gx false := ⟨Group153.side12315,Group153.side12315_sound⟩
def t12316 : Card gx false := ⟨Group153.side12316,Group153.side12316_sound⟩
def t12317 : Card gx false := ⟨Group153.side12317,Group153.side12317_sound⟩
def t12318 : Card gx false := ⟨Group153.side12318,Group153.side12318_sound⟩
def t12319 : Card gx false := ⟨Group153.side12319,Group153.side12319_sound⟩
def t12320 : Card gx false := ⟨Group153.side12320,Group153.side12320_sound⟩
def t12321 : Card gx false := ⟨Group153.side12321,Group153.side12321_sound⟩
def t12322 : Card gx false := ⟨Group153.side12322,Group153.side12322_sound⟩
def t12323 : Card gx false := ⟨Group153.side12323,Group153.side12323_sound⟩
def t12324 : Card gx false := ⟨Group153.side12324,Group153.side12324_sound⟩
def t12325 : Card gx false := ⟨Group153.side12325,Group153.side12325_sound⟩
def t12326 : Card gx false := ⟨Group153.side12326,Group153.side12326_sound⟩
def t12327 : Card gx false := ⟨Group153.side12327,Group153.side12327_sound⟩
def t12328 : Card gx false := ⟨Group153.side12328,Group153.side12328_sound⟩
def t12329 : Card gx false := ⟨Group153.side12329,Group153.side12329_sound⟩
def t12330 : Card gx false := ⟨Group153.side12330,Group153.side12330_sound⟩
def t12331 : Card gx false := ⟨Group153.side12331,Group153.side12331_sound⟩
def t12332 : Card gx false := ⟨Group153.side12332,Group153.side12332_sound⟩
def t12333 : Card gx false := ⟨Group153.side12333,Group153.side12333_sound⟩
def t12334 : Card gx false := ⟨Group153.side12334,Group153.side12334_sound⟩
def t12335 : Card gx false := ⟨Group153.side12335,Group153.side12335_sound⟩
def t12336 : Card gx false := ⟨Group153.side12336,Group153.side12336_sound⟩
def t12337 : Card gx false := ⟨Group153.side12337,Group153.side12337_sound⟩
def t12338 : Card gx false := ⟨Group153.side12338,Group153.side12338_sound⟩
def t12339 : Card gx false := ⟨Group153.side12339,Group153.side12339_sound⟩
def t12340 : Card gx false := ⟨Group153.side12340,Group153.side12340_sound⟩
def t12341 : Card gx false := ⟨Group153.side12341,Group153.side12341_sound⟩
def t12342 : Card gx false := ⟨Group153.side12342,Group153.side12342_sound⟩
def t12343 : Card gx false := ⟨Group153.side12343,Group153.side12343_sound⟩
def t12344 : Card gx false := ⟨Group153.side12344,Group153.side12344_sound⟩
def t12345 : Card gx false := ⟨Group153.side12345,Group153.side12345_sound⟩
def t12346 : Card gx false := ⟨Group153.side12346,Group153.side12346_sound⟩
def t12347 : Card gx false := ⟨Group153.side12347,Group153.side12347_sound⟩
def t12348 : Card gx false := ⟨Group153.side12348,Group153.side12348_sound⟩
def t12349 : Card gx false := ⟨Group153.side12349,Group153.side12349_sound⟩
def t12350 : Card gx false := ⟨Group153.side12350,Group153.side12350_sound⟩
def t12351 : Card gx false := ⟨Group153.side12351,Group153.side12351_sound⟩
def t12352 : Card gx false := ⟨Group153.side12352,Group153.side12352_sound⟩
def t12353 : Card gx false := ⟨Group153.side12353,Group153.side12353_sound⟩
def t12354 : Card gx false := ⟨Group153.side12354,Group153.side12354_sound⟩
def t12355 : Card gx false := ⟨Group153.side12355,Group153.side12355_sound⟩
def t12356 : Card gx false := ⟨Group153.side12356,Group153.side12356_sound⟩
def t12357 : Card gx false := ⟨Group153.side12357,Group153.side12357_sound⟩
def t12358 : Card gx false := ⟨Group153.side12358,Group153.side12358_sound⟩
def t12359 : Card gx false := ⟨Group153.side12359,Group153.side12359_sound⟩
def t12360 : Card gx false := ⟨Group153.side12360,Group153.side12360_sound⟩
def t12361 : Card gx false := ⟨Group153.side12361,Group153.side12361_sound⟩
def t12362 : Card gx false := ⟨Group153.side12362,Group153.side12362_sound⟩
def t12363 : Card gx false := ⟨Group153.side12363,Group153.side12363_sound⟩
def t12364 : Card gx false := ⟨Group153.side12364,Group153.side12364_sound⟩
def t12365 : Card gx false := ⟨Group153.side12365,Group153.side12365_sound⟩
def t12366 : Card gx false := ⟨Group153.side12366,Group153.side12366_sound⟩
def t12367 : Card gx false := ⟨Group153.side12367,Group153.side12367_sound⟩
def t12368 : Card gx false := ⟨Group153.side12368,Group153.side12368_sound⟩
def t12369 : Card gy true := ⟨Group153.side12369,Group153.side12369_sound⟩
def t12370 : Card gy true := ⟨Group153.side12370,Group153.side12370_sound⟩
def t12371 : Card gy true := ⟨Group153.side12371,Group153.side12371_sound⟩
def t12372 : Card gy true := ⟨Group153.side12372,Group153.side12372_sound⟩
def t12373 : Card gx false := ⟨Group153.side12373,Group153.side12373_sound⟩
def t12374 : Card gx false := ⟨Group153.side12374,Group153.side12374_sound⟩
def t12375 : Card gx false := ⟨Group153.side12375,Group153.side12375_sound⟩
def t12376 : Card gx false := ⟨Group153.side12376,Group153.side12376_sound⟩
def t12377 : Card gx false := ⟨Group153.side12377,Group153.side12377_sound⟩
def t12378 : Card gx false := ⟨Group153.side12378,Group153.side12378_sound⟩
def t12379 : Card gx false := ⟨Group153.side12379,Group153.side12379_sound⟩
def t12380 : Card gx false := ⟨Group153.side12380,Group153.side12380_sound⟩
def t12381 : Card gx false := ⟨Group153.side12381,Group153.side12381_sound⟩
def t12382 : Card gx false := ⟨Group153.side12382,Group153.side12382_sound⟩
def t12383 : Card gx false := ⟨Group153.side12383,Group153.side12383_sound⟩
def t12384 : Card gx false := ⟨Group153.side12384,Group153.side12384_sound⟩
def t12385 : Card gx false := ⟨Group153.side12385,Group153.side12385_sound⟩
def t12386 : Card gx false := ⟨Group153.side12386,Group153.side12386_sound⟩
def t12387 : Card gx false := ⟨Group153.side12387,Group153.side12387_sound⟩
def t12388 : Card gx false := ⟨Group153.side12388,Group153.side12388_sound⟩
def t12389 : Card gy true := ⟨Group153.side12389,Group153.side12389_sound⟩
def t12390 : Card gy true := ⟨Group153.side12390,Group153.side12390_sound⟩
def t12391 : Card gx false := ⟨Group153.side12391,Group153.side12391_sound⟩
def t12392 : Card gx false := ⟨Group153.side12392,Group153.side12392_sound⟩
def t12393 : Card gx false := ⟨Group153.side12393,Group153.side12393_sound⟩
def t12394 : Card gx false := ⟨Group153.side12394,Group153.side12394_sound⟩
def t12395 : Card gx false := ⟨Group153.side12395,Group153.side12395_sound⟩
def t12396 : Card gx false := ⟨Group153.side12396,Group153.side12396_sound⟩
def t12397 : Card gx false := ⟨Group153.side12397,Group153.side12397_sound⟩
def t12398 : Card gx false := ⟨Group153.side12398,Group153.side12398_sound⟩
def t12399 : Card gx false := ⟨Group153.side12399,Group153.side12399_sound⟩
def t12400 : Card gx false := ⟨Group153.side12400,Group153.side12400_sound⟩
def t12401 : Card gx false := ⟨Group153.side12401,Group153.side12401_sound⟩
def t12402 : Card gx false := ⟨Group153.side12402,Group153.side12402_sound⟩
def t12403 : Card gx false := ⟨Group153.side12403,Group153.side12403_sound⟩
def t12404 : Card gx false := ⟨Group153.side12404,Group153.side12404_sound⟩
def t12405 : Card gx false := ⟨Group153.side12405,Group153.side12405_sound⟩
def t12406 : Card gx false := ⟨Group153.side12406,Group153.side12406_sound⟩
def t12407 : Card gx false := ⟨Group153.side12407,Group153.side12407_sound⟩
def t12408 : Card gy true := ⟨Group154.side12408,Group154.side12408_sound⟩
def t12409 : Card gy true := ⟨Group154.side12409,Group154.side12409_sound⟩
def t12410 : Card gx false := ⟨Group154.side12410,Group154.side12410_sound⟩
def t12411 : Card gx false := ⟨Group154.side12411,Group154.side12411_sound⟩
def t12412 : Card gx false := ⟨Group154.side12412,Group154.side12412_sound⟩
def t12413 : Card gx false := ⟨Group154.side12413,Group154.side12413_sound⟩
def t12414 : Card gx false := ⟨Group154.side12414,Group154.side12414_sound⟩
def t12415 : Card gx false := ⟨Group154.side12415,Group154.side12415_sound⟩
def t12416 : Card gx false := ⟨Group154.side12416,Group154.side12416_sound⟩
def t12417 : Card gx false := ⟨Group154.side12417,Group154.side12417_sound⟩
def t12418 : Card gx false := ⟨Group154.side12418,Group154.side12418_sound⟩
def t12419 : Card gx false := ⟨Group154.side12419,Group154.side12419_sound⟩
def t12420 : Card gx false := ⟨Group154.side12420,Group154.side12420_sound⟩
def t12421 : Card gx false := ⟨Group154.side12421,Group154.side12421_sound⟩
def t12422 : Card gx false := ⟨Group154.side12422,Group154.side12422_sound⟩
def t12423 : Card gx false := ⟨Group154.side12423,Group154.side12423_sound⟩
def t12424 : Card gx false := ⟨Group154.side12424,Group154.side12424_sound⟩
def t12425 : Card gx false := ⟨Group154.side12425,Group154.side12425_sound⟩
def t12426 : Card gx false := ⟨Group154.side12426,Group154.side12426_sound⟩
def t12427 : Card gx false := ⟨Group154.side12427,Group154.side12427_sound⟩
def t12428 : Card gx false := ⟨Group154.side12428,Group154.side12428_sound⟩
def t12429 : Card gx false := ⟨Group154.side12429,Group154.side12429_sound⟩
def t12430 : Card gx false := ⟨Group154.side12430,Group154.side12430_sound⟩
def t12431 : Card gx false := ⟨Group154.side12431,Group154.side12431_sound⟩
def t12432 : Card gx false := ⟨Group154.side12432,Group154.side12432_sound⟩
def t12433 : Card gx false := ⟨Group154.side12433,Group154.side12433_sound⟩
def t12434 : Card gx false := ⟨Group154.side12434,Group154.side12434_sound⟩
def t12435 : Card gx false := ⟨Group154.side12435,Group154.side12435_sound⟩
def t12436 : Card gx false := ⟨Group154.side12436,Group154.side12436_sound⟩
def t12437 : Card gy true := ⟨Group154.side12437,Group154.side12437_sound⟩
def t12438 : Card gy true := ⟨Group154.side12438,Group154.side12438_sound⟩
def t12439 : Card gx false := ⟨Group154.side12439,Group154.side12439_sound⟩
def t12440 : Card gx false := ⟨Group154.side12440,Group154.side12440_sound⟩
def t12441 : Card gx false := ⟨Group154.side12441,Group154.side12441_sound⟩
def t12442 : Card gx false := ⟨Group154.side12442,Group154.side12442_sound⟩
def t12443 : Card gx false := ⟨Group154.side12443,Group154.side12443_sound⟩
def t12444 : Card gx false := ⟨Group154.side12444,Group154.side12444_sound⟩
def t12445 : Card gx false := ⟨Group154.side12445,Group154.side12445_sound⟩
def t12446 : Card gx false := ⟨Group154.side12446,Group154.side12446_sound⟩
def t12447 : Card gy true := ⟨Group154.side12447,Group154.side12447_sound⟩
def t12448 : Card gy true := ⟨Group154.side12448,Group154.side12448_sound⟩
def t12449 : Card gx false := ⟨Group154.side12449,Group154.side12449_sound⟩
def t12450 : Card gx false := ⟨Group154.side12450,Group154.side12450_sound⟩
def t12451 : Card gx false := ⟨Group154.side12451,Group154.side12451_sound⟩
def t12452 : Card gx false := ⟨Group154.side12452,Group154.side12452_sound⟩
def t12453 : Card gx false := ⟨Group154.side12453,Group154.side12453_sound⟩
def t12454 : Card gx false := ⟨Group154.side12454,Group154.side12454_sound⟩
def t12455 : Card gx false := ⟨Group154.side12455,Group154.side12455_sound⟩
def t12456 : Card gx false := ⟨Group154.side12456,Group154.side12456_sound⟩
def t12457 : Card gx false := ⟨Group154.side12457,Group154.side12457_sound⟩
def t12458 : Card gx false := ⟨Group154.side12458,Group154.side12458_sound⟩
def t12459 : Card gx false := ⟨Group154.side12459,Group154.side12459_sound⟩
def t12460 : Card gx false := ⟨Group154.side12460,Group154.side12460_sound⟩
def t12461 : Card gx false := ⟨Group154.side12461,Group154.side12461_sound⟩
def t12462 : Card gy true := ⟨Group154.side12462,Group154.side12462_sound⟩
def t12463 : Card gy true := ⟨Group154.side12463,Group154.side12463_sound⟩
def t12464 : Card gy true := ⟨Group154.side12464,Group154.side12464_sound⟩
def t12465 : Card gy true := ⟨Group154.side12465,Group154.side12465_sound⟩
def t12466 : Card gx false := ⟨Group154.side12466,Group154.side12466_sound⟩
def t12467 : Card gx false := ⟨Group155.side12467,Group155.side12467_sound⟩
def t12468 : Card gx false := ⟨Group155.side12468,Group155.side12468_sound⟩
def t12469 : Card gx false := ⟨Group155.side12469,Group155.side12469_sound⟩
def t12470 : Card gy true := ⟨Group155.side12470,Group155.side12470_sound⟩
def t12471 : Card gy true := ⟨Group155.side12471,Group155.side12471_sound⟩
def t12472 : Card gy true := ⟨Group155.side12472,Group155.side12472_sound⟩
def t12473 : Card gy true := ⟨Group155.side12473,Group155.side12473_sound⟩
def t12474 : Card gx false := ⟨Group155.side12474,Group155.side12474_sound⟩
def t12475 : Card gy true := ⟨Group155.side12475,Group155.side12475_sound⟩
def t12476 : Card gx false := ⟨Group155.side12476,Group155.side12476_sound⟩
def t12477 : Card gy true := ⟨Group155.side12477,Group155.side12477_sound⟩
def t12478 : Card gx false := ⟨Group155.side12478,Group155.side12478_sound⟩
def t12479 : Card gx false := ⟨Group155.side12479,Group155.side12479_sound⟩
def t12480 : Card gx false := ⟨Group155.side12480,Group155.side12480_sound⟩
def t12481 : Card gx false := ⟨Group155.side12481,Group155.side12481_sound⟩
def t12482 : Card gx false := ⟨Group155.side12482,Group155.side12482_sound⟩
def t12483 : Card gx false := ⟨Group155.side12483,Group155.side12483_sound⟩
def t12484 : Card gx false := ⟨Group155.side12484,Group155.side12484_sound⟩
def t12485 : Card gx false := ⟨Group155.side12485,Group155.side12485_sound⟩
def t12486 : Card gx false := ⟨Group155.side12486,Group155.side12486_sound⟩
def t12487 : Card gx false := ⟨Group155.side12487,Group155.side12487_sound⟩
def t12488 : Card gy true := ⟨Group155.side12488,Group155.side12488_sound⟩
def t12489 : Card gy true := ⟨Group155.side12489,Group155.side12489_sound⟩
def t12490 : Card gx false := ⟨Group155.side12490,Group155.side12490_sound⟩
def t12491 : Card gx false := ⟨Group155.side12491,Group155.side12491_sound⟩
def t12492 : Card gx false := ⟨Group155.side12492,Group155.side12492_sound⟩
def t12493 : Card gx false := ⟨Group155.side12493,Group155.side12493_sound⟩
def t12494 : Card gx false := ⟨Group155.side12494,Group155.side12494_sound⟩
def t12495 : Card gx false := ⟨Group155.side12495,Group155.side12495_sound⟩
def t12496 : Card gy true := ⟨Group155.side12496,Group155.side12496_sound⟩
def t12497 : Card gy true := ⟨Group155.side12497,Group155.side12497_sound⟩
def t12498 : Card gx false := ⟨Group155.side12498,Group155.side12498_sound⟩
def t12499 : Card gx false := ⟨Group155.side12499,Group155.side12499_sound⟩
def t12500 : Card gx false := ⟨Group155.side12500,Group155.side12500_sound⟩
def t12501 : Card gx false := ⟨Group155.side12501,Group155.side12501_sound⟩
def t12502 : Card gx false := ⟨Group155.side12502,Group155.side12502_sound⟩
def t12503 : Card gx false := ⟨Group155.side12503,Group155.side12503_sound⟩
def t12504 : Card gx false := ⟨Group155.side12504,Group155.side12504_sound⟩
def t12505 : Card gx false := ⟨Group155.side12505,Group155.side12505_sound⟩
def t12506 : Card gx false := ⟨Group155.side12506,Group155.side12506_sound⟩
def t12507 : Card gy true := ⟨Group155.side12507,Group155.side12507_sound⟩
def t12508 : Card gy true := ⟨Group155.side12508,Group155.side12508_sound⟩
def t12509 : Card gx false := ⟨Group155.side12509,Group155.side12509_sound⟩
def t12510 : Card gx false := ⟨Group155.side12510,Group155.side12510_sound⟩
def t12511 : Card gx false := ⟨Group155.side12511,Group155.side12511_sound⟩
def t12512 : Card gx false := ⟨Group156.side12512,Group156.side12512_sound⟩
def t12513 : Card gy true := ⟨Group156.side12513,Group156.side12513_sound⟩
def t12514 : Card gy true := ⟨Group156.side12514,Group156.side12514_sound⟩
def t12515 : Card gy true := ⟨Group156.side12515,Group156.side12515_sound⟩
def t12516 : Card gy true := ⟨Group156.side12516,Group156.side12516_sound⟩
def t12517 : Card gy true := ⟨Group156.side12517,Group156.side12517_sound⟩
def t12518 : Card gy true := ⟨Group156.side12518,Group156.side12518_sound⟩
def t12519 : Card gy true := ⟨Group156.side12519,Group156.side12519_sound⟩
def t12520 : Card gy true := ⟨Group156.side12520,Group156.side12520_sound⟩
def t12521 : Card gx false := ⟨Group156.side12521,Group156.side12521_sound⟩
def t12522 : Card gx false := ⟨Group156.side12522,Group156.side12522_sound⟩
def t12523 : Card gx false := ⟨Group156.side12523,Group156.side12523_sound⟩
def t12524 : Card gx false := ⟨Group156.side12524,Group156.side12524_sound⟩
def t12525 : Card gx false := ⟨Group156.side12525,Group156.side12525_sound⟩
def t12526 : Card gx false := ⟨Group156.side12526,Group156.side12526_sound⟩
def t12527 : Card gx false := ⟨Group156.side12527,Group156.side12527_sound⟩
def t12528 : Card gx false := ⟨Group156.side12528,Group156.side12528_sound⟩
def t12529 : Card gx false := ⟨Group156.side12529,Group156.side12529_sound⟩
def t12530 : Card gx false := ⟨Group156.side12530,Group156.side12530_sound⟩
def t12531 : Card gx false := ⟨Group156.side12531,Group156.side12531_sound⟩
def t12532 : Card gx false := ⟨Group156.side12532,Group156.side12532_sound⟩
def t12533 : Card gx false := ⟨Group156.side12533,Group156.side12533_sound⟩
def t12534 : Card gy true := ⟨Group156.side12534,Group156.side12534_sound⟩
def t12535 : Card gy true := ⟨Group156.side12535,Group156.side12535_sound⟩
def t12536 : Card gy true := ⟨Group156.side12536,Group156.side12536_sound⟩
def t12537 : Card gy true := ⟨Group156.side12537,Group156.side12537_sound⟩
def t12538 : Card gx false := ⟨Group156.side12538,Group156.side12538_sound⟩
def t12539 : Card gx false := ⟨Group156.side12539,Group156.side12539_sound⟩
def t12540 : Card gx false := ⟨Group156.side12540,Group156.side12540_sound⟩
def t12541 : Card gx false := ⟨Group156.side12541,Group156.side12541_sound⟩
def t12542 : Card gx false := ⟨Group156.side12542,Group156.side12542_sound⟩
def t12543 : Card gx false := ⟨Group156.side12543,Group156.side12543_sound⟩
def t12544 : Card gx false := ⟨Group156.side12544,Group156.side12544_sound⟩
def t12545 : Card gy true := ⟨Group156.side12545,Group156.side12545_sound⟩
def t12546 : Card gy true := ⟨Group156.side12546,Group156.side12546_sound⟩
def t12547 : Card gx false := ⟨Group156.side12547,Group156.side12547_sound⟩
def t12548 : Card gx false := ⟨Group156.side12548,Group156.side12548_sound⟩
def t12549 : Card gx false := ⟨Group156.side12549,Group156.side12549_sound⟩
def t12550 : Card gx false := ⟨Group156.side12550,Group156.side12550_sound⟩
def t12551 : Card gy true := ⟨Group156.side12551,Group156.side12551_sound⟩
def t12552 : Card gy true := ⟨Group156.side12552,Group156.side12552_sound⟩
def t12553 : Card gx false := ⟨Group156.side12553,Group156.side12553_sound⟩
def t12554 : Card gx false := ⟨Group156.side12554,Group156.side12554_sound⟩
def t12555 : Card gx false := ⟨Group156.side12555,Group156.side12555_sound⟩
def t12556 : Card gx false := ⟨Group156.side12556,Group156.side12556_sound⟩
def t12557 : Card gx false := ⟨Group157.side12557,Group157.side12557_sound⟩
def t12558 : Card gx false := ⟨Group157.side12558,Group157.side12558_sound⟩
def t12559 : Card gx false := ⟨Group157.side12559,Group157.side12559_sound⟩
def t12560 : Card gx false := ⟨Group157.side12560,Group157.side12560_sound⟩
def t12561 : Card gx false := ⟨Group157.side12561,Group157.side12561_sound⟩
def t12562 : Card gx false := ⟨Group157.side12562,Group157.side12562_sound⟩
def t12563 : Card gx false := ⟨Group157.side12563,Group157.side12563_sound⟩
def t12564 : Card gx false := ⟨Group157.side12564,Group157.side12564_sound⟩
def t12565 : Card gx false := ⟨Group157.side12565,Group157.side12565_sound⟩
def t12566 : Card gx false := ⟨Group157.side12566,Group157.side12566_sound⟩
def t12567 : Card gx false := ⟨Group157.side12567,Group157.side12567_sound⟩
def t12568 : Card gx false := ⟨Group157.side12568,Group157.side12568_sound⟩
def t12569 : Card gx false := ⟨Group157.side12569,Group157.side12569_sound⟩
def t12570 : Card gx false := ⟨Group157.side12570,Group157.side12570_sound⟩
def t12571 : Card gx false := ⟨Group157.side12571,Group157.side12571_sound⟩
def t12572 : Card gy true := ⟨Group157.side12572,Group157.side12572_sound⟩
def t12573 : Card gy true := ⟨Group157.side12573,Group157.side12573_sound⟩
def t12574 : Card gy true := ⟨Group157.side12574,Group157.side12574_sound⟩
def t12575 : Card gx false := ⟨Group157.side12575,Group157.side12575_sound⟩
def t12576 : Card gy true := ⟨Group157.side12576,Group157.side12576_sound⟩
def t12577 : Card gx false := ⟨Group157.side12577,Group157.side12577_sound⟩
def t12578 : Card gx false := ⟨Group157.side12578,Group157.side12578_sound⟩
def t12579 : Card gx false := ⟨Group157.side12579,Group157.side12579_sound⟩
def t12580 : Card gx false := ⟨Group157.side12580,Group157.side12580_sound⟩
def t12581 : Card gx false := ⟨Group157.side12581,Group157.side12581_sound⟩
def t12582 : Card gx false := ⟨Group157.side12582,Group157.side12582_sound⟩
def t12583 : Card gx false := ⟨Group157.side12583,Group157.side12583_sound⟩
def t12584 : Card gy true := ⟨Group157.side12584,Group157.side12584_sound⟩
def t12585 : Card gy true := ⟨Group157.side12585,Group157.side12585_sound⟩
def t12586 : Card gx false := ⟨Group157.side12586,Group157.side12586_sound⟩
def t12587 : Card gx false := ⟨Group157.side12587,Group157.side12587_sound⟩
def t12588 : Card gy true := ⟨Group157.side12588,Group157.side12588_sound⟩
def t12589 : Card gy true := ⟨Group157.side12589,Group157.side12589_sound⟩
def t12590 : Card gx false := ⟨Group157.side12590,Group157.side12590_sound⟩
def t12591 : Card gx false := ⟨Group157.side12591,Group157.side12591_sound⟩
def t12592 : Card gx false := ⟨Group157.side12592,Group157.side12592_sound⟩
def t12593 : Card gx false := ⟨Group157.side12593,Group157.side12593_sound⟩
def t12594 : Card gx false := ⟨Group157.side12594,Group157.side12594_sound⟩
def t12595 : Card gx false := ⟨Group157.side12595,Group157.side12595_sound⟩
def t12596 : Card gx false := ⟨Group158.side12596,Group158.side12596_sound⟩
def t12597 : Card gx false := ⟨Group158.side12597,Group158.side12597_sound⟩
def t12598 : Card gx false := ⟨Group158.side12598,Group158.side12598_sound⟩
def t12599 : Card gx false := ⟨Group158.side12599,Group158.side12599_sound⟩
def t12600 : Card gx false := ⟨Group158.side12600,Group158.side12600_sound⟩
def t12601 : Card gx false := ⟨Group158.side12601,Group158.side12601_sound⟩
def t12602 : Card gx false := ⟨Group158.side12602,Group158.side12602_sound⟩
def t12603 : Card gx false := ⟨Group158.side12603,Group158.side12603_sound⟩
def t12604 : Card gx false := ⟨Group158.side12604,Group158.side12604_sound⟩
def t12605 : Card gx false := ⟨Group158.side12605,Group158.side12605_sound⟩
def t12606 : Card gx false := ⟨Group158.side12606,Group158.side12606_sound⟩
def t12607 : Card gx false := ⟨Group158.side12607,Group158.side12607_sound⟩
def t12608 : Card gx false := ⟨Group158.side12608,Group158.side12608_sound⟩
def t12609 : Card gx false := ⟨Group158.side12609,Group158.side12609_sound⟩
def t12610 : Card gx false := ⟨Group158.side12610,Group158.side12610_sound⟩
def t12611 : Card gx false := ⟨Group158.side12611,Group158.side12611_sound⟩
def t12612 : Card gx false := ⟨Group158.side12612,Group158.side12612_sound⟩
def t12613 : Card gy true := ⟨Group158.side12613,Group158.side12613_sound⟩
def t12614 : Card gy true := ⟨Group158.side12614,Group158.side12614_sound⟩
def t12615 : Card gy true := ⟨Group158.side12615,Group158.side12615_sound⟩
def t12616 : Card gy true := ⟨Group158.side12616,Group158.side12616_sound⟩
def t12617 : Card gx false := ⟨Group158.side12617,Group158.side12617_sound⟩
def t12618 : Card gx false := ⟨Group158.side12618,Group158.side12618_sound⟩
def t12619 : Card gx false := ⟨Group158.side12619,Group158.side12619_sound⟩
def t12620 : Card gx false := ⟨Group158.side12620,Group158.side12620_sound⟩
def t12621 : Card gx false := ⟨Group158.side12621,Group158.side12621_sound⟩
def t12622 : Card gx false := ⟨Group158.side12622,Group158.side12622_sound⟩
def t12623 : Card gx false := ⟨Group158.side12623,Group158.side12623_sound⟩
def t12624 : Card gx false := ⟨Group158.side12624,Group158.side12624_sound⟩
def t12625 : Card gy true := ⟨Group158.side12625,Group158.side12625_sound⟩
def t12626 : Card gy true := ⟨Group158.side12626,Group158.side12626_sound⟩
def t12627 : Card gy true := ⟨Group158.side12627,Group158.side12627_sound⟩
def t12628 : Card gy true := ⟨Group158.side12628,Group158.side12628_sound⟩
def t12629 : Card gx false := ⟨Group158.side12629,Group158.side12629_sound⟩
def t12630 : Card gx false := ⟨Group158.side12630,Group158.side12630_sound⟩
def t12631 : Card gx false := ⟨Group158.side12631,Group158.side12631_sound⟩
def t12632 : Card gx false := ⟨Group158.side12632,Group158.side12632_sound⟩
def t12633 : Card gx false := ⟨Group158.side12633,Group158.side12633_sound⟩
def t12634 : Card gx false := ⟨Group158.side12634,Group158.side12634_sound⟩
def t12635 : Card gx false := ⟨Group158.side12635,Group158.side12635_sound⟩
def t12636 : Card gx false := ⟨Group158.side12636,Group158.side12636_sound⟩
def t12637 : Card gx false := ⟨Group158.side12637,Group158.side12637_sound⟩
def t12638 : Card gx false := ⟨Group158.side12638,Group158.side12638_sound⟩
def t12639 : Card gx false := ⟨Group158.side12639,Group158.side12639_sound⟩
def t12640 : Card gx false := ⟨Group158.side12640,Group158.side12640_sound⟩
def t12641 : Card gx false := ⟨Group158.side12641,Group158.side12641_sound⟩
def t12642 : Card gx false := ⟨Group158.side12642,Group158.side12642_sound⟩
def t12643 : Card gx false := ⟨Group158.side12643,Group158.side12643_sound⟩
def t12644 : Card gx false := ⟨Group158.side12644,Group158.side12644_sound⟩
def t12645 : Card gx false := ⟨Group158.side12645,Group158.side12645_sound⟩
def t12646 : Card gx false := ⟨Group158.side12646,Group158.side12646_sound⟩
def t12647 : Card gx false := ⟨Group158.side12647,Group158.side12647_sound⟩
def t12648 : Card gx false := ⟨Group158.side12648,Group158.side12648_sound⟩
def t12649 : Card gx false := ⟨Group158.side12649,Group158.side12649_sound⟩
def t12650 : Card gx false := ⟨Group158.side12650,Group158.side12650_sound⟩
def t12651 : Card gx false := ⟨Group158.side12651,Group158.side12651_sound⟩
def t12652 : Card gx false := ⟨Group158.side12652,Group158.side12652_sound⟩
def t12653 : Card gx false := ⟨Group158.side12653,Group158.side12653_sound⟩
def t12654 : Card gx false := ⟨Group158.side12654,Group158.side12654_sound⟩
def t12655 : Card gx false := ⟨Group158.side12655,Group158.side12655_sound⟩
def t12656 : Card gx false := ⟨Group158.side12656,Group158.side12656_sound⟩
def t12657 : Card gx false := ⟨Group158.side12657,Group158.side12657_sound⟩
def t12658 : Card gx false := ⟨Group158.side12658,Group158.side12658_sound⟩
def t12659 : Card gx false := ⟨Group158.side12659,Group158.side12659_sound⟩
def t12660 : Card gx false := ⟨Group158.side12660,Group158.side12660_sound⟩
def t12661 : Card gx false := ⟨Group158.side12661,Group158.side12661_sound⟩
def t12662 : Card gx false := ⟨Group158.side12662,Group158.side12662_sound⟩
def t12663 : Card gx false := ⟨Group158.side12663,Group158.side12663_sound⟩
def t12664 : Card gx false := ⟨Group158.side12664,Group158.side12664_sound⟩
def t12665 : Card gx false := ⟨Group158.side12665,Group158.side12665_sound⟩
def t12666 : Card gx false := ⟨Group158.side12666,Group158.side12666_sound⟩
def t12667 : Card gx false := ⟨Group158.side12667,Group158.side12667_sound⟩
def t12668 : Card gx false := ⟨Group158.side12668,Group158.side12668_sound⟩
def t12669 : Card gx false := ⟨Group158.side12669,Group158.side12669_sound⟩
def t12670 : Card gy true := ⟨Group158.side12670,Group158.side12670_sound⟩
def t12671 : Card gy true := ⟨Group158.side12671,Group158.side12671_sound⟩
def t12672 : Card gx false := ⟨Group158.side12672,Group158.side12672_sound⟩
def t12673 : Card gx false := ⟨Group158.side12673,Group158.side12673_sound⟩
def t12674 : Card gx false := ⟨Group158.side12674,Group158.side12674_sound⟩
def t12675 : Card gx false := ⟨Group158.side12675,Group158.side12675_sound⟩
def t12676 : Card gx false := ⟨Group158.side12676,Group158.side12676_sound⟩
def t12677 : Card gx false := ⟨Group158.side12677,Group158.side12677_sound⟩
def t12678 : Card gx false := ⟨Group158.side12678,Group158.side12678_sound⟩
def t12679 : Card gx false := ⟨Group158.side12679,Group158.side12679_sound⟩
def t12680 : Card gx false := ⟨Group159.side12680,Group159.side12680_sound⟩
def t12681 : Card gx false := ⟨Group159.side12681,Group159.side12681_sound⟩
def t12682 : Card gx false := ⟨Group159.side12682,Group159.side12682_sound⟩
def t12683 : Card gx false := ⟨Group159.side12683,Group159.side12683_sound⟩
def t12684 : Card gx false := ⟨Group159.side12684,Group159.side12684_sound⟩
def t12685 : Card gx false := ⟨Group159.side12685,Group159.side12685_sound⟩
def t12686 : Card gx false := ⟨Group159.side12686,Group159.side12686_sound⟩
def t12687 : Card gx false := ⟨Group159.side12687,Group159.side12687_sound⟩
def t12688 : Card gy true := ⟨Group159.side12688,Group159.side12688_sound⟩
def t12689 : Card gx false := ⟨Group159.side12689,Group159.side12689_sound⟩
def t12690 : Card gx false := ⟨Group159.side12690,Group159.side12690_sound⟩
def t12691 : Card gx false := ⟨Group159.side12691,Group159.side12691_sound⟩
def t12692 : Card gx false := ⟨Group159.side12692,Group159.side12692_sound⟩
def t12693 : Card gx false := ⟨Group159.side12693,Group159.side12693_sound⟩
def t12694 : Card gy true := ⟨Group159.side12694,Group159.side12694_sound⟩
def t12695 : Card gy true := ⟨Group159.side12695,Group159.side12695_sound⟩
def t12696 : Card gy true := ⟨Group159.side12696,Group159.side12696_sound⟩
def t12697 : Card gx false := ⟨Group159.side12697,Group159.side12697_sound⟩
def t12698 : Card gx false := ⟨Group159.side12698,Group159.side12698_sound⟩
def t12699 : Card gy true := ⟨Group159.side12699,Group159.side12699_sound⟩
def t12700 : Card gy true := ⟨Group159.side12700,Group159.side12700_sound⟩
def t12701 : Card gy true := ⟨Group159.side12701,Group159.side12701_sound⟩
def t12702 : Card gy true := ⟨Group159.side12702,Group159.side12702_sound⟩
def t12703 : Card gx false := ⟨Group159.side12703,Group159.side12703_sound⟩
def t12704 : Card gx false := ⟨Group159.side12704,Group159.side12704_sound⟩
def t12705 : Card gx false := ⟨Group159.side12705,Group159.side12705_sound⟩
def t12706 : Card gx false := ⟨Group159.side12706,Group159.side12706_sound⟩
def t12707 : Card gx false := ⟨Group159.side12707,Group159.side12707_sound⟩
def t12708 : Card gx false := ⟨Group159.side12708,Group159.side12708_sound⟩
def t12709 : Card gx false := ⟨Group159.side12709,Group159.side12709_sound⟩
def t12710 : Card gx false := ⟨Group159.side12710,Group159.side12710_sound⟩
def t12711 : Card gx false := ⟨Group159.side12711,Group159.side12711_sound⟩
def t12712 : Card gx false := ⟨Group159.side12712,Group159.side12712_sound⟩
def t12713 : Card gx false := ⟨Group159.side12713,Group159.side12713_sound⟩
def t12714 : Card gx false := ⟨Group159.side12714,Group159.side12714_sound⟩
def t12715 : Card gx false := ⟨Group159.side12715,Group159.side12715_sound⟩
def t12716 : Card gx false := ⟨Group159.side12716,Group159.side12716_sound⟩
def t12717 : Card gx false := ⟨Group159.side12717,Group159.side12717_sound⟩
def t12718 : Card gx false := ⟨Group159.side12718,Group159.side12718_sound⟩
def t12719 : Card gx false := ⟨Group159.side12719,Group159.side12719_sound⟩
def t12720 : Card gx false := ⟨Group159.side12720,Group159.side12720_sound⟩
def t12721 : Card gy true := ⟨Group159.side12721,Group159.side12721_sound⟩
def t12722 : Card gy true := ⟨Group159.side12722,Group159.side12722_sound⟩
def t12723 : Card gy true := ⟨Group159.side12723,Group159.side12723_sound⟩
def t12724 : Card gy true := ⟨Group159.side12724,Group159.side12724_sound⟩
def t12725 : Card gx false := ⟨Group159.side12725,Group159.side12725_sound⟩
def t12726 : Card gx false := ⟨Group159.side12726,Group159.side12726_sound⟩
def t12727 : Card gx false := ⟨Group159.side12727,Group159.side12727_sound⟩
def t12728 : Card gx false := ⟨Group159.side12728,Group159.side12728_sound⟩
def t12729 : Card gx false := ⟨Group159.side12729,Group159.side12729_sound⟩
def t12730 : Card gx false := ⟨Group159.side12730,Group159.side12730_sound⟩
def t12731 : Card gx false := ⟨Group159.side12731,Group159.side12731_sound⟩
def t12732 : Card gx false := ⟨Group159.side12732,Group159.side12732_sound⟩
def t12733 : Card gx false := ⟨Group159.side12733,Group159.side12733_sound⟩
def t12734 : Card gx false := ⟨Group159.side12734,Group159.side12734_sound⟩
def t12735 : Card gx false := ⟨Group159.side12735,Group159.side12735_sound⟩
def t12736 : Card gx false := ⟨Group159.side12736,Group159.side12736_sound⟩
def t12737 : Card gx false := ⟨Group159.side12737,Group159.side12737_sound⟩
def t12738 : Card gx false := ⟨Group159.side12738,Group159.side12738_sound⟩
def t12739 : Card gx false := ⟨Group159.side12739,Group159.side12739_sound⟩
def t12740 : Card gx false := ⟨Group159.side12740,Group159.side12740_sound⟩
def t12741 : Card gx false := ⟨Group159.side12741,Group159.side12741_sound⟩
def t12742 : Card gy true := ⟨Group159.side12742,Group159.side12742_sound⟩
def t12743 : Card gy true := ⟨Group159.side12743,Group159.side12743_sound⟩
def t12744 : Card gx false := ⟨Group159.side12744,Group159.side12744_sound⟩
def t12745 : Card gx false := ⟨Group159.side12745,Group159.side12745_sound⟩
def t12746 : Card gx false := ⟨Group159.side12746,Group159.side12746_sound⟩
def t12747 : Card gx false := ⟨Group159.side12747,Group159.side12747_sound⟩
def t12748 : Card gx false := ⟨Group159.side12748,Group159.side12748_sound⟩
def t12749 : Card gx false := ⟨Group159.side12749,Group159.side12749_sound⟩
def t12750 : Card gy true := ⟨Group159.side12750,Group159.side12750_sound⟩
def t12751 : Card gx false := ⟨Group159.side12751,Group159.side12751_sound⟩
def t12752 : Card gx false := ⟨Group159.side12752,Group159.side12752_sound⟩
def t12753 : Card gx false := ⟨Group159.side12753,Group159.side12753_sound⟩
def t12754 : Card gx false := ⟨Group159.side12754,Group159.side12754_sound⟩
def t12755 : Card gy true := ⟨Group159.side12755,Group159.side12755_sound⟩
def t12756 : Card gy true := ⟨Group159.side12756,Group159.side12756_sound⟩
def t12757 : Card gy true := ⟨Group159.side12757,Group159.side12757_sound⟩
def t12758 : Card gy true := ⟨Group159.side12758,Group159.side12758_sound⟩
def t12759 : Card gx false := ⟨Group159.side12759,Group159.side12759_sound⟩
def t12760 : Card gx false := ⟨Group159.side12760,Group159.side12760_sound⟩
def t12761 : Card gx false := ⟨Group159.side12761,Group159.side12761_sound⟩
def t12762 : Card gx false := ⟨Group159.side12762,Group159.side12762_sound⟩
def t12763 : Card gy true := ⟨Group159.side12763,Group159.side12763_sound⟩
def t12764 : Card gy true := ⟨Group159.side12764,Group159.side12764_sound⟩
def t12765 : Card gx false := ⟨Group159.side12765,Group159.side12765_sound⟩
def t12766 : Card gx false := ⟨Group159.side12766,Group159.side12766_sound⟩
def t12767 : Card gx false := ⟨Group159.side12767,Group159.side12767_sound⟩
def t12768 : Card gx false := ⟨Group159.side12768,Group159.side12768_sound⟩
def t12769 : Card gy true := ⟨Group159.side12769,Group159.side12769_sound⟩
def t12770 : Card gy true := ⟨Group160.side12770,Group160.side12770_sound⟩
def t12771 : Card gy true := ⟨Group160.side12771,Group160.side12771_sound⟩
def t12772 : Card gx false := ⟨Group160.side12772,Group160.side12772_sound⟩
def t12773 : Card gx false := ⟨Group160.side12773,Group160.side12773_sound⟩
def t12774 : Card gx false := ⟨Group160.side12774,Group160.side12774_sound⟩
def t12775 : Card gx false := ⟨Group160.side12775,Group160.side12775_sound⟩
def t12776 : Card gx false := ⟨Group160.side12776,Group160.side12776_sound⟩
def t12777 : Card gx false := ⟨Group160.side12777,Group160.side12777_sound⟩
def t12778 : Card gx false := ⟨Group160.side12778,Group160.side12778_sound⟩
def t12779 : Card gx false := ⟨Group160.side12779,Group160.side12779_sound⟩
def t12780 : Card gx false := ⟨Group160.side12780,Group160.side12780_sound⟩
def t12781 : Card gx false := ⟨Group160.side12781,Group160.side12781_sound⟩
def t12782 : Card gx false := ⟨Group160.side12782,Group160.side12782_sound⟩
def t12783 : Card gx false := ⟨Group160.side12783,Group160.side12783_sound⟩
def t12784 : Card gy true := ⟨Group160.side12784,Group160.side12784_sound⟩
def t12785 : Card gy true := ⟨Group160.side12785,Group160.side12785_sound⟩
def t12786 : Card gx false := ⟨Group160.side12786,Group160.side12786_sound⟩
def t12787 : Card gx false := ⟨Group160.side12787,Group160.side12787_sound⟩
def t12788 : Card gx false := ⟨Group160.side12788,Group160.side12788_sound⟩
def t12789 : Card gx false := ⟨Group160.side12789,Group160.side12789_sound⟩
def t12790 : Card gx false := ⟨Group160.side12790,Group160.side12790_sound⟩
def t12791 : Card gx false := ⟨Group160.side12791,Group160.side12791_sound⟩
def t12792 : Card gx false := ⟨Group160.side12792,Group160.side12792_sound⟩
def t12793 : Card gx false := ⟨Group160.side12793,Group160.side12793_sound⟩
def t12794 : Card gx false := ⟨Group160.side12794,Group160.side12794_sound⟩
def t12795 : Card gx false := ⟨Group160.side12795,Group160.side12795_sound⟩
def t12796 : Card gx false := ⟨Group160.side12796,Group160.side12796_sound⟩
def t12797 : Card gx false := ⟨Group160.side12797,Group160.side12797_sound⟩
def t12798 : Card gy true := ⟨Group160.side12798,Group160.side12798_sound⟩
def t12799 : Card gx false := ⟨Group160.side12799,Group160.side12799_sound⟩
def t12800 : Card gx false := ⟨Group160.side12800,Group160.side12800_sound⟩
def t12801 : Card gx false := ⟨Group160.side12801,Group160.side12801_sound⟩
def t12802 : Card gx false := ⟨Group160.side12802,Group160.side12802_sound⟩
def t12803 : Card gx false := ⟨Group160.side12803,Group160.side12803_sound⟩
def t12804 : Card gx false := ⟨Group160.side12804,Group160.side12804_sound⟩
def t12805 : Card gx false := ⟨Group160.side12805,Group160.side12805_sound⟩
def t12806 : Card gx false := ⟨Group160.side12806,Group160.side12806_sound⟩
def t12807 : Card gx false := ⟨Group160.side12807,Group160.side12807_sound⟩
def t12808 : Card gx false := ⟨Group160.side12808,Group160.side12808_sound⟩
def t12809 : Card gx false := ⟨Group160.side12809,Group160.side12809_sound⟩
def t12810 : Card gx false := ⟨Group160.side12810,Group160.side12810_sound⟩
def t12811 : Card gx false := ⟨Group160.side12811,Group160.side12811_sound⟩
def t12812 : Card gx false := ⟨Group160.side12812,Group160.side12812_sound⟩
def t12813 : Card gx false := ⟨Group160.side12813,Group160.side12813_sound⟩
def t12814 : Card gx false := ⟨Group160.side12814,Group160.side12814_sound⟩
def t12815 : Card gx false := ⟨Group160.side12815,Group160.side12815_sound⟩
def t12816 : Card gx false := ⟨Group160.side12816,Group160.side12816_sound⟩
def t12817 : Card gx false := ⟨Group160.side12817,Group160.side12817_sound⟩
def t12818 : Card gx false := ⟨Group160.side12818,Group160.side12818_sound⟩
def t12819 : Card gx false := ⟨Group160.side12819,Group160.side12819_sound⟩
def t12820 : Card gx false := ⟨Group160.side12820,Group160.side12820_sound⟩
def t12821 : Card gx false := ⟨Group160.side12821,Group160.side12821_sound⟩
def t12822 : Card gx false := ⟨Group160.side12822,Group160.side12822_sound⟩
def t12823 : Card gx false := ⟨Group160.side12823,Group160.side12823_sound⟩
def t12824 : Card gx false := ⟨Group160.side12824,Group160.side12824_sound⟩
def t12825 : Card gx false := ⟨Group160.side12825,Group160.side12825_sound⟩
def t12826 : Card gx false := ⟨Group160.side12826,Group160.side12826_sound⟩
def t12827 : Card gx false := ⟨Group160.side12827,Group160.side12827_sound⟩
def t12828 : Card gx false := ⟨Group160.side12828,Group160.side12828_sound⟩
def t12829 : Card gx false := ⟨Group160.side12829,Group160.side12829_sound⟩
def t12830 : Card gx false := ⟨Group160.side12830,Group160.side12830_sound⟩
def t12831 : Card gx false := ⟨Group160.side12831,Group160.side12831_sound⟩
def t12832 : Card gx false := ⟨Group160.side12832,Group160.side12832_sound⟩
def t12833 : Card gx false := ⟨Group160.side12833,Group160.side12833_sound⟩
def t12834 : Card gx false := ⟨Group160.side12834,Group160.side12834_sound⟩
def t12835 : Card gy true := ⟨Group160.side12835,Group160.side12835_sound⟩
def t12836 : Card gy true := ⟨Group160.side12836,Group160.side12836_sound⟩
def t12837 : Card gx false := ⟨Group161.side12837,Group161.side12837_sound⟩
def t12838 : Card gx false := ⟨Group161.side12838,Group161.side12838_sound⟩
def t12839 : Card gx false := ⟨Group161.side12839,Group161.side12839_sound⟩
def t12840 : Card gx false := ⟨Group161.side12840,Group161.side12840_sound⟩
def t12841 : Card gx false := ⟨Group161.side12841,Group161.side12841_sound⟩
def t12842 : Card gx false := ⟨Group161.side12842,Group161.side12842_sound⟩
def t12843 : Card gy true := ⟨Group161.side12843,Group161.side12843_sound⟩
def t12844 : Card gy true := ⟨Group161.side12844,Group161.side12844_sound⟩
def t12845 : Card gy true := ⟨Group161.side12845,Group161.side12845_sound⟩
def t12846 : Card gy true := ⟨Group161.side12846,Group161.side12846_sound⟩
def t12847 : Card gx false := ⟨Group161.side12847,Group161.side12847_sound⟩
def t12848 : Card gx false := ⟨Group161.side12848,Group161.side12848_sound⟩
def t12849 : Card gx false := ⟨Group161.side12849,Group161.side12849_sound⟩
def t12850 : Card gx false := ⟨Group161.side12850,Group161.side12850_sound⟩
def t12851 : Card gx false := ⟨Group161.side12851,Group161.side12851_sound⟩
def t12852 : Card gx false := ⟨Group161.side12852,Group161.side12852_sound⟩
def t12853 : Card gx false := ⟨Group161.side12853,Group161.side12853_sound⟩
def t12854 : Card gx false := ⟨Group161.side12854,Group161.side12854_sound⟩
def t12855 : Card gx false := ⟨Group161.side12855,Group161.side12855_sound⟩
def t12856 : Card gx false := ⟨Group161.side12856,Group161.side12856_sound⟩
def t12857 : Card gx false := ⟨Group161.side12857,Group161.side12857_sound⟩
def t12858 : Card gx false := ⟨Group161.side12858,Group161.side12858_sound⟩
def t12859 : Card gx false := ⟨Group161.side12859,Group161.side12859_sound⟩
def t12860 : Card gx false := ⟨Group161.side12860,Group161.side12860_sound⟩
def t12861 : Card gx false := ⟨Group161.side12861,Group161.side12861_sound⟩
def t12862 : Card gx false := ⟨Group161.side12862,Group161.side12862_sound⟩
def t12863 : Card gx false := ⟨Group161.side12863,Group161.side12863_sound⟩
def t12864 : Card gx false := ⟨Group161.side12864,Group161.side12864_sound⟩
def t12865 : Card gy true := ⟨Group161.side12865,Group161.side12865_sound⟩
def t12866 : Card gy true := ⟨Group161.side12866,Group161.side12866_sound⟩
def t12867 : Card gx false := ⟨Group161.side12867,Group161.side12867_sound⟩
def t12868 : Card gy true := ⟨Group161.side12868,Group161.side12868_sound⟩
def t12869 : Card gy true := ⟨Group161.side12869,Group161.side12869_sound⟩
def t12870 : Card gx false := ⟨Group161.side12870,Group161.side12870_sound⟩
def t12871 : Card gx false := ⟨Group161.side12871,Group161.side12871_sound⟩
def t12872 : Card gx false := ⟨Group161.side12872,Group161.side12872_sound⟩
def t12873 : Card gy true := ⟨Group161.side12873,Group161.side12873_sound⟩
def t12874 : Card gy true := ⟨Group161.side12874,Group161.side12874_sound⟩
def t12875 : Card gx false := ⟨Group161.side12875,Group161.side12875_sound⟩
def t12876 : Card gx false := ⟨Group161.side12876,Group161.side12876_sound⟩
def t12877 : Card gx false := ⟨Group161.side12877,Group161.side12877_sound⟩
def t12878 : Card gx false := ⟨Group161.side12878,Group161.side12878_sound⟩
def t12879 : Card gy true := ⟨Group161.side12879,Group161.side12879_sound⟩
def t12880 : Card gy true := ⟨Group161.side12880,Group161.side12880_sound⟩
def t12881 : Card gx false := ⟨Group161.side12881,Group161.side12881_sound⟩
def t12882 : Card gx false := ⟨Group161.side12882,Group161.side12882_sound⟩
def t12883 : Card gx false := ⟨Group161.side12883,Group161.side12883_sound⟩
def t12884 : Card gx false := ⟨Group161.side12884,Group161.side12884_sound⟩
def t12885 : Card gy true := ⟨Group161.side12885,Group161.side12885_sound⟩
def t12886 : Card gy true := ⟨Group161.side12886,Group161.side12886_sound⟩
def t12887 : Card gx false := ⟨Group161.side12887,Group161.side12887_sound⟩
def t12888 : Card gx false := ⟨Group161.side12888,Group161.side12888_sound⟩
def t12889 : Card gx false := ⟨Group161.side12889,Group161.side12889_sound⟩
def t12890 : Card gx false := ⟨Group161.side12890,Group161.side12890_sound⟩
def t12891 : Card gx false := ⟨Group161.side12891,Group161.side12891_sound⟩
def t12892 : Card gy true := ⟨Group161.side12892,Group161.side12892_sound⟩
def t12893 : Card gy true := ⟨Group161.side12893,Group161.side12893_sound⟩
def t12894 : Card gx false := ⟨Group161.side12894,Group161.side12894_sound⟩
def t12895 : Card gx false := ⟨Group161.side12895,Group161.side12895_sound⟩
def t12896 : Card gx false := ⟨Group161.side12896,Group161.side12896_sound⟩
def t12897 : Card gx false := ⟨Group161.side12897,Group161.side12897_sound⟩
def t12898 : Card gx false := ⟨Group161.side12898,Group161.side12898_sound⟩
def t12899 : Card gy true := ⟨Group161.side12899,Group161.side12899_sound⟩
def t12900 : Card gy true := ⟨Group162.side12900,Group162.side12900_sound⟩
def t12901 : Card gx false := ⟨Group162.side12901,Group162.side12901_sound⟩
def t12902 : Card gx false := ⟨Group162.side12902,Group162.side12902_sound⟩
def t12903 : Card gx false := ⟨Group162.side12903,Group162.side12903_sound⟩
def t12904 : Card gx false := ⟨Group162.side12904,Group162.side12904_sound⟩
def t12905 : Card gx false := ⟨Group162.side12905,Group162.side12905_sound⟩
def t12906 : Card gx false := ⟨Group162.side12906,Group162.side12906_sound⟩
def t12907 : Card gx false := ⟨Group162.side12907,Group162.side12907_sound⟩
def t12908 : Card gx false := ⟨Group162.side12908,Group162.side12908_sound⟩
def t12909 : Card gx false := ⟨Group162.side12909,Group162.side12909_sound⟩
def t12910 : Card gx false := ⟨Group162.side12910,Group162.side12910_sound⟩
def t12911 : Card gx false := ⟨Group162.side12911,Group162.side12911_sound⟩
def t12912 : Card gx false := ⟨Group162.side12912,Group162.side12912_sound⟩
def t12913 : Card gx false := ⟨Group162.side12913,Group162.side12913_sound⟩
def t12914 : Card gx false := ⟨Group162.side12914,Group162.side12914_sound⟩
def t12915 : Card gx false := ⟨Group162.side12915,Group162.side12915_sound⟩
def t12916 : Card gx false := ⟨Group162.side12916,Group162.side12916_sound⟩
def t12917 : Card gx false := ⟨Group162.side12917,Group162.side12917_sound⟩
def t12918 : Card gx false := ⟨Group162.side12918,Group162.side12918_sound⟩
def t12919 : Card gx false := ⟨Group162.side12919,Group162.side12919_sound⟩
def t12920 : Card gx false := ⟨Group162.side12920,Group162.side12920_sound⟩
def t12921 : Card gy true := ⟨Group162.side12921,Group162.side12921_sound⟩
def t12922 : Card gy true := ⟨Group162.side12922,Group162.side12922_sound⟩
def t12923 : Card gx false := ⟨Group162.side12923,Group162.side12923_sound⟩
def t12924 : Card gx false := ⟨Group162.side12924,Group162.side12924_sound⟩
def t12925 : Card gx false := ⟨Group162.side12925,Group162.side12925_sound⟩
def t12926 : Card gx false := ⟨Group162.side12926,Group162.side12926_sound⟩
def t12927 : Card gy true := ⟨Group162.side12927,Group162.side12927_sound⟩
def t12928 : Card gy true := ⟨Group162.side12928,Group162.side12928_sound⟩
def t12929 : Card gx false := ⟨Group162.side12929,Group162.side12929_sound⟩
def t12930 : Card gx false := ⟨Group162.side12930,Group162.side12930_sound⟩
def t12931 : Card gx false := ⟨Group162.side12931,Group162.side12931_sound⟩
def t12932 : Card gx false := ⟨Group162.side12932,Group162.side12932_sound⟩
def t12933 : Card gx false := ⟨Group162.side12933,Group162.side12933_sound⟩
def t12934 : Card gx false := ⟨Group162.side12934,Group162.side12934_sound⟩
def t12935 : Card gx false := ⟨Group162.side12935,Group162.side12935_sound⟩
def t12936 : Card gx false := ⟨Group162.side12936,Group162.side12936_sound⟩
def t12937 : Card gx false := ⟨Group162.side12937,Group162.side12937_sound⟩
def t12938 : Card gx false := ⟨Group162.side12938,Group162.side12938_sound⟩
def t12939 : Card gx false := ⟨Group162.side12939,Group162.side12939_sound⟩
def t12940 : Card gx false := ⟨Group162.side12940,Group162.side12940_sound⟩
def t12941 : Card gx false := ⟨Group162.side12941,Group162.side12941_sound⟩
def t12942 : Card gx false := ⟨Group162.side12942,Group162.side12942_sound⟩
def t12943 : Card gx false := ⟨Group162.side12943,Group162.side12943_sound⟩
def t12944 : Card gy true := ⟨Group162.side12944,Group162.side12944_sound⟩
def t12945 : Card gy true := ⟨Group162.side12945,Group162.side12945_sound⟩
def t12946 : Card gy true := ⟨Group162.side12946,Group162.side12946_sound⟩
def t12947 : Card gy true := ⟨Group162.side12947,Group162.side12947_sound⟩
def t12948 : Card gx false := ⟨Group162.side12948,Group162.side12948_sound⟩
def t12949 : Card gx false := ⟨Group163.side12949,Group163.side12949_sound⟩
def t12950 : Card gx false := ⟨Group163.side12950,Group163.side12950_sound⟩
def t12951 : Card gx false := ⟨Group163.side12951,Group163.side12951_sound⟩
def t12952 : Card gx false := ⟨Group163.side12952,Group163.side12952_sound⟩
def t12953 : Card gx false := ⟨Group163.side12953,Group163.side12953_sound⟩
def t12954 : Card gx false := ⟨Group163.side12954,Group163.side12954_sound⟩
def t12955 : Card gx false := ⟨Group163.side12955,Group163.side12955_sound⟩

def tree11 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 265000000000000000000000000
(.left false 250000000000000000000000000
(.stop 63 t12252 t12253)
(.stop 63 t12254 t12253))
(.left false 250000000000000000000000000
(.stop 63 t12252 t12255)
(.right false 397500000000000000000000000
(.stop 63 t12254 t12256)
(.left false 375000000000000000000000000
(.stop 63 t12257 t12258)
(.stop 63 t12259 t12258)))))
(.right false 265000000000000000000000000
(.right false 132500000000000000000000000
(.stop 63 t12260 t12261)
(.left false 750000000000000000000000000
(.stop 63 t12262 t12263)
(.stop 63 t12264 t12263)))
(.right false 397500000000000000000000000
(.left false 750000000000000000000000000
(.stop 63 t12262 t12256)
(.stop 63 t12264 t12256))
(.right true 41250000000000000000000000
(.stop 95 t12260 t12266)
(.left false 750000000000000000000000000
(.stop 63 t12262 t12265)
(.stop 63 t12264 t12265))))))

theorem tree11_ok : Route.test 92 359 60993174665737 tree11 x1 y1 = true := by
  decide +kernel

def tree10 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 265000000000000000000000000
(.right false 132500000000000000000000000
(.left false 250000000000000000000000000
(.right false 66250000000000000000000000
(.stop 95 t12252 t12267)
(.stop 95 t12252 t12268))
(.right false 66250000000000000000000000
(.stop 95 t12254 t12267)
(.right true 76250000000000000000000000
(.stop 63 t12254 t12269)
(.stop 95 t12254 t12270))))
(.left false 250000000000000000000000000
(.right false 198750000000000000000000000
(.left false 125000000000000000000000000
(.stop 95 t12271 t12272)
(.stop 95 t12273 t12272))
(.left false 125000000000000000000000000
(.stop 95 t12271 t12274)
(.stop 95 t12273 t12274)))
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 63 t12254 t12275)
(.stop 95 t12254 t12276))
(.right true 76250000000000000000000000
(.stop 63 t12254 t12277)
(.left false 375000000000000000000000000
(.stop 95 t12257 t12278)
(.stop 95 t12259 t12278))))))
(.right false 397500000000000000000000000
(.left false 250000000000000000000000000
(.left false 125000000000000000000000000
(.stop 95 t12271 t12279)
(.right false 331250000000000000000000000
(.stop 95 t12273 t12280)
(.stop 95 t12273 t12281)))
(.right false 331250000000000000000000000
(.left false 375000000000000000000000000
(.right true 76250000000000000000000000
(.stop 63 t12257 t12282)
(.stop 95 t12257 t12283))
(.right true 76250000000000000000000000
(.stop 63 t12259 t12282)
(.stop 95 t12259 t12283)))
(.left false 375000000000000000000000000
(.right true 76250000000000000000000000
(.stop 63 t12257 t12284)
(.stop 95 t12257 t12285))
(.right true 76250000000000000000000000
(.stop 63 t12259 t12284)
(.stop 95 t12259 t12285)))))
(.left false 250000000000000000000000000
(.left false 125000000000000000000000000
(.stop 95 t12271 t12286)
(.left false 187500000000000000000000000
(.stop 95 t12287 t12286)
(.stop 95 t12288 t12286)))
(.left false 375000000000000000000000000
(.left true 41250000000000000000000000
(.stop 95 t12292 t12286)
(.right true 76250000000000000000000000
(.stop 63 t12289 t12290)
(.stop 95 t12289 t12291)))
(.left true 41250000000000000000000000
(.stop 127 t12294 t12286)
(.right true 76250000000000000000000000
(.stop 63 t12293 t12290)
(.stop 95 t12293 t12291)))))))
(.right false 265000000000000000000000000
(.right false 132500000000000000000000000
(.left false 750000000000000000000000000
(.right false 66250000000000000000000000
(.stop 95 t12262 t12267)
(.stop 95 t12262 t12268))
(.right false 66250000000000000000000000
(.stop 95 t12264 t12267)
(.stop 95 t12264 t12268)))
(.right false 198750000000000000000000000
(.left false 750000000000000000000000000
(.right true 76250000000000000000000000
(.stop 63 t12262 t12275)
(.stop 95 t12262 t12276))
(.right true 76250000000000000000000000
(.stop 63 t12264 t12275)
(.stop 95 t12264 t12276)))
(.left false 750000000000000000000000000
(.right true 76250000000000000000000000
(.stop 63 t12262 t12277)
(.stop 95 t12262 t12278))
(.right true 76250000000000000000000000
(.stop 63 t12264 t12277)
(.stop 95 t12264 t12278)))))
(.right false 397500000000000000000000000
(.right false 331250000000000000000000000
(.left false 750000000000000000000000000
(.right true 76250000000000000000000000
(.stop 63 t12262 t12282)
(.left true 41250000000000000000000000
(.stop 95 t12296 t12283)
(.stop 95 t12295 t12283)))
(.right true 76250000000000000000000000
(.stop 63 t12264 t12282)
(.left true 41250000000000000000000000
(.stop 95 t12298 t12283)
(.stop 95 t12297 t12283))))
(.left false 750000000000000000000000000
(.right true 76250000000000000000000000
(.stop 63 t12262 t12284)
(.left true 41250000000000000000000000
(.stop 95 t12296 t12285)
(.stop 95 t12295 t12285)))
(.right true 76250000000000000000000000
(.stop 63 t12264 t12284)
(.left true 41250000000000000000000000
(.stop 95 t12298 t12285)
(.stop 95 t12297 t12285)))))
(.left false 750000000000000000000000000
(.left true 41250000000000000000000000
(.stop 127 t12296 t12286)
(.right true 76250000000000000000000000
(.stop 63 t12295 t12290)
(.right true 102812500000000000000000000
(.stop 95 t12295 t12299)
(.stop 95 t12295 t12300))))
(.left true 41250000000000000000000000
(.stop 127 t12298 t12286)
(.right true 76250000000000000000000000
(.stop 63 t12297 t12290)
(.right true 102812500000000000000000000
(.stop 95 t12297 t12299)
(.stop 95 t12297 t12300))))))))

theorem tree10_ok : Route.test 92 359 60993174665737 tree10 x1 y0 = true := by
  decide +kernel

def tree01 : Route gx gy :=
(.left false 500000000000000000000000000
(.left true 1291250000000000000000000000
(.left false 250000000000000000000000000
(.left true 364062500000000000000000000
(.right false 265000000000000000000000000
(.left false 125000000000000000000000000
(.left true 132265625000000000000000000
(.stop 63 t12301 t12253)
(.stop 95 t12302 t12253))
(.left true 132265625000000000000000000
(.stop 63 t12303 t12253)
(.left true 228847656250000000000000000
(.stop 63 t12304 t12253)
(.stop 63 t12305 t12253))))
(.left false 125000000000000000000000000
(.left true 132265625000000000000000000
(.stop 95 t12301 t12255)
(.left true 228847656250000000000000000
(.stop 63 t12306 t12255)
(.stop 63 t12307 t12255)))
(.left true 132265625000000000000000000
(.right false 397500000000000000000000000
(.stop 63 t12303 t12256)
(.stop 63 t12303 t12258))
(.left true 228847656250000000000000000
(.stop 95 t12304 t12255)
(.stop 63 t12305 t12255)))))
(.left true 750390625000000000000000000
(.left false 125000000000000000000000000
(.right false 265000000000000000000000000
(.stop 63 t12308 t12253)
(.left true 537910156250000000000000000
(.stop 63 t12309 t12255)
(.stop 47 t12310 t12255)))
(.left true 537910156250000000000000000
(.right false 265000000000000000000000000
(.stop 63 t12311 t12253)
(.stop 63 t12311 t12255))
(.right false 265000000000000000000000000
(.stop 47 t12312 t12253)
(.stop 63 t12312 t12255))))
(.left false 125000000000000000000000000
(.left true 1001503906250000000000000000
(.stop 47 t12313 t12314)
(.stop 47 t12315 t12314))
(.left true 1001503906250000000000000000
(.stop 47 t12316 t12314)
(.stop 47 t12317 t12314)))))
(.left true 364062500000000000000000000
(.left false 375000000000000000000000000
(.right false 265000000000000000000000000
(.left true 132265625000000000000000000
(.stop 63 t12318 t12253)
(.left true 228847656250000000000000000
(.stop 63 t12319 t12253)
(.stop 95 t12320 t12253)))
(.left true 132265625000000000000000000
(.right false 397500000000000000000000000
(.stop 63 t12318 t12256)
(.right true 41250000000000000000000000
(.stop 63 t12318 t12266)
(.stop 95 t12318 t12265)))
(.left true 228847656250000000000000000
(.right false 397500000000000000000000000
(.stop 63 t12319 t12256)
(.stop 95 t12319 t12258))
(.left false 312500000000000000000000000
(.stop 95 t12321 t12255)
(.stop 95 t12322 t12255)))))
(.right false 265000000000000000000000000
(.left true 132265625000000000000000000
(.stop 63 t12323 t12253)
(.right false 132500000000000000000000000
(.left true 228847656250000000000000000
(.stop 63 t12324 t12261)
(.stop 63 t12325 t12261))
(.left true 228847656250000000000000000
(.stop 63 t12324 t12263)
(.stop 95 t12325 t12263))))
(.left true 132265625000000000000000000
(.right false 397500000000000000000000000
(.stop 95 t12323 t12256)
(.stop 95 t12323 t12258))
(.left true 228847656250000000000000000
(.right false 397500000000000000000000000
(.stop 95 t12324 t12256)
(.stop 95 t12324 t12258))
(.right false 397500000000000000000000000
(.stop 95 t12325 t12256)
(.left false 437500000000000000000000000
(.stop 95 t12326 t12258)
(.stop 95 t12327 t12258)))))))
(.left true 750390625000000000000000000
(.left false 375000000000000000000000000
(.right false 265000000000000000000000000
(.left true 537910156250000000000000000
(.left false 312500000000000000000000000
(.stop 63 t12328 t12253)
(.stop 63 t12329 t12253))
(.stop 95 t12330 t12253))
(.left true 537910156250000000000000000
(.left false 312500000000000000000000000
(.stop 63 t12328 t12255)
(.stop 95 t12329 t12255))
(.left false 312500000000000000000000000
(.stop 63 t12331 t12255)
(.stop 63 t12332 t12255))))
(.right false 265000000000000000000000000
(.left true 537910156250000000000000000
(.right false 132500000000000000000000000
(.stop 95 t12333 t12261)
(.left false 437500000000000000000000000
(.stop 63 t12334 t12263)
(.stop 95 t12335 t12263)))
(.left false 437500000000000000000000000
(.stop 63 t12336 t12253)
(.left true 639321289062500000000000000
(.stop 63 t12337 t12253)
(.stop 63 t12338 t12253))))
(.left true 537910156250000000000000000
(.left false 437500000000000000000000000
(.right false 397500000000000000000000000
(.stop 95 t12334 t12256)
(.stop 95 t12334 t12258))
(.right false 397500000000000000000000000
(.stop 95 t12335 t12256)
(.stop 95 t12335 t12258)))
(.left false 437500000000000000000000000
(.left true 639321289062500000000000000
(.stop 63 t12339 t12255)
(.stop 63 t12340 t12255))
(.left true 639321289062500000000000000
(.stop 95 t12337 t12255)
(.stop 95 t12338 t12255))))))
(.left false 375000000000000000000000000
(.left true 1001503906250000000000000000
(.right false 265000000000000000000000000
(.stop 47 t12341 t12253)
(.stop 95 t12341 t12255))
(.stop 47 t12342 t12314))
(.left true 1001503906250000000000000000
(.right false 265000000000000000000000000
(.left false 437500000000000000000000000
(.stop 47 t12343 t12253)
(.stop 63 t12344 t12253))
(.left false 437500000000000000000000000
(.stop 63 t12343 t12255)
(.left true 871118164062500000000000000
(.stop 63 t12345 t12255)
(.stop 63 t12346 t12255))))
(.right false 265000000000000000000000000
(.stop 63 t12347 t12253)
(.left false 437500000000000000000000000
(.stop 47 t12348 t12255)
(.stop 47 t12349 t12255))))))))
(.left true 2836562500000000000000000000
(.left false 250000000000000000000000000
(.left true 1986640625000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t12350 t12314)
(.stop 47 t12351 t12314))
(.stop 31 t12352 t12314))
(.left true 1986640625000000000000000000
(.left false 375000000000000000000000000
(.left true 1619628906250000000000000000
(.stop 31 t12353 t12314)
(.stop 31 t12354 t12314))
(.left true 1619628906250000000000000000
(.stop 47 t12355 t12314)
(.stop 31 t12356 t12314)))
(.left false 375000000000000000000000000
(.stop 23 t12357 t12314)
(.stop 23 t12358 t12314))))
(.left false 250000000000000000000000000
(.left true 3841015625000000000000000000
(.stop 23 t12359 t12314)
(.stop 23 t12360 t12314))
(.left true 3841015625000000000000000000
(.stop 23 t12361 t12314)
(.stop 23 t12362 t12314)))))
(.left true 1291250000000000000000000000
(.left false 750000000000000000000000000
(.left true 364062500000000000000000000
(.right false 265000000000000000000000000
(.left true 132265625000000000000000000
(.right false 132500000000000000000000000
(.stop 63 t12363 t12261)
(.stop 95 t12363 t12263))
(.left false 625000000000000000000000000
(.right false 132500000000000000000000000
(.left true 228847656250000000000000000
(.stop 63 t12364 t12261)
(.stop 95 t12365 t12261))
(.left true 228847656250000000000000000
(.stop 95 t12364 t12263)
(.stop 95 t12365 t12263)))
(.right false 132500000000000000000000000
(.stop 127 t12366 t12261)
(.left true 228847656250000000000000000
(.stop 95 t12367 t12263)
(.right false 198750000000000000000000000
(.stop 95 t12368 t12369)
(.stop 95 t12368 t12370))))))
(.left true 132265625000000000000000000
(.right false 397500000000000000000000000
(.right true 41250000000000000000000000
(.stop 95 t12363 t12372)
(.stop 95 t12363 t12371))
(.right true 41250000000000000000000000
(.stop 95 t12363 t12266)
(.stop 95 t12363 t12265)))
(.left false 625000000000000000000000000
(.left true 228847656250000000000000000
(.right false 397500000000000000000000000
(.stop 95 t12364 t12256)
(.stop 95 t12364 t12258))
(.right false 397500000000000000000000000
(.right true 41250000000000000000000000
(.stop 95 t12365 t12372)
(.stop 95 t12365 t12371))
(.right true 41250000000000000000000000
(.stop 95 t12365 t12266)
(.stop 95 t12365 t12265))))
(.right false 397500000000000000000000000
(.left true 228847656250000000000000000
(.stop 95 t12367 t12256)
(.right true 41250000000000000000000000
(.stop 95 t12368 t12372)
(.stop 95 t12368 t12371)))
(.left true 228847656250000000000000000
(.right true 41250000000000000000000000
(.stop 95 t12367 t12266)
(.stop 95 t12367 t12265))
(.right true 41250000000000000000000000
(.stop 95 t12368 t12266)
(.stop 95 t12368 t12265)))))))
(.left true 750390625000000000000000000
(.left false 625000000000000000000000000
(.right false 265000000000000000000000000
(.left true 537910156250000000000000000
(.right false 132500000000000000000000000
(.stop 127 t12373 t12261)
(.left true 446157226562500000000000000
(.stop 95 t12374 t12263)
(.stop 95 t12375 t12263)))
(.right false 132500000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t12376 t12261)
(.left true 639321289062500000000000000
(.stop 95 t12377 t12261)
(.stop 95 t12378 t12261)))
(.left false 562500000000000000000000000
(.left true 639321289062500000000000000
(.stop 95 t12379 t12263)
(.stop 63 t12380 t12263))
(.left true 639321289062500000000000000
(.stop 95 t12377 t12263)
(.stop 95 t12378 t12263)))))
(.left true 537910156250000000000000000
(.right false 397500000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t12374 t12256)
(.left false 562500000000000000000000000
(.stop 95 t12381 t12256)
(.stop 95 t12382 t12256)))
(.left true 446157226562500000000000000
(.stop 95 t12374 t12258)
(.left false 562500000000000000000000000
(.stop 95 t12381 t12258)
(.stop 95 t12382 t12258))))
(.right false 397500000000000000000000000
(.left false 562500000000000000000000000
(.left true 639321289062500000000000000
(.stop 95 t12379 t12256)
(.stop 95 t12380 t12256))
(.left true 639321289062500000000000000
(.stop 95 t12377 t12256)
(.stop 127 t12378 t12256)))
(.left false 562500000000000000000000000
(.left true 639321289062500000000000000
(.stop 95 t12379 t12258)
(.stop 95 t12380 t12258))
(.left true 639321289062500000000000000
(.stop 127 t12377 t12258)
(.stop 159 t12378 t12258))))))
(.right false 265000000000000000000000000
(.left true 537910156250000000000000000
(.right false 132500000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t12383 t12261)
(.stop 95 t12384 t12261))
(.right false 198750000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t12383 t12369)
(.stop 95 t12384 t12369))
(.left true 446157226562500000000000000
(.stop 95 t12383 t12370)
(.stop 95 t12384 t12370))))
(.right false 132500000000000000000000000
(.left true 639321289062500000000000000
(.left false 687500000000000000000000000
(.stop 95 t12385 t12261)
(.stop 95 t12386 t12261))
(.left false 687500000000000000000000000
(.stop 95 t12387 t12261)
(.stop 191 t12388 t12261)))
(.left true 639321289062500000000000000
(.right false 198750000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t12385 t12369)
(.stop 95 t12386 t12369))
(.left false 687500000000000000000000000
(.stop 95 t12385 t12370)
(.stop 127 t12386 t12370)))
(.left false 687500000000000000000000000
(.right false 198750000000000000000000000
(.stop 95 t12387 t12369)
(.stop 127 t12387 t12370))
(.right false 198750000000000000000000000
(.stop 191 t12388 t12369)
(.right true 41250000000000000000000000
(.stop 127 t12388 t12390)
(.stop 159 t12388 t12389)))))))
(.left true 537910156250000000000000000
(.right false 397500000000000000000000000
(.right true 41250000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t12383 t12372)
(.stop 95 t12384 t12372))
(.left true 446157226562500000000000000
(.stop 95 t12383 t12371)
(.stop 127 t12384 t12371)))
(.right true 41250000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t12383 t12266)
(.stop 127 t12384 t12266))
(.left true 446157226562500000000000000
(.stop 95 t12383 t12265)
(.stop 127 t12384 t12265))))
(.right false 397500000000000000000000000
(.left true 639321289062500000000000000
(.left false 687500000000000000000000000
(.right true 41250000000000000000000000
(.stop 95 t12385 t12372)
(.stop 127 t12385 t12371))
(.right true 41250000000000000000000000
(.stop 127 t12386 t12372)
(.stop 159 t12386 t12371)))
(.left false 687500000000000000000000000
(.right true 41250000000000000000000000
(.stop 127 t12387 t12372)
(.stop 191 t12387 t12371))
(.right true 41250000000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t12391 t12372)
(.stop 127 t12392 t12372))
(.left true 693648681640625000000000000
(.stop 127 t12391 t12371)
(.stop 159 t12392 t12371)))))
(.left true 639321289062500000000000000
(.left false 687500000000000000000000000
(.right true 41250000000000000000000000
(.stop 95 t12385 t12266)
(.stop 127 t12385 t12265))
(.right true 41250000000000000000000000
(.stop 127 t12386 t12266)
(.stop 159 t12386 t12265)))
(.left false 687500000000000000000000000
(.right true 41250000000000000000000000
(.stop 127 t12387 t12266)
(.stop 191 t12387 t12265))
(.right true 41250000000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t12391 t12266)
(.stop 127 t12392 t12266))
(.left true 693648681640625000000000000
(.stop 127 t12391 t12265)
(.stop 159 t12392 t12265)))))))))
(.left false 625000000000000000000000000
(.left true 1001503906250000000000000000
(.right false 265000000000000000000000000
(.left false 562500000000000000000000000
(.left true 871118164062500000000000000
(.stop 63 t12393 t12253)
(.stop 63 t12394 t12253))
(.left true 871118164062500000000000000
(.right false 132500000000000000000000000
(.stop 63 t12395 t12261)
(.stop 95 t12395 t12263))
(.stop 95 t12396 t12253)))
(.left false 562500000000000000000000000
(.left true 871118164062500000000000000
(.stop 159 t12393 t12255)
(.stop 95 t12394 t12255))
(.left true 871118164062500000000000000
(.right false 397500000000000000000000000
(.stop 95 t12395 t12256)
(.stop 127 t12395 t12258))
(.right false 397500000000000000000000000
(.stop 95 t12396 t12256)
(.stop 95 t12396 t12258)))))
(.right false 265000000000000000000000000
(.left false 562500000000000000000000000
(.stop 47 t12397 t12253)
(.stop 95 t12398 t12253))
(.left false 562500000000000000000000000
(.stop 63 t12397 t12255)
(.left true 1141547851562500000000000000
(.stop 63 t12399 t12255)
(.stop 47 t12400 t12255)))))
(.left true 1001503906250000000000000000
(.right false 265000000000000000000000000
(.left false 687500000000000000000000000
(.left true 871118164062500000000000000
(.right false 132500000000000000000000000
(.stop 95 t12401 t12261)
(.right false 198750000000000000000000000
(.stop 95 t12401 t12369)
(.stop 127 t12401 t12370)))
(.right false 132500000000000000000000000
(.stop 95 t12402 t12261)
(.stop 127 t12402 t12263)))
(.right false 132500000000000000000000000
(.left true 871118164062500000000000000
(.left true 809547119140625000000000000
(.stop 127 t12403 t12261)
(.stop 95 t12404 t12261))
(.stop 319 t12405 t12261))
(.left true 871118164062500000000000000
(.right false 198750000000000000000000000
(.left true 809547119140625000000000000
(.stop 127 t12403 t12369)
(.stop 127 t12404 t12369))
(.left true 809547119140625000000000000
(.stop 159 t12403 t12370)
(.stop 127 t12404 t12370)))
(.right false 198750000000000000000000000
(.left true 935103759765625000000000000
(.stop 95 t12406 t12369)
(.stop 95 t12407 t12369))
(.left true 935103759765625000000000000
(.stop 127 t12406 t12370)
(.stop 95 t12407 t12370))))))
(.left true 871118164062500000000000000
(.right false 397500000000000000000000000
(.left false 687500000000000000000000000
(.right true 41250000000000000000000000
(.stop 127 t12401 t12372)
(.stop 159 t12401 t12371))
(.right true 41250000000000000000000000
(.left true 809547119140625000000000000
(.stop 159 t12403 t12372)
(.stop 127 t12404 t12372))
(.left true 809547119140625000000000000
(.right false 331250000000000000000000000
(.stop 127 t12403 t12408)
(.stop 159 t12403 t12409))
(.left false 718750000000000000000000000
(.stop 127 t12410 t12371)
(.stop 159 t12411 t12371)))))
(.left false 687500000000000000000000000
(.right true 41250000000000000000000000
(.stop 127 t12401 t12266)
(.left true 809547119140625000000000000
(.stop 127 t12412 t12265)
(.stop 127 t12413 t12265)))
(.right true 41250000000000000000000000
(.left true 809547119140625000000000000
(.stop 159 t12403 t12266)
(.stop 159 t12404 t12266))
(.left true 809547119140625000000000000
(.left false 718750000000000000000000000
(.stop 127 t12414 t12265)
(.stop 159 t12415 t12265))
(.left false 718750000000000000000000000
(.stop 127 t12410 t12265)
(.stop 159 t12411 t12265))))))
(.left false 687500000000000000000000000
(.right false 397500000000000000000000000
(.left true 935103759765625000000000000
(.stop 95 t12416 t12256)
(.stop 95 t12417 t12256))
(.left true 935103759765625000000000000
(.stop 127 t12416 t12258)
(.stop 95 t12417 t12258)))
(.right false 397500000000000000000000000
(.left true 935103759765625000000000000
(.right true 41250000000000000000000000
(.stop 127 t12406 t12372)
(.stop 255 t12406 t12371))
(.left false 718750000000000000000000000
(.stop 95 t12418 t12256)
(.stop 127 t12419 t12256)))
(.left true 935103759765625000000000000
(.right true 41250000000000000000000000
(.stop 127 t12406 t12266)
(.left false 718750000000000000000000000
(.stop 127 t12420 t12265)
(.stop 127 t12421 t12265)))
(.right true 41250000000000000000000000
(.stop 127 t12407 t12266)
(.stop 127 t12407 t12265)))))))
(.right false 265000000000000000000000000
(.left false 687500000000000000000000000
(.left true 1141547851562500000000000000
(.stop 63 t12422 t12253)
(.stop 47 t12423 t12253))
(.left true 1141547851562500000000000000
(.right false 132500000000000000000000000
(.stop 95 t12424 t12261)
(.stop 95 t12424 t12263))
(.stop 63 t12425 t12253)))
(.left false 687500000000000000000000000
(.left true 1141547851562500000000000000
(.right false 397500000000000000000000000
(.stop 63 t12422 t12256)
(.stop 95 t12422 t12258))
(.stop 47 t12423 t12255))
(.left true 1141547851562500000000000000
(.right false 397500000000000000000000000
(.stop 127 t12424 t12256)
(.left true 1070318603515625000000000000
(.stop 127 t12426 t12258)
(.stop 95 t12427 t12258)))
(.stop 63 t12425 t12255))))))))
(.left true 364062500000000000000000000
(.right false 265000000000000000000000000
(.right false 132500000000000000000000000
(.left true 132265625000000000000000000
(.stop 63 t12428 t12261)
(.left false 875000000000000000000000000
(.stop 95 t12429 t12261)
(.stop 95 t12430 t12261)))
(.left true 132265625000000000000000000
(.stop 63 t12428 t12263)
(.right false 198750000000000000000000000
(.left false 875000000000000000000000000
(.left true 228847656250000000000000000
(.stop 63 t12431 t12369)
(.stop 95 t12432 t12369))
(.stop 127 t12430 t12369))
(.left false 875000000000000000000000000
(.left true 228847656250000000000000000
(.stop 63 t12431 t12370)
(.stop 95 t12432 t12370))
(.left true 228847656250000000000000000
(.stop 63 t12433 t12370)
(.stop 95 t12434 t12370))))))
(.left true 132265625000000000000000000
(.right false 397500000000000000000000000
(.stop 95 t12428 t12256)
(.stop 95 t12428 t12258))
(.right false 397500000000000000000000000
(.left true 228847656250000000000000000
(.right true 41250000000000000000000000
(.stop 95 t12435 t12372)
(.stop 95 t12435 t12371))
(.left false 875000000000000000000000000
(.right true 41250000000000000000000000
(.stop 95 t12432 t12372)
(.stop 95 t12432 t12371))
(.right true 41250000000000000000000000
(.stop 95 t12434 t12372)
(.stop 95 t12434 t12371))))
(.left true 228847656250000000000000000
(.right true 41250000000000000000000000
(.stop 95 t12435 t12266)
(.stop 95 t12435 t12265))
(.left false 875000000000000000000000000
(.right true 41250000000000000000000000
(.stop 95 t12432 t12266)
(.stop 95 t12432 t12265))
(.right true 41250000000000000000000000
(.stop 95 t12434 t12266)
(.stop 95 t12434 t12265)))))))
(.left true 750390625000000000000000000
(.right false 265000000000000000000000000
(.left false 875000000000000000000000000
(.left true 537910156250000000000000000
(.right false 132500000000000000000000000
(.right false 66250000000000000000000000
(.stop 95 t12436 t12437)
(.stop 127 t12436 t12438))
(.right false 198750000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t12439 t12369)
(.stop 95 t12440 t12369))
(.right true 41250000000000000000000000
(.stop 159 t12436 t12390)
(.left true 446157226562500000000000000
(.stop 95 t12439 t12389)
(.stop 127 t12440 t12389)))))
(.right false 132500000000000000000000000
(.left true 639321289062500000000000000
(.left false 812500000000000000000000000
(.stop 95 t12441 t12261)
(.stop 127 t12442 t12261))
(.left false 812500000000000000000000000
(.right false 66250000000000000000000000
(.stop 127 t12443 t12437)
(.stop 159 t12443 t12438))
(.right false 66250000000000000000000000
(.stop 127 t12444 t12437)
(.left true 693648681640625000000000000
(.stop 95 t12445 t12438)
(.stop 127 t12446 t12438)))))
(.left true 639321289062500000000000000
(.right false 198750000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t12441 t12369)
(.stop 127 t12442 t12369))
(.left false 812500000000000000000000000
(.stop 127 t12441 t12370)
(.right true 41250000000000000000000000
(.stop 127 t12442 t12390)
(.stop 127 t12442 t12389))))
(.right false 198750000000000000000000000
(.left false 812500000000000000000000000
(.right true 41250000000000000000000000
(.stop 159 t12443 t12448)
(.stop 191 t12443 t12447))
(.right true 41250000000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t12445 t12448)
(.stop 127 t12446 t12448))
(.left true 693648681640625000000000000
(.stop 127 t12445 t12447)
(.stop 159 t12446 t12447))))
(.left false 812500000000000000000000000
(.right true 41250000000000000000000000
(.stop 191 t12443 t12390)
(.left true 693648681640625000000000000
(.stop 127 t12449 t12389)
(.stop 159 t12450 t12389)))
(.right true 41250000000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t12445 t12390)
(.stop 159 t12446 t12390))
(.left true 693648681640625000000000000
(.stop 127 t12445 t12389)
(.stop 159 t12446 t12389))))))))
(.left true 537910156250000000000000000
(.right false 132500000000000000000000000
(.right false 66250000000000000000000000
(.stop 95 t12451 t12437)
(.stop 127 t12451 t12438))
(.right false 198750000000000000000000000
(.right true 41250000000000000000000000
(.stop 127 t12451 t12448)
(.stop 159 t12451 t12447))
(.right true 41250000000000000000000000
(.stop 159 t12451 t12390)
(.left true 446157226562500000000000000
(.stop 95 t12452 t12389)
(.stop 127 t12453 t12389)))))
(.right false 132500000000000000000000000
(.left false 937500000000000000000000000
(.left true 639321289062500000000000000
(.stop 127 t12454 t12261)
(.right false 66250000000000000000000000
(.stop 127 t12455 t12437)
(.left true 693648681640625000000000000
(.stop 127 t12456 t12438)
(.stop 159 t12457 t12438))))
(.left true 639321289062500000000000000
(.stop 127 t12458 t12261)
(.right false 66250000000000000000000000
(.stop 159 t12459 t12437)
(.left true 693648681640625000000000000
(.stop 127 t12460 t12438)
(.stop 191 t12461 t12438)))))
(.right false 198750000000000000000000000
(.left true 639321289062500000000000000
(.left false 937500000000000000000000000
(.stop 127 t12454 t12369)
(.stop 127 t12458 t12369))
(.left false 937500000000000000000000000
(.right true 41250000000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t12456 t12448)
(.stop 159 t12457 t12448))
(.left true 693648681640625000000000000
(.stop 127 t12456 t12447)
(.stop 159 t12457 t12447)))
(.right true 41250000000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t12460 t12448)
(.stop 159 t12461 t12448))
(.left true 693648681640625000000000000
(.stop 127 t12460 t12447)
(.stop 191 t12461 t12447)))))
(.left true 639321289062500000000000000
(.right true 41250000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t12454 t12390)
(.stop 127 t12458 t12390))
(.left false 937500000000000000000000000
(.stop 127 t12454 t12389)
(.stop 127 t12458 t12389)))
(.left false 937500000000000000000000000
(.right true 41250000000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t12456 t12390)
(.stop 159 t12457 t12390))
(.left true 693648681640625000000000000
(.stop 127 t12456 t12389)
(.stop 191 t12457 t12389)))
(.right true 41250000000000000000000000
(.right true 24062500000000000000000000
(.stop 159 t12459 t12463)
(.stop 191 t12459 t12462))
(.left true 693648681640625000000000000
(.stop 127 t12460 t12389)
(.stop 191 t12461 t12389)))))))))
(.left false 875000000000000000000000000
(.left true 537910156250000000000000000
(.right false 397500000000000000000000000
(.right true 41250000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t12439 t12372)
(.stop 127 t12440 t12372))
(.left true 446157226562500000000000000
(.stop 95 t12439 t12371)
(.stop 159 t12440 t12371)))
(.right true 41250000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t12439 t12266)
(.stop 127 t12440 t12266))
(.left true 446157226562500000000000000
(.stop 95 t12439 t12265)
(.stop 159 t12440 t12265))))
(.right false 397500000000000000000000000
(.left true 639321289062500000000000000
(.right true 41250000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t12441 t12372)
(.stop 127 t12442 t12372))
(.left false 812500000000000000000000000
(.stop 159 t12441 t12371)
(.right false 331250000000000000000000000
(.stop 127 t12442 t12408)
(.stop 159 t12442 t12409))))
(.left false 812500000000000000000000000
(.right true 41250000000000000000000000
(.right true 24062500000000000000000000
(.stop 159 t12443 t12465)
(.left true 693648681640625000000000000
(.stop 127 t12449 t12464)
(.stop 159 t12450 t12464)))
(.right false 331250000000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t12449 t12408)
(.stop 159 t12450 t12408))
(.left true 693648681640625000000000000
(.stop 127 t12449 t12409)
(.stop 159 t12450 t12409))))
(.right true 41250000000000000000000000
(.right true 24062500000000000000000000
(.stop 159 t12444 t12465)
(.left true 693648681640625000000000000
(.stop 127 t12445 t12464)
(.stop 159 t12446 t12464)))
(.right false 331250000000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t12445 t12408)
(.stop 191 t12446 t12408))
(.left true 693648681640625000000000000
(.stop 159 t12445 t12409)
(.stop 191 t12446 t12409))))))
(.left true 639321289062500000000000000
(.right true 41250000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t12441 t12266)
(.stop 127 t12442 t12266))
(.left false 812500000000000000000000000
(.stop 159 t12441 t12265)
(.stop 191 t12442 t12265)))
(.right true 41250000000000000000000000
(.left false 812500000000000000000000000
(.right true 24062500000000000000000000
(.stop 127 t12443 t12471)
(.stop 255 t12443 t12470))
(.right true 24062500000000000000000000
(.stop 159 t12444 t12471)
(.left true 693648681640625000000000000
(.stop 127 t12445 t12470)
(.stop 159 t12446 t12470))))
(.left false 812500000000000000000000000
(.left true 693648681640625000000000000
(.stop 159 t12449 t12265)
(.left false 781250000000000000000000000
(.stop 159 t12466 t12265)
(.stop 159 t12467 t12265)))
(.left true 693648681640625000000000000
(.stop 191 t12445 t12265)
(.left false 843750000000000000000000000
(.stop 191 t12468 t12265)
(.stop 255 t12469 t12265))))))))
(.left true 537910156250000000000000000
(.right false 397500000000000000000000000
(.right true 41250000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t12452 t12372)
(.stop 127 t12453 t12372))
(.left true 446157226562500000000000000
(.stop 95 t12452 t12371)
(.stop 159 t12453 t12371)))
(.right true 41250000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t12452 t12266)
(.stop 127 t12453 t12266))
(.left true 446157226562500000000000000
(.stop 95 t12452 t12265)
(.stop 159 t12453 t12265))))
(.right false 397500000000000000000000000
(.right true 41250000000000000000000000
(.left true 639321289062500000000000000
(.left false 937500000000000000000000000
(.stop 159 t12454 t12372)
(.stop 159 t12458 t12372))
(.left false 937500000000000000000000000
(.right true 24062500000000000000000000
(.stop 191 t12455 t12465)
(.left true 693648681640625000000000000
(.stop 127 t12456 t12464)
(.stop 191 t12457 t12464)))
(.right true 24062500000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t12460 t12465)
(.stop 159 t12461 t12465))
(.left true 693648681640625000000000000
(.stop 127 t12460 t12464)
(.stop 191 t12461 t12464)))))
(.left true 639321289062500000000000000
(.left false 937500000000000000000000000
(.right false 331250000000000000000000000
(.stop 159 t12454 t12408)
(.stop 159 t12454 t12409))
(.right false 331250000000000000000000000
(.stop 127 t12458 t12408)
(.stop 159 t12458 t12409)))
(.left false 937500000000000000000000000
(.right false 331250000000000000000000000
(.left true 693648681640625000000000000
(.stop 159 t12456 t12408)
(.stop 255 t12457 t12408))
(.left true 693648681640625000000000000
(.stop 159 t12456 t12409)
(.stop 255 t12457 t12409)))
(.right false 331250000000000000000000000
(.left true 693648681640625000000000000
(.stop 159 t12460 t12408)
(.stop 255 t12461 t12408))
(.left true 693648681640625000000000000
(.stop 159 t12460 t12409)
(.right true 51562500000000000000000000
(.stop 191 t12461 t12473)
(.stop 255 t12461 t12472)))))))
(.right true 41250000000000000000000000
(.left true 639321289062500000000000000
(.left false 937500000000000000000000000
(.stop 159 t12454 t12266)
(.stop 159 t12458 t12266))
(.left false 937500000000000000000000000
(.right true 24062500000000000000000000
(.stop 159 t12455 t12471)
(.left true 693648681640625000000000000
(.stop 127 t12456 t12470)
(.stop 159 t12457 t12470)))
(.right true 24062500000000000000000000
(.stop 191 t12459 t12471)
(.left true 693648681640625000000000000
(.stop 127 t12460 t12470)
(.stop 159 t12461 t12470)))))
(.left true 639321289062500000000000000
(.left false 937500000000000000000000000
(.stop 191 t12454 t12265)
(.stop 191 t12458 t12265))
(.left false 937500000000000000000000000
(.left true 693648681640625000000000000
(.stop 191 t12456 t12265)
(.right true 51562500000000000000000000
(.stop 255 t12457 t12477)
(.left false 906250000000000000000000000
(.stop 191 t12474 t12475)
(.stop 255 t12476 t12475))))
(.left true 693648681640625000000000000
(.stop 255 t12460 t12265)
(.right true 51562500000000000000000000
(.stop 255 t12461 t12477)
(.stop 359 t12461 t12475))))))))))
(.left false 875000000000000000000000000
(.left true 1001503906250000000000000000
(.right false 265000000000000000000000000
(.right false 132500000000000000000000000
(.left false 812500000000000000000000000
(.left true 871118164062500000000000000
(.right false 66250000000000000000000000
(.left true 809547119140625000000000000
(.stop 127 t12478 t12437)
(.stop 127 t12479 t12437))
(.left true 809547119140625000000000000
(.stop 127 t12478 t12438)
(.stop 159 t12479 t12438)))
(.left true 935103759765625000000000000
(.right false 66250000000000000000000000
(.stop 127 t12480 t12437)
(.stop 159 t12480 t12438))
(.left false 781250000000000000000000000
(.stop 95 t12481 t12261)
(.stop 95 t12482 t12261))))
(.left true 871118164062500000000000000
(.right false 66250000000000000000000000
(.left true 809547119140625000000000000
(.stop 127 t12483 t12437)
(.left false 843750000000000000000000000
(.stop 127 t12484 t12437)
(.stop 127 t12485 t12437)))
(.left true 809547119140625000000000000
(.left false 843750000000000000000000000
(.stop 127 t12486 t12438)
(.stop 159 t12487 t12438))
(.left false 843750000000000000000000000
(.stop 159 t12484 t12438)
(.right true 41250000000000000000000000
(.stop 127 t12485 t12489)
(.stop 159 t12485 t12488)))))
(.left true 935103759765625000000000000
(.right false 66250000000000000000000000
(.left false 843750000000000000000000000
(.stop 127 t12490 t12437)
(.stop 127 t12491 t12437))
(.left false 843750000000000000000000000
(.stop 127 t12490 t12438)
(.stop 191 t12491 t12438)))
(.left false 843750000000000000000000000
(.stop 159 t12492 t12261)
(.right false 66250000000000000000000000
(.stop 127 t12493 t12437)
(.stop 159 t12493 t12438))))))
(.left true 871118164062500000000000000
(.left false 812500000000000000000000000
(.right false 198750000000000000000000000
(.left true 809547119140625000000000000
(.right true 41250000000000000000000000
(.stop 127 t12478 t12448)
(.stop 159 t12478 t12447))
(.left false 781250000000000000000000000
(.stop 127 t12494 t12369)
(.stop 159 t12495 t12369)))
(.right true 41250000000000000000000000
(.left true 809547119140625000000000000
(.stop 159 t12478 t12390)
(.stop 191 t12479 t12390))
(.left true 809547119140625000000000000
(.stop 191 t12478 t12389)
(.left false 781250000000000000000000000
(.stop 127 t12494 t12389)
(.stop 159 t12495 t12389)))))
(.right false 198750000000000000000000000
(.left true 809547119140625000000000000
(.right true 41250000000000000000000000
(.left false 843750000000000000000000000
(.stop 127 t12486 t12448)
(.stop 159 t12487 t12448))
(.left false 843750000000000000000000000
(.stop 159 t12486 t12447)
(.stop 159 t12487 t12447)))
(.right true 41250000000000000000000000
(.left false 843750000000000000000000000
(.stop 127 t12484 t12448)
(.stop 191 t12485 t12448))
(.left false 843750000000000000000000000
(.stop 159 t12484 t12447)
(.right false 165625000000000000000000000
(.stop 159 t12485 t12496)
(.stop 159 t12485 t12497)))))
(.right true 41250000000000000000000000
(.left true 809547119140625000000000000
(.left false 843750000000000000000000000
(.stop 159 t12486 t12390)
(.stop 159 t12487 t12390))
(.left false 843750000000000000000000000
(.stop 159 t12484 t12390)
(.right true 24062500000000000000000000
(.stop 127 t12485 t12463)
(.stop 159 t12485 t12462))))
(.left true 809547119140625000000000000
(.left false 843750000000000000000000000
(.stop 159 t12486 t12389)
(.stop 191 t12487 t12389))
(.left false 843750000000000000000000000
(.stop 191 t12484 t12389)
(.left true 840030822753906250000000000
(.stop 159 t12498 t12389)
(.stop 191 t12499 t12389)))))))
(.left false 812500000000000000000000000
(.right false 198750000000000000000000000
(.left true 935103759765625000000000000
(.left false 781250000000000000000000000
(.stop 127 t12500 t12369)
(.stop 127 t12501 t12369))
(.stop 255 t12502 t12369))
(.left true 935103759765625000000000000
(.left false 781250000000000000000000000
(.stop 127 t12500 t12370)
(.right true 41250000000000000000000000
(.stop 127 t12501 t12390)
(.stop 127 t12501 t12389)))
(.left false 781250000000000000000000000
(.stop 95 t12481 t12370)
(.stop 127 t12482 t12370))))
(.right false 198750000000000000000000000
(.left true 935103759765625000000000000
(.left false 843750000000000000000000000
(.right true 41250000000000000000000000
(.stop 127 t12490 t12448)
(.stop 159 t12490 t12447))
(.right true 41250000000000000000000000
(.stop 159 t12491 t12448)
(.stop 191 t12491 t12447)))
(.left false 843750000000000000000000000
(.stop 159 t12492 t12369)
(.right true 41250000000000000000000000
(.stop 127 t12493 t12448)
(.stop 159 t12493 t12447))))
(.left true 935103759765625000000000000
(.right true 41250000000000000000000000
(.left false 843750000000000000000000000
(.stop 159 t12490 t12390)
(.stop 191 t12491 t12390))
(.left false 843750000000000000000000000
(.stop 159 t12490 t12389)
(.stop 255 t12491 t12389)))
(.left false 843750000000000000000000000
(.right true 41250000000000000000000000
(.stop 127 t12492 t12390)
(.stop 159 t12492 t12389))
(.right true 41250000000000000000000000
(.stop 159 t12493 t12390)
(.stop 191 t12493 t12389))))))))
(.right false 397500000000000000000000000
(.left true 871118164062500000000000000
(.left false 812500000000000000000000000
(.right true 41250000000000000000000000
(.left true 809547119140625000000000000
(.right true 24062500000000000000000000
(.stop 127 t12478 t12465)
(.stop 255 t12478 t12464))
(.left false 781250000000000000000000000
(.stop 159 t12494 t12372)
(.right true 24062500000000000000000000
(.stop 127 t12495 t12465)
(.stop 159 t12495 t12464))))
(.left true 809547119140625000000000000
(.right false 331250000000000000000000000
(.stop 255 t12478 t12408)
(.left false 781250000000000000000000000
(.stop 159 t12503 t12409)
(.stop 159 t12504 t12409)))
(.right false 331250000000000000000000000
(.left false 781250000000000000000000000
(.stop 127 t12494 t12408)
(.stop 159 t12495 t12408))
(.left false 781250000000000000000000000
(.stop 159 t12494 t12409)
(.stop 191 t12495 t12409)))))
(.right true 41250000000000000000000000
(.left true 809547119140625000000000000
(.right true 24062500000000000000000000
(.stop 191 t12483 t12465)
(.left false 843750000000000000000000000
(.stop 159 t12486 t12464)
(.stop 191 t12487 t12464)))
(.left false 843750000000000000000000000
(.right true 24062500000000000000000000
(.stop 127 t12484 t12465)
(.stop 255 t12484 t12464))
(.right true 24062500000000000000000000
(.stop 159 t12485 t12465)
(.right false 331250000000000000000000000
(.stop 159 t12485 t12507)
(.stop 159 t12485 t12508)))))
(.left true 809547119140625000000000000
(.right false 331250000000000000000000000
(.left false 843750000000000000000000000
(.stop 191 t12486 t12408)
(.stop 191 t12487 t12408))
(.left false 843750000000000000000000000
(.stop 191 t12486 t12409)
(.stop 255 t12487 t12409)))
(.right false 331250000000000000000000000
(.left false 843750000000000000000000000
(.stop 255 t12484 t12408)
(.left true 840030822753906250000000000
(.stop 191 t12498 t12408)
(.stop 255 t12499 t12408)))
(.left false 843750000000000000000000000
(.left true 840030822753906250000000000
(.stop 191 t12505 t12409)
(.stop 191 t12506 t12409))
(.right true 51562500000000000000000000
(.stop 255 t12485 t12473)
(.stop 359 t12485 t12472)))))))
(.left false 812500000000000000000000000
(.right true 41250000000000000000000000
(.left true 935103759765625000000000000
(.left false 781250000000000000000000000
(.stop 127 t12500 t12372)
(.stop 255 t12501 t12372))
(.left false 781250000000000000000000000
(.stop 127 t12481 t12372)
(.stop 127 t12482 t12372)))
(.left true 935103759765625000000000000
(.left false 781250000000000000000000000
(.stop 191 t12500 t12371)
(.right false 331250000000000000000000000
(.stop 159 t12501 t12408)
(.stop 159 t12501 t12409)))
(.left false 781250000000000000000000000
(.stop 127 t12481 t12371)
(.stop 255 t12482 t12371))))
(.right true 41250000000000000000000000
(.left true 935103759765625000000000000
(.left false 843750000000000000000000000
(.right true 24062500000000000000000000
(.stop 127 t12490 t12465)
(.stop 191 t12490 t12464))
(.right true 24062500000000000000000000
(.stop 159 t12491 t12465)
(.right false 331250000000000000000000000
(.stop 159 t12491 t12507)
(.stop 159 t12491 t12508))))
(.left false 843750000000000000000000000
(.right true 24062500000000000000000000
(.stop 127 t12492 t12465)
(.stop 159 t12492 t12464))
(.right true 24062500000000000000000000
(.stop 127 t12493 t12465)
(.right false 331250000000000000000000000
(.stop 159 t12493 t12507)
(.stop 159 t12493 t12508)))))
(.left true 935103759765625000000000000
(.right false 331250000000000000000000000
(.left false 843750000000000000000000000
(.stop 191 t12490 t12408)
(.left true 902809143066406250000000000
(.stop 255 t12509 t12408)
(.stop 255 t12510 t12408)))
(.left false 843750000000000000000000000
(.stop 255 t12490 t12409)
(.left true 902809143066406250000000000
(.stop 359 t12509 t12409)
(.stop 255 t12510 t12409))))
(.left false 843750000000000000000000000
(.right false 331250000000000000000000000
(.stop 159 t12492 t12408)
(.stop 191 t12492 t12409))
(.right false 331250000000000000000000000
(.stop 255 t12493 t12408)
(.left true 968002014160156250000000000
(.stop 255 t12511 t12409)
(.stop 159 t12512 t12409))))))))
(.left true 871118164062500000000000000
(.left false 812500000000000000000000000
(.right true 41250000000000000000000000
(.left true 809547119140625000000000000
(.right true 24062500000000000000000000
(.stop 127 t12478 t12471)
(.stop 191 t12478 t12470))
(.left false 781250000000000000000000000
(.stop 159 t12494 t12266)
(.right true 24062500000000000000000000
(.stop 127 t12495 t12471)
(.stop 159 t12495 t12470))))
(.left true 809547119140625000000000000
(.left false 781250000000000000000000000
(.stop 255 t12503 t12265)
(.right false 463750000000000000000000000
(.stop 191 t12504 t12513)
(.stop 191 t12504 t12514)))
(.left false 781250000000000000000000000
(.stop 255 t12494 t12265)
(.right false 463750000000000000000000000
(.stop 255 t12495 t12513)
(.stop 255 t12495 t12514)))))
(.right true 41250000000000000000000000
(.left true 809547119140625000000000000
(.right true 24062500000000000000000000
(.stop 159 t12483 t12471)
(.left false 843750000000000000000000000
(.stop 159 t12486 t12470)
(.stop 159 t12487 t12470)))
(.right true 24062500000000000000000000
(.left false 843750000000000000000000000
(.stop 127 t12484 t12471)
(.stop 159 t12485 t12471))
(.left false 843750000000000000000000000
(.stop 191 t12484 t12470)
(.right false 463750000000000000000000000
(.stop 191 t12485 t12519)
(.stop 191 t12485 t12520)))))
(.left true 809547119140625000000000000
(.left false 843750000000000000000000000
(.right true 51562500000000000000000000
(.stop 255 t12486 t12477)
(.stop 319 t12486 t12475))
(.right true 51562500000000000000000000
(.stop 255 t12487 t12477)
(.right false 463750000000000000000000000
(.stop 255 t12487 t12515)
(.stop 255 t12487 t12516))))
(.left false 843750000000000000000000000
(.right false 463750000000000000000000000
(.right true 51562500000000000000000000
(.stop 255 t12484 t12517)
(.stop 255 t12484 t12515))
(.right true 51562500000000000000000000
(.stop 255 t12484 t12518)
(.stop 319 t12484 t12516)))
(.right true 51562500000000000000000000
(.right false 463750000000000000000000000
(.stop 319 t12485 t12517)
(.stop 319 t12485 t12518))
(.right false 463750000000000000000000000
(.left true 840030822753906250000000000
(.stop 255 t12498 t12515)
(.stop 255 t12499 t12515))
(.left true 840030822753906250000000000
(.stop 255 t12498 t12516)
(.stop 255 t12499 t12516))))))))
(.left false 812500000000000000000000000
(.right true 41250000000000000000000000
(.left true 935103759765625000000000000
(.left false 781250000000000000000000000
(.stop 127 t12500 t12266)
(.stop 255 t12501 t12266))
(.left false 781250000000000000000000000
(.stop 127 t12481 t12266)
(.stop 127 t12482 t12266)))
(.left true 935103759765625000000000000
(.left false 781250000000000000000000000
(.stop 191 t12500 t12265)
(.right false 463750000000000000000000000
(.stop 191 t12501 t12513)
(.stop 255 t12501 t12514)))
(.left false 781250000000000000000000000
(.stop 127 t12481 t12265)
(.stop 255 t12482 t12265))))
(.right true 41250000000000000000000000
(.left true 935103759765625000000000000
(.left false 843750000000000000000000000
(.right true 24062500000000000000000000
(.stop 127 t12490 t12471)
(.stop 191 t12490 t12470))
(.right true 24062500000000000000000000
(.stop 159 t12491 t12471)
(.stop 319 t12491 t12470)))
(.left false 843750000000000000000000000
(.right true 24062500000000000000000000
(.stop 127 t12492 t12471)
(.stop 159 t12492 t12470))
(.right true 24062500000000000000000000
(.stop 127 t12493 t12471)
(.stop 255 t12493 t12470))))
(.left true 935103759765625000000000000
(.left false 843750000000000000000000000
(.right false 463750000000000000000000000
(.left true 902809143066406250000000000
(.stop 255 t12521 t12513)
(.stop 191 t12522 t12513))
(.left true 902809143066406250000000000
(.stop 255 t12521 t12514)
(.stop 255 t12522 t12514)))
(.right false 463750000000000000000000000
(.right true 51562500000000000000000000
(.stop 255 t12491 t12517)
(.stop 359 t12491 t12515))
(.right true 51562500000000000000000000
(.stop 319 t12491 t12518)
(.left true 902809143066406250000000000
(.stop 255 t12509 t12516)
(.stop 255 t12510 t12516)))))
(.left false 843750000000000000000000000
(.right false 463750000000000000000000000
(.stop 255 t12492 t12513)
(.stop 255 t12492 t12514))
(.right false 463750000000000000000000000
(.left true 968002014160156250000000000
(.stop 255 t12511 t12513)
(.stop 191 t12512 t12513))
(.left true 968002014160156250000000000
(.right true 51562500000000000000000000
(.stop 191 t12511 t12518)
(.stop 255 t12511 t12516))
(.stop 191 t12512 t12514))))))))))
(.right false 265000000000000000000000000
(.left false 812500000000000000000000000
(.left true 1141547851562500000000000000
(.right false 132500000000000000000000000
(.left true 1070318603515625000000000000
(.stop 95 t12523 t12261)
(.stop 63 t12524 t12261))
(.left true 1070318603515625000000000000
(.right false 198750000000000000000000000
(.stop 95 t12523 t12369)
(.stop 127 t12523 t12370))
(.stop 95 t12524 t12263)))
(.stop 95 t12525 t12253))
(.left true 1141547851562500000000000000
(.right false 132500000000000000000000000
(.left true 1070318603515625000000000000
(.left false 843750000000000000000000000
(.stop 95 t12526 t12261)
(.stop 127 t12527 t12261))
(.stop 95 t12528 t12261))
(.right false 198750000000000000000000000
(.left true 1070318603515625000000000000
(.left false 843750000000000000000000000
(.stop 95 t12526 t12369)
(.stop 127 t12527 t12369))
(.stop 95 t12528 t12369))
(.left true 1070318603515625000000000000
(.left false 843750000000000000000000000
(.stop 127 t12526 t12370)
(.stop 159 t12527 t12370))
(.stop 127 t12528 t12370))))
(.right false 132500000000000000000000000
(.stop 95 t12529 t12261)
(.stop 95 t12529 t12263))))
(.left false 812500000000000000000000000
(.left true 1141547851562500000000000000
(.right false 397500000000000000000000000
(.left true 1070318603515625000000000000
(.right true 41250000000000000000000000
(.stop 127 t12523 t12372)
(.stop 159 t12523 t12371))
(.stop 95 t12524 t12256))
(.left true 1070318603515625000000000000
(.right true 41250000000000000000000000
(.stop 127 t12523 t12266)
(.stop 191 t12523 t12265))
(.stop 127 t12524 t12258)))
(.right false 397500000000000000000000000
(.stop 95 t12525 t12256)
(.stop 95 t12525 t12258)))
(.left true 1141547851562500000000000000
(.right false 397500000000000000000000000
(.right true 41250000000000000000000000
(.left true 1070318603515625000000000000
(.left false 843750000000000000000000000
(.stop 127 t12526 t12372)
(.stop 159 t12527 t12372))
(.stop 127 t12528 t12372))
(.left true 1070318603515625000000000000
(.left false 843750000000000000000000000
(.stop 159 t12526 t12371)
(.right false 331250000000000000000000000
(.stop 127 t12527 t12408)
(.stop 159 t12527 t12409)))
(.stop 127 t12528 t12371)))
(.right true 41250000000000000000000000
(.left true 1070318603515625000000000000
(.left false 843750000000000000000000000
(.stop 127 t12526 t12266)
(.stop 159 t12527 t12266))
(.stop 127 t12528 t12266))
(.left true 1070318603515625000000000000
(.left false 843750000000000000000000000
(.stop 159 t12526 t12265)
(.stop 255 t12527 t12265))
(.stop 159 t12528 t12265))))
(.right false 397500000000000000000000000
(.stop 127 t12529 t12256)
(.stop 127 t12529 t12258))))))
(.right false 265000000000000000000000000
(.left true 1001503906250000000000000000
(.right false 132500000000000000000000000
(.left false 937500000000000000000000000
(.left true 871118164062500000000000000
(.right false 66250000000000000000000000
(.left true 809547119140625000000000000
(.left false 906250000000000000000000000
(.stop 127 t12530 t12437)
(.stop 127 t12531 t12437))
(.left false 906250000000000000000000000
(.stop 159 t12532 t12437)
(.stop 191 t12533 t12437)))
(.left true 809547119140625000000000000
(.left false 906250000000000000000000000
(.stop 159 t12530 t12438)
(.right true 41250000000000000000000000
(.stop 127 t12531 t12489)
(.stop 159 t12531 t12488)))
(.left false 906250000000000000000000000
(.right true 41250000000000000000000000
(.stop 191 t12532 t12489)
(.right false 99375000000000000000000000
(.stop 159 t12532 t12534)
(.stop 159 t12532 t12535)))
(.right true 41250000000000000000000000
(.right false 99375000000000000000000000
(.stop 159 t12533 t12536)
(.stop 159 t12533 t12537))
(.right false 99375000000000000000000000
(.stop 159 t12533 t12534)
(.stop 159 t12533 t12535))))))
(.right false 66250000000000000000000000
(.left true 935103759765625000000000000
(.left false 906250000000000000000000000
(.stop 127 t12538 t12437)
(.left true 902809143066406250000000000
(.stop 159 t12539 t12437)
(.stop 159 t12540 t12437)))
(.left false 906250000000000000000000000
(.stop 127 t12541 t12437)
(.left true 968002014160156250000000000
(.stop 127 t12542 t12437)
(.stop 127 t12543 t12437))))
(.left true 935103759765625000000000000
(.left false 906250000000000000000000000
(.right true 41250000000000000000000000
(.stop 159 t12538 t12489)
(.right false 99375000000000000000000000
(.stop 127 t12538 t12534)
(.stop 159 t12538 t12535)))
(.right true 41250000000000000000000000
(.left true 902809143066406250000000000
(.stop 191 t12539 t12489)
(.stop 191 t12540 t12489))
(.right false 99375000000000000000000000
(.stop 159 t12544 t12534)
(.stop 191 t12544 t12535))))
(.left false 906250000000000000000000000
(.right false 99375000000000000000000000
(.stop 127 t12541 t12545)
(.stop 159 t12541 t12546))
(.right false 99375000000000000000000000
(.left true 968002014160156250000000000
(.stop 159 t12542 t12545)
(.stop 127 t12543 t12545))
(.right true 41250000000000000000000000
(.stop 191 t12547 t12537)
(.stop 191 t12547 t12535)))))))
(.left true 871118164062500000000000000
(.right false 66250000000000000000000000
(.left true 809547119140625000000000000
(.left false 968750000000000000000000000
(.stop 127 t12548 t12437)
(.stop 127 t12549 t12437))
(.left false 968750000000000000000000000
(.right false 33125000000000000000000000
(.stop 159 t12550 t12551)
(.stop 159 t12550 t12552))
(.right false 33125000000000000000000000
(.stop 159 t12553 t12551)
(.stop 159 t12553 t12552))))
(.left true 809547119140625000000000000
(.left false 968750000000000000000000000
(.right true 41250000000000000000000000
(.stop 159 t12548 t12489)
(.stop 159 t12548 t12488))
(.right true 41250000000000000000000000
(.stop 159 t12549 t12489)
(.stop 159 t12549 t12488)))
(.left false 968750000000000000000000000
(.right true 41250000000000000000000000
(.right false 99375000000000000000000000
(.stop 159 t12550 t12536)
(.stop 255 t12550 t12537))
(.right false 99375000000000000000000000
(.stop 159 t12550 t12534)
(.stop 191 t12550 t12535)))
(.right true 41250000000000000000000000
(.right false 99375000000000000000000000
(.stop 191 t12553 t12536)
(.left true 840030822753906250000000000
(.stop 159 t12554 t12537)
(.stop 159 t12555 t12537)))
(.right false 99375000000000000000000000
(.stop 159 t12553 t12534)
(.stop 191 t12553 t12535))))))
(.right false 66250000000000000000000000
(.left false 968750000000000000000000000
(.left true 935103759765625000000000000
(.left true 902809143066406250000000000
(.right false 33125000000000000000000000
(.stop 127 t12556 t12551)
(.stop 159 t12556 t12552))
(.right false 33125000000000000000000000
(.stop 127 t12557 t12551)
(.stop 159 t12557 t12552)))
(.left true 968002014160156250000000000
(.left false 953125000000000000000000000
(.stop 127 t12558 t12437)
(.stop 159 t12559 t12437))
(.stop 159 t12560 t12437)))
(.left true 935103759765625000000000000
(.left true 902809143066406250000000000
(.right false 33125000000000000000000000
(.stop 159 t12561 t12551)
(.stop 159 t12561 t12552))
(.right false 33125000000000000000000000
(.stop 159 t12562 t12551)
(.stop 191 t12562 t12552)))
(.left true 968002014160156250000000000
(.left false 984375000000000000000000000
(.stop 159 t12563 t12437)
(.stop 159 t12564 t12437))
(.left false 984375000000000000000000000
(.stop 127 t12565 t12437)
(.stop 159 t12566 t12437)))))
(.left true 935103759765625000000000000
(.left false 968750000000000000000000000
(.right true 41250000000000000000000000
(.left true 902809143066406250000000000
(.right false 99375000000000000000000000
(.stop 159 t12556 t12536)
(.stop 191 t12556 t12537))
(.right false 99375000000000000000000000
(.stop 159 t12557 t12536)
(.stop 191 t12557 t12537)))
(.right false 99375000000000000000000000
(.left true 902809143066406250000000000
(.stop 159 t12556 t12534)
(.stop 159 t12557 t12534))
(.left true 902809143066406250000000000
(.stop 159 t12556 t12535)
(.stop 191 t12557 t12535))))
(.right true 41250000000000000000000000
(.right false 99375000000000000000000000
(.left true 902809143066406250000000000
(.stop 159 t12561 t12536)
(.stop 191 t12562 t12536))
(.left true 902809143066406250000000000
(.stop 255 t12561 t12537)
(.left false 984375000000000000000000000
(.stop 159 t12567 t12537)
(.stop 159 t12568 t12537))))
(.right false 99375000000000000000000000
(.left true 902809143066406250000000000
(.stop 159 t12561 t12534)
(.stop 159 t12562 t12534))
(.left true 902809143066406250000000000
(.stop 191 t12561 t12535)
(.stop 191 t12562 t12535)))))
(.left false 968750000000000000000000000
(.right true 41250000000000000000000000
(.left true 968002014160156250000000000
(.left false 953125000000000000000000000
(.stop 159 t12558 t12489)
(.stop 191 t12559 t12489))
(.stop 191 t12560 t12489))
(.right false 99375000000000000000000000
(.left true 968002014160156250000000000
(.stop 159 t12569 t12534)
(.stop 159 t12560 t12534))
(.left true 968002014160156250000000000
(.stop 159 t12569 t12535)
(.stop 159 t12560 t12535))))
(.right true 41250000000000000000000000
(.left true 968002014160156250000000000
(.left false 984375000000000000000000000
(.right false 99375000000000000000000000
(.stop 159 t12563 t12536)
(.stop 159 t12563 t12537))
(.right false 99375000000000000000000000
(.stop 159 t12564 t12536)
(.stop 159 t12564 t12537)))
(.left false 984375000000000000000000000
(.stop 159 t12565 t12489)
(.stop 191 t12566 t12489)))
(.right false 99375000000000000000000000
(.left true 968002014160156250000000000
(.stop 159 t12570 t12534)
(.stop 159 t12571 t12534))
(.left true 968002014160156250000000000
(.stop 191 t12570 t12535)
(.stop 191 t12571 t12535)))))))))
(.left false 937500000000000000000000000
(.left true 871118164062500000000000000
(.right false 198750000000000000000000000
(.right true 41250000000000000000000000
(.left true 809547119140625000000000000
(.left false 906250000000000000000000000
(.stop 159 t12530 t12448)
(.stop 159 t12531 t12448))
(.left false 906250000000000000000000000
(.right true 24062500000000000000000000
(.stop 159 t12532 t12573)
(.stop 191 t12532 t12572))
(.right true 24062500000000000000000000
(.stop 159 t12533 t12573)
(.stop 255 t12533 t12572))))
(.left true 809547119140625000000000000
(.left false 906250000000000000000000000
(.stop 191 t12530 t12447)
(.stop 191 t12531 t12447))
(.left false 906250000000000000000000000
(.right false 165625000000000000000000000
(.stop 159 t12532 t12496)
(.stop 191 t12532 t12497))
(.right false 165625000000000000000000000
(.stop 191 t12533 t12496)
(.stop 255 t12533 t12497)))))
(.right true 41250000000000000000000000
(.left true 809547119140625000000000000
(.left false 906250000000000000000000000
(.stop 159 t12530 t12390)
(.stop 191 t12531 t12390))
(.left false 906250000000000000000000000
(.right true 24062500000000000000000000
(.stop 159 t12532 t12463)
(.stop 191 t12532 t12462))
(.right true 24062500000000000000000000
(.stop 159 t12533 t12463)
(.stop 255 t12533 t12462))))
(.left true 809547119140625000000000000
(.left false 906250000000000000000000000
(.stop 191 t12530 t12389)
(.stop 255 t12531 t12389))
(.left false 906250000000000000000000000
(.right false 231875000000000000000000000
(.stop 255 t12532 t12574)
(.left true 840030822753906250000000000
(.stop 191 t12575 t12576)
(.stop 191 t12577 t12576)))
(.right false 231875000000000000000000000
(.left true 840030822753906250000000000
(.stop 159 t12578 t12574)
(.stop 191 t12579 t12574))
(.left true 840030822753906250000000000
(.stop 191 t12578 t12576)
(.stop 255 t12579 t12576)))))))
(.right false 198750000000000000000000000
(.left true 935103759765625000000000000
(.left false 906250000000000000000000000
(.right true 41250000000000000000000000
(.right true 24062500000000000000000000
(.stop 127 t12538 t12573)
(.stop 159 t12538 t12572))
(.right false 165625000000000000000000000
(.stop 159 t12538 t12496)
(.stop 191 t12538 t12497)))
(.right true 41250000000000000000000000
(.right true 24062500000000000000000000
(.stop 159 t12544 t12573)
(.left true 902809143066406250000000000
(.stop 191 t12539 t12572)
(.stop 191 t12540 t12572)))
(.right false 165625000000000000000000000
(.stop 255 t12544 t12496)
(.left true 902809143066406250000000000
(.stop 191 t12539 t12497)
(.stop 191 t12540 t12497)))))
(.left false 906250000000000000000000000
(.right true 41250000000000000000000000
(.right true 24062500000000000000000000
(.stop 127 t12541 t12573)
(.stop 159 t12541 t12572))
(.right false 165625000000000000000000000
(.stop 159 t12541 t12496)
(.stop 191 t12541 t12497)))
(.right true 41250000000000000000000000
(.right true 24062500000000000000000000
(.stop 159 t12547 t12573)
(.left true 968002014160156250000000000
(.stop 159 t12542 t12572)
(.stop 159 t12543 t12572)))
(.right false 165625000000000000000000000
(.stop 255 t12547 t12496)
(.left true 968002014160156250000000000
(.stop 191 t12542 t12497)
(.stop 159 t12543 t12497))))))
(.right true 41250000000000000000000000
(.left true 935103759765625000000000000
(.left false 906250000000000000000000000
(.right true 24062500000000000000000000
(.stop 159 t12538 t12463)
(.stop 191 t12538 t12462))
(.right true 24062500000000000000000000
(.stop 191 t12544 t12463)
(.left true 902809143066406250000000000
(.stop 191 t12539 t12462)
(.stop 191 t12540 t12462))))
(.left false 906250000000000000000000000
(.right true 24062500000000000000000000
(.stop 127 t12541 t12463)
(.stop 159 t12541 t12462))
(.right true 24062500000000000000000000
(.stop 191 t12547 t12463)
(.left true 968002014160156250000000000
(.stop 159 t12542 t12462)
(.stop 159 t12543 t12462)))))
(.left true 935103759765625000000000000
(.left false 906250000000000000000000000
(.left true 902809143066406250000000000
(.right false 231875000000000000000000000
(.stop 191 t12580 t12574)
(.stop 191 t12580 t12576))
(.right false 231875000000000000000000000
(.stop 191 t12581 t12574)
(.stop 191 t12581 t12576)))
(.left true 902809143066406250000000000
(.right false 231875000000000000000000000
(.stop 255 t12539 t12574)
(.stop 319 t12539 t12576))
(.right false 231875000000000000000000000
(.stop 255 t12540 t12574)
(.stop 255 t12540 t12576))))
(.left false 906250000000000000000000000
(.left true 968002014160156250000000000
(.stop 255 t12582 t12389)
(.stop 159 t12583 t12389))
(.left true 968002014160156250000000000
(.right false 231875000000000000000000000
(.stop 191 t12542 t12574)
(.stop 255 t12542 t12576))
(.stop 255 t12543 t12389)))))))
(.left true 871118164062500000000000000
(.right false 198750000000000000000000000
(.right true 41250000000000000000000000
(.left true 809547119140625000000000000
(.left false 968750000000000000000000000
(.stop 191 t12548 t12448)
(.stop 191 t12549 t12448))
(.left false 968750000000000000000000000
(.right true 24062500000000000000000000
(.stop 191 t12550 t12573)
(.right false 165625000000000000000000000
(.stop 159 t12550 t12584)
(.stop 191 t12550 t12585)))
(.right true 24062500000000000000000000
(.stop 191 t12553 t12573)
(.right false 165625000000000000000000000
(.stop 191 t12553 t12584)
(.stop 191 t12553 t12585)))))
(.left true 809547119140625000000000000
(.left false 968750000000000000000000000
(.stop 255 t12548 t12447)
(.stop 255 t12549 t12447))
(.left false 968750000000000000000000000
(.right false 165625000000000000000000000
(.stop 255 t12550 t12496)
(.stop 255 t12550 t12497))
(.right false 165625000000000000000000000
(.stop 255 t12553 t12496)
(.left true 840030822753906250000000000
(.stop 159 t12554 t12497)
(.stop 191 t12555 t12497))))))
(.right true 41250000000000000000000000
(.left true 809547119140625000000000000
(.left false 968750000000000000000000000
(.stop 255 t12548 t12390)
(.right true 24062500000000000000000000
(.stop 127 t12549 t12463)
(.stop 159 t12549 t12462)))
(.left false 968750000000000000000000000
(.right true 24062500000000000000000000
(.stop 191 t12550 t12463)
(.stop 319 t12550 t12462))
(.right true 24062500000000000000000000
(.stop 191 t12553 t12463)
(.left true 840030822753906250000000000
(.stop 159 t12554 t12462)
(.stop 191 t12555 t12462)))))
(.left true 809547119140625000000000000
(.left false 968750000000000000000000000
(.stop 255 t12548 t12389)
(.stop 255 t12549 t12389))
(.left false 968750000000000000000000000
(.right false 231875000000000000000000000
(.left true 840030822753906250000000000
(.stop 191 t12586 t12574)
(.stop 255 t12587 t12574))
(.left true 840030822753906250000000000
(.stop 191 t12586 t12576)
(.stop 255 t12587 t12576)))
(.right false 231875000000000000000000000
(.left true 840030822753906250000000000
(.stop 191 t12554 t12574)
(.stop 255 t12555 t12574))
(.right true 51562500000000000000000000
(.stop 255 t12553 t12589)
(.stop 319 t12553 t12588)))))))
(.right false 198750000000000000000000000
(.left true 935103759765625000000000000
(.right true 41250000000000000000000000
(.left false 968750000000000000000000000
(.right true 24062500000000000000000000
(.left true 902809143066406250000000000
(.stop 159 t12556 t12573)
(.stop 159 t12557 t12573))
(.left true 902809143066406250000000000
(.stop 319 t12556 t12572)
(.left false 953125000000000000000000000
(.stop 159 t12590 t12572)
(.stop 191 t12591 t12572))))
(.right true 24062500000000000000000000
(.left true 902809143066406250000000000
(.stop 191 t12561 t12573)
(.left false 984375000000000000000000000
(.stop 159 t12567 t12573)
(.stop 159 t12568 t12573)))
(.left true 902809143066406250000000000
(.right false 165625000000000000000000000
(.stop 159 t12561 t12584)
(.stop 191 t12561 t12585))
(.right false 165625000000000000000000000
(.stop 191 t12562 t12584)
(.stop 191 t12562 t12585)))))
(.left false 968750000000000000000000000
(.right false 165625000000000000000000000
(.left true 902809143066406250000000000
(.stop 191 t12556 t12496)
(.stop 191 t12557 t12496))
(.left true 902809143066406250000000000
(.stop 255 t12556 t12497)
(.stop 255 t12557 t12497)))
(.right false 165625000000000000000000000
(.left true 902809143066406250000000000
(.stop 255 t12561 t12496)
(.stop 255 t12562 t12496))
(.left true 902809143066406250000000000
(.stop 255 t12561 t12497)
(.stop 319 t12562 t12497)))))
(.left false 968750000000000000000000000
(.right true 41250000000000000000000000
(.right true 24062500000000000000000000
(.left true 968002014160156250000000000
(.stop 159 t12569 t12573)
(.stop 159 t12560 t12573))
(.left true 968002014160156250000000000
(.stop 359 t12569 t12572)
(.stop 191 t12560 t12572)))
(.right false 165625000000000000000000000
(.left true 968002014160156250000000000
(.stop 191 t12569 t12496)
(.stop 159 t12560 t12496))
(.left true 968002014160156250000000000
(.stop 255 t12569 t12497)
(.stop 191 t12560 t12497))))
(.right true 41250000000000000000000000
(.right true 24062500000000000000000000
(.left true 968002014160156250000000000
(.left false 984375000000000000000000000
(.stop 159 t12563 t12573)
(.stop 159 t12564 t12573))
(.stop 159 t12571 t12573))
(.left true 968002014160156250000000000
(.left false 984375000000000000000000000
(.stop 191 t12563 t12572)
(.stop 191 t12564 t12572))
(.left false 984375000000000000000000000
(.stop 159 t12565 t12572)
(.stop 159 t12566 t12572))))
(.right false 165625000000000000000000000
(.left true 968002014160156250000000000
(.stop 255 t12570 t12496)
(.stop 191 t12571 t12496))
(.left true 968002014160156250000000000
(.stop 319 t12570 t12497)
(.stop 255 t12571 t12497))))))
(.right true 41250000000000000000000000
(.left true 935103759765625000000000000
(.left false 968750000000000000000000000
(.right true 24062500000000000000000000
(.left true 902809143066406250000000000
(.stop 159 t12556 t12463)
(.stop 159 t12557 t12463))
(.left true 902809143066406250000000000
(.stop 255 t12556 t12462)
(.stop 255 t12557 t12462)))
(.right true 24062500000000000000000000
(.left true 902809143066406250000000000
(.stop 191 t12561 t12463)
(.left false 984375000000000000000000000
(.stop 159 t12567 t12463)
(.stop 159 t12568 t12463)))
(.left true 902809143066406250000000000
(.stop 255 t12561 t12462)
(.left false 984375000000000000000000000
(.stop 191 t12567 t12462)
(.stop 191 t12568 t12462)))))
(.left false 968750000000000000000000000
(.right true 24062500000000000000000000
(.left true 968002014160156250000000000
(.stop 159 t12569 t12463)
(.stop 159 t12560 t12463))
(.left true 968002014160156250000000000
(.stop 255 t12569 t12462)
(.stop 191 t12560 t12462)))
(.right true 24062500000000000000000000
(.left true 968002014160156250000000000
(.left false 984375000000000000000000000
(.stop 159 t12563 t12463)
(.stop 159 t12564 t12463))
(.stop 191 t12571 t12463))
(.left true 968002014160156250000000000
(.left false 984375000000000000000000000
(.stop 191 t12563 t12462)
(.stop 191 t12564 t12462))
(.stop 255 t12571 t12462)))))
(.left true 935103759765625000000000000
(.left false 968750000000000000000000000
(.right false 231875000000000000000000000
(.left true 902809143066406250000000000
(.stop 319 t12556 t12574)
(.stop 359 t12557 t12574))
(.left true 902809143066406250000000000
(.right true 51562500000000000000000000
(.stop 255 t12556 t12589)
(.stop 255 t12556 t12588))
(.left false 953125000000000000000000000
(.stop 255 t12590 t12576)
(.stop 255 t12591 t12576))))
(.right false 231875000000000000000000000
(.left true 902809143066406250000000000
(.left false 984375000000000000000000000
(.stop 255 t12592 t12574)
(.stop 255 t12593 t12574))
(.left false 984375000000000000000000000
(.stop 255 t12567 t12574)
(.stop 255 t12568 t12574)))
(.left true 902809143066406250000000000
(.right true 51562500000000000000000000
(.stop 255 t12561 t12589)
(.stop 255 t12561 t12588))
(.right true 51562500000000000000000000
(.stop 255 t12562 t12589)
(.stop 319 t12562 t12588)))))
(.left false 968750000000000000000000000
(.left true 968002014160156250000000000
(.right false 231875000000000000000000000
(.stop 319 t12569 t12574)
(.left false 953125000000000000000000000
(.stop 191 t12558 t12576)
(.stop 255 t12559 t12576)))
(.right false 231875000000000000000000000
(.stop 255 t12560 t12574)
(.stop 255 t12560 t12576)))
(.left true 968002014160156250000000000
(.right false 231875000000000000000000000
(.left false 984375000000000000000000000
(.stop 255 t12563 t12574)
(.stop 255 t12564 t12574))
(.left false 984375000000000000000000000
(.stop 255 t12563 t12576)
(.stop 255 t12564 t12576)))
(.right false 231875000000000000000000000
(.stop 319 t12571 t12574)
(.left false 984375000000000000000000000
(.stop 191 t12565 t12576)
(.stop 255 t12566 t12576)))))))))))
(.left false 937500000000000000000000000
(.left true 1141547851562500000000000000
(.right false 132500000000000000000000000
(.left false 906250000000000000000000000
(.left true 1070318603515625000000000000
(.right false 66250000000000000000000000
(.stop 95 t12594 t12437)
(.stop 127 t12594 t12438))
(.stop 95 t12595 t12261))
(.left true 1070318603515625000000000000
(.right false 66250000000000000000000000
(.stop 127 t12596 t12437)
(.stop 159 t12596 t12438))
(.stop 127 t12597 t12261)))
(.right false 198750000000000000000000000
(.left true 1070318603515625000000000000
(.left false 906250000000000000000000000
(.stop 255 t12594 t12369)
(.right true 41250000000000000000000000
(.stop 159 t12596 t12448)
(.stop 159 t12596 t12447)))
(.left false 906250000000000000000000000
(.stop 95 t12595 t12369)
(.stop 127 t12597 t12369)))
(.left true 1070318603515625000000000000
(.left false 906250000000000000000000000
(.right true 41250000000000000000000000
(.stop 127 t12594 t12390)
(.stop 159 t12594 t12389))
(.right true 41250000000000000000000000
(.stop 159 t12596 t12390)
(.stop 255 t12596 t12389)))
(.left false 906250000000000000000000000
(.stop 127 t12595 t12370)
(.stop 127 t12597 t12370)))))
(.right false 132500000000000000000000000
(.stop 127 t12598 t12261)
(.left false 906250000000000000000000000
(.stop 95 t12599 t12263)
(.stop 127 t12600 t12263))))
(.left true 1141547851562500000000000000
(.right false 132500000000000000000000000
(.left false 968750000000000000000000000
(.left true 1070318603515625000000000000
(.right false 66250000000000000000000000
(.stop 127 t12601 t12437)
(.right false 99375000000000000000000000
(.stop 159 t12601 t12545)
(.stop 191 t12601 t12546)))
(.stop 127 t12602 t12261))
(.left true 1070318603515625000000000000
(.right false 66250000000000000000000000
(.left true 1035609436035156250000000000
(.stop 127 t12603 t12437)
(.stop 127 t12604 t12437))
(.right true 41250000000000000000000000
(.left true 1035609436035156250000000000
(.stop 159 t12603 t12489)
(.stop 127 t12604 t12489))
(.right false 99375000000000000000000000
(.stop 159 t12605 t12534)
(.stop 191 t12605 t12535))))
(.right false 66250000000000000000000000
(.stop 127 t12606 t12437)
(.stop 127 t12606 t12438))))
(.right false 198750000000000000000000000
(.left false 968750000000000000000000000
(.left true 1070318603515625000000000000
(.right true 41250000000000000000000000
(.left true 1035609436035156250000000000
(.stop 159 t12607 t12448)
(.stop 127 t12608 t12448))
(.right false 165625000000000000000000000
(.stop 159 t12601 t12496)
(.stop 191 t12601 t12497)))
(.stop 127 t12602 t12369))
(.left true 1070318603515625000000000000
(.right true 41250000000000000000000000
(.right true 24062500000000000000000000
(.stop 159 t12605 t12573)
(.left true 1035609436035156250000000000
(.stop 159 t12603 t12572)
(.stop 127 t12604 t12572)))
(.right false 165625000000000000000000000
(.stop 191 t12605 t12496)
(.stop 255 t12605 t12497)))
(.stop 191 t12606 t12369)))
(.left true 1070318603515625000000000000
(.right true 41250000000000000000000000
(.left false 968750000000000000000000000
(.right true 24062500000000000000000000
(.stop 159 t12601 t12463)
(.stop 159 t12601 t12462))
(.right true 24062500000000000000000000
(.stop 159 t12605 t12463)
(.stop 255 t12605 t12462)))
(.left false 968750000000000000000000000
(.left true 1035609436035156250000000000
(.stop 191 t12607 t12389)
(.stop 159 t12608 t12389))
(.left true 1035609436035156250000000000
(.left false 984375000000000000000000000
(.stop 191 t12609 t12389)
(.stop 191 t12610 t12389))
(.stop 159 t12604 t12389))))
(.left false 968750000000000000000000000
(.stop 159 t12602 t12370)
(.right true 41250000000000000000000000
(.stop 127 t12606 t12390)
(.stop 159 t12606 t12389))))))
(.right false 132500000000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t12611 t12261)
(.stop 127 t12612 t12261))
(.right false 198750000000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t12611 t12369)
(.stop 127 t12612 t12369))
(.left false 968750000000000000000000000
(.stop 127 t12611 t12370)
(.stop 127 t12612 t12370)))))))
(.left true 1001503906250000000000000000
(.right false 397500000000000000000000000
(.left true 871118164062500000000000000
(.left false 937500000000000000000000000
(.right true 41250000000000000000000000
(.right true 24062500000000000000000000
(.left true 809547119140625000000000000
(.left false 906250000000000000000000000
(.stop 159 t12530 t12465)
(.stop 159 t12531 t12465))
(.left false 906250000000000000000000000
(.right false 331250000000000000000000000
(.stop 159 t12532 t12615)
(.stop 159 t12532 t12616))
(.right false 331250000000000000000000000
(.stop 159 t12533 t12615)
(.stop 159 t12533 t12616))))
(.left true 809547119140625000000000000
(.left false 906250000000000000000000000
(.stop 255 t12530 t12464)
(.stop 255 t12531 t12464))
(.left false 906250000000000000000000000
(.right false 331250000000000000000000000
(.stop 191 t12532 t12507)
(.stop 191 t12532 t12508))
(.right false 331250000000000000000000000
(.stop 255 t12533 t12507)
(.stop 255 t12533 t12508)))))
(.right false 331250000000000000000000000
(.left true 809547119140625000000000000
(.left false 906250000000000000000000000
(.stop 255 t12530 t12408)
(.stop 255 t12531 t12408))
(.left false 906250000000000000000000000
(.right true 51562500000000000000000000
(.stop 319 t12532 t12614)
(.left true 840030822753906250000000000
(.stop 191 t12575 t12613)
(.stop 255 t12577 t12613)))
(.right true 51562500000000000000000000
(.left true 840030822753906250000000000
(.stop 191 t12578 t12614)
(.stop 255 t12579 t12614))
(.left true 840030822753906250000000000
(.stop 255 t12578 t12613)
(.stop 255 t12579 t12613)))))
(.left true 809547119140625000000000000
(.left false 906250000000000000000000000
(.right true 51562500000000000000000000
(.stop 191 t12530 t12473)
(.stop 255 t12530 t12472))
(.right true 51562500000000000000000000
(.stop 191 t12531 t12473)
(.stop 255 t12531 t12472)))
(.left false 906250000000000000000000000
(.right true 51562500000000000000000000
(.stop 359 t12532 t12473)
(.left true 840030822753906250000000000
(.stop 255 t12575 t12472)
(.stop 255 t12577 t12472)))
(.right true 51562500000000000000000000
(.left true 840030822753906250000000000
(.stop 191 t12578 t12473)
(.stop 255 t12579 t12473))
(.left true 840030822753906250000000000
(.stop 255 t12578 t12472)
(.stop 319 t12579 t12472)))))))
(.right true 41250000000000000000000000
(.right true 24062500000000000000000000
(.left true 809547119140625000000000000
(.left false 968750000000000000000000000
(.stop 159 t12548 t12465)
(.stop 159 t12549 t12465))
(.left false 968750000000000000000000000
(.right false 331250000000000000000000000
(.stop 191 t12550 t12615)
(.stop 191 t12550 t12616))
(.right false 331250000000000000000000000
(.stop 255 t12553 t12615)
(.stop 255 t12553 t12616))))
(.left true 809547119140625000000000000
(.left false 968750000000000000000000000
(.right false 331250000000000000000000000
(.stop 159 t12548 t12507)
(.stop 159 t12548 t12508))
(.stop 359 t12549 t12464))
(.left false 968750000000000000000000000
(.right false 331250000000000000000000000
(.stop 255 t12550 t12507)
(.stop 255 t12550 t12508))
(.right false 331250000000000000000000000
(.left true 840030822753906250000000000
(.stop 159 t12554 t12507)
(.stop 191 t12555 t12507))
(.stop 319 t12553 t12508)))))
(.right false 331250000000000000000000000
(.left true 809547119140625000000000000
(.left false 968750000000000000000000000
(.right true 51562500000000000000000000
(.stop 191 t12548 t12614)
(.stop 255 t12548 t12613))
(.right true 51562500000000000000000000
(.stop 191 t12549 t12614)
(.stop 255 t12549 t12613)))
(.left false 968750000000000000000000000
(.right true 51562500000000000000000000
(.left true 840030822753906250000000000
(.stop 191 t12586 t12614)
(.stop 255 t12587 t12614))
(.left true 840030822753906250000000000
(.stop 255 t12586 t12613)
(.stop 319 t12587 t12613)))
(.right true 51562500000000000000000000
(.left true 840030822753906250000000000
(.stop 191 t12554 t12614)
(.stop 255 t12555 t12614))
(.left true 840030822753906250000000000
(.stop 255 t12554 t12613)
(.stop 319 t12555 t12613)))))
(.left true 809547119140625000000000000
(.left false 968750000000000000000000000
(.right true 51562500000000000000000000
(.stop 191 t12548 t12473)
(.stop 255 t12548 t12472))
(.right true 51562500000000000000000000
(.stop 191 t12549 t12473)
(.stop 255 t12549 t12472)))
(.left false 968750000000000000000000000
(.right true 51562500000000000000000000
(.left true 840030822753906250000000000
(.stop 255 t12586 t12473)
(.stop 255 t12587 t12473))
(.left true 840030822753906250000000000
(.stop 255 t12586 t12472)
(.stop 319 t12587 t12472)))
(.right true 51562500000000000000000000
(.left true 840030822753906250000000000
(.stop 255 t12554 t12473)
(.stop 255 t12555 t12473))
(.left true 840030822753906250000000000
(.stop 255 t12554 t12472)
(.stop 319 t12555 t12472))))))))
(.left false 937500000000000000000000000
(.right true 41250000000000000000000000
(.left true 935103759765625000000000000
(.left false 906250000000000000000000000
(.right true 24062500000000000000000000
(.left true 902809143066406250000000000
(.stop 159 t12580 t12465)
(.stop 159 t12581 t12465))
(.right false 331250000000000000000000000
(.stop 191 t12538 t12507)
(.stop 255 t12538 t12508)))
(.right true 24062500000000000000000000
(.right false 331250000000000000000000000
(.stop 191 t12544 t12615)
(.stop 191 t12544 t12616))
(.right false 331250000000000000000000000
(.left true 902809143066406250000000000
(.stop 191 t12539 t12507)
(.stop 191 t12540 t12507))
(.left true 902809143066406250000000000
(.stop 191 t12539 t12508)
(.stop 191 t12540 t12508)))))
(.left false 906250000000000000000000000
(.right true 24062500000000000000000000
(.stop 191 t12541 t12465)
(.right false 331250000000000000000000000
(.stop 191 t12541 t12507)
(.stop 191 t12541 t12508)))
(.right true 24062500000000000000000000
(.left true 968002014160156250000000000
(.stop 255 t12542 t12465)
(.stop 159 t12543 t12465))
(.right false 331250000000000000000000000
(.left true 968002014160156250000000000
(.stop 191 t12542 t12507)
(.stop 159 t12543 t12507))
(.left true 968002014160156250000000000
(.stop 191 t12542 t12508)
(.stop 159 t12543 t12508))))))
(.left true 935103759765625000000000000
(.right false 331250000000000000000000000
(.left false 906250000000000000000000000
(.left true 902809143066406250000000000
(.right true 51562500000000000000000000
(.stop 255 t12580 t12614)
(.stop 255 t12580 t12613))
(.right true 51562500000000000000000000
(.stop 255 t12581 t12614)
(.stop 255 t12581 t12613)))
(.left true 902809143066406250000000000
(.right true 51562500000000000000000000
(.stop 255 t12539 t12614)
(.stop 359 t12539 t12613))
(.right true 51562500000000000000000000
(.stop 255 t12540 t12614)
(.stop 359 t12540 t12613))))
(.left false 906250000000000000000000000
(.right true 51562500000000000000000000
(.left true 902809143066406250000000000
(.stop 255 t12580 t12473)
(.stop 255 t12581 t12473))
(.left true 902809143066406250000000000
(.stop 319 t12580 t12472)
(.stop 255 t12581 t12472)))
(.right true 51562500000000000000000000
(.left true 902809143066406250000000000
(.stop 319 t12539 t12473)
(.stop 319 t12540 t12473))
(.left true 902809143066406250000000000
(.stop 359 t12539 t12472)
(.stop 359 t12540 t12472)))))
(.left false 906250000000000000000000000
(.right false 331250000000000000000000000
(.left true 968002014160156250000000000
(.stop 359 t12582 t12408)
(.stop 191 t12583 t12408))
(.left true 968002014160156250000000000
(.right true 51562500000000000000000000
(.stop 255 t12582 t12473)
(.stop 255 t12582 t12472))
(.stop 255 t12583 t12409)))
(.right false 331250000000000000000000000
(.left true 968002014160156250000000000
(.right true 51562500000000000000000000
(.stop 255 t12542 t12614)
(.stop 319 t12542 t12613))
(.left false 921875000000000000000000000
(.stop 191 t12617 t12408)
(.stop 255 t12618 t12408)))
(.left true 968002014160156250000000000
(.right true 51562500000000000000000000
(.stop 255 t12542 t12473)
(.stop 359 t12542 t12472))
(.right true 51562500000000000000000000
(.stop 255 t12543 t12473)
(.stop 255 t12543 t12472)))))))
(.right true 41250000000000000000000000
(.left true 935103759765625000000000000
(.left false 968750000000000000000000000
(.right true 24062500000000000000000000
(.right false 331250000000000000000000000
(.left true 902809143066406250000000000
(.stop 159 t12556 t12615)
(.stop 159 t12557 t12615))
(.left true 902809143066406250000000000
(.stop 191 t12556 t12616)
(.stop 191 t12557 t12616)))
(.right false 331250000000000000000000000
(.left true 902809143066406250000000000
(.stop 255 t12556 t12507)
(.stop 255 t12557 t12507))
(.left true 902809143066406250000000000
(.stop 255 t12556 t12508)
(.stop 255 t12557 t12508))))
(.right true 24062500000000000000000000
(.right false 331250000000000000000000000
(.left true 902809143066406250000000000
(.stop 191 t12561 t12615)
(.left false 984375000000000000000000000
(.stop 159 t12567 t12615)
(.stop 159 t12568 t12615)))
(.left true 902809143066406250000000000
(.stop 191 t12561 t12616)
(.left false 984375000000000000000000000
(.stop 159 t12567 t12616)
(.stop 159 t12568 t12616))))
(.right false 331250000000000000000000000
(.left true 902809143066406250000000000
(.stop 255 t12561 t12507)
(.left false 984375000000000000000000000
(.stop 191 t12567 t12507)
(.stop 191 t12568 t12507)))
(.left true 902809143066406250000000000
(.stop 255 t12561 t12508)
(.stop 319 t12562 t12508)))))
(.left false 968750000000000000000000000
(.right true 24062500000000000000000000
(.left true 968002014160156250000000000
(.right false 331250000000000000000000000
(.stop 159 t12569 t12615)
(.stop 159 t12569 t12616))
(.right false 331250000000000000000000000
(.stop 159 t12560 t12615)
(.stop 159 t12560 t12616)))
(.right false 331250000000000000000000000
(.left true 968002014160156250000000000
(.stop 255 t12569 t12507)
(.stop 191 t12560 t12507))
(.left true 968002014160156250000000000
(.stop 255 t12569 t12508)
(.stop 191 t12560 t12508))))
(.right true 24062500000000000000000000
(.left true 968002014160156250000000000
(.right false 331250000000000000000000000
(.left false 984375000000000000000000000
(.stop 159 t12563 t12615)
(.stop 159 t12564 t12615))
(.left false 984375000000000000000000000
(.stop 159 t12563 t12616)
(.stop 159 t12564 t12616)))
(.right false 331250000000000000000000000
(.stop 191 t12571 t12615)
(.stop 191 t12571 t12616)))
(.right false 331250000000000000000000000
(.left true 968002014160156250000000000
(.stop 359 t12570 t12507)
(.stop 255 t12571 t12507))
(.left true 968002014160156250000000000
(.stop 255 t12570 t12508)
(.stop 255 t12571 t12508))))))
(.left true 935103759765625000000000000
(.right false 331250000000000000000000000
(.left false 968750000000000000000000000
(.right true 51562500000000000000000000
(.left true 902809143066406250000000000
(.stop 319 t12556 t12614)
(.left false 953125000000000000000000000
(.stop 255 t12590 t12614)
(.stop 255 t12591 t12614)))
(.left true 902809143066406250000000000
(.left false 953125000000000000000000000
(.stop 255 t12619 t12613)
(.stop 319 t12620 t12613))
(.left false 953125000000000000000000000
(.stop 255 t12590 t12613)
(.stop 319 t12591 t12613))))
(.right true 51562500000000000000000000
(.left true 902809143066406250000000000
(.left false 984375000000000000000000000
(.stop 255 t12592 t12614)
(.stop 255 t12593 t12614))
(.left false 984375000000000000000000000
(.stop 255 t12567 t12614)
(.stop 255 t12568 t12614)))
(.left true 902809143066406250000000000
(.left false 984375000000000000000000000
(.stop 319 t12592 t12613)
(.stop 319 t12593 t12613))
(.left false 984375000000000000000000000
(.stop 319 t12567 t12613)
(.stop 319 t12568 t12613)))))
(.left false 968750000000000000000000000
(.right true 51562500000000000000000000
(.left true 902809143066406250000000000
(.stop 319 t12556 t12473)
(.left false 953125000000000000000000000
(.stop 255 t12590 t12473)
(.stop 255 t12591 t12473)))
(.left true 902809143066406250000000000
(.left false 953125000000000000000000000
(.stop 319 t12619 t12472)
(.stop 319 t12620 t12472))
(.left false 953125000000000000000000000
(.stop 319 t12590 t12472)
(.stop 319 t12591 t12472))))
(.right true 51562500000000000000000000
(.left true 902809143066406250000000000
(.left false 984375000000000000000000000
(.stop 255 t12592 t12473)
(.stop 255 t12593 t12473))
(.left false 984375000000000000000000000
(.stop 255 t12567 t12473)
(.stop 255 t12568 t12473)))
(.left true 902809143066406250000000000
(.left false 984375000000000000000000000
(.stop 319 t12592 t12472)
(.stop 319 t12593 t12472))
(.left false 984375000000000000000000000
(.stop 319 t12567 t12472)
(.stop 319 t12568 t12472))))))
(.right false 331250000000000000000000000
(.left false 968750000000000000000000000
(.left true 968002014160156250000000000
(.right true 51562500000000000000000000
(.left false 953125000000000000000000000
(.stop 255 t12558 t12614)
(.stop 255 t12559 t12614))
(.left false 953125000000000000000000000
(.stop 255 t12558 t12613)
(.stop 255 t12559 t12613)))
(.right true 51562500000000000000000000
(.stop 255 t12560 t12614)
(.stop 319 t12560 t12613)))
(.right true 51562500000000000000000000
(.left true 968002014160156250000000000
(.left false 984375000000000000000000000
(.stop 255 t12563 t12614)
(.stop 255 t12564 t12614))
(.stop 319 t12571 t12614))
(.left true 968002014160156250000000000
(.left false 984375000000000000000000000
(.stop 319 t12563 t12613)
(.stop 319 t12564 t12613))
(.left false 984375000000000000000000000
(.stop 255 t12565 t12613)
(.stop 255 t12566 t12613)))))
(.left false 968750000000000000000000000
(.right true 51562500000000000000000000
(.left true 968002014160156250000000000
(.stop 359 t12569 t12473)
(.stop 255 t12560 t12473))
(.left true 968002014160156250000000000
(.left false 953125000000000000000000000
(.stop 255 t12558 t12472)
(.stop 319 t12559 t12472))
(.stop 319 t12560 t12472)))
(.right true 51562500000000000000000000
(.left true 968002014160156250000000000
(.left false 984375000000000000000000000
(.stop 255 t12563 t12473)
(.stop 255 t12564 t12473))
(.stop 319 t12571 t12473))
(.left true 968002014160156250000000000
(.left false 984375000000000000000000000
(.stop 319 t12563 t12472)
(.stop 319 t12564 t12472))
(.stop 359 t12571 t12472)))))))))
(.left true 871118164062500000000000000
(.left false 937500000000000000000000000
(.right true 41250000000000000000000000
(.right true 24062500000000000000000000
(.left true 809547119140625000000000000
(.left false 906250000000000000000000000
(.stop 127 t12530 t12471)
(.stop 159 t12531 t12471))
(.left false 906250000000000000000000000
(.stop 191 t12532 t12471)
(.left true 840030822753906250000000000
(.stop 159 t12578 t12471)
(.stop 159 t12579 t12471))))
(.left true 809547119140625000000000000
(.left false 906250000000000000000000000
(.stop 191 t12530 t12470)
(.stop 191 t12531 t12470))
(.left false 906250000000000000000000000
(.right false 463750000000000000000000000
(.stop 255 t12532 t12519)
(.stop 255 t12532 t12520))
(.right false 463750000000000000000000000
(.stop 255 t12533 t12519)
(.stop 255 t12533 t12520)))))
(.left true 809547119140625000000000000
(.left false 906250000000000000000000000
(.right true 51562500000000000000000000
(.stop 319 t12530 t12477)
(.right false 463750000000000000000000000
(.stop 255 t12530 t12515)
(.stop 255 t12530 t12516)))
(.right true 51562500000000000000000000
(.stop 319 t12531 t12477)
(.right false 463750000000000000000000000
(.stop 255 t12531 t12515)
(.stop 255 t12531 t12516))))
(.left false 906250000000000000000000000
(.right true 51562500000000000000000000
(.right false 463750000000000000000000000
(.left true 840030822753906250000000000
(.stop 191 t12575 t12517)
(.stop 255 t12577 t12517))
(.left true 840030822753906250000000000
(.stop 255 t12575 t12518)
(.stop 255 t12577 t12518)))
(.right false 463750000000000000000000000
(.left true 840030822753906250000000000
(.stop 255 t12575 t12515)
(.stop 319 t12577 t12515))
(.left true 840030822753906250000000000
(.stop 255 t12575 t12516)
(.stop 319 t12577 t12516))))
(.right true 51562500000000000000000000
(.right false 463750000000000000000000000
(.left true 840030822753906250000000000
(.stop 255 t12578 t12517)
(.stop 255 t12579 t12517))
(.left true 840030822753906250000000000
(.stop 255 t12578 t12518)
(.stop 255 t12579 t12518)))
(.right false 463750000000000000000000000
(.left true 840030822753906250000000000
(.stop 255 t12578 t12515)
(.stop 319 t12579 t12515))
(.left true 840030822753906250000000000
(.stop 255 t12578 t12516)
(.stop 319 t12579 t12516)))))))
(.right true 41250000000000000000000000
(.right true 24062500000000000000000000
(.left true 809547119140625000000000000
(.left false 968750000000000000000000000
(.stop 159 t12548 t12471)
(.stop 159 t12549 t12471))
(.left false 968750000000000000000000000
(.left true 840030822753906250000000000
(.stop 159 t12586 t12471)
(.stop 191 t12587 t12471))
(.left true 840030822753906250000000000
(.stop 159 t12554 t12471)
(.stop 191 t12555 t12471))))
(.left true 809547119140625000000000000
(.left false 968750000000000000000000000
(.stop 191 t12548 t12470)
(.stop 191 t12549 t12470))
(.left false 968750000000000000000000000
(.right false 463750000000000000000000000
(.stop 255 t12550 t12519)
(.stop 255 t12550 t12520))
(.right false 463750000000000000000000000
(.stop 319 t12553 t12519)
(.stop 319 t12553 t12520)))))
(.left true 809547119140625000000000000
(.right true 51562500000000000000000000
(.left false 968750000000000000000000000
(.stop 319 t12548 t12477)
(.stop 319 t12549 t12477))
(.left false 968750000000000000000000000
(.right false 463750000000000000000000000
(.stop 255 t12548 t12515)
(.stop 255 t12548 t12516))
(.right false 463750000000000000000000000
(.stop 255 t12549 t12515)
(.stop 255 t12549 t12516))))
(.left false 968750000000000000000000000
(.right true 51562500000000000000000000
(.right false 463750000000000000000000000
(.left true 840030822753906250000000000
(.stop 255 t12586 t12517)
(.stop 255 t12587 t12517))
(.left true 840030822753906250000000000
(.stop 255 t12586 t12518)
(.stop 319 t12587 t12518)))
(.right false 463750000000000000000000000
(.left true 840030822753906250000000000
(.stop 255 t12586 t12515)
(.stop 319 t12587 t12515))
(.left true 840030822753906250000000000
(.stop 255 t12586 t12516)
(.stop 359 t12587 t12516))))
(.right true 51562500000000000000000000
(.right false 463750000000000000000000000
(.left true 840030822753906250000000000
(.stop 255 t12554 t12517)
(.stop 255 t12555 t12517))
(.left true 840030822753906250000000000
(.stop 255 t12554 t12518)
(.stop 319 t12555 t12518)))
(.right false 463750000000000000000000000
(.left true 840030822753906250000000000
(.stop 255 t12554 t12515)
(.stop 319 t12555 t12515))
(.left true 840030822753906250000000000
(.stop 255 t12554 t12516)
(.stop 319 t12555 t12516))))))))
(.left false 937500000000000000000000000
(.right true 41250000000000000000000000
(.left true 935103759765625000000000000
(.left false 906250000000000000000000000
(.right true 24062500000000000000000000
(.stop 191 t12538 t12471)
(.left true 902809143066406250000000000
(.right false 463750000000000000000000000
(.stop 191 t12580 t12519)
(.stop 191 t12580 t12520))
(.stop 319 t12581 t12470)))
(.right true 24062500000000000000000000
(.left true 902809143066406250000000000
(.stop 191 t12539 t12471)
(.stop 159 t12540 t12471))
(.right false 463750000000000000000000000
(.left true 902809143066406250000000000
(.stop 191 t12539 t12519)
(.stop 191 t12540 t12519))
(.left true 902809143066406250000000000
(.stop 191 t12539 t12520)
(.stop 191 t12540 t12520)))))
(.left false 906250000000000000000000000
(.right true 24062500000000000000000000
(.stop 159 t12541 t12471)
(.left true 968002014160156250000000000
(.stop 255 t12582 t12470)
(.stop 159 t12583 t12470)))
(.right true 24062500000000000000000000
(.left true 968002014160156250000000000
(.stop 159 t12542 t12471)
(.stop 159 t12543 t12471))
(.left true 968002014160156250000000000
(.right false 463750000000000000000000000
(.stop 191 t12542 t12519)
(.stop 191 t12542 t12520))
(.stop 255 t12543 t12470)))))
(.left true 935103759765625000000000000
(.left false 906250000000000000000000000
(.right false 463750000000000000000000000
(.right true 51562500000000000000000000
(.left true 902809143066406250000000000
(.stop 255 t12580 t12517)
(.stop 255 t12581 t12517))
(.left true 902809143066406250000000000
(.stop 319 t12580 t12515)
(.stop 319 t12581 t12515)))
(.right true 51562500000000000000000000
(.left true 902809143066406250000000000
(.stop 255 t12580 t12518)
(.stop 255 t12581 t12518))
(.left true 902809143066406250000000000
(.stop 359 t12580 t12516)
(.stop 319 t12581 t12516))))
(.right true 51562500000000000000000000
(.right false 463750000000000000000000000
(.left true 902809143066406250000000000
(.stop 319 t12539 t12517)
(.stop 319 t12540 t12517))
(.left true 902809143066406250000000000
(.stop 319 t12539 t12518)
(.stop 319 t12540 t12518)))
(.right false 463750000000000000000000000
(.left true 902809143066406250000000000
(.left false 921875000000000000000000000
(.stop 255 t12621 t12515)
(.stop 319 t12622 t12515))
(.left false 921875000000000000000000000
(.stop 255 t12623 t12515)
(.stop 319 t12624 t12515)))
(.left true 902809143066406250000000000
(.left false 921875000000000000000000000
(.stop 319 t12621 t12516)
(.stop 319 t12622 t12516))
(.left false 921875000000000000000000000
(.stop 255 t12623 t12516)
(.stop 319 t12624 t12516))))))
(.left false 906250000000000000000000000
(.right false 463750000000000000000000000
(.left true 968002014160156250000000000
(.right true 51562500000000000000000000
(.stop 255 t12582 t12517)
(.stop 255 t12582 t12515))
(.stop 255 t12583 t12513))
(.right true 51562500000000000000000000
(.left true 968002014160156250000000000
(.stop 255 t12582 t12518)
(.stop 191 t12583 t12518))
(.left true 968002014160156250000000000
(.stop 319 t12582 t12516)
(.stop 255 t12583 t12516))))
(.right false 463750000000000000000000000
(.right true 51562500000000000000000000
(.left true 968002014160156250000000000
(.stop 319 t12542 t12517)
(.stop 255 t12543 t12517))
(.left true 968002014160156250000000000
(.stop 359 t12542 t12515)
(.stop 255 t12543 t12515)))
(.right true 51562500000000000000000000
(.left true 968002014160156250000000000
(.stop 319 t12542 t12518)
(.stop 255 t12543 t12518))
(.left true 968002014160156250000000000
(.stop 359 t12542 t12516)
(.stop 319 t12543 t12516)))))))
(.right true 41250000000000000000000000
(.left true 935103759765625000000000000
(.right true 24062500000000000000000000
(.left false 968750000000000000000000000
(.left true 902809143066406250000000000
(.left false 953125000000000000000000000
(.stop 159 t12619 t12471)
(.stop 191 t12620 t12471))
(.left false 953125000000000000000000000
(.stop 159 t12590 t12471)
(.stop 191 t12591 t12471)))
(.left true 902809143066406250000000000
(.left false 984375000000000000000000000
(.stop 191 t12592 t12471)
(.stop 191 t12593 t12471))
(.left false 984375000000000000000000000
(.stop 191 t12567 t12471)
(.right true 12890625000000000000000000
(.stop 159 t12568 t12628)
(.stop 159 t12568 t12627)))))
(.left false 968750000000000000000000000
(.right false 463750000000000000000000000
(.left true 902809143066406250000000000
(.stop 255 t12556 t12519)
(.stop 255 t12557 t12519))
(.left true 902809143066406250000000000
(.stop 255 t12556 t12520)
(.stop 255 t12557 t12520)))
(.right false 463750000000000000000000000
(.left true 902809143066406250000000000
(.stop 255 t12561 t12519)
(.stop 319 t12562 t12519))
(.left true 902809143066406250000000000
(.stop 255 t12561 t12520)
(.stop 255 t12562 t12520)))))
(.left false 968750000000000000000000000
(.right true 24062500000000000000000000
(.left true 968002014160156250000000000
(.left false 953125000000000000000000000
(.stop 159 t12558 t12471)
(.stop 159 t12559 t12471))
(.stop 191 t12560 t12471))
(.left true 968002014160156250000000000
(.right false 463750000000000000000000000
(.stop 255 t12569 t12519)
(.stop 255 t12569 t12520))
(.right false 463750000000000000000000000
(.stop 191 t12560 t12519)
(.stop 191 t12560 t12520))))
(.right true 24062500000000000000000000
(.left true 968002014160156250000000000
(.left false 984375000000000000000000000
(.stop 191 t12563 t12471)
(.stop 255 t12564 t12471))
(.left false 984375000000000000000000000
(.stop 159 t12565 t12471)
(.stop 159 t12566 t12471)))
(.left true 968002014160156250000000000
(.right false 463750000000000000000000000
(.stop 255 t12570 t12519)
(.stop 255 t12570 t12520))
(.right false 463750000000000000000000000
(.stop 255 t12571 t12519)
(.stop 255 t12571 t12520))))))
(.left true 935103759765625000000000000
(.left false 968750000000000000000000000
(.right true 51562500000000000000000000
(.right false 463750000000000000000000000
(.left true 902809143066406250000000000
(.stop 359 t12556 t12517)
(.left false 953125000000000000000000000
(.stop 255 t12590 t12517)
(.stop 255 t12591 t12517)))
(.left true 902809143066406250000000000
(.stop 359 t12556 t12518)
(.left false 953125000000000000000000000
(.stop 255 t12590 t12518)
(.stop 255 t12591 t12518))))
(.right false 463750000000000000000000000
(.left true 902809143066406250000000000
(.left false 953125000000000000000000000
(.stop 319 t12619 t12515)
(.stop 319 t12620 t12515))
(.left false 953125000000000000000000000
(.stop 319 t12590 t12515)
(.stop 319 t12591 t12515)))
(.left true 902809143066406250000000000
(.left false 953125000000000000000000000
(.stop 319 t12619 t12516)
(.stop 319 t12620 t12516))
(.left false 953125000000000000000000000
(.stop 319 t12590 t12516)
(.stop 319 t12591 t12516)))))
(.right true 51562500000000000000000000
(.right false 463750000000000000000000000
(.left true 902809143066406250000000000
(.left false 984375000000000000000000000
(.stop 255 t12592 t12517)
(.stop 255 t12593 t12517))
(.left false 984375000000000000000000000
(.stop 255 t12567 t12517)
(.stop 319 t12568 t12517)))
(.left true 902809143066406250000000000
(.right true 47265625000000000000000000
(.stop 255 t12561 t12626)
(.stop 319 t12561 t12625))
(.left false 984375000000000000000000000
(.stop 319 t12567 t12518)
(.stop 319 t12568 t12518))))
(.right false 463750000000000000000000000
(.left true 902809143066406250000000000
(.left false 984375000000000000000000000
(.stop 319 t12592 t12515)
(.stop 319 t12593 t12515))
(.left false 984375000000000000000000000
(.stop 319 t12567 t12515)
(.stop 319 t12568 t12515)))
(.left true 902809143066406250000000000
(.left false 984375000000000000000000000
(.stop 319 t12592 t12516)
(.stop 319 t12593 t12516))
(.left false 984375000000000000000000000
(.stop 319 t12567 t12516)
(.stop 319 t12568 t12516))))))
(.left false 968750000000000000000000000
(.right true 51562500000000000000000000
(.right false 463750000000000000000000000
(.left true 968002014160156250000000000
(.stop 359 t12569 t12517)
(.stop 255 t12560 t12517))
(.left true 968002014160156250000000000
(.stop 359 t12569 t12518)
(.stop 319 t12560 t12518)))
(.right false 463750000000000000000000000
(.left true 968002014160156250000000000
(.left false 953125000000000000000000000
(.stop 319 t12558 t12515)
(.stop 319 t12559 t12515))
(.stop 319 t12560 t12515))
(.left true 968002014160156250000000000
(.left false 953125000000000000000000000
(.stop 319 t12558 t12516)
(.stop 319 t12559 t12516))
(.stop 359 t12560 t12516))))
(.right true 51562500000000000000000000
(.right false 463750000000000000000000000
(.left true 968002014160156250000000000
(.left false 984375000000000000000000000
(.stop 255 t12563 t12517)
(.stop 255 t12564 t12517))
(.stop 319 t12571 t12517))
(.left true 968002014160156250000000000
(.left false 984375000000000000000000000
(.stop 255 t12563 t12518)
(.stop 255 t12564 t12518))
(.stop 319 t12571 t12518)))
(.right false 463750000000000000000000000
(.left true 968002014160156250000000000
(.left false 984375000000000000000000000
(.stop 319 t12563 t12515)
(.stop 319 t12564 t12515))
(.left false 984375000000000000000000000
(.stop 255 t12565 t12515)
(.stop 319 t12566 t12515)))
(.left true 968002014160156250000000000
(.left false 984375000000000000000000000
(.stop 319 t12563 t12516)
(.stop 319 t12564 t12516))
(.left false 984375000000000000000000000
(.stop 255 t12565 t12516)
(.stop 319 t12566 t12516)))))))))))
(.left false 937500000000000000000000000
(.left true 1141547851562500000000000000
(.right false 397500000000000000000000000
(.right true 41250000000000000000000000
(.left true 1070318603515625000000000000
(.left false 906250000000000000000000000
(.right true 24062500000000000000000000
(.stop 127 t12594 t12465)
(.stop 159 t12594 t12464))
(.right true 24062500000000000000000000
(.stop 127 t12596 t12465)
(.right false 331250000000000000000000000
(.stop 159 t12596 t12507)
(.stop 159 t12596 t12508))))
(.left false 906250000000000000000000000
(.stop 127 t12595 t12372)
(.stop 127 t12597 t12372)))
(.left true 1070318603515625000000000000
(.left false 906250000000000000000000000
(.right false 331250000000000000000000000
(.stop 159 t12594 t12408)
(.stop 191 t12594 t12409))
(.right false 331250000000000000000000000
(.stop 255 t12596 t12408)
(.left true 1035609436035156250000000000
(.stop 191 t12629 t12409)
(.stop 159 t12630 t12409))))
(.left false 906250000000000000000000000
(.stop 127 t12595 t12371)
(.stop 159 t12597 t12371))))
(.right true 41250000000000000000000000
(.left true 1070318603515625000000000000
(.left false 906250000000000000000000000
(.right true 24062500000000000000000000
(.stop 127 t12594 t12471)
(.stop 159 t12594 t12470))
(.right true 24062500000000000000000000
(.stop 127 t12596 t12471)
(.stop 191 t12596 t12470)))
(.left false 906250000000000000000000000
(.stop 127 t12595 t12266)
(.stop 127 t12597 t12266)))
(.left true 1070318603515625000000000000
(.left false 906250000000000000000000000
(.right false 463750000000000000000000000
(.stop 255 t12594 t12513)
(.stop 255 t12594 t12514))
(.right false 463750000000000000000000000
(.left true 1035609436035156250000000000
(.stop 255 t12629 t12513)
(.stop 159 t12630 t12513))
(.left true 1035609436035156250000000000
(.stop 255 t12629 t12514)
(.stop 159 t12630 t12514))))
(.left false 906250000000000000000000000
(.stop 127 t12595 t12265)
(.stop 159 t12597 t12265)))))
(.right false 397500000000000000000000000
(.left true 1215191650390625000000000000
(.stop 127 t12631 t12256)
(.stop 95 t12632 t12256))
(.left true 1215191650390625000000000000
(.right true 41250000000000000000000000
(.stop 127 t12631 t12266)
(.stop 127 t12631 t12265))
(.stop 95 t12632 t12258))))
(.left true 1141547851562500000000000000
(.right false 397500000000000000000000000
(.right true 41250000000000000000000000
(.left false 968750000000000000000000000
(.left true 1070318603515625000000000000
(.right true 24062500000000000000000000
(.stop 191 t12601 t12465)
(.right false 331250000000000000000000000
(.stop 191 t12601 t12507)
(.stop 191 t12601 t12508)))
(.stop 159 t12602 t12372))
(.left true 1070318603515625000000000000
(.right true 24062500000000000000000000
(.left true 1035609436035156250000000000
(.stop 191 t12603 t12465)
(.stop 127 t12604 t12465))
(.right false 331250000000000000000000000
(.stop 255 t12605 t12507)
(.stop 255 t12605 t12508)))
(.right true 24062500000000000000000000
(.stop 127 t12606 t12465)
(.stop 159 t12606 t12464))))
(.left true 1070318603515625000000000000
(.left false 968750000000000000000000000
(.right false 331250000000000000000000000
(.left true 1035609436035156250000000000
(.stop 255 t12607 t12408)
(.stop 159 t12608 t12408))
(.left true 1035609436035156250000000000
(.stop 255 t12607 t12409)
(.stop 159 t12608 t12409)))
(.right false 331250000000000000000000000
(.left true 1035609436035156250000000000
(.right true 51562500000000000000000000
(.stop 255 t12603 t12614)
(.stop 255 t12603 t12613))
(.stop 191 t12604 t12408))
(.left true 1035609436035156250000000000
(.right true 51562500000000000000000000
(.stop 255 t12603 t12473)
(.stop 255 t12603 t12472))
(.stop 191 t12604 t12409))))
(.left false 968750000000000000000000000
(.right false 331250000000000000000000000
(.stop 127 t12602 t12408)
(.stop 159 t12602 t12409))
(.right false 331250000000000000000000000
(.stop 159 t12606 t12408)
(.stop 159 t12606 t12409)))))
(.right true 41250000000000000000000000
(.left false 968750000000000000000000000
(.left true 1070318603515625000000000000
(.right true 24062500000000000000000000
(.stop 159 t12601 t12471)
(.left true 1035609436035156250000000000
(.stop 191 t12607 t12470)
(.stop 159 t12608 t12470)))
(.stop 159 t12602 t12266))
(.left true 1070318603515625000000000000
(.right true 24062500000000000000000000
(.left true 1035609436035156250000000000
(.stop 159 t12603 t12471)
(.stop 127 t12604 t12471))
(.left true 1035609436035156250000000000
(.stop 255 t12603 t12470)
(.stop 159 t12604 t12470)))
(.stop 191 t12606 t12266)))
(.left true 1070318603515625000000000000
(.left false 968750000000000000000000000
(.right false 463750000000000000000000000
(.left true 1035609436035156250000000000
(.right true 51562500000000000000000000
(.stop 191 t12607 t12517)
(.stop 255 t12607 t12515))
(.stop 191 t12608 t12513))
(.right true 51562500000000000000000000
(.stop 319 t12601 t12518)
(.left true 1035609436035156250000000000
(.stop 255 t12607 t12516)
(.stop 191 t12608 t12516))))
(.right true 51562500000000000000000000
(.right false 463750000000000000000000000
(.left true 1035609436035156250000000000
(.stop 255 t12603 t12517)
(.stop 191 t12604 t12517))
(.left true 1035609436035156250000000000
(.stop 255 t12603 t12518)
(.stop 191 t12604 t12518)))
(.right false 463750000000000000000000000
(.left true 1035609436035156250000000000
(.stop 255 t12603 t12515)
(.stop 191 t12604 t12515))
(.left true 1035609436035156250000000000
(.stop 255 t12603 t12516)
(.stop 191 t12604 t12516)))))
(.left false 968750000000000000000000000
(.stop 191 t12602 t12265)
(.right false 463750000000000000000000000
(.stop 191 t12606 t12513)
(.stop 191 t12606 t12514))))))
(.right false 397500000000000000000000000
(.left false 968750000000000000000000000
(.left true 1215191650390625000000000000
(.stop 127 t12633 t12256)
(.stop 95 t12634 t12256))
(.right true 41250000000000000000000000
(.stop 127 t12612 t12372)
(.stop 191 t12612 t12371)))
(.right true 41250000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t12611 t12266)
(.stop 127 t12612 t12266))
(.left true 1215191650390625000000000000
(.stop 191 t12635 t12265)
(.stop 95 t12636 t12265))))))))))))
(.left false 750000000000000000000000000
(.left true 2836562500000000000000000000
(.left true 1986640625000000000000000000
(.left false 625000000000000000000000000
(.left true 1619628906250000000000000000
(.left false 562500000000000000000000000
(.stop 47 t12637 t12314)
(.stop 47 t12638 t12314))
(.stop 31 t12639 t12314))
(.left true 1619628906250000000000000000
(.left false 687500000000000000000000000
(.stop 47 t12640 t12314)
(.right false 265000000000000000000000000
(.stop 47 t12641 t12253)
(.stop 47 t12641 t12255)))
(.stop 31 t12642 t12314)))
(.left false 625000000000000000000000000
(.stop 31 t12643 t12314)
(.stop 47 t12644 t12314)))
(.left true 3841015625000000000000000000
(.left false 625000000000000000000000000
(.stop 23 t12645 t12314)
(.stop 23 t12646 t12314))
(.left false 625000000000000000000000000
(.stop 15 t12647 t12314)
(.stop 15 t12648 t12314))))
(.left true 2836562500000000000000000000
(.left true 1986640625000000000000000000
(.left false 875000000000000000000000000
(.left true 1619628906250000000000000000
(.right false 265000000000000000000000000
(.left false 812500000000000000000000000
(.stop 63 t12649 t12253)
(.stop 127 t12650 t12253))
(.left false 812500000000000000000000000
(.stop 95 t12649 t12255)
(.left true 1450610351562500000000000000
(.stop 63 t12651 t12255)
(.stop 47 t12652 t12255))))
(.stop 47 t12653 t12314))
(.left true 1619628906250000000000000000
(.right false 265000000000000000000000000
(.left false 937500000000000000000000000
(.left true 1450610351562500000000000000
(.stop 63 t12654 t12253)
(.stop 47 t12655 t12253))
(.left true 1450610351562500000000000000
(.stop 95 t12656 t12253)
(.stop 47 t12657 t12253)))
(.left false 937500000000000000000000000
(.left true 1450610351562500000000000000
(.stop 95 t12654 t12255)
(.stop 47 t12655 t12255))
(.left true 1450610351562500000000000000
(.right false 397500000000000000000000000
(.stop 95 t12656 t12256)
(.stop 95 t12656 t12258))
(.stop 47 t12657 t12255))))
(.left false 937500000000000000000000000
(.stop 47 t12658 t12314)
(.stop 47 t12659 t12314))))
(.left false 875000000000000000000000000
(.left true 2392285156250000000000000000
(.stop 23 t12660 t12314)
(.stop 23 t12661 t12314))
(.left true 2392285156250000000000000000
(.stop 31 t12662 t12314)
(.stop 23 t12663 t12314))))
(.left false 875000000000000000000000000
(.left true 3841015625000000000000000000
(.stop 23 t12664 t12314)
(.stop 23 t12665 t12314))
(.left true 3841015625000000000000000000
(.left true 3319472656250000000000000000
(.stop 23 t12666 t12314)
(.stop 15 t12667 t12314))
(.left true 4401191406250000000000000000
(.stop 15 t12668 t12314)
(.stop 11 t12669 t12314))))))))

theorem tree01_ok : Route.test 92 359 60993174665737 tree01 x0 y1 = true := by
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
(.stop 127 t12301 t12670)
(.right false 198750000000000000000000000
(.stop 95 t12301 t12272)
(.stop 127 t12301 t12274)))
(.right false 132500000000000000000000000
(.left true 228847656250000000000000000
(.stop 95 t12306 t12670)
(.stop 63 t12307 t12670))
(.left true 228847656250000000000000000
(.right false 198750000000000000000000000
(.stop 95 t12306 t12272)
(.stop 95 t12306 t12274))
(.stop 95 t12307 t12671))))
(.left true 132265625000000000000000000
(.right false 132500000000000000000000000
(.right false 66250000000000000000000000
(.stop 95 t12303 t12267)
(.right true 76250000000000000000000000
(.stop 63 t12303 t12269)
(.stop 95 t12303 t12270)))
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 63 t12303 t12275)
(.stop 95 t12303 t12276))
(.left false 187500000000000000000000000
(.right true 76250000000000000000000000
(.stop 63 t12672 t12277)
(.stop 95 t12672 t12278))
(.right true 76250000000000000000000000
(.stop 63 t12673 t12277)
(.stop 95 t12673 t12278)))))
(.right false 132500000000000000000000000
(.left true 228847656250000000000000000
(.right false 66250000000000000000000000
(.stop 95 t12304 t12267)
(.stop 95 t12304 t12268))
(.left false 187500000000000000000000000
(.stop 63 t12674 t12670)
(.stop 95 t12675 t12670)))
(.left true 228847656250000000000000000
(.right false 198750000000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t12676 t12272)
(.stop 95 t12677 t12272))
(.left false 187500000000000000000000000
(.stop 95 t12676 t12274)
(.stop 95 t12677 t12274)))
(.left false 187500000000000000000000000
(.stop 95 t12674 t12671)
(.right false 198750000000000000000000000
(.stop 95 t12675 t12272)
(.stop 95 t12675 t12274)))))))
(.left false 125000000000000000000000000
(.right false 397500000000000000000000000
(.left true 132265625000000000000000000
(.right false 331250000000000000000000000
(.stop 159 t12301 t12280)
(.stop 159 t12301 t12281))
(.left true 228847656250000000000000000
(.left false 62500000000000000000000000
(.stop 95 t12678 t12279)
(.stop 95 t12679 t12279))
(.stop 127 t12307 t12279)))
(.left true 132265625000000000000000000
(.left false 62500000000000000000000000
(.stop 127 t12680 t12286)
(.stop 127 t12681 t12286))
(.left true 228847656250000000000000000
(.stop 95 t12306 t12286)
(.stop 127 t12307 t12286))))
(.left true 132265625000000000000000000
(.right false 397500000000000000000000000
(.left false 187500000000000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 63 t12672 t12282)
(.stop 95 t12672 t12283))
(.left true 74316406250000000000000000
(.stop 95 t12682 t12281)
(.stop 95 t12683 t12281)))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 63 t12673 t12282)
(.stop 95 t12673 t12283))
(.right true 76250000000000000000000000
(.stop 63 t12673 t12284)
(.stop 95 t12673 t12285))))
(.left false 187500000000000000000000000
(.left true 74316406250000000000000000
(.stop 95 t12682 t12286)
(.stop 127 t12683 t12286))
(.left true 74316406250000000000000000
(.stop 95 t12684 t12286)
(.stop 127 t12685 t12286))))
(.right false 397500000000000000000000000
(.left true 228847656250000000000000000
(.left false 187500000000000000000000000
(.right false 331250000000000000000000000
(.stop 95 t12676 t12280)
(.stop 95 t12676 t12281))
(.right false 331250000000000000000000000
(.stop 95 t12677 t12280)
(.stop 95 t12677 t12281)))
(.left false 187500000000000000000000000
(.stop 95 t12674 t12279)
(.left true 291625976562500000000000000
(.stop 95 t12686 t12279)
(.stop 95 t12687 t12279))))
(.left true 228847656250000000000000000
(.left false 187500000000000000000000000
(.stop 95 t12676 t12286)
(.stop 127 t12677 t12286))
(.left false 187500000000000000000000000
(.stop 95 t12674 t12286)
(.left true 291625976562500000000000000
(.stop 95 t12686 t12286)
(.stop 95 t12687 t12286))))))))
(.left true 750390625000000000000000000
(.right false 265000000000000000000000000
(.left false 125000000000000000000000000
(.left true 537910156250000000000000000
(.stop 95 t12309 t12688)
(.stop 63 t12310 t12688))
(.left true 537910156250000000000000000
(.right false 132500000000000000000000000
(.stop 63 t12311 t12670)
(.left false 187500000000000000000000000
(.stop 63 t12689 t12671)
(.stop 63 t12690 t12671)))
(.right false 132500000000000000000000000
(.stop 47 t12312 t12670)
(.stop 63 t12312 t12671))))
(.left false 125000000000000000000000000
(.left true 537910156250000000000000000
(.right false 397500000000000000000000000
(.stop 63 t12309 t12279)
(.stop 95 t12309 t12286))
(.right false 397500000000000000000000000
(.stop 63 t12310 t12279)
(.stop 63 t12310 t12286)))
(.left true 537910156250000000000000000
(.right false 397500000000000000000000000
(.left false 187500000000000000000000000
(.stop 63 t12689 t12279)
(.stop 95 t12690 t12279))
(.left false 187500000000000000000000000
(.stop 95 t12689 t12286)
(.stop 127 t12690 t12286)))
(.right false 397500000000000000000000000
(.left false 187500000000000000000000000
(.stop 63 t12691 t12279)
(.stop 63 t12692 t12279))
(.left false 187500000000000000000000000
(.stop 63 t12691 t12286)
(.stop 63 t12692 t12286))))))
(.left false 125000000000000000000000000
(.right false 265000000000000000000000000
(.stop 63 t12693 t12688)
(.left true 1001503906250000000000000000
(.stop 47 t12313 t12694)
(.stop 47 t12315 t12694)))
(.right false 265000000000000000000000000
(.left true 1001503906250000000000000000
(.stop 47 t12316 t12688)
(.stop 47 t12317 t12688))
(.left true 1001503906250000000000000000
(.right false 397500000000000000000000000
(.stop 47 t12316 t12279)
(.stop 47 t12316 t12286))
(.stop 47 t12317 t12694))))))
(.left true 364062500000000000000000000
(.right false 265000000000000000000000000
(.left false 375000000000000000000000000
(.right false 132500000000000000000000000
(.left true 132265625000000000000000000
(.right false 66250000000000000000000000
(.stop 95 t12318 t12267)
(.right true 76250000000000000000000000
(.stop 63 t12318 t12269)
(.stop 95 t12318 t12270)))
(.left true 228847656250000000000000000
(.right false 66250000000000000000000000
(.stop 95 t12319 t12267)
(.right true 76250000000000000000000000
(.stop 63 t12319 t12269)
(.stop 95 t12319 t12270)))
(.left false 312500000000000000000000000
(.stop 95 t12321 t12670)
(.right false 66250000000000000000000000
(.stop 95 t12322 t12267)
(.stop 95 t12322 t12268)))))
(.left true 132265625000000000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 63 t12318 t12275)
(.stop 95 t12318 t12276))
(.right true 76250000000000000000000000
(.stop 63 t12318 t12277)
(.right true 102812500000000000000000000
(.stop 95 t12318 t12695)
(.stop 95 t12318 t12696))))
(.left true 228847656250000000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 63 t12319 t12275)
(.left false 312500000000000000000000000
(.stop 95 t12697 t12276)
(.stop 95 t12698 t12276)))
(.left false 312500000000000000000000000
(.stop 127 t12697 t12274)
(.right true 76250000000000000000000000
(.stop 63 t12698 t12277)
(.stop 95 t12698 t12278))))
(.left false 312500000000000000000000000
(.right false 198750000000000000000000000
(.stop 95 t12321 t12272)
(.stop 127 t12321 t12274))
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 63 t12322 t12275)
(.stop 95 t12322 t12276))
(.right true 76250000000000000000000000
(.stop 63 t12322 t12277)
(.stop 127 t12322 t12278)))))))
(.right false 132500000000000000000000000
(.left true 132265625000000000000000000
(.right false 66250000000000000000000000
(.stop 95 t12323 t12267)
(.right true 76250000000000000000000000
(.stop 63 t12323 t12269)
(.stop 95 t12323 t12270)))
(.left true 228847656250000000000000000
(.right false 66250000000000000000000000
(.stop 127 t12324 t12267)
(.right true 76250000000000000000000000
(.stop 63 t12324 t12269)
(.stop 95 t12324 t12270)))
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12325 t12699)
(.stop 127 t12325 t12700))
(.right true 76250000000000000000000000
(.stop 95 t12325 t12269)
(.left false 437500000000000000000000000
(.stop 95 t12326 t12270)
(.stop 95 t12327 t12270))))))
(.left true 132265625000000000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 63 t12323 t12275)
(.stop 95 t12323 t12276))
(.right true 76250000000000000000000000
(.stop 95 t12323 t12277)
(.stop 127 t12323 t12278)))
(.right false 198750000000000000000000000
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12324 t12275)
(.stop 127 t12324 t12276))
(.right true 76250000000000000000000000
(.stop 95 t12325 t12275)
(.left false 437500000000000000000000000
(.stop 127 t12326 t12276)
(.right true 102812500000000000000000000
(.stop 95 t12327 t12701)
(.stop 95 t12327 t12702)))))
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12324 t12277)
(.right true 102812500000000000000000000
(.stop 95 t12324 t12695)
(.stop 95 t12324 t12696)))
(.right true 76250000000000000000000000
(.stop 95 t12325 t12277)
(.left false 437500000000000000000000000
(.left true 291625976562500000000000000
(.stop 95 t12703 t12278)
(.stop 95 t12704 t12278))
(.left true 291625976562500000000000000
(.stop 95 t12705 t12278)
(.stop 95 t12706 t12278)))))))))
(.left false 375000000000000000000000000
(.right false 397500000000000000000000000
(.left true 132265625000000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12318 t12282)
(.left false 312500000000000000000000000
(.stop 95 t12707 t12283)
(.stop 127 t12708 t12283)))
(.left false 312500000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12707 t12284)
(.stop 127 t12707 t12285))
(.right true 76250000000000000000000000
(.stop 95 t12708 t12284)
(.stop 127 t12708 t12285))))
(.left true 228847656250000000000000000
(.left false 312500000000000000000000000
(.right false 331250000000000000000000000
(.stop 127 t12697 t12280)
(.stop 127 t12697 t12281))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 63 t12698 t12282)
(.stop 95 t12698 t12283))
(.right true 76250000000000000000000000
(.stop 63 t12698 t12284)
(.stop 127 t12698 t12285))))
(.left false 312500000000000000000000000
(.right false 331250000000000000000000000
(.left true 291625976562500000000000000
(.stop 95 t12709 t12280)
(.stop 95 t12710 t12280))
(.left true 291625976562500000000000000
(.stop 95 t12709 t12281)
(.stop 95 t12710 t12281)))
(.right false 331250000000000000000000000
(.left true 291625976562500000000000000
(.stop 95 t12711 t12280)
(.stop 95 t12712 t12280))
(.left true 291625976562500000000000000
(.stop 95 t12711 t12281)
(.stop 95 t12712 t12281))))))
(.left true 132265625000000000000000000
(.left false 312500000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12707 t12290)
(.left true 74316406250000000000000000
(.stop 95 t12713 t12291)
(.stop 127 t12714 t12291)))
(.right true 76250000000000000000000000
(.stop 95 t12708 t12290)
(.left true 74316406250000000000000000
(.stop 95 t12715 t12291)
(.stop 127 t12716 t12291))))
(.left true 228847656250000000000000000
(.left false 312500000000000000000000000
(.left true 175727539062500000000000000
(.stop 95 t12717 t12286)
(.stop 95 t12718 t12286))
(.right true 76250000000000000000000000
(.stop 95 t12698 t12290)
(.left true 175727539062500000000000000
(.stop 95 t12719 t12291)
(.stop 95 t12720 t12291))))
(.left false 312500000000000000000000000
(.left true 291625976562500000000000000
(.stop 95 t12709 t12286)
(.stop 95 t12710 t12286))
(.left true 291625976562500000000000000
(.stop 127 t12711 t12286)
(.stop 127 t12712 t12286))))))
(.right false 397500000000000000000000000
(.left true 132265625000000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12323 t12282)
(.right true 102812500000000000000000000
(.stop 95 t12323 t12721)
(.stop 95 t12323 t12722)))
(.right true 76250000000000000000000000
(.stop 95 t12323 t12284)
(.right true 102812500000000000000000000
(.stop 95 t12323 t12723)
(.stop 95 t12323 t12724))))
(.left true 228847656250000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12324 t12282)
(.right true 102812500000000000000000000
(.stop 95 t12324 t12721)
(.stop 127 t12324 t12722)))
(.right true 76250000000000000000000000
(.stop 95 t12324 t12284)
(.left false 437500000000000000000000000
(.stop 127 t12725 t12285)
(.stop 127 t12726 t12285))))
(.right false 331250000000000000000000000
(.left false 437500000000000000000000000
(.left true 291625976562500000000000000
(.stop 127 t12703 t12280)
(.stop 127 t12704 t12280))
(.right true 76250000000000000000000000
(.stop 95 t12327 t12282)
(.left true 291625976562500000000000000
(.stop 95 t12705 t12283)
(.stop 95 t12706 t12283))))
(.left false 437500000000000000000000000
(.left true 291625976562500000000000000
(.stop 127 t12703 t12281)
(.stop 127 t12704 t12281))
(.left true 291625976562500000000000000
(.stop 127 t12705 t12281)
(.stop 159 t12706 t12281))))))
(.left true 132265625000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12323 t12290)
(.right true 102812500000000000000000000
(.stop 95 t12323 t12299)
(.stop 127 t12323 t12300)))
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12324 t12290)
(.left true 175727539062500000000000000
(.stop 127 t12727 t12291)
(.left false 437500000000000000000000000
(.stop 95 t12728 t12291)
(.stop 127 t12729 t12291))))
(.left false 437500000000000000000000000
(.left true 291625976562500000000000000
(.stop 127 t12703 t12286)
(.right true 76250000000000000000000000
(.stop 63 t12704 t12290)
(.stop 127 t12704 t12291)))
(.left true 291625976562500000000000000
(.right true 76250000000000000000000000
(.stop 95 t12705 t12290)
(.stop 127 t12705 t12291))
(.right true 76250000000000000000000000
(.stop 95 t12706 t12290)
(.stop 159 t12706 t12291)))))))))
(.left true 750390625000000000000000000
(.left false 375000000000000000000000000
(.right false 265000000000000000000000000
(.left true 537910156250000000000000000
(.right false 132500000000000000000000000
(.left false 312500000000000000000000000
(.stop 63 t12328 t12670)
(.stop 95 t12329 t12670))
(.left false 312500000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t12730 t12671)
(.stop 63 t12731 t12671))
(.right false 198750000000000000000000000
(.stop 95 t12329 t12272)
(.left true 446157226562500000000000000
(.stop 95 t12732 t12274)
(.stop 63 t12733 t12274)))))
(.left false 312500000000000000000000000
(.right false 132500000000000000000000000
(.stop 47 t12331 t12670)
(.stop 63 t12331 t12671))
(.right false 132500000000000000000000000
(.stop 63 t12332 t12670)
(.stop 95 t12332 t12671))))
(.left true 537910156250000000000000000
(.right false 397500000000000000000000000
(.left false 312500000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t12730 t12279)
(.stop 95 t12731 t12279))
(.left true 446157226562500000000000000
(.right false 331250000000000000000000000
(.stop 95 t12732 t12280)
(.stop 95 t12732 t12281))
(.stop 127 t12733 t12279)))
(.left false 312500000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t12730 t12286)
(.stop 95 t12731 t12286))
(.left true 446157226562500000000000000
(.stop 159 t12732 t12286)
(.stop 159 t12733 t12286))))
(.right false 397500000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t12331 t12279)
(.left true 639321289062500000000000000
(.stop 95 t12734 t12279)
(.stop 63 t12735 t12279)))
(.left false 312500000000000000000000000
(.left true 639321289062500000000000000
(.stop 63 t12736 t12286)
(.stop 63 t12737 t12286))
(.left true 639321289062500000000000000
(.stop 95 t12734 t12286)
(.stop 63 t12735 t12286))))))
(.right false 265000000000000000000000000
(.left true 537910156250000000000000000
(.right false 132500000000000000000000000
(.left false 437500000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t12738 t12670)
(.stop 95 t12739 t12670))
(.right false 66250000000000000000000000
(.stop 159 t12335 t12267)
(.left true 446157226562500000000000000
(.stop 95 t12740 t12268)
(.stop 95 t12741 t12268))))
(.right false 198750000000000000000000000
(.left false 437500000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t12738 t12272)
(.stop 95 t12739 t12272))
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.stop 63 t12740 t12275)
(.stop 95 t12740 t12276))
(.stop 127 t12741 t12272)))
(.left false 437500000000000000000000000
(.left true 446157226562500000000000000
(.stop 127 t12738 t12274)
(.stop 95 t12739 t12274))
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.stop 63 t12740 t12277)
(.stop 95 t12740 t12278))
(.right true 76250000000000000000000000
(.stop 63 t12741 t12277)
(.stop 95 t12741 t12278))))))
(.right false 132500000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t12336 t12670)
(.left true 639321289062500000000000000
(.stop 95 t12337 t12670)
(.stop 63 t12338 t12670)))
(.left false 437500000000000000000000000
(.left true 639321289062500000000000000
(.stop 95 t12339 t12671)
(.stop 63 t12340 t12671))
(.left true 639321289062500000000000000
(.right false 198750000000000000000000000
(.stop 95 t12337 t12272)
(.stop 95 t12337 t12274))
(.stop 127 t12338 t12671)))))
(.left true 537910156250000000000000000
(.right false 397500000000000000000000000
(.left false 437500000000000000000000000
(.left true 446157226562500000000000000
(.right false 331250000000000000000000000
(.stop 127 t12738 t12280)
(.stop 127 t12738 t12281))
(.right false 331250000000000000000000000
(.stop 95 t12739 t12280)
(.stop 127 t12739 t12281)))
(.left true 446157226562500000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 63 t12740 t12282)
(.stop 127 t12740 t12283))
(.right true 76250000000000000000000000
(.stop 63 t12740 t12284)
(.stop 127 t12740 t12285)))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 63 t12741 t12282)
(.stop 127 t12741 t12283))
(.right true 76250000000000000000000000
(.stop 95 t12741 t12284)
(.stop 159 t12741 t12285)))))
(.left false 437500000000000000000000000
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.stop 63 t12738 t12290)
(.stop 159 t12738 t12291))
(.right true 76250000000000000000000000
(.stop 63 t12739 t12290)
(.right false 463750000000000000000000000
(.stop 127 t12739 t12742)
(.stop 127 t12739 t12743))))
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.stop 95 t12740 t12290)
(.right false 463750000000000000000000000
(.stop 127 t12740 t12742)
(.stop 127 t12740 t12743)))
(.right true 76250000000000000000000000
(.stop 95 t12741 t12290)
(.right false 463750000000000000000000000
(.left true 490826416015625000000000000
(.stop 127 t12744 t12742)
(.stop 127 t12745 t12742))
(.left true 490826416015625000000000000
(.stop 127 t12744 t12743)
(.stop 127 t12745 t12743)))))))
(.right false 397500000000000000000000000
(.left false 437500000000000000000000000
(.left true 639321289062500000000000000
(.right false 331250000000000000000000000
(.stop 95 t12339 t12280)
(.stop 95 t12339 t12281))
(.stop 95 t12340 t12279))
(.left true 639321289062500000000000000
(.right false 331250000000000000000000000
(.stop 127 t12337 t12280)
(.right true 76250000000000000000000000
(.stop 63 t12337 t12284)
(.stop 127 t12337 t12285)))
(.right false 331250000000000000000000000
(.stop 95 t12338 t12280)
(.stop 95 t12338 t12281))))
(.left false 437500000000000000000000000
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.stop 63 t12339 t12290)
(.stop 159 t12339 t12291))
(.stop 95 t12340 t12286))
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.stop 95 t12337 t12290)
(.right false 463750000000000000000000000
(.stop 127 t12337 t12742)
(.stop 255 t12337 t12743)))
(.right true 76250000000000000000000000
(.stop 63 t12338 t12290)
(.left true 693648681640625000000000000
(.stop 127 t12746 t12291)
(.stop 95 t12747 t12291)))))))))
(.left false 375000000000000000000000000
(.right false 265000000000000000000000000
(.left true 1001503906250000000000000000
(.stop 127 t12341 t12688)
(.stop 47 t12342 t12688))
(.left true 1001503906250000000000000000
(.left false 312500000000000000000000000
(.stop 95 t12748 t12694)
(.right false 397500000000000000000000000
(.stop 47 t12749 t12279)
(.stop 63 t12749 t12286)))
(.stop 47 t12342 t12694)))
(.right false 265000000000000000000000000
(.left true 1001503906250000000000000000
(.left false 437500000000000000000000000
(.stop 63 t12343 t12688)
(.right false 132500000000000000000000000
(.stop 63 t12344 t12670)
(.stop 95 t12344 t12671)))
(.left false 437500000000000000000000000
(.stop 47 t12348 t12688)
(.stop 47 t12349 t12688)))
(.left true 1001503906250000000000000000
(.right false 397500000000000000000000000
(.left false 437500000000000000000000000
(.stop 63 t12343 t12279)
(.left true 871118164062500000000000000
(.stop 63 t12345 t12279)
(.stop 47 t12346 t12279)))
(.left false 437500000000000000000000000
(.stop 95 t12343 t12286)
(.left true 871118164062500000000000000
(.stop 95 t12345 t12286)
(.stop 47 t12346 t12286))))
(.left false 437500000000000000000000000
(.stop 47 t12348 t12694)
(.stop 63 t12349 t12694))))))))
(.left true 2836562500000000000000000000
(.left false 250000000000000000000000000
(.left true 1986640625000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t12350 t12750)
(.left true 1619628906250000000000000000
(.stop 31 t12751 t12750)
(.stop 31 t12752 t12750)))
(.stop 31 t12352 t12750))
(.left true 1986640625000000000000000000
(.left false 375000000000000000000000000
(.left true 1619628906250000000000000000
(.stop 47 t12353 t12750)
(.stop 31 t12354 t12750))
(.left true 1619628906250000000000000000
(.stop 63 t12355 t12750)
(.stop 31 t12356 t12750)))
(.left false 375000000000000000000000000
(.stop 23 t12357 t12750)
(.stop 23 t12358 t12750))))
(.left false 250000000000000000000000000
(.left true 3841015625000000000000000000
(.stop 23 t12359 t12750)
(.stop 23 t12360 t12750))
(.left true 3841015625000000000000000000
(.stop 23 t12361 t12750)
(.stop 23 t12362 t12750)))))
(.left true 1291250000000000000000000000
(.left false 750000000000000000000000000
(.left true 364062500000000000000000000
(.right false 265000000000000000000000000
(.right false 132500000000000000000000000
(.left true 132265625000000000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 63 t12363 t12699)
(.stop 95 t12363 t12700))
(.right true 76250000000000000000000000
(.stop 95 t12363 t12269)
(.stop 127 t12363 t12270)))
(.left false 625000000000000000000000000
(.right false 66250000000000000000000000
(.left true 228847656250000000000000000
(.stop 127 t12364 t12267)
(.right true 76250000000000000000000000
(.stop 95 t12365 t12699)
(.left false 562500000000000000000000000
(.stop 95 t12753 t12700)
(.stop 95 t12754 t12700))))
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 63 t12364 t12269)
(.stop 95 t12364 t12270))
(.right true 76250000000000000000000000
(.stop 95 t12365 t12269)
(.right true 102812500000000000000000000
(.stop 95 t12365 t12755)
(.stop 127 t12365 t12756)))))
(.right false 66250000000000000000000000
(.left true 228847656250000000000000000
(.stop 127 t12367 t12267)
(.right true 76250000000000000000000000
(.stop 95 t12368 t12699)
(.right true 102812500000000000000000000
(.stop 95 t12368 t12757)
(.stop 95 t12368 t12758))))
(.right true 76250000000000000000000000
(.stop 127 t12366 t12269)
(.left true 228847656250000000000000000
(.stop 95 t12367 t12270)
(.right true 102812500000000000000000000
(.stop 95 t12368 t12755)
(.stop 127 t12368 t12756)))))))
(.left true 132265625000000000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12363 t12275)
(.right true 102812500000000000000000000
(.stop 95 t12363 t12701)
(.stop 95 t12363 t12702)))
(.right true 76250000000000000000000000
(.stop 95 t12363 t12277)
(.left false 625000000000000000000000000
(.stop 127 t12759 t12278)
(.stop 127 t12760 t12278))))
(.left false 625000000000000000000000000
(.right false 198750000000000000000000000
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12364 t12275)
(.stop 159 t12364 t12276))
(.right true 76250000000000000000000000
(.stop 95 t12365 t12275)
(.right true 102812500000000000000000000
(.stop 95 t12365 t12701)
(.left true 291625976562500000000000000
(.stop 95 t12761 t12702)
(.stop 95 t12762 t12702)))))
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12364 t12277)
(.right true 102812500000000000000000000
(.stop 95 t12364 t12695)
(.stop 95 t12364 t12696)))
(.right true 76250000000000000000000000
(.stop 95 t12365 t12277)
(.left true 291625976562500000000000000
(.stop 127 t12761 t12278)
(.right true 102812500000000000000000000
(.stop 95 t12762 t12695)
(.stop 127 t12762 t12696))))))
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.left true 228847656250000000000000000
(.stop 95 t12367 t12275)
(.stop 95 t12368 t12275))
(.left true 228847656250000000000000000
(.stop 255 t12367 t12276)
(.right true 102812500000000000000000000
(.stop 95 t12368 t12701)
(.right false 165625000000000000000000000
(.stop 127 t12368 t12763)
(.stop 127 t12368 t12764)))))
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12367 t12277)
(.right true 102812500000000000000000000
(.stop 95 t12367 t12695)
(.stop 95 t12367 t12696)))
(.right true 76250000000000000000000000
(.stop 95 t12368 t12277)
(.right true 102812500000000000000000000
(.stop 127 t12368 t12695)
(.left true 291625976562500000000000000
(.stop 95 t12765 t12696)
(.stop 127 t12766 t12696)))))))))
(.right false 397500000000000000000000000
(.left true 132265625000000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12363 t12282)
(.left false 625000000000000000000000000
(.stop 127 t12759 t12283)
(.stop 127 t12760 t12283)))
(.right true 76250000000000000000000000
(.stop 95 t12363 t12284)
(.left false 625000000000000000000000000
(.stop 127 t12759 t12285)
(.stop 127 t12760 t12285))))
(.left false 625000000000000000000000000
(.left true 228847656250000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12364 t12282)
(.right true 102812500000000000000000000
(.stop 95 t12364 t12721)
(.stop 127 t12364 t12722)))
(.right true 76250000000000000000000000
(.stop 95 t12364 t12284)
(.right true 102812500000000000000000000
(.stop 95 t12364 t12723)
(.stop 127 t12364 t12724))))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12365 t12282)
(.left true 291625976562500000000000000
(.stop 127 t12761 t12283)
(.left false 562500000000000000000000000
(.stop 127 t12767 t12283)
(.stop 127 t12768 t12283))))
(.right true 76250000000000000000000000
(.stop 95 t12365 t12284)
(.left true 291625976562500000000000000
(.stop 127 t12761 t12285)
(.left false 562500000000000000000000000
(.stop 127 t12767 t12285)
(.stop 127 t12768 t12285))))))
(.left true 228847656250000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12367 t12282)
(.right true 102812500000000000000000000
(.stop 95 t12367 t12721)
(.stop 127 t12367 t12722)))
(.right true 76250000000000000000000000
(.stop 95 t12367 t12284)
(.stop 159 t12367 t12285)))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12368 t12282)
(.right true 102812500000000000000000000
(.stop 127 t12368 t12721)
(.left true 291625976562500000000000000
(.stop 95 t12765 t12722)
(.stop 127 t12766 t12722))))
(.right true 76250000000000000000000000
(.stop 95 t12368 t12284)
(.left true 291625976562500000000000000
(.stop 127 t12765 t12285)
(.right true 102812500000000000000000000
(.stop 95 t12766 t12723)
(.stop 127 t12766 t12724))))))))
(.left true 132265625000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12363 t12290)
(.left false 625000000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t12759 t12299)
(.stop 127 t12759 t12300))
(.right true 102812500000000000000000000
(.stop 95 t12760 t12299)
(.stop 127 t12760 t12300))))
(.left false 625000000000000000000000000
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12364 t12290)
(.right true 102812500000000000000000000
(.stop 95 t12364 t12299)
(.right false 463750000000000000000000000
(.stop 127 t12364 t12769)
(.stop 127 t12364 t12770))))
(.left true 291625976562500000000000000
(.right true 76250000000000000000000000
(.stop 95 t12761 t12290)
(.right false 463750000000000000000000000
(.stop 127 t12761 t12742)
(.stop 127 t12761 t12743)))
(.right true 76250000000000000000000000
(.stop 95 t12762 t12290)
(.left false 562500000000000000000000000
(.right false 463750000000000000000000000
(.stop 127 t12767 t12742)
(.stop 127 t12767 t12743))
(.right false 463750000000000000000000000
(.stop 127 t12768 t12742)
(.stop 127 t12768 t12743))))))
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12367 t12290)
(.right true 102812500000000000000000000
(.stop 95 t12367 t12299)
(.stop 127 t12367 t12300)))
(.right true 76250000000000000000000000
(.stop 127 t12368 t12290)
(.left true 291625976562500000000000000
(.right true 102812500000000000000000000
(.stop 95 t12765 t12299)
(.stop 127 t12765 t12300))
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t12766 t12771)
(.stop 127 t12766 t12769))
(.stop 191 t12766 t12743)))))))))
(.left true 750390625000000000000000000
(.right false 265000000000000000000000000
(.left false 625000000000000000000000000
(.left true 537910156250000000000000000
(.right false 132500000000000000000000000
(.right false 66250000000000000000000000
(.left false 562500000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t12772 t12267)
(.stop 95 t12381 t12267))
(.right true 76250000000000000000000000
(.stop 95 t12773 t12699)
(.left true 446157226562500000000000000
(.stop 95 t12774 t12700)
(.stop 95 t12382 t12700))))
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t12374 t12269)
(.stop 95 t12375 t12269))
(.left false 562500000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t12772 t12270)
(.stop 95 t12381 t12270))
(.left true 446157226562500000000000000
(.stop 127 t12774 t12270)
(.stop 127 t12382 t12270)))))
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t12374 t12275)
(.stop 95 t12375 t12275))
(.left true 446157226562500000000000000
(.left false 562500000000000000000000000
(.stop 127 t12772 t12276)
(.right true 102812500000000000000000000
(.stop 95 t12774 t12701)
(.stop 95 t12774 t12702)))
(.left false 562500000000000000000000000
(.stop 127 t12381 t12276)
(.right true 102812500000000000000000000
(.stop 95 t12382 t12701)
(.stop 95 t12382 t12702)))))
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.stop 95 t12374 t12277)
(.left false 562500000000000000000000000
(.stop 127 t12772 t12278)
(.right true 102812500000000000000000000
(.stop 95 t12774 t12695)
(.stop 95 t12774 t12696))))
(.left false 562500000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12381 t12277)
(.right true 102812500000000000000000000
(.stop 95 t12381 t12695)
(.stop 95 t12381 t12696)))
(.right true 76250000000000000000000000
(.stop 95 t12382 t12277)
(.right true 102812500000000000000000000
(.stop 95 t12382 t12695)
(.stop 127 t12382 t12696)))))))
(.right false 132500000000000000000000000
(.left false 562500000000000000000000000
(.left true 639321289062500000000000000
(.right false 66250000000000000000000000
(.stop 95 t12379 t12267)
(.stop 95 t12379 t12268))
(.stop 95 t12380 t12670))
(.left true 639321289062500000000000000
(.right false 66250000000000000000000000
(.stop 127 t12377 t12267)
(.right true 76250000000000000000000000
(.stop 95 t12377 t12269)
(.stop 95 t12377 t12270)))
(.right false 66250000000000000000000000
(.stop 95 t12378 t12267)
(.stop 159 t12378 t12268))))
(.right false 198750000000000000000000000
(.left false 562500000000000000000000000
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.stop 95 t12379 t12275)
(.stop 95 t12379 t12276))
(.stop 95 t12380 t12272))
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.stop 95 t12377 t12275)
(.right true 102812500000000000000000000
(.stop 95 t12377 t12701)
(.stop 95 t12377 t12702)))
(.right true 76250000000000000000000000
(.stop 95 t12378 t12275)
(.stop 127 t12378 t12276))))
(.left false 562500000000000000000000000
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.stop 95 t12379 t12277)
(.stop 127 t12379 t12278))
(.stop 127 t12380 t12274))
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.stop 95 t12377 t12277)
(.right true 102812500000000000000000000
(.stop 95 t12377 t12695)
(.stop 127 t12377 t12696)))
(.right true 76250000000000000000000000
(.stop 95 t12378 t12277)
(.left true 693648681640625000000000000
(.stop 127 t12775 t12278)
(.stop 95 t12776 t12278))))))))
(.right false 132500000000000000000000000
(.left true 537910156250000000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t12777 t12699)
(.left true 446157226562500000000000000
(.left false 687500000000000000000000000
(.stop 95 t12778 t12700)
(.stop 127 t12779 t12700))
(.left false 687500000000000000000000000
(.stop 127 t12780 t12700)
(.right true 102812500000000000000000000
(.stop 95 t12781 t12757)
(.stop 95 t12781 t12758)))))
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t12383 t12269)
(.stop 95 t12384 t12269))
(.left true 446157226562500000000000000
(.right true 102812500000000000000000000
(.stop 95 t12383 t12755)
(.stop 127 t12383 t12756))
(.left false 687500000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t12780 t12755)
(.stop 95 t12780 t12756))
(.right true 102812500000000000000000000
(.stop 95 t12781 t12755)
(.stop 127 t12781 t12756))))))
(.right false 66250000000000000000000000
(.left true 639321289062500000000000000
(.left false 687500000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12385 t12699)
(.stop 95 t12385 t12700))
(.right true 76250000000000000000000000
(.stop 95 t12386 t12699)
(.right true 102812500000000000000000000
(.stop 95 t12386 t12757)
(.stop 95 t12386 t12758))))
(.left false 687500000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12387 t12699)
(.stop 95 t12387 t12700))
(.right true 76250000000000000000000000
(.stop 95 t12388 t12699)
(.right true 102812500000000000000000000
(.stop 95 t12388 t12757)
(.stop 95 t12388 t12758)))))
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t12385 t12269)
(.stop 95 t12386 t12269))
(.left false 687500000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t12385 t12755)
(.stop 95 t12385 t12756))
(.right true 102812500000000000000000000
(.stop 95 t12386 t12755)
(.left true 587408447265625000000000000
(.stop 95 t12782 t12756)
(.stop 95 t12783 t12756)))))
(.left false 687500000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12387 t12269)
(.right true 102812500000000000000000000
(.stop 95 t12387 t12755)
(.stop 95 t12387 t12756)))
(.right true 76250000000000000000000000
(.stop 127 t12388 t12269)
(.right true 102812500000000000000000000
(.stop 95 t12388 t12755)
(.stop 191 t12388 t12756)))))))
(.left true 537910156250000000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t12383 t12275)
(.stop 95 t12384 t12275))
(.left true 446157226562500000000000000
(.right true 102812500000000000000000000
(.stop 95 t12383 t12701)
(.left false 687500000000000000000000000
(.stop 95 t12778 t12702)
(.stop 127 t12779 t12702)))
(.left false 687500000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t12780 t12701)
(.stop 159 t12780 t12702))
(.right true 102812500000000000000000000
(.stop 95 t12781 t12701)
(.right false 165625000000000000000000000
(.stop 127 t12781 t12763)
(.stop 127 t12781 t12764))))))
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t12383 t12277)
(.stop 127 t12384 t12277))
(.left true 446157226562500000000000000
(.right true 102812500000000000000000000
(.stop 95 t12383 t12695)
(.left false 687500000000000000000000000
(.stop 127 t12778 t12696)
(.stop 127 t12779 t12696)))
(.left false 687500000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t12780 t12695)
(.stop 159 t12780 t12696))
(.right true 102812500000000000000000000
(.stop 95 t12781 t12695)
(.right false 231875000000000000000000000
(.stop 127 t12781 t12784)
(.stop 159 t12781 t12785)))))))
(.right false 198750000000000000000000000
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t12385 t12275)
(.stop 127 t12386 t12275))
(.left false 687500000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t12385 t12701)
(.stop 255 t12385 t12702))
(.right true 102812500000000000000000000
(.stop 127 t12386 t12701)
(.right false 165625000000000000000000000
(.stop 127 t12386 t12763)
(.stop 159 t12386 t12764)))))
(.left false 687500000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12387 t12275)
(.right true 102812500000000000000000000
(.stop 95 t12387 t12701)
(.stop 127 t12387 t12702)))
(.right true 76250000000000000000000000
(.stop 159 t12388 t12275)
(.right true 102812500000000000000000000
(.stop 127 t12388 t12701)
(.left true 693648681640625000000000000
(.stop 127 t12391 t12702)
(.stop 95 t12392 t12702))))))
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t12385 t12277)
(.stop 127 t12386 t12277))
(.left false 687500000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t12385 t12695)
(.left true 587408447265625000000000000
(.stop 127 t12786 t12696)
(.stop 127 t12787 t12696)))
(.right true 102812500000000000000000000
(.stop 127 t12386 t12695)
(.left true 587408447265625000000000000
(.stop 159 t12782 t12696)
(.stop 319 t12783 t12696)))))
(.left false 687500000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t12387 t12277)
(.right true 102812500000000000000000000
(.stop 127 t12387 t12695)
(.left true 693648681640625000000000000
(.stop 127 t12788 t12696)
(.stop 95 t12789 t12696))))
(.right true 76250000000000000000000000
(.stop 191 t12388 t12277)
(.right true 102812500000000000000000000
(.stop 159 t12388 t12695)
(.left true 693648681640625000000000000
(.stop 159 t12391 t12696)
(.stop 127 t12392 t12696))))))))))
(.left false 625000000000000000000000000
(.right false 397500000000000000000000000
(.left true 537910156250000000000000000
(.right false 331250000000000000000000000
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.stop 95 t12374 t12282)
(.left false 562500000000000000000000000
(.stop 159 t12772 t12283)
(.right true 102812500000000000000000000
(.stop 95 t12774 t12721)
(.stop 127 t12774 t12722))))
(.left false 562500000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12381 t12282)
(.right true 102812500000000000000000000
(.stop 95 t12381 t12721)
(.stop 127 t12381 t12722)))
(.right true 76250000000000000000000000
(.stop 95 t12382 t12282)
(.right true 102812500000000000000000000
(.stop 95 t12382 t12721)
(.stop 159 t12382 t12722)))))
(.left true 446157226562500000000000000
(.left false 562500000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12772 t12284)
(.stop 159 t12772 t12285))
(.right true 76250000000000000000000000
(.stop 95 t12774 t12284)
(.right true 102812500000000000000000000
(.stop 95 t12774 t12723)
(.stop 127 t12774 t12724))))
(.left false 562500000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12381 t12284)
(.right true 102812500000000000000000000
(.stop 95 t12381 t12723)
(.stop 159 t12381 t12724)))
(.right true 76250000000000000000000000
(.stop 95 t12382 t12284)
(.right true 102812500000000000000000000
(.stop 95 t12382 t12723)
(.stop 191 t12382 t12724))))))
(.left false 562500000000000000000000000
(.left true 639321289062500000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12379 t12282)
(.stop 159 t12379 t12283))
(.right true 76250000000000000000000000
(.stop 95 t12379 t12284)
(.left true 587408447265625000000000000
(.stop 159 t12790 t12285)
(.stop 127 t12791 t12285))))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12380 t12282)
(.stop 95 t12380 t12283))
(.right true 76250000000000000000000000
(.stop 95 t12380 t12284)
(.stop 159 t12380 t12285))))
(.left true 639321289062500000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12377 t12282)
(.right true 102812500000000000000000000
(.stop 95 t12377 t12721)
(.stop 191 t12377 t12722)))
(.right true 76250000000000000000000000
(.stop 95 t12377 t12284)
(.right true 102812500000000000000000000
(.stop 127 t12377 t12723)
(.left true 587408447265625000000000000
(.stop 159 t12792 t12724)
(.stop 127 t12793 t12724)))))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12378 t12282)
(.left true 693648681640625000000000000
(.stop 159 t12775 t12283)
(.stop 95 t12776 t12283)))
(.right true 76250000000000000000000000
(.stop 95 t12378 t12284)
(.left true 693648681640625000000000000
(.right true 102812500000000000000000000
(.stop 95 t12775 t12723)
(.stop 127 t12775 t12724))
(.stop 127 t12776 t12285)))))))
(.left true 537910156250000000000000000
(.left true 446157226562500000000000000
(.left false 562500000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12772 t12290)
(.right false 463750000000000000000000000
(.stop 159 t12772 t12742)
(.stop 159 t12772 t12743)))
(.right true 76250000000000000000000000
(.stop 95 t12774 t12290)
(.right false 463750000000000000000000000
(.stop 255 t12774 t12742)
(.stop 191 t12774 t12743))))
(.left false 562500000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12381 t12290)
(.right false 463750000000000000000000000
(.left true 490826416015625000000000000
(.stop 127 t12794 t12742)
(.stop 159 t12795 t12742))
(.left true 490826416015625000000000000
(.stop 127 t12794 t12743)
(.stop 191 t12795 t12743))))
(.right true 76250000000000000000000000
(.stop 95 t12382 t12290)
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t12382 t12771)
(.left true 490826416015625000000000000
(.stop 127 t12796 t12769)
(.stop 159 t12797 t12769)))
(.left true 490826416015625000000000000
(.stop 159 t12796 t12743)
(.right true 102812500000000000000000000
(.stop 95 t12797 t12798)
(.stop 159 t12797 t12770)))))))
(.left false 562500000000000000000000000
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.stop 95 t12379 t12290)
(.right false 463750000000000000000000000
(.left true 587408447265625000000000000
(.stop 191 t12790 t12742)
(.stop 159 t12791 t12742))
(.left true 587408447265625000000000000
(.left false 531250000000000000000000000
(.stop 127 t12799 t12743)
(.stop 159 t12800 t12743))
(.stop 255 t12791 t12743))))
(.right true 76250000000000000000000000
(.stop 95 t12380 t12290)
(.left true 693648681640625000000000000
(.right false 463750000000000000000000000
(.stop 127 t12801 t12742)
(.stop 159 t12801 t12743))
(.right false 463750000000000000000000000
(.stop 95 t12802 t12742)
(.stop 127 t12802 t12743)))))
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.stop 127 t12377 t12290)
(.right false 463750000000000000000000000
(.left true 587408447265625000000000000
(.right true 102812500000000000000000000
(.stop 95 t12792 t12771)
(.stop 159 t12792 t12769))
(.right true 102812500000000000000000000
(.stop 95 t12793 t12771)
(.stop 191 t12793 t12769)))
(.left true 587408447265625000000000000
(.right true 102812500000000000000000000
(.stop 95 t12792 t12798)
(.stop 191 t12792 t12770))
(.right true 102812500000000000000000000
(.stop 127 t12793 t12798)
(.stop 319 t12793 t12770)))))
(.right true 76250000000000000000000000
(.stop 127 t12378 t12290)
(.right false 463750000000000000000000000
(.left true 693648681640625000000000000
(.right true 102812500000000000000000000
(.stop 95 t12775 t12771)
(.stop 159 t12775 t12769))
(.stop 159 t12776 t12742))
(.left true 693648681640625000000000000
(.left false 593750000000000000000000000
(.stop 159 t12803 t12743)
(.stop 191 t12804 t12743))
(.left false 593750000000000000000000000
(.stop 127 t12805 t12743)
(.stop 159 t12806 t12743)))))))))
(.right false 397500000000000000000000000
(.left true 537910156250000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t12383 t12282)
(.stop 127 t12384 t12282))
(.left true 446157226562500000000000000
(.right true 102812500000000000000000000
(.stop 127 t12383 t12721)
(.left false 687500000000000000000000000
(.stop 127 t12778 t12722)
(.stop 127 t12779 t12722)))
(.left false 687500000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t12780 t12721)
(.stop 255 t12780 t12722))
(.right true 102812500000000000000000000
(.stop 127 t12781 t12721)
(.left true 490826416015625000000000000
(.stop 127 t12807 t12722)
(.stop 159 t12808 t12722))))))
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.stop 95 t12383 t12284)
(.left false 687500000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t12778 t12723)
(.stop 127 t12778 t12724))
(.right true 102812500000000000000000000
(.stop 95 t12779 t12723)
(.stop 127 t12779 t12724))))
(.right true 76250000000000000000000000
(.stop 159 t12384 t12284)
(.left false 687500000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t12780 t12723)
(.left true 490826416015625000000000000
(.stop 127 t12809 t12724)
(.stop 159 t12810 t12724)))
(.right true 102812500000000000000000000
(.stop 127 t12781 t12723)
(.left true 490826416015625000000000000
(.stop 127 t12807 t12724)
(.stop 159 t12808 t12724)))))))
(.left true 639321289062500000000000000
(.right false 331250000000000000000000000
(.left false 687500000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t12385 t12282)
(.right true 102812500000000000000000000
(.stop 127 t12385 t12721)
(.left true 587408447265625000000000000
(.stop 159 t12786 t12722)
(.stop 159 t12787 t12722))))
(.right true 76250000000000000000000000
(.stop 127 t12386 t12282)
(.right true 102812500000000000000000000
(.stop 159 t12386 t12721)
(.left true 587408447265625000000000000
(.stop 191 t12782 t12722)
(.stop 319 t12783 t12722)))))
(.left false 687500000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t12385 t12284)
(.right true 102812500000000000000000000
(.stop 159 t12385 t12723)
(.left true 587408447265625000000000000
(.stop 191 t12786 t12724)
(.stop 255 t12787 t12724))))
(.right true 76250000000000000000000000
(.stop 159 t12386 t12284)
(.right true 102812500000000000000000000
(.stop 159 t12386 t12723)
(.left true 587408447265625000000000000
(.stop 255 t12782 t12724)
(.left false 718750000000000000000000000
(.stop 159 t12811 t12724)
(.stop 191 t12812 t12724)))))))
(.left false 687500000000000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t12387 t12282)
(.right true 102812500000000000000000000
(.stop 127 t12387 t12721)
(.left true 693648681640625000000000000
(.stop 127 t12788 t12722)
(.stop 127 t12789 t12722))))
(.right true 76250000000000000000000000
(.stop 159 t12387 t12284)
(.left true 693648681640625000000000000
(.right true 102812500000000000000000000
(.stop 127 t12788 t12723)
(.stop 191 t12788 t12724))
(.right true 102812500000000000000000000
(.stop 127 t12789 t12723)
(.stop 159 t12789 t12724)))))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 255 t12388 t12282)
(.right true 102812500000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t12391 t12721)
(.stop 127 t12392 t12721))
(.left true 693648681640625000000000000
(.stop 255 t12391 t12722)
(.stop 191 t12392 t12722))))
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t12391 t12284)
(.stop 159 t12392 t12284))
(.right true 102812500000000000000000000
(.left true 693648681640625000000000000
(.stop 159 t12391 t12723)
(.stop 159 t12392 t12723))
(.left true 693648681640625000000000000
(.left false 718750000000000000000000000
(.stop 159 t12813 t12724)
(.stop 159 t12814 t12724))
(.stop 255 t12392 t12724))))))))
(.left true 537910156250000000000000000
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.stop 127 t12383 t12290)
(.left false 687500000000000000000000000
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t12778 t12771)
(.stop 127 t12778 t12769))
(.stop 191 t12778 t12743))
(.right false 463750000000000000000000000
(.stop 191 t12779 t12742)
(.stop 191 t12779 t12743))))
(.right true 76250000000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t12780 t12290)
(.stop 127 t12781 t12290))
(.left false 687500000000000000000000000
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t12780 t12771)
(.left true 490826416015625000000000000
(.stop 127 t12809 t12769)
(.stop 159 t12810 t12769)))
(.right true 102812500000000000000000000
(.stop 127 t12780 t12798)
(.left true 490826416015625000000000000
(.stop 127 t12809 t12770)
(.stop 191 t12810 t12770))))
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t12781 t12771)
(.left true 490826416015625000000000000
(.stop 127 t12807 t12769)
(.stop 159 t12808 t12769)))
(.right true 102812500000000000000000000
(.stop 127 t12781 t12798)
(.left true 490826416015625000000000000
(.stop 127 t12807 t12770)
(.stop 159 t12808 t12770)))))))
(.left true 639321289062500000000000000
(.left false 687500000000000000000000000
(.right true 76250000000000000000000000
(.stop 159 t12385 t12290)
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 159 t12385 t12771)
(.left true 587408447265625000000000000
(.stop 255 t12786 t12769)
(.left false 656250000000000000000000000
(.stop 159 t12815 t12769)
(.stop 191 t12816 t12769))))
(.left true 587408447265625000000000000
(.right true 102812500000000000000000000
(.stop 127 t12786 t12798)
(.stop 255 t12786 t12770))
(.right true 102812500000000000000000000
(.stop 127 t12787 t12798)
(.left false 656250000000000000000000000
(.stop 191 t12815 t12770)
(.stop 191 t12816 t12770))))))
(.right true 76250000000000000000000000
(.stop 191 t12386 t12290)
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 191 t12386 t12771)
(.left true 587408447265625000000000000
(.stop 255 t12782 t12769)
(.left false 718750000000000000000000000
(.stop 191 t12811 t12769)
(.stop 255 t12812 t12769))))
(.left true 587408447265625000000000000
(.right true 102812500000000000000000000
(.stop 127 t12782 t12798)
(.stop 255 t12782 t12770))
(.right true 102812500000000000000000000
(.stop 159 t12783 t12798)
(.left false 718750000000000000000000000
(.stop 255 t12811 t12770)
(.stop 255 t12812 t12770)))))))
(.left false 687500000000000000000000000
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t12788 t12290)
(.stop 159 t12789 t12290))
(.right false 463750000000000000000000000
(.left true 693648681640625000000000000
(.right true 102812500000000000000000000
(.stop 127 t12788 t12771)
(.stop 255 t12788 t12769))
(.right true 102812500000000000000000000
(.stop 127 t12789 t12771)
(.stop 191 t12789 t12769)))
(.left true 693648681640625000000000000
(.right true 102812500000000000000000000
(.stop 159 t12788 t12798)
(.left false 656250000000000000000000000
(.stop 159 t12817 t12770)
(.stop 191 t12818 t12770)))
(.left false 656250000000000000000000000
(.stop 191 t12819 t12743)
(.right true 102812500000000000000000000
(.stop 127 t12820 t12798)
(.stop 159 t12820 t12770))))))
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.stop 159 t12391 t12290)
(.stop 255 t12392 t12290))
(.right false 463750000000000000000000000
(.left true 693648681640625000000000000
(.right true 102812500000000000000000000
(.stop 159 t12391 t12771)
(.left false 718750000000000000000000000
(.stop 191 t12813 t12769)
(.stop 191 t12814 t12769)))
(.right true 102812500000000000000000000
(.stop 159 t12392 t12771)
(.left false 718750000000000000000000000
(.stop 159 t12821 t12769)
(.stop 159 t12822 t12769))))
(.left true 693648681640625000000000000
(.right true 102812500000000000000000000
(.stop 159 t12391 t12798)
(.left false 718750000000000000000000000
(.stop 191 t12813 t12770)
(.stop 255 t12814 t12770)))
(.right true 102812500000000000000000000
(.stop 191 t12392 t12798)
(.left false 718750000000000000000000000
(.stop 191 t12821 t12770)
(.stop 191 t12822 t12770))))))))))))
(.left false 625000000000000000000000000
(.right false 265000000000000000000000000
(.left true 1001503906250000000000000000
(.right false 132500000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t12823 t12670)
(.left true 871118164062500000000000000
(.stop 95 t12395 t12670)
(.stop 63 t12396 t12670)))
(.left false 562500000000000000000000000
(.left true 871118164062500000000000000
(.stop 95 t12393 t12671)
(.stop 63 t12394 t12671))
(.left true 871118164062500000000000000
(.right false 198750000000000000000000000
(.stop 95 t12395 t12272)
(.stop 95 t12395 t12274))
(.stop 95 t12396 t12671))))
(.left false 562500000000000000000000000
(.stop 63 t12397 t12688)
(.left true 1141547851562500000000000000
(.stop 63 t12399 t12688)
(.stop 47 t12400 t12688))))
(.left true 1001503906250000000000000000
(.right false 397500000000000000000000000
(.left false 562500000000000000000000000
(.left true 871118164062500000000000000
(.stop 127 t12393 t12279)
(.stop 63 t12394 t12279))
(.left true 871118164062500000000000000
(.right false 331250000000000000000000000
(.stop 127 t12395 t12280)
(.stop 159 t12395 t12281))
(.stop 127 t12396 t12279)))
(.left false 562500000000000000000000000
(.left true 871118164062500000000000000
(.left true 809547119140625000000000000
(.stop 127 t12824 t12286)
(.stop 95 t12825 t12286))
(.stop 63 t12394 t12286))
(.left true 871118164062500000000000000
(.right true 76250000000000000000000000
(.stop 127 t12395 t12290)
(.left true 809547119140625000000000000
(.right false 463750000000000000000000000
(.stop 95 t12826 t12742)
(.stop 127 t12826 t12743))
(.stop 95 t12827 t12291)))
(.stop 127 t12396 t12286))))
(.left false 562500000000000000000000000
(.right false 397500000000000000000000000
(.stop 63 t12397 t12279)
(.stop 63 t12397 t12286))
(.right false 397500000000000000000000000
(.left true 1141547851562500000000000000
(.stop 63 t12399 t12279)
(.stop 47 t12400 t12279))
(.left true 1141547851562500000000000000
(.stop 63 t12399 t12286)
(.stop 47 t12400 t12286))))))
(.right false 265000000000000000000000000
(.left true 1001503906250000000000000000
(.right false 132500000000000000000000000
(.left false 687500000000000000000000000
(.left true 871118164062500000000000000
(.right false 66250000000000000000000000
(.stop 95 t12401 t12267)
(.stop 127 t12401 t12268))
(.right false 66250000000000000000000000
(.stop 95 t12402 t12267)
(.stop 95 t12402 t12268)))
(.left true 871118164062500000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12828 t12699)
(.stop 95 t12828 t12700))
(.right true 76250000000000000000000000
(.stop 127 t12828 t12269)
(.stop 127 t12828 t12270)))
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12405 t12699)
(.stop 95 t12405 t12700))
(.right true 76250000000000000000000000
(.stop 127 t12405 t12269)
(.stop 95 t12405 t12270)))))
(.left false 687500000000000000000000000
(.left true 871118164062500000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12401 t12275)
(.stop 95 t12401 t12276))
(.right true 76250000000000000000000000
(.stop 127 t12401 t12277)
(.stop 127 t12401 t12278)))
(.right false 198750000000000000000000000
(.stop 127 t12402 t12272)
(.stop 159 t12402 t12274)))
(.left true 871118164062500000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.stop 127 t12403 t12275)
(.stop 127 t12404 t12275))
(.right true 102812500000000000000000000
(.stop 127 t12828 t12701)
(.stop 95 t12828 t12702)))
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.stop 127 t12403 t12277)
(.stop 127 t12404 t12277))
(.left true 809547119140625000000000000
(.stop 159 t12403 t12278)
(.stop 127 t12404 t12278))))
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 159 t12405 t12275)
(.stop 127 t12405 t12276))
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.stop 127 t12406 t12277)
(.stop 95 t12407 t12277))
(.stop 159 t12405 t12278))))))
(.left false 687500000000000000000000000
(.left true 1141547851562500000000000000
(.right false 132500000000000000000000000
(.stop 63 t12422 t12670)
(.stop 95 t12422 t12671))
(.stop 47 t12423 t12688))
(.right false 132500000000000000000000000
(.left true 1141547851562500000000000000
(.right false 66250000000000000000000000
(.stop 95 t12424 t12267)
(.stop 95 t12424 t12268))
(.stop 47 t12425 t12670))
(.left true 1141547851562500000000000000
(.right false 198750000000000000000000000
(.stop 95 t12424 t12272)
(.stop 127 t12424 t12274))
(.stop 63 t12425 t12671)))))
(.left true 1001503906250000000000000000
(.right false 397500000000000000000000000
(.left true 871118164062500000000000000
(.left false 687500000000000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t12401 t12282)
(.stop 191 t12401 t12283))
(.right true 76250000000000000000000000
(.stop 127 t12401 t12284)
(.left true 809547119140625000000000000
(.stop 127 t12412 t12285)
(.stop 95 t12413 t12285))))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.stop 159 t12403 t12282)
(.stop 127 t12404 t12282))
(.left true 809547119140625000000000000
(.right true 102812500000000000000000000
(.stop 127 t12403 t12721)
(.stop 127 t12403 t12722))
(.stop 159 t12404 t12283)))
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.stop 159 t12403 t12284)
(.stop 159 t12404 t12284))
(.left true 809547119140625000000000000
(.right true 102812500000000000000000000
(.stop 127 t12403 t12723)
(.stop 159 t12403 t12724))
(.stop 159 t12404 t12285)))))
(.left false 687500000000000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12402 t12282)
(.stop 95 t12402 t12283))
(.left true 935103759765625000000000000
(.stop 127 t12416 t12281)
(.stop 95 t12417 t12281)))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.stop 127 t12406 t12282)
(.stop 127 t12407 t12282))
(.left true 935103759765625000000000000
(.stop 127 t12406 t12283)
(.stop 95 t12407 t12283)))
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.stop 127 t12406 t12284)
(.stop 127 t12407 t12284))
(.left true 935103759765625000000000000
(.stop 127 t12406 t12285)
(.stop 95 t12407 t12285))))))
(.left true 871118164062500000000000000
(.left false 687500000000000000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.stop 127 t12412 t12290)
(.stop 127 t12413 t12290))
(.left true 809547119140625000000000000
(.right false 463750000000000000000000000
(.stop 159 t12412 t12742)
(.stop 319 t12412 t12743))
(.stop 159 t12413 t12291)))
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.left false 718750000000000000000000000
(.stop 127 t12414 t12290)
(.stop 159 t12415 t12290))
(.left false 718750000000000000000000000
(.stop 127 t12410 t12290)
(.stop 159 t12411 t12290)))
(.left true 809547119140625000000000000
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 159 t12403 t12771)
(.stop 159 t12403 t12769))
(.left false 718750000000000000000000000
(.stop 159 t12414 t12743)
(.stop 191 t12415 t12743)))
(.right false 463750000000000000000000000
(.stop 191 t12404 t12742)
(.stop 255 t12404 t12743)))))
(.left false 687500000000000000000000000
(.left true 935103759765625000000000000
(.right true 76250000000000000000000000
(.stop 127 t12416 t12290)
(.stop 127 t12416 t12291))
(.stop 127 t12417 t12286))
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.left false 718750000000000000000000000
(.stop 127 t12420 t12290)
(.stop 159 t12421 t12290))
(.stop 159 t12407 t12290))
(.left true 935103759765625000000000000
(.right false 463750000000000000000000000
(.stop 127 t12406 t12742)
(.stop 159 t12406 t12743))
(.stop 127 t12407 t12291))))))
(.right false 397500000000000000000000000
(.left false 687500000000000000000000000
(.left true 1141547851562500000000000000
(.stop 95 t12422 t12279)
(.stop 47 t12423 t12279))
(.left true 1141547851562500000000000000
(.right false 331250000000000000000000000
(.stop 127 t12424 t12280)
(.stop 159 t12424 t12281))
(.stop 63 t12425 t12279)))
(.left false 687500000000000000000000000
(.left true 1141547851562500000000000000
(.stop 95 t12422 t12286)
(.stop 47 t12423 t12286))
(.left true 1141547851562500000000000000
(.left true 1070318603515625000000000000
(.stop 191 t12426 t12286)
(.stop 95 t12427 t12286))
(.stop 63 t12425 t12286)))))))))
(.left true 364062500000000000000000000
(.right false 265000000000000000000000000
(.right false 132500000000000000000000000
(.left true 132265625000000000000000000
(.right false 66250000000000000000000000
(.stop 127 t12428 t12267)
(.right true 76250000000000000000000000
(.stop 63 t12428 t12269)
(.stop 95 t12428 t12270)))
(.right false 66250000000000000000000000
(.left false 875000000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12429 t12699)
(.left true 228847656250000000000000000
(.stop 95 t12431 t12700)
(.right true 102812500000000000000000000
(.stop 95 t12432 t12757)
(.stop 95 t12432 t12758))))
(.right true 76250000000000000000000000
(.stop 95 t12430 t12699)
(.left true 228847656250000000000000000
(.stop 95 t12433 t12700)
(.right true 102812500000000000000000000
(.stop 95 t12434 t12757)
(.stop 95 t12434 t12758)))))
(.left false 875000000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t12429 t12269)
(.left true 228847656250000000000000000
(.stop 95 t12431 t12270)
(.right true 102812500000000000000000000
(.stop 95 t12432 t12755)
(.stop 127 t12432 t12756))))
(.right true 76250000000000000000000000
(.stop 95 t12430 t12269)
(.left true 228847656250000000000000000
(.stop 95 t12433 t12270)
(.right true 102812500000000000000000000
(.stop 95 t12434 t12755)
(.stop 127 t12434 t12756)))))))
(.right false 198750000000000000000000000
(.left true 132265625000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12428 t12275)
(.stop 159 t12428 t12276))
(.left false 875000000000000000000000000
(.right true 76250000000000000000000000
(.left true 228847656250000000000000000
(.stop 95 t12431 t12275)
(.stop 95 t12432 t12275))
(.left true 228847656250000000000000000
(.stop 191 t12431 t12276)
(.right true 102812500000000000000000000
(.stop 95 t12432 t12701)
(.right false 165625000000000000000000000
(.stop 127 t12432 t12763)
(.stop 127 t12432 t12764)))))
(.right true 76250000000000000000000000
(.stop 127 t12430 t12275)
(.left true 228847656250000000000000000
(.stop 159 t12433 t12276)
(.right true 102812500000000000000000000
(.stop 95 t12434 t12701)
(.stop 191 t12434 t12702))))))
(.left true 132265625000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12428 t12277)
(.right true 102812500000000000000000000
(.stop 95 t12428 t12695)
(.stop 95 t12428 t12696)))
(.left false 875000000000000000000000000
(.right true 76250000000000000000000000
(.left true 228847656250000000000000000
(.stop 95 t12431 t12277)
(.stop 95 t12432 t12277))
(.left true 228847656250000000000000000
(.right true 102812500000000000000000000
(.stop 95 t12431 t12695)
(.stop 95 t12431 t12696))
(.right true 102812500000000000000000000
(.stop 95 t12432 t12695)
(.left true 291625976562500000000000000
(.stop 95 t12829 t12696)
(.stop 127 t12830 t12696)))))
(.right true 76250000000000000000000000
(.stop 127 t12430 t12277)
(.left true 228847656250000000000000000
(.stop 159 t12433 t12278)
(.right true 102812500000000000000000000
(.stop 95 t12434 t12695)
(.stop 159 t12434 t12696))))))))
(.right false 397500000000000000000000000
(.left true 132265625000000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12428 t12282)
(.right true 102812500000000000000000000
(.stop 95 t12428 t12721)
(.stop 95 t12428 t12722)))
(.right true 76250000000000000000000000
(.stop 95 t12428 t12284)
(.right true 102812500000000000000000000
(.stop 95 t12428 t12723)
(.stop 127 t12428 t12724))))
(.right false 331250000000000000000000000
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12435 t12282)
(.left false 875000000000000000000000000
(.stop 159 t12431 t12283)
(.stop 127 t12433 t12283)))
(.left false 875000000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12432 t12282)
(.right true 102812500000000000000000000
(.stop 127 t12432 t12721)
(.left true 291625976562500000000000000
(.stop 95 t12829 t12722)
(.stop 127 t12830 t12722))))
(.right true 76250000000000000000000000
(.stop 95 t12434 t12282)
(.right true 102812500000000000000000000
(.stop 95 t12434 t12721)
(.stop 159 t12434 t12722)))))
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12435 t12284)
(.left false 875000000000000000000000000
(.stop 127 t12431 t12285)
(.stop 127 t12433 t12285)))
(.left false 875000000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12432 t12284)
(.right true 102812500000000000000000000
(.stop 127 t12432 t12723)
(.stop 159 t12432 t12724)))
(.right true 76250000000000000000000000
(.stop 95 t12434 t12284)
(.right true 102812500000000000000000000
(.stop 127 t12434 t12723)
(.stop 159 t12434 t12724)))))))
(.left true 132265625000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12428 t12290)
(.right true 102812500000000000000000000
(.stop 95 t12428 t12299)
(.stop 127 t12428 t12300)))
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12435 t12290)
(.left false 875000000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t12431 t12299)
(.stop 127 t12431 t12300))
(.right true 102812500000000000000000000
(.stop 95 t12433 t12299)
(.stop 127 t12433 t12300))))
(.left false 875000000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t12432 t12290)
(.left true 291625976562500000000000000
(.stop 159 t12829 t12291)
(.right true 102812500000000000000000000
(.stop 95 t12830 t12299)
(.stop 159 t12830 t12300))))
(.right true 76250000000000000000000000
(.stop 127 t12434 t12290)
(.right true 102812500000000000000000000
(.stop 127 t12434 t12299)
(.right false 463750000000000000000000000
(.stop 127 t12434 t12769)
(.stop 127 t12434 t12770)))))))))
(.left true 750390625000000000000000000
(.right false 265000000000000000000000000
(.left false 875000000000000000000000000
(.right false 132500000000000000000000000
(.left true 537910156250000000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t12436 t12699)
(.left true 446157226562500000000000000
(.left false 812500000000000000000000000
(.stop 127 t12831 t12700)
(.stop 127 t12832 t12700))
(.left false 812500000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t12833 t12757)
(.stop 95 t12833 t12758))
(.right true 102812500000000000000000000
(.stop 95 t12834 t12757)
(.stop 127 t12834 t12758)))))
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t12439 t12269)
(.stop 95 t12440 t12269))
(.left true 446157226562500000000000000
(.right true 102812500000000000000000000
(.stop 95 t12439 t12755)
(.stop 191 t12439 t12756))
(.left false 812500000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t12833 t12755)
(.stop 191 t12833 t12756))
(.right true 102812500000000000000000000
(.stop 95 t12834 t12755)
(.right false 99375000000000000000000000
(.stop 127 t12834 t12835)
(.stop 127 t12834 t12836)))))))
(.right false 66250000000000000000000000
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t12441 t12699)
(.stop 95 t12442 t12699))
(.left false 812500000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t12441 t12757)
(.left true 587408447265625000000000000
(.stop 95 t12837 t12758)
(.stop 95 t12838 t12758)))
(.right true 102812500000000000000000000
(.stop 95 t12442 t12757)
(.left true 587408447265625000000000000
(.stop 127 t12839 t12758)
(.left false 843750000000000000000000000
(.stop 95 t12840 t12758)
(.stop 95 t12841 t12758))))))
(.left false 812500000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t12443 t12699)
(.right true 102812500000000000000000000
(.stop 95 t12443 t12757)
(.left true 693648681640625000000000000
(.stop 95 t12449 t12758)
(.stop 95 t12450 t12758))))
(.right true 76250000000000000000000000
(.stop 159 t12444 t12699)
(.right true 102812500000000000000000000
(.stop 159 t12444 t12757)
(.left true 693648681640625000000000000
(.stop 159 t12445 t12758)
(.stop 127 t12446 t12758))))))
(.right true 76250000000000000000000000
(.left true 639321289062500000000000000
(.left false 812500000000000000000000000
(.stop 95 t12441 t12269)
(.stop 127 t12442 t12269))
(.left false 812500000000000000000000000
(.left true 693648681640625000000000000
(.stop 95 t12449 t12269)
(.stop 127 t12450 t12269))
(.left true 693648681640625000000000000
(.stop 127 t12445 t12269)
(.stop 127 t12446 t12269))))
(.left false 812500000000000000000000000
(.left true 639321289062500000000000000
(.right true 102812500000000000000000000
(.stop 127 t12441 t12755)
(.right false 99375000000000000000000000
(.stop 159 t12441 t12835)
(.left true 587408447265625000000000000
(.stop 127 t12837 t12836)
(.stop 127 t12838 t12836))))
(.right true 102812500000000000000000000
(.stop 159 t12443 t12755)
(.left true 693648681640625000000000000
(.stop 159 t12449 t12756)
(.stop 127 t12450 t12756))))
(.left true 639321289062500000000000000
(.right true 102812500000000000000000000
(.stop 127 t12442 t12755)
(.right false 99375000000000000000000000
(.left true 587408447265625000000000000
(.stop 127 t12839 t12835)
(.stop 127 t12842 t12835))
(.left true 587408447265625000000000000
(.stop 127 t12839 t12836)
(.stop 127 t12842 t12836))))
(.right true 102812500000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t12445 t12755)
(.stop 127 t12446 t12755))
(.left true 693648681640625000000000000
(.right false 99375000000000000000000000
(.stop 127 t12445 t12835)
(.stop 127 t12445 t12836))
(.left false 843750000000000000000000000
(.stop 95 t12468 t12756)
(.stop 127 t12469 t12756)))))))))
(.left true 537910156250000000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t12439 t12275)
(.stop 127 t12440 t12275))
(.right true 102812500000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t12439 t12701)
(.stop 191 t12440 t12701))
(.left true 446157226562500000000000000
(.left false 812500000000000000000000000
(.stop 127 t12831 t12702)
(.stop 127 t12832 t12702))
(.left false 812500000000000000000000000
(.right false 165625000000000000000000000
(.stop 127 t12833 t12763)
(.stop 127 t12833 t12764))
(.right false 165625000000000000000000000
(.stop 127 t12834 t12763)
(.stop 127 t12834 t12764))))))
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t12439 t12277)
(.stop 127 t12440 t12277))
(.left true 446157226562500000000000000
(.right true 102812500000000000000000000
(.stop 127 t12439 t12695)
(.left false 812500000000000000000000000
(.stop 127 t12831 t12696)
(.stop 127 t12832 t12696)))
(.right true 102812500000000000000000000
(.stop 191 t12440 t12695)
(.left false 812500000000000000000000000
(.right false 231875000000000000000000000
(.stop 127 t12833 t12784)
(.stop 159 t12833 t12785))
(.right false 231875000000000000000000000
(.stop 159 t12834 t12784)
(.stop 159 t12834 t12785)))))))
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.left true 639321289062500000000000000
(.left false 812500000000000000000000000
(.stop 127 t12441 t12275)
(.stop 127 t12442 t12275))
(.left false 812500000000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t12449 t12275)
(.stop 127 t12450 t12275))
(.right false 165625000000000000000000000
(.stop 191 t12444 t12843)
(.stop 255 t12444 t12844))))
(.left true 639321289062500000000000000
(.left false 812500000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t12441 t12701)
(.right false 165625000000000000000000000
(.left true 587408447265625000000000000
(.stop 127 t12837 t12763)
(.stop 127 t12838 t12763))
(.left true 587408447265625000000000000
(.stop 127 t12837 t12764)
(.stop 127 t12838 t12764))))
(.right true 102812500000000000000000000
(.stop 159 t12442 t12701)
(.right false 165625000000000000000000000
(.left true 587408447265625000000000000
(.stop 127 t12839 t12763)
(.stop 127 t12842 t12763))
(.left true 587408447265625000000000000
(.stop 127 t12839 t12764)
(.stop 159 t12842 t12764)))))
(.left false 812500000000000000000000000
(.right true 102812500000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t12449 t12701)
(.stop 127 t12450 t12701))
(.right false 165625000000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t12449 t12763)
(.stop 127 t12450 t12763))
(.left true 693648681640625000000000000
(.stop 127 t12449 t12764)
(.stop 127 t12450 t12764))))
(.right true 102812500000000000000000000
(.right false 165625000000000000000000000
(.stop 159 t12444 t12845)
(.stop 191 t12444 t12846))
(.right false 165625000000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t12445 t12763)
(.stop 127 t12446 t12763))
(.left true 693648681640625000000000000
(.stop 159 t12445 t12764)
(.stop 127 t12446 t12764)))))))
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t12441 t12277)
(.stop 159 t12442 t12277))
(.left false 812500000000000000000000000
(.right true 102812500000000000000000000
(.stop 159 t12441 t12695)
(.right false 231875000000000000000000000
(.left true 587408447265625000000000000
(.stop 127 t12837 t12784)
(.stop 127 t12838 t12784))
(.left true 587408447265625000000000000
(.stop 127 t12837 t12785)
(.stop 159 t12838 t12785))))
(.right true 102812500000000000000000000
(.stop 191 t12442 t12695)
(.right false 231875000000000000000000000
(.left true 587408447265625000000000000
(.stop 127 t12839 t12784)
(.stop 159 t12842 t12784))
(.left true 587408447265625000000000000
(.stop 159 t12839 t12785)
(.stop 159 t12842 t12785))))))
(.right true 76250000000000000000000000
(.left false 812500000000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t12449 t12277)
(.stop 159 t12450 t12277))
(.left true 693648681640625000000000000
(.stop 159 t12445 t12277)
(.stop 191 t12446 t12277)))
(.left false 812500000000000000000000000
(.right true 102812500000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t12449 t12695)
(.stop 159 t12450 t12695))
(.left true 693648681640625000000000000
(.right false 231875000000000000000000000
(.stop 127 t12449 t12784)
(.stop 159 t12449 t12785))
(.left false 781250000000000000000000000
(.stop 127 t12466 t12696)
(.stop 127 t12467 t12696))))
(.right true 102812500000000000000000000
(.left true 693648681640625000000000000
(.stop 159 t12445 t12695)
(.stop 191 t12446 t12695))
(.left true 693648681640625000000000000
(.right false 231875000000000000000000000
(.stop 159 t12445 t12784)
(.stop 159 t12445 t12785))
(.right false 231875000000000000000000000
(.stop 159 t12446 t12784)
(.stop 159 t12446 t12785))))))))))
(.right false 132500000000000000000000000
(.left true 537910156250000000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t12451 t12699)
(.left false 937500000000000000000000000
(.left true 446157226562500000000000000
(.stop 127 t12847 t12700)
(.right true 102812500000000000000000000
(.stop 95 t12848 t12757)
(.stop 127 t12848 t12758)))
(.left true 446157226562500000000000000
(.stop 127 t12849 t12700)
(.right true 102812500000000000000000000
(.stop 95 t12850 t12757)
(.stop 127 t12850 t12758)))))
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t12452 t12269)
(.stop 127 t12453 t12269))
(.right true 102812500000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t12851 t12755)
(.stop 127 t12852 t12755))
(.left false 937500000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t12847 t12756)
(.right false 99375000000000000000000000
(.stop 127 t12848 t12835)
(.stop 127 t12848 t12836)))
(.left true 446157226562500000000000000
(.stop 95 t12849 t12756)
(.right false 99375000000000000000000000
(.stop 127 t12850 t12835)
(.stop 127 t12850 t12836)))))))
(.right false 66250000000000000000000000
(.left false 937500000000000000000000000
(.right true 76250000000000000000000000
(.left true 639321289062500000000000000
(.stop 95 t12454 t12699)
(.left true 693648681640625000000000000
(.stop 127 t12456 t12699)
(.stop 127 t12457 t12699)))
(.left true 639321289062500000000000000
(.right true 102812500000000000000000000
(.stop 127 t12454 t12757)
(.left true 587408447265625000000000000
(.stop 127 t12853 t12758)
(.left false 906250000000000000000000000
(.stop 127 t12854 t12758)
(.stop 127 t12855 t12758))))
(.right true 102812500000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t12456 t12757)
(.stop 127 t12457 t12757))
(.left true 693648681640625000000000000
(.left false 906250000000000000000000000
(.stop 127 t12856 t12758)
(.stop 127 t12857 t12758))
(.left false 906250000000000000000000000
(.stop 95 t12474 t12758)
(.stop 127 t12476 t12758))))))
(.right true 76250000000000000000000000
(.left true 639321289062500000000000000
(.stop 127 t12458 t12699)
(.left true 693648681640625000000000000
(.stop 127 t12460 t12699)
(.stop 127 t12461 t12699)))
(.left true 639321289062500000000000000
(.right true 102812500000000000000000000
(.stop 127 t12458 t12757)
(.left true 587408447265625000000000000
(.stop 127 t12858 t12758)
(.left false 968750000000000000000000000
(.stop 127 t12859 t12758)
(.stop 127 t12860 t12758))))
(.right true 102812500000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t12460 t12757)
(.stop 127 t12461 t12757))
(.left false 968750000000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t12861 t12758)
(.stop 127 t12862 t12758))
(.left true 693648681640625000000000000
(.stop 127 t12863 t12758)
(.stop 127 t12864 t12758)))))))
(.right true 76250000000000000000000000
(.left false 937500000000000000000000000
(.left true 639321289062500000000000000
(.stop 127 t12454 t12269)
(.right false 99375000000000000000000000
(.stop 159 t12455 t12865)
(.stop 191 t12455 t12866)))
(.left true 639321289062500000000000000
(.stop 127 t12458 t12269)
(.right false 99375000000000000000000000
(.stop 191 t12459 t12865)
(.stop 255 t12459 t12866))))
(.left false 937500000000000000000000000
(.left true 639321289062500000000000000
(.right true 102812500000000000000000000
(.stop 127 t12454 t12755)
(.right false 99375000000000000000000000
(.left true 587408447265625000000000000
(.stop 127 t12853 t12835)
(.stop 127 t12867 t12835))
(.left true 587408447265625000000000000
(.stop 127 t12853 t12836)
(.stop 159 t12867 t12836))))
(.right true 102812500000000000000000000
(.right false 99375000000000000000000000
(.stop 159 t12455 t12868)
(.stop 191 t12455 t12869))
(.left true 693648681640625000000000000
(.right false 99375000000000000000000000
(.stop 159 t12456 t12835)
(.stop 159 t12456 t12836))
(.left false 906250000000000000000000000
(.stop 127 t12474 t12756)
(.right false 99375000000000000000000000
(.stop 95 t12476 t12835)
(.stop 127 t12476 t12836))))))
(.left true 639321289062500000000000000
(.right true 102812500000000000000000000
(.stop 127 t12458 t12755)
(.right false 99375000000000000000000000
(.left true 587408447265625000000000000
(.stop 127 t12858 t12835)
(.stop 159 t12870 t12835))
(.left true 587408447265625000000000000
(.stop 127 t12858 t12836)
(.stop 159 t12870 t12836))))
(.right true 102812500000000000000000000
(.right false 99375000000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t12460 t12868)
(.stop 127 t12461 t12868))
(.left true 693648681640625000000000000
(.stop 127 t12460 t12869)
(.stop 127 t12461 t12869)))
(.right false 99375000000000000000000000
(.left false 968750000000000000000000000
(.stop 191 t12871 t12835)
(.stop 159 t12872 t12835))
(.left true 693648681640625000000000000
(.left false 968750000000000000000000000
(.stop 127 t12861 t12836)
(.stop 127 t12863 t12836))
(.left false 968750000000000000000000000
(.stop 127 t12862 t12836)
(.stop 127 t12864 t12836))))))))))
(.left true 537910156250000000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t12452 t12275)
(.stop 127 t12453 t12275))
(.right true 102812500000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t12452 t12701)
(.stop 255 t12453 t12701))
(.left false 937500000000000000000000000
(.left true 446157226562500000000000000
(.stop 127 t12847 t12702)
(.right false 165625000000000000000000000
(.stop 127 t12848 t12763)
(.stop 127 t12848 t12764)))
(.left true 446157226562500000000000000
(.stop 127 t12849 t12702)
(.right false 165625000000000000000000000
(.stop 127 t12850 t12763)
(.stop 127 t12850 t12764))))))
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t12452 t12277)
(.stop 127 t12453 t12277))
(.right true 102812500000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t12452 t12695)
(.stop 159 t12453 t12695))
(.left true 446157226562500000000000000
(.left false 937500000000000000000000000
(.stop 127 t12847 t12696)
(.stop 127 t12849 t12696))
(.left false 937500000000000000000000000
(.right false 231875000000000000000000000
(.stop 127 t12848 t12784)
(.stop 127 t12848 t12785))
(.stop 191 t12850 t12696))))))
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.left true 639321289062500000000000000
(.left false 937500000000000000000000000
(.stop 127 t12454 t12275)
(.stop 127 t12458 t12275))
(.left false 937500000000000000000000000
(.right false 165625000000000000000000000
(.stop 255 t12455 t12843)
(.left true 693648681640625000000000000
(.stop 127 t12456 t12844)
(.stop 159 t12457 t12844)))
(.right false 165625000000000000000000000
(.stop 319 t12459 t12843)
(.left true 693648681640625000000000000
(.stop 127 t12460 t12844)
(.stop 159 t12461 t12844)))))
(.left false 937500000000000000000000000
(.left true 639321289062500000000000000
(.right true 102812500000000000000000000
(.stop 255 t12454 t12701)
(.right false 165625000000000000000000000
(.left true 587408447265625000000000000
(.stop 127 t12853 t12763)
(.stop 159 t12867 t12763))
(.left true 587408447265625000000000000
(.stop 127 t12853 t12764)
(.stop 159 t12867 t12764))))
(.right true 102812500000000000000000000
(.right false 165625000000000000000000000
(.stop 191 t12455 t12845)
(.left true 693648681640625000000000000
(.stop 127 t12456 t12846)
(.stop 127 t12457 t12846)))
(.right false 165625000000000000000000000
(.left true 693648681640625000000000000
(.stop 159 t12456 t12763)
(.stop 159 t12457 t12763))
(.left true 693648681640625000000000000
(.stop 159 t12456 t12764)
(.stop 159 t12457 t12764)))))
(.left true 639321289062500000000000000
(.right true 102812500000000000000000000
(.stop 191 t12458 t12701)
(.right false 165625000000000000000000000
(.left true 587408447265625000000000000
(.stop 127 t12858 t12763)
(.stop 159 t12870 t12763))
(.left true 587408447265625000000000000
(.stop 127 t12858 t12764)
(.stop 159 t12870 t12764))))
(.right true 102812500000000000000000000
(.right false 165625000000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t12460 t12845)
(.stop 127 t12461 t12845))
(.left true 693648681640625000000000000
(.stop 127 t12460 t12846)
(.stop 159 t12461 t12846)))
(.right false 165625000000000000000000000
(.left true 693648681640625000000000000
(.stop 255 t12460 t12763)
(.stop 255 t12461 t12763))
(.left true 693648681640625000000000000
(.stop 191 t12460 t12764)
(.stop 159 t12461 t12764)))))))
(.right true 76250000000000000000000000
(.left true 639321289062500000000000000
(.left false 937500000000000000000000000
(.stop 159 t12454 t12277)
(.stop 159 t12458 t12277))
(.left false 937500000000000000000000000
(.left true 693648681640625000000000000
(.stop 159 t12456 t12277)
(.stop 255 t12457 t12277))
(.left true 693648681640625000000000000
(.stop 159 t12460 t12277)
(.stop 319 t12461 t12277))))
(.left true 639321289062500000000000000
(.left false 937500000000000000000000000
(.right true 102812500000000000000000000
(.stop 191 t12454 t12695)
(.right false 231875000000000000000000000
(.left true 587408447265625000000000000
(.stop 127 t12853 t12784)
(.stop 159 t12867 t12784))
(.left true 587408447265625000000000000
(.stop 127 t12853 t12785)
(.stop 159 t12867 t12785))))
(.right true 102812500000000000000000000
(.stop 159 t12458 t12695)
(.right false 231875000000000000000000000
(.left true 587408447265625000000000000
(.stop 127 t12858 t12784)
(.stop 159 t12870 t12784))
(.stop 255 t12458 t12785))))
(.left false 937500000000000000000000000
(.right true 102812500000000000000000000
(.left true 693648681640625000000000000
(.stop 159 t12456 t12695)
(.right false 231875000000000000000000000
(.stop 159 t12457 t12873)
(.stop 159 t12457 t12874)))
(.right false 231875000000000000000000000
(.left true 693648681640625000000000000
(.stop 191 t12456 t12784)
(.stop 159 t12457 t12784))
(.left true 693648681640625000000000000
(.stop 191 t12456 t12785)
(.stop 159 t12457 t12785))))
(.right true 102812500000000000000000000
(.left true 693648681640625000000000000
(.stop 159 t12460 t12695)
(.right false 231875000000000000000000000
(.stop 159 t12461 t12873)
(.stop 159 t12461 t12874)))
(.right false 231875000000000000000000000
(.left true 693648681640625000000000000
(.stop 159 t12460 t12784)
(.stop 159 t12461 t12784))
(.left true 693648681640625000000000000
(.stop 159 t12460 t12785)
(.stop 159 t12461 t12785)))))))))))
(.right false 397500000000000000000000000
(.left false 875000000000000000000000000
(.left true 537910156250000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t12439 t12282)
(.stop 159 t12440 t12282))
(.left true 446157226562500000000000000
(.right true 102812500000000000000000000
(.stop 127 t12439 t12721)
(.left false 812500000000000000000000000
(.stop 127 t12831 t12722)
(.stop 127 t12832 t12722)))
(.right true 102812500000000000000000000
(.stop 255 t12440 t12721)
(.left false 812500000000000000000000000
(.left true 490826416015625000000000000
(.stop 127 t12875 t12722)
(.stop 159 t12876 t12722))
(.stop 255 t12834 t12722)))))
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t12439 t12284)
(.stop 159 t12440 t12284))
(.left true 446157226562500000000000000
(.right true 102812500000000000000000000
(.stop 127 t12439 t12723)
(.stop 191 t12439 t12724))
(.left false 812500000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t12833 t12723)
(.stop 255 t12833 t12724))
(.right true 102812500000000000000000000
(.stop 127 t12834 t12723)
(.stop 191 t12834 t12724))))))
(.right false 331250000000000000000000000
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t12441 t12282)
(.stop 159 t12442 t12282))
(.left false 812500000000000000000000000
(.right true 102812500000000000000000000
(.stop 191 t12441 t12721)
(.left true 587408447265625000000000000
(.stop 255 t12837 t12722)
(.left false 781250000000000000000000000
(.stop 159 t12877 t12722)
(.stop 191 t12878 t12722))))
(.right true 102812500000000000000000000
(.stop 191 t12442 t12721)
(.left true 587408447265625000000000000
(.stop 191 t12839 t12722)
(.right false 298125000000000000000000000
(.stop 191 t12842 t12879)
(.stop 191 t12842 t12880))))))
(.left false 812500000000000000000000000
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.stop 159 t12449 t12282)
(.stop 159 t12450 t12282))
(.right true 102812500000000000000000000
(.left true 693648681640625000000000000
(.stop 159 t12449 t12721)
(.stop 159 t12450 t12721))
(.left true 693648681640625000000000000
(.left false 781250000000000000000000000
(.stop 159 t12881 t12722)
(.stop 159 t12882 t12722))
(.left false 781250000000000000000000000
(.stop 127 t12466 t12722)
(.stop 159 t12467 t12722)))))
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.stop 159 t12445 t12282)
(.stop 191 t12446 t12282))
(.right true 102812500000000000000000000
(.left true 693648681640625000000000000
(.stop 159 t12445 t12721)
(.stop 191 t12446 t12721))
(.left true 693648681640625000000000000
(.left false 843750000000000000000000000
(.stop 191 t12883 t12722)
(.stop 191 t12884 t12722))
(.left false 843750000000000000000000000
(.stop 159 t12468 t12722)
(.stop 159 t12469 t12722)))))))
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t12441 t12284)
(.stop 191 t12442 t12284))
(.left false 812500000000000000000000000
(.right true 102812500000000000000000000
(.stop 191 t12441 t12723)
(.left true 587408447265625000000000000
(.stop 255 t12837 t12724)
(.left false 781250000000000000000000000
(.stop 191 t12877 t12724)
(.stop 191 t12878 t12724))))
(.right true 102812500000000000000000000
(.stop 255 t12442 t12723)
(.left true 587408447265625000000000000
(.stop 191 t12839 t12724)
(.left false 843750000000000000000000000
(.stop 191 t12840 t12724)
(.stop 191 t12841 t12724))))))
(.left false 812500000000000000000000000
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.stop 159 t12449 t12284)
(.stop 191 t12450 t12284))
(.right true 102812500000000000000000000
(.left true 693648681640625000000000000
(.stop 159 t12449 t12723)
(.stop 191 t12450 t12723))
(.left true 693648681640625000000000000
(.left false 781250000000000000000000000
(.stop 191 t12881 t12724)
(.stop 191 t12882 t12724))
(.left false 781250000000000000000000000
(.stop 159 t12466 t12724)
(.stop 159 t12467 t12724)))))
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.stop 159 t12445 t12284)
(.stop 255 t12446 t12284))
(.right true 102812500000000000000000000
(.left true 693648681640625000000000000
(.stop 191 t12445 t12723)
(.stop 255 t12446 t12723))
(.left true 693648681640625000000000000
(.left false 843750000000000000000000000
(.stop 191 t12883 t12724)
(.stop 191 t12884 t12724))
(.left false 843750000000000000000000000
(.stop 191 t12468 t12724)
(.stop 159 t12469 t12724)))))))))
(.left true 537910156250000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t12452 t12282)
(.stop 127 t12453 t12282))
(.left true 446157226562500000000000000
(.right true 102812500000000000000000000
(.stop 127 t12452 t12721)
(.stop 159 t12452 t12722))
(.right true 102812500000000000000000000
(.stop 159 t12453 t12721)
(.left false 937500000000000000000000000
(.stop 159 t12848 t12722)
(.stop 159 t12850 t12722)))))
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t12452 t12284)
(.stop 159 t12453 t12284))
(.left true 446157226562500000000000000
(.right true 102812500000000000000000000
(.stop 127 t12452 t12723)
(.stop 159 t12452 t12724))
(.right true 102812500000000000000000000
(.stop 159 t12453 t12723)
(.left false 937500000000000000000000000
(.stop 159 t12848 t12724)
(.stop 159 t12850 t12724))))))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 639321289062500000000000000
(.left false 937500000000000000000000000
(.stop 159 t12454 t12282)
(.stop 159 t12458 t12282))
(.left false 937500000000000000000000000
(.left true 693648681640625000000000000
(.stop 159 t12456 t12282)
(.stop 255 t12457 t12282))
(.left true 693648681640625000000000000
(.stop 159 t12460 t12282)
(.stop 255 t12461 t12282))))
(.left true 639321289062500000000000000
(.left false 937500000000000000000000000
(.right true 102812500000000000000000000
(.stop 191 t12454 t12721)
(.left true 587408447265625000000000000
(.stop 159 t12853 t12722)
(.right false 298125000000000000000000000
(.stop 159 t12867 t12879)
(.stop 159 t12867 t12880))))
(.right true 102812500000000000000000000
(.stop 159 t12458 t12721)
(.left true 587408447265625000000000000
(.stop 159 t12858 t12722)
(.stop 191 t12870 t12722))))
(.left false 937500000000000000000000000
(.right true 102812500000000000000000000
(.left true 693648681640625000000000000
(.stop 191 t12456 t12721)
(.stop 255 t12457 t12721))
(.left true 693648681640625000000000000
(.left false 906250000000000000000000000
(.stop 191 t12856 t12722)
(.stop 191 t12857 t12722))
(.left false 906250000000000000000000000
(.stop 159 t12474 t12722)
(.stop 159 t12476 t12722))))
(.right true 102812500000000000000000000
(.left true 693648681640625000000000000
(.stop 159 t12460 t12721)
(.stop 255 t12461 t12721))
(.left true 693648681640625000000000000
(.right false 298125000000000000000000000
(.stop 159 t12460 t12879)
(.stop 159 t12460 t12880))
(.left false 968750000000000000000000000
(.stop 159 t12862 t12722)
(.stop 159 t12864 t12722)))))))
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.left false 937500000000000000000000000
(.stop 191 t12454 t12284)
(.stop 159 t12458 t12284))
(.left false 937500000000000000000000000
(.right true 102812500000000000000000000
(.stop 191 t12454 t12723)
(.left true 587408447265625000000000000
(.stop 159 t12853 t12724)
(.stop 255 t12867 t12724)))
(.right true 102812500000000000000000000
(.stop 159 t12458 t12723)
(.left true 587408447265625000000000000
(.stop 159 t12858 t12724)
(.stop 191 t12870 t12724)))))
(.left false 937500000000000000000000000
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.stop 191 t12456 t12284)
(.stop 255 t12457 t12284))
(.right true 102812500000000000000000000
(.left true 693648681640625000000000000
(.stop 191 t12456 t12723)
(.stop 255 t12457 t12723))
(.left true 693648681640625000000000000
(.left false 906250000000000000000000000
(.stop 191 t12856 t12724)
(.stop 191 t12857 t12724))
(.left false 906250000000000000000000000
(.stop 159 t12474 t12724)
(.stop 159 t12476 t12724)))))
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.stop 191 t12460 t12284)
(.stop 255 t12461 t12284))
(.right true 102812500000000000000000000
(.left true 693648681640625000000000000
(.stop 191 t12460 t12723)
(.stop 255 t12461 t12723))
(.left true 693648681640625000000000000
(.stop 255 t12460 t12724)
(.stop 319 t12461 t12724)))))))))
(.left false 875000000000000000000000000
(.left true 537910156250000000000000000
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.stop 127 t12439 t12290)
(.right true 102812500000000000000000000
(.stop 159 t12439 t12299)
(.right false 463750000000000000000000000
(.stop 191 t12439 t12769)
(.stop 191 t12439 t12770))))
(.right true 76250000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t12833 t12290)
(.stop 127 t12834 t12290))
(.left false 812500000000000000000000000
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t12833 t12771)
(.stop 255 t12833 t12769))
(.right true 102812500000000000000000000
(.stop 127 t12833 t12798)
(.stop 255 t12833 t12770)))
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t12834 t12771)
(.stop 191 t12834 t12769))
(.right true 102812500000000000000000000
(.stop 127 t12834 t12798)
(.stop 191 t12834 t12770))))))
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.left false 812500000000000000000000000
(.stop 255 t12441 t12290)
(.stop 319 t12442 t12290))
(.left false 812500000000000000000000000
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 255 t12441 t12771)
(.left true 587408447265625000000000000
(.stop 255 t12837 t12769)
(.left false 781250000000000000000000000
(.stop 255 t12877 t12769)
(.stop 191 t12878 t12769))))
(.right true 102812500000000000000000000
(.stop 255 t12441 t12798)
(.left true 587408447265625000000000000
(.stop 255 t12837 t12770)
(.left false 781250000000000000000000000
(.stop 255 t12877 t12770)
(.stop 255 t12878 t12770)))))
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 255 t12442 t12771)
(.left true 587408447265625000000000000
(.stop 191 t12839 t12769)
(.stop 359 t12842 t12769)))
(.right true 102812500000000000000000000
(.stop 255 t12442 t12798)
(.left true 587408447265625000000000000
(.stop 191 t12839 t12770)
(.stop 319 t12842 t12770))))))
(.left false 812500000000000000000000000
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.stop 191 t12449 t12290)
(.right false 463750000000000000000000000
(.stop 191 t12450 t12885)
(.stop 191 t12450 t12886)))
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.left true 693648681640625000000000000
(.stop 191 t12449 t12771)
(.stop 191 t12450 t12771))
(.left true 693648681640625000000000000
(.left false 781250000000000000000000000
(.stop 255 t12881 t12769)
(.stop 255 t12882 t12769))
(.left false 781250000000000000000000000
(.stop 191 t12466 t12769)
(.stop 191 t12467 t12769))))
(.left true 693648681640625000000000000
(.right true 102812500000000000000000000
(.stop 191 t12449 t12798)
(.left false 781250000000000000000000000
(.stop 255 t12881 t12770)
(.stop 255 t12882 t12770)))
(.right true 102812500000000000000000000
(.stop 255 t12450 t12798)
(.left false 781250000000000000000000000
(.stop 191 t12466 t12770)
(.stop 191 t12467 t12770))))))
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.stop 255 t12445 t12290)
(.right false 463750000000000000000000000
(.stop 255 t12446 t12885)
(.stop 255 t12446 t12886)))
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.left true 693648681640625000000000000
(.stop 191 t12445 t12771)
(.stop 255 t12446 t12771))
(.left true 693648681640625000000000000
(.left false 843750000000000000000000000
(.stop 255 t12883 t12769)
(.stop 255 t12884 t12769))
(.left false 843750000000000000000000000
(.stop 191 t12468 t12769)
(.stop 191 t12469 t12769))))
(.left true 693648681640625000000000000
(.right true 102812500000000000000000000
(.stop 191 t12445 t12798)
(.left false 843750000000000000000000000
(.stop 255 t12883 t12770)
(.stop 255 t12884 t12770)))
(.right true 102812500000000000000000000
(.stop 319 t12446 t12798)
(.left false 843750000000000000000000000
(.stop 191 t12468 t12770)
(.stop 191 t12469 t12770)))))))))
(.left true 537910156250000000000000000
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.stop 127 t12452 t12290)
(.stop 255 t12453 t12290))
(.left true 446157226562500000000000000
(.right true 102812500000000000000000000
(.stop 127 t12452 t12299)
(.right false 463750000000000000000000000
(.stop 159 t12452 t12769)
(.stop 127 t12452 t12770)))
(.right true 102812500000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t12848 t12299)
(.stop 127 t12850 t12299))
(.right false 463750000000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t12848 t12769)
(.stop 127 t12850 t12769))
(.left false 937500000000000000000000000
(.stop 159 t12848 t12770)
(.stop 127 t12850 t12770))))))
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.left false 937500000000000000000000000
(.stop 255 t12454 t12290)
(.stop 255 t12458 t12290))
(.left false 937500000000000000000000000
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 255 t12454 t12771)
(.left true 587408447265625000000000000
(.stop 159 t12853 t12769)
(.stop 255 t12867 t12769)))
(.right true 102812500000000000000000000
(.stop 255 t12454 t12798)
(.left true 587408447265625000000000000
(.stop 159 t12853 t12770)
(.stop 255 t12867 t12770))))
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 191 t12458 t12771)
(.stop 359 t12458 t12769))
(.right true 102812500000000000000000000
(.stop 191 t12458 t12798)
(.stop 319 t12458 t12770)))))
(.left false 937500000000000000000000000
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.stop 255 t12456 t12290)
(.right false 463750000000000000000000000
(.stop 255 t12457 t12885)
(.stop 319 t12457 t12886)))
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.left true 693648681640625000000000000
(.stop 191 t12456 t12771)
(.stop 255 t12457 t12771))
(.left true 693648681640625000000000000
(.left false 906250000000000000000000000
(.stop 191 t12856 t12769)
(.stop 191 t12857 t12769))
(.left false 906250000000000000000000000
(.stop 191 t12474 t12769)
(.stop 191 t12476 t12769))))
(.right true 102812500000000000000000000
(.left true 693648681640625000000000000
(.stop 191 t12456 t12798)
(.stop 255 t12457 t12798))
(.left true 693648681640625000000000000
(.stop 319 t12456 t12770)
(.left false 906250000000000000000000000
(.stop 191 t12474 t12770)
(.stop 191 t12476 t12770))))))
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.stop 255 t12460 t12290)
(.right false 463750000000000000000000000
(.stop 255 t12461 t12885)
(.stop 255 t12461 t12886)))
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.left true 693648681640625000000000000
(.stop 191 t12460 t12771)
(.stop 255 t12461 t12771))
(.left true 693648681640625000000000000
(.stop 255 t12460 t12769)
(.stop 255 t12461 t12769)))
(.right true 102812500000000000000000000
(.left true 693648681640625000000000000
(.stop 191 t12460 t12798)
(.stop 255 t12461 t12798))
(.left true 693648681640625000000000000
(.stop 255 t12460 t12770)
(.stop 255 t12461 t12770)))))))))))
(.left false 875000000000000000000000000
(.right false 265000000000000000000000000
(.left true 1001503906250000000000000000
(.right false 132500000000000000000000000
(.left false 812500000000000000000000000
(.left true 871118164062500000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.stop 127 t12478 t12699)
(.stop 127 t12479 t12699))
(.left true 809547119140625000000000000
(.stop 127 t12478 t12700)
(.stop 95 t12479 t12700)))
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.stop 159 t12478 t12269)
(.stop 191 t12479 t12269))
(.right true 102812500000000000000000000
(.stop 127 t12887 t12755)
(.stop 127 t12887 t12756))))
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.stop 127 t12480 t12699)
(.stop 95 t12502 t12699))
(.left true 935103759765625000000000000
(.stop 95 t12480 t12700)
(.stop 95 t12502 t12700)))
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.stop 159 t12480 t12269)
(.stop 127 t12502 t12269))
(.left true 935103759765625000000000000
(.stop 127 t12480 t12270)
(.stop 95 t12502 t12270)))))
(.left true 871118164062500000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.stop 159 t12483 t12699)
(.left false 843750000000000000000000000
(.stop 127 t12484 t12699)
(.stop 127 t12485 t12699)))
(.left true 809547119140625000000000000
(.right true 102812500000000000000000000
(.stop 127 t12483 t12757)
(.stop 95 t12483 t12758))
(.right true 102812500000000000000000000
(.stop 127 t12888 t12757)
(.stop 95 t12888 t12758))))
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.left false 843750000000000000000000000
(.stop 127 t12486 t12269)
(.stop 159 t12487 t12269))
(.left false 843750000000000000000000000
(.stop 159 t12484 t12269)
(.right false 99375000000000000000000000
(.stop 127 t12485 t12865)
(.stop 159 t12485 t12866))))
(.right true 102812500000000000000000000
(.left true 809547119140625000000000000
(.stop 159 t12483 t12755)
(.stop 159 t12888 t12755))
(.left true 809547119140625000000000000
(.stop 127 t12483 t12756)
(.stop 95 t12888 t12756)))))
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.left false 843750000000000000000000000
(.stop 127 t12490 t12699)
(.stop 127 t12491 t12699))
(.left false 843750000000000000000000000
(.stop 95 t12492 t12699)
(.stop 127 t12493 t12699)))
(.left true 935103759765625000000000000
(.left false 843750000000000000000000000
(.stop 95 t12490 t12700)
(.stop 95 t12491 t12700))
(.stop 95 t12889 t12700)))
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.left false 843750000000000000000000000
(.stop 127 t12490 t12269)
(.right false 99375000000000000000000000
(.stop 127 t12491 t12865)
(.stop 159 t12491 t12866)))
(.left false 843750000000000000000000000
(.stop 127 t12492 t12269)
(.stop 159 t12493 t12269)))
(.left true 935103759765625000000000000
(.right true 102812500000000000000000000
(.stop 127 t12890 t12755)
(.stop 95 t12890 t12756))
(.left false 843750000000000000000000000
(.stop 95 t12492 t12270)
(.stop 95 t12493 t12270)))))))
(.right false 198750000000000000000000000
(.left false 812500000000000000000000000
(.left true 871118164062500000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.left false 781250000000000000000000000
(.stop 127 t12503 t12275)
(.stop 127 t12504 t12275))
(.left false 781250000000000000000000000
(.stop 127 t12494 t12275)
(.stop 159 t12495 t12275)))
(.right true 102812500000000000000000000
(.left true 809547119140625000000000000
(.stop 127 t12478 t12701)
(.stop 127 t12479 t12701))
(.left true 809547119140625000000000000
(.stop 127 t12478 t12702)
(.stop 95 t12479 t12702))))
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.left false 781250000000000000000000000
(.stop 127 t12500 t12275)
(.stop 127 t12501 t12275))
(.stop 159 t12502 t12275))
(.left true 935103759765625000000000000
(.right true 102812500000000000000000000
(.stop 127 t12480 t12701)
(.stop 95 t12480 t12702))
(.stop 95 t12502 t12276))))
(.left true 871118164062500000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.right false 165625000000000000000000000
(.stop 191 t12483 t12843)
(.stop 255 t12483 t12844))
(.left false 843750000000000000000000000
(.right false 165625000000000000000000000
(.stop 127 t12484 t12843)
(.stop 159 t12484 t12844))
(.right false 165625000000000000000000000
(.stop 159 t12485 t12843)
(.stop 191 t12485 t12844))))
(.right true 102812500000000000000000000
(.left true 809547119140625000000000000
(.right false 165625000000000000000000000
(.stop 127 t12483 t12845)
(.stop 159 t12483 t12846))
(.left false 843750000000000000000000000
(.stop 127 t12484 t12701)
(.stop 127 t12485 t12701)))
(.left true 809547119140625000000000000
(.right false 165625000000000000000000000
(.stop 127 t12483 t12763)
(.stop 127 t12483 t12764))
(.stop 127 t12888 t12702))))
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.left false 843750000000000000000000000
(.stop 191 t12490 t12275)
(.right false 165625000000000000000000000
(.stop 159 t12491 t12843)
(.stop 159 t12491 t12844)))
(.left false 843750000000000000000000000
(.stop 127 t12492 t12275)
(.right false 165625000000000000000000000
(.stop 127 t12493 t12843)
(.stop 159 t12493 t12844))))
(.right true 102812500000000000000000000
(.left true 935103759765625000000000000
(.left false 843750000000000000000000000
(.stop 95 t12490 t12701)
(.stop 127 t12491 t12701))
(.stop 127 t12889 t12701))
(.stop 191 t12891 t12702)))))
(.left true 871118164062500000000000000
(.left false 812500000000000000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.stop 319 t12478 t12277)
(.left false 781250000000000000000000000
(.stop 127 t12494 t12277)
(.stop 159 t12495 t12277)))
(.right true 102812500000000000000000000
(.left true 809547119140625000000000000
(.stop 159 t12478 t12695)
(.stop 159 t12479 t12695))
(.left true 809547119140625000000000000
(.stop 127 t12478 t12696)
(.stop 95 t12479 t12696))))
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.left false 843750000000000000000000000
(.stop 191 t12486 t12277)
(.stop 191 t12487 t12277))
(.left false 843750000000000000000000000
(.stop 255 t12484 t12277)
(.right false 231875000000000000000000000
(.stop 191 t12485 t12892)
(.stop 255 t12485 t12893))))
(.right true 102812500000000000000000000
(.left true 809547119140625000000000000
(.left false 843750000000000000000000000
(.stop 159 t12486 t12695)
(.stop 159 t12487 t12695))
(.left false 843750000000000000000000000
(.stop 127 t12484 t12695)
(.stop 159 t12485 t12695)))
(.left true 809547119140625000000000000
(.stop 191 t12483 t12696)
(.stop 159 t12888 t12696)))))
(.left false 812500000000000000000000000
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.left false 781250000000000000000000000
(.stop 127 t12500 t12277)
(.stop 159 t12501 t12277))
(.stop 191 t12502 t12277))
(.left true 935103759765625000000000000
(.right true 102812500000000000000000000
(.stop 127 t12480 t12695)
(.stop 95 t12480 t12696))
(.stop 127 t12502 t12278)))
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.left false 843750000000000000000000000
(.stop 191 t12490 t12277)
(.right false 231875000000000000000000000
(.stop 191 t12491 t12892)
(.stop 191 t12491 t12893)))
(.left false 843750000000000000000000000
(.stop 159 t12492 t12277)
(.right false 231875000000000000000000000
(.stop 159 t12493 t12892)
(.stop 191 t12493 t12893))))
(.left true 935103759765625000000000000
(.right true 102812500000000000000000000
(.left false 843750000000000000000000000
(.stop 127 t12490 t12695)
(.stop 127 t12491 t12695))
(.stop 127 t12890 t12696))
(.right true 102812500000000000000000000
(.stop 159 t12889 t12695)
(.stop 95 t12889 t12696))))))))
(.right false 132500000000000000000000000
(.left false 812500000000000000000000000
(.left true 1141547851562500000000000000
(.right false 66250000000000000000000000
(.left true 1070318603515625000000000000
(.stop 95 t12523 t12267)
(.stop 95 t12524 t12267))
(.right true 76250000000000000000000000
(.stop 127 t12894 t12269)
(.stop 95 t12894 t12270)))
(.stop 63 t12525 t12670))
(.left true 1141547851562500000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.left true 1070318603515625000000000000
(.stop 127 t12895 t12699)
(.stop 95 t12528 t12699))
(.stop 95 t12896 t12700))
(.right true 76250000000000000000000000
(.left true 1070318603515625000000000000
(.stop 159 t12895 t12269)
(.stop 95 t12528 t12269))
(.stop 127 t12896 t12270)))
(.right false 66250000000000000000000000
(.stop 95 t12529 t12267)
(.stop 95 t12529 t12268))))
(.left false 812500000000000000000000000
(.left true 1141547851562500000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 159 t12894 t12275)
(.stop 95 t12894 t12276))
(.right true 76250000000000000000000000
(.left true 1070318603515625000000000000
(.stop 127 t12523 t12277)
(.stop 95 t12524 t12277))
(.stop 95 t12894 t12278)))
(.stop 95 t12525 t12671))
(.left true 1141547851562500000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.left true 1070318603515625000000000000
(.left false 843750000000000000000000000
(.stop 95 t12526 t12275)
(.stop 127 t12527 t12275))
(.stop 95 t12528 t12275))
(.left true 1070318603515625000000000000
(.stop 95 t12895 t12276)
(.stop 63 t12528 t12276)))
(.right true 76250000000000000000000000
(.left true 1070318603515625000000000000
(.left false 843750000000000000000000000
(.stop 127 t12526 t12277)
(.stop 127 t12527 t12277))
(.stop 127 t12528 t12277))
(.left true 1070318603515625000000000000
(.stop 127 t12895 t12278)
(.stop 95 t12528 t12278))))
(.right false 198750000000000000000000000
(.stop 95 t12529 t12272)
(.stop 127 t12529 t12274))))))
(.left true 1001503906250000000000000000
(.right false 397500000000000000000000000
(.left true 871118164062500000000000000
(.left false 812500000000000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.stop 319 t12478 t12282)
(.left false 781250000000000000000000000
(.stop 127 t12494 t12282)
(.stop 159 t12495 t12282)))
(.right true 102812500000000000000000000
(.left true 809547119140625000000000000
(.stop 191 t12478 t12721)
(.stop 159 t12479 t12721))
(.left true 809547119140625000000000000
(.stop 159 t12478 t12722)
(.stop 127 t12479 t12722))))
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.left false 781250000000000000000000000
(.stop 159 t12503 t12284)
(.stop 159 t12504 t12284))
(.left false 781250000000000000000000000
(.stop 159 t12494 t12284)
(.stop 191 t12495 t12284)))
(.left true 809547119140625000000000000
(.right true 102812500000000000000000000
(.stop 191 t12478 t12723)
(.stop 191 t12478 t12724))
(.right true 102812500000000000000000000
(.stop 191 t12479 t12723)
(.stop 159 t12479 t12724)))))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.left false 843750000000000000000000000
(.stop 191 t12486 t12282)
(.stop 255 t12487 t12282))
(.left false 843750000000000000000000000
(.stop 255 t12484 t12282)
(.left true 840030822753906250000000000
(.stop 255 t12498 t12282)
(.stop 255 t12499 t12282))))
(.right true 102812500000000000000000000
(.left true 809547119140625000000000000
(.left false 843750000000000000000000000
(.stop 159 t12486 t12721)
(.stop 159 t12487 t12721))
(.left false 843750000000000000000000000
(.stop 159 t12484 t12721)
(.stop 159 t12485 t12721)))
(.left true 809547119140625000000000000
(.stop 255 t12483 t12722)
(.stop 159 t12888 t12722))))
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.left false 843750000000000000000000000
(.stop 191 t12486 t12284)
(.stop 255 t12487 t12284))
(.left false 843750000000000000000000000
(.stop 319 t12484 t12284)
(.left true 840030822753906250000000000
(.stop 255 t12498 t12284)
(.stop 255 t12499 t12284))))
(.right true 102812500000000000000000000
(.left true 809547119140625000000000000
(.left false 843750000000000000000000000
(.stop 159 t12486 t12723)
(.stop 191 t12487 t12723))
(.left false 843750000000000000000000000
(.stop 159 t12484 t12723)
(.stop 191 t12485 t12723)))
(.left true 809547119140625000000000000
(.stop 255 t12483 t12724)
(.stop 191 t12888 t12724))))))
(.left false 812500000000000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.left false 781250000000000000000000000
(.stop 127 t12500 t12282)
(.stop 159 t12501 t12282))
(.stop 255 t12502 t12282))
(.left true 935103759765625000000000000
(.right true 102812500000000000000000000
(.stop 159 t12480 t12721)
(.stop 95 t12480 t12722))
(.stop 127 t12502 t12283)))
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.left false 781250000000000000000000000
(.stop 127 t12500 t12284)
(.stop 159 t12501 t12284))
(.left false 781250000000000000000000000
(.stop 127 t12481 t12284)
(.stop 159 t12482 t12284)))
(.left true 935103759765625000000000000
(.left false 781250000000000000000000000
(.stop 127 t12500 t12285)
(.stop 159 t12501 t12285))
(.stop 127 t12502 t12285))))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.left false 843750000000000000000000000
(.stop 255 t12490 t12282)
(.left true 902809143066406250000000000
(.stop 255 t12509 t12282)
(.stop 255 t12510 t12282)))
(.left false 843750000000000000000000000
(.stop 159 t12492 t12282)
(.stop 359 t12493 t12282)))
(.left true 935103759765625000000000000
(.right true 102812500000000000000000000
(.left false 843750000000000000000000000
(.stop 127 t12490 t12721)
(.stop 159 t12491 t12721))
(.stop 127 t12890 t12722))
(.left false 843750000000000000000000000
(.stop 127 t12492 t12283)
(.stop 159 t12493 t12283))))
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.left false 843750000000000000000000000
(.stop 255 t12490 t12284)
(.left true 902809143066406250000000000
(.stop 319 t12509 t12284)
(.stop 255 t12510 t12284)))
(.left false 843750000000000000000000000
(.stop 191 t12492 t12284)
(.left true 968002014160156250000000000
(.stop 255 t12511 t12284)
(.stop 159 t12512 t12284))))
(.left true 935103759765625000000000000
(.right true 102812500000000000000000000
(.left false 843750000000000000000000000
(.stop 159 t12490 t12723)
(.stop 159 t12491 t12723))
(.stop 159 t12890 t12724))
(.left false 843750000000000000000000000
(.stop 127 t12492 t12285)
(.stop 159 t12493 t12285)))))))
(.left true 871118164062500000000000000
(.left false 812500000000000000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.left false 781250000000000000000000000
(.stop 255 t12503 t12290)
(.right false 463750000000000000000000000
(.stop 191 t12504 t12885)
(.stop 191 t12504 t12886)))
(.left false 781250000000000000000000000
(.stop 319 t12494 t12290)
(.right false 463750000000000000000000000
(.stop 255 t12495 t12885)
(.stop 255 t12495 t12886))))
(.right false 463750000000000000000000000
(.left true 809547119140625000000000000
(.right true 102812500000000000000000000
(.stop 255 t12478 t12771)
(.stop 255 t12478 t12769))
(.right true 102812500000000000000000000
(.stop 255 t12479 t12771)
(.stop 159 t12479 t12769)))
(.left true 809547119140625000000000000
(.right true 102812500000000000000000000
(.stop 319 t12478 t12798)
(.left false 781250000000000000000000000
(.stop 159 t12503 t12770)
(.stop 159 t12504 t12770)))
(.left false 781250000000000000000000000
(.stop 159 t12494 t12743)
(.stop 255 t12495 t12743)))))
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.left false 843750000000000000000000000
(.right false 463750000000000000000000000
(.stop 255 t12486 t12885)
(.stop 255 t12486 t12886))
(.right false 463750000000000000000000000
(.stop 255 t12487 t12885)
(.stop 255 t12487 t12886)))
(.left false 843750000000000000000000000
(.right false 463750000000000000000000000
(.stop 359 t12484 t12885)
(.left true 840030822753906250000000000
(.stop 255 t12505 t12886)
(.stop 255 t12506 t12886)))
(.right false 463750000000000000000000000
(.left true 840030822753906250000000000
(.stop 255 t12498 t12885)
(.stop 319 t12499 t12885))
(.left true 840030822753906250000000000
(.stop 255 t12498 t12886)
(.stop 319 t12499 t12886)))))
(.right false 463750000000000000000000000
(.left true 809547119140625000000000000
(.right true 102812500000000000000000000
(.left false 843750000000000000000000000
(.stop 191 t12486 t12771)
(.stop 191 t12487 t12771))
(.left false 843750000000000000000000000
(.stop 159 t12486 t12769)
(.stop 159 t12487 t12769)))
(.right true 102812500000000000000000000
(.left false 843750000000000000000000000
(.stop 159 t12484 t12771)
(.stop 191 t12485 t12771))
(.stop 191 t12888 t12769)))
(.left true 809547119140625000000000000
(.right true 102812500000000000000000000
(.left false 843750000000000000000000000
(.stop 191 t12486 t12798)
(.stop 191 t12487 t12798))
(.left false 843750000000000000000000000
(.stop 191 t12486 t12770)
(.stop 191 t12487 t12770)))
(.right true 102812500000000000000000000
(.left false 843750000000000000000000000
(.stop 191 t12484 t12798)
(.stop 191 t12485 t12798))
(.stop 255 t12888 t12770))))))
(.left false 812500000000000000000000000
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.left false 781250000000000000000000000
(.stop 255 t12500 t12290)
(.right false 463750000000000000000000000
(.stop 191 t12501 t12885)
(.stop 255 t12501 t12886)))
(.left false 781250000000000000000000000
(.stop 159 t12481 t12290)
(.stop 255 t12482 t12290)))
(.left true 935103759765625000000000000
(.right false 463750000000000000000000000
(.left false 781250000000000000000000000
(.stop 127 t12500 t12742)
(.stop 159 t12501 t12742))
(.left false 781250000000000000000000000
(.stop 159 t12500 t12743)
(.stop 159 t12501 t12743)))
(.right false 463750000000000000000000000
(.stop 159 t12502 t12742)
(.stop 159 t12502 t12743))))
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.left false 843750000000000000000000000
(.right false 463750000000000000000000000
(.stop 255 t12490 t12885)
(.stop 319 t12490 t12886))
(.right false 463750000000000000000000000
(.left true 902809143066406250000000000
(.stop 319 t12509 t12885)
(.stop 255 t12510 t12885))
(.left true 902809143066406250000000000
(.stop 319 t12509 t12886)
(.stop 319 t12510 t12886))))
(.left false 843750000000000000000000000
(.right false 463750000000000000000000000
(.stop 255 t12492 t12885)
(.stop 255 t12492 t12886))
(.right false 463750000000000000000000000
(.left true 968002014160156250000000000
(.stop 255 t12511 t12885)
(.stop 191 t12512 t12885))
(.left true 968002014160156250000000000
(.stop 255 t12511 t12886)
(.stop 191 t12512 t12886)))))
(.left true 935103759765625000000000000
(.right false 463750000000000000000000000
(.left false 843750000000000000000000000
(.stop 319 t12490 t12742)
(.right true 102812500000000000000000000
(.stop 159 t12491 t12771)
(.stop 127 t12491 t12769)))
(.left false 843750000000000000000000000
(.stop 319 t12490 t12743)
(.right true 102812500000000000000000000
(.stop 191 t12491 t12798)
(.stop 127 t12491 t12770))))
(.right false 463750000000000000000000000
(.left false 843750000000000000000000000
(.stop 127 t12492 t12742)
(.stop 159 t12493 t12742))
(.left false 843750000000000000000000000
(.stop 159 t12492 t12743)
(.stop 159 t12493 t12743))))))))
(.right false 397500000000000000000000000
(.left false 812500000000000000000000000
(.left true 1141547851562500000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 1070318603515625000000000000
(.stop 127 t12523 t12282)
(.stop 95 t12524 t12282))
(.stop 95 t12894 t12283))
(.left true 1070318603515625000000000000
(.right true 76250000000000000000000000
(.stop 127 t12523 t12284)
(.stop 95 t12523 t12285))
(.stop 95 t12524 t12281)))
(.stop 95 t12525 t12279))
(.left true 1141547851562500000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 1070318603515625000000000000
(.left false 843750000000000000000000000
(.stop 127 t12526 t12282)
(.stop 127 t12527 t12282))
(.stop 127 t12528 t12282))
(.left true 1070318603515625000000000000
(.stop 127 t12895 t12283)
(.stop 95 t12528 t12283)))
(.right true 76250000000000000000000000
(.left true 1070318603515625000000000000
(.left false 843750000000000000000000000
(.stop 127 t12526 t12284)
(.stop 159 t12527 t12284))
(.stop 127 t12528 t12284))
(.left true 1070318603515625000000000000
(.stop 127 t12895 t12285)
(.stop 95 t12528 t12285))))
(.right false 331250000000000000000000000
(.stop 127 t12529 t12280)
(.stop 127 t12529 t12281))))
(.left false 812500000000000000000000000
(.left true 1141547851562500000000000000
(.left true 1070318603515625000000000000
(.right true 76250000000000000000000000
(.stop 255 t12523 t12290)
(.stop 127 t12523 t12291))
(.stop 159 t12524 t12286))
(.stop 95 t12525 t12286))
(.left true 1141547851562500000000000000
(.right true 76250000000000000000000000
(.left true 1070318603515625000000000000
(.left false 843750000000000000000000000
(.stop 159 t12526 t12290)
(.stop 319 t12527 t12290))
(.stop 159 t12528 t12290))
(.left true 1070318603515625000000000000
(.left false 843750000000000000000000000
(.stop 127 t12526 t12291)
(.stop 159 t12527 t12291))
(.stop 127 t12528 t12291)))
(.left true 1215191650390625000000000000
(.stop 127 t12897 t12286)
(.stop 63 t12898 t12286)))))))
(.right false 265000000000000000000000000
(.left true 1001503906250000000000000000
(.right false 132500000000000000000000000
(.left false 937500000000000000000000000
(.left true 871118164062500000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.left false 906250000000000000000000000
(.stop 127 t12530 t12699)
(.stop 127 t12531 t12699))
(.left false 906250000000000000000000000
(.stop 191 t12532 t12699)
(.right false 33125000000000000000000000
(.stop 159 t12533 t12899)
(.stop 159 t12533 t12900))))
(.right true 102812500000000000000000000
(.left true 809547119140625000000000000
(.stop 159 t12901 t12757)
(.left false 906250000000000000000000000
(.stop 95 t12532 t12757)
(.stop 127 t12533 t12757)))
(.left true 809547119140625000000000000
(.stop 127 t12901 t12758)
(.stop 95 t12902 t12758))))
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.right false 99375000000000000000000000
(.stop 191 t12901 t12865)
(.stop 255 t12901 t12866))
(.left false 906250000000000000000000000
(.right false 99375000000000000000000000
(.stop 159 t12532 t12865)
(.stop 191 t12532 t12866))
(.right false 99375000000000000000000000
(.stop 191 t12533 t12865)
(.stop 255 t12533 t12866))))
(.right true 102812500000000000000000000
(.left true 809547119140625000000000000
(.left false 906250000000000000000000000
(.stop 127 t12530 t12755)
(.stop 127 t12531 t12755))
(.left false 906250000000000000000000000
(.stop 127 t12532 t12755)
(.stop 127 t12533 t12755)))
(.left true 809547119140625000000000000
(.left false 906250000000000000000000000
(.stop 95 t12530 t12756)
(.stop 127 t12531 t12756))
(.stop 127 t12902 t12756)))))
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.left false 906250000000000000000000000
(.stop 159 t12538 t12699)
(.right false 33125000000000000000000000
(.stop 159 t12544 t12899)
(.stop 191 t12544 t12900)))
(.left false 906250000000000000000000000
(.stop 159 t12541 t12699)
(.right false 33125000000000000000000000
(.stop 159 t12547 t12899)
(.stop 191 t12547 t12900))))
(.left true 935103759765625000000000000
(.left false 906250000000000000000000000
(.stop 127 t12538 t12700)
(.right true 102812500000000000000000000
(.stop 95 t12544 t12757)
(.stop 95 t12544 t12758)))
(.left false 906250000000000000000000000
(.stop 95 t12541 t12700)
(.stop 127 t12547 t12700))))
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.left false 906250000000000000000000000
(.right false 99375000000000000000000000
(.stop 159 t12538 t12865)
(.stop 159 t12538 t12866))
(.right false 99375000000000000000000000
(.left true 902809143066406250000000000
(.stop 159 t12539 t12865)
(.stop 159 t12540 t12865))
(.left true 902809143066406250000000000
(.stop 191 t12539 t12866)
(.stop 191 t12540 t12866))))
(.left false 906250000000000000000000000
(.right false 99375000000000000000000000
(.stop 159 t12541 t12865)
(.stop 159 t12541 t12866))
(.right false 99375000000000000000000000
(.left true 968002014160156250000000000
(.stop 159 t12542 t12865)
(.stop 127 t12543 t12865))
(.left true 968002014160156250000000000
(.stop 159 t12542 t12866)
(.stop 159 t12543 t12866)))))
(.right true 102812500000000000000000000
(.left true 935103759765625000000000000
(.left false 906250000000000000000000000
(.stop 127 t12538 t12755)
(.stop 127 t12544 t12755))
(.left false 906250000000000000000000000
(.stop 95 t12541 t12755)
(.stop 95 t12547 t12755)))
(.left false 906250000000000000000000000
(.stop 95 t12903 t12756)
(.stop 95 t12904 t12756))))))
(.right false 66250000000000000000000000
(.left true 871118164062500000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.left false 968750000000000000000000000
(.stop 127 t12548 t12699)
(.stop 127 t12549 t12699))
(.left false 968750000000000000000000000
(.right false 33125000000000000000000000
(.stop 159 t12550 t12899)
(.stop 191 t12550 t12900))
(.right false 33125000000000000000000000
(.stop 191 t12553 t12899)
(.left true 840030822753906250000000000
(.stop 127 t12554 t12900)
(.stop 159 t12555 t12900)))))
(.right true 102812500000000000000000000
(.left false 968750000000000000000000000
(.left true 809547119140625000000000000
(.stop 127 t12548 t12757)
(.stop 127 t12550 t12757))
(.left true 809547119140625000000000000
(.stop 127 t12549 t12757)
(.stop 127 t12553 t12757)))
(.left false 968750000000000000000000000
(.left true 809547119140625000000000000
(.stop 95 t12548 t12758)
(.stop 95 t12550 t12758))
(.left true 809547119140625000000000000
(.stop 95 t12549 t12758)
(.stop 95 t12553 t12758)))))
(.right true 76250000000000000000000000
(.left false 968750000000000000000000000
(.left true 935103759765625000000000000
(.right false 33125000000000000000000000
(.left true 902809143066406250000000000
(.stop 159 t12556 t12899)
(.stop 159 t12557 t12899))
(.left true 902809143066406250000000000
(.stop 159 t12556 t12900)
(.stop 159 t12557 t12900)))
(.right false 33125000000000000000000000
(.left true 968002014160156250000000000
(.stop 159 t12569 t12899)
(.stop 127 t12560 t12899))
(.left true 968002014160156250000000000
(.stop 159 t12569 t12900)
(.stop 159 t12560 t12900))))
(.left true 935103759765625000000000000
(.right false 33125000000000000000000000
(.left true 902809143066406250000000000
(.stop 159 t12561 t12899)
(.left false 984375000000000000000000000
(.stop 127 t12567 t12899)
(.stop 159 t12568 t12899)))
(.left true 902809143066406250000000000
(.stop 191 t12561 t12900)
(.left false 984375000000000000000000000
(.stop 159 t12567 t12900)
(.stop 159 t12568 t12900))))
(.right false 33125000000000000000000000
(.left true 968002014160156250000000000
(.left false 984375000000000000000000000
(.stop 127 t12563 t12899)
(.stop 159 t12564 t12899))
(.stop 159 t12571 t12899))
(.left true 968002014160156250000000000
(.left false 984375000000000000000000000
(.stop 159 t12563 t12900)
(.stop 159 t12564 t12900))
(.stop 159 t12571 t12900)))))
(.left false 968750000000000000000000000
(.left true 935103759765625000000000000
(.right true 102812500000000000000000000
(.stop 127 t12905 t12757)
(.stop 95 t12905 t12758))
(.stop 159 t12906 t12700))
(.left true 935103759765625000000000000
(.right true 102812500000000000000000000
(.stop 127 t12907 t12757)
(.stop 95 t12907 t12758))
(.right true 102812500000000000000000000
(.stop 127 t12908 t12757)
(.stop 95 t12908 t12758))))))
(.left true 871118164062500000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.right false 99375000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t12548 t12865)
(.stop 127 t12549 t12865))
(.left false 968750000000000000000000000
(.stop 159 t12548 t12866)
(.stop 159 t12549 t12866)))
(.left false 968750000000000000000000000
(.right false 99375000000000000000000000
(.left true 840030822753906250000000000
(.stop 127 t12586 t12865)
(.stop 159 t12587 t12865))
(.left true 840030822753906250000000000
(.stop 159 t12586 t12866)
(.stop 191 t12587 t12866)))
(.right false 99375000000000000000000000
(.left true 840030822753906250000000000
(.stop 127 t12554 t12865)
(.stop 159 t12555 t12865))
(.left true 840030822753906250000000000
(.stop 159 t12554 t12866)
(.stop 191 t12555 t12866)))))
(.right true 102812500000000000000000000
(.left true 809547119140625000000000000
(.left false 968750000000000000000000000
(.stop 127 t12548 t12755)
(.stop 159 t12549 t12755))
(.left false 968750000000000000000000000
(.stop 159 t12550 t12755)
(.stop 191 t12553 t12755)))
(.left false 968750000000000000000000000
(.left true 809547119140625000000000000
(.stop 127 t12548 t12756)
(.stop 95 t12550 t12756))
(.left true 809547119140625000000000000
(.stop 127 t12549 t12756)
(.stop 95 t12553 t12756)))))
(.right true 76250000000000000000000000
(.left false 968750000000000000000000000
(.left true 935103759765625000000000000
(.right false 99375000000000000000000000
(.left true 902809143066406250000000000
(.stop 191 t12556 t12865)
(.stop 255 t12557 t12865))
(.left true 902809143066406250000000000
(.stop 255 t12556 t12866)
(.left false 953125000000000000000000000
(.stop 159 t12590 t12866)
(.stop 159 t12591 t12866))))
(.right false 99375000000000000000000000
(.left true 968002014160156250000000000
(.stop 191 t12569 t12865)
(.stop 159 t12560 t12865))
(.left true 968002014160156250000000000
(.stop 319 t12569 t12866)
(.stop 159 t12560 t12866))))
(.left true 935103759765625000000000000
(.right false 99375000000000000000000000
(.left true 902809143066406250000000000
(.left false 984375000000000000000000000
(.stop 159 t12592 t12865)
(.stop 159 t12593 t12865))
(.left false 984375000000000000000000000
(.stop 159 t12567 t12865)
(.stop 159 t12568 t12865)))
(.left true 902809143066406250000000000
(.left false 984375000000000000000000000
(.stop 191 t12592 t12866)
(.stop 191 t12593 t12866))
(.left false 984375000000000000000000000
(.stop 191 t12567 t12866)
(.stop 191 t12568 t12866))))
(.right false 99375000000000000000000000
(.left true 968002014160156250000000000
(.left false 984375000000000000000000000
(.stop 159 t12563 t12865)
(.stop 159 t12564 t12865))
(.stop 255 t12571 t12865))
(.left true 968002014160156250000000000
(.left false 984375000000000000000000000
(.stop 191 t12563 t12866)
(.stop 191 t12564 t12866))
(.stop 319 t12571 t12866)))))
(.right true 102812500000000000000000000
(.left false 968750000000000000000000000
(.left true 935103759765625000000000000
(.stop 127 t12905 t12755)
(.stop 127 t12906 t12755))
(.left true 935103759765625000000000000
(.stop 159 t12907 t12755)
(.stop 127 t12908 t12755)))
(.left false 968750000000000000000000000
(.stop 127 t12909 t12756)
(.stop 127 t12910 t12756)))))))
(.right false 198750000000000000000000000
(.left false 937500000000000000000000000
(.left true 871118164062500000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.right false 165625000000000000000000000
(.stop 255 t12901 t12843)
(.left false 906250000000000000000000000
(.stop 159 t12530 t12844)
(.stop 159 t12531 t12844)))
(.left false 906250000000000000000000000
(.right false 165625000000000000000000000
(.stop 191 t12532 t12843)
(.stop 255 t12532 t12844))
(.right false 165625000000000000000000000
(.left true 840030822753906250000000000
(.stop 159 t12578 t12843)
(.stop 191 t12579 t12843))
(.left true 840030822753906250000000000
(.stop 159 t12578 t12844)
(.stop 191 t12579 t12844)))))
(.right true 102812500000000000000000000
(.left true 809547119140625000000000000
(.right false 165625000000000000000000000
(.stop 159 t12901 t12845)
(.stop 159 t12901 t12846))
(.left false 906250000000000000000000000
(.stop 159 t12532 t12701)
(.stop 319 t12533 t12701)))
(.left true 809547119140625000000000000
(.right false 165625000000000000000000000
(.stop 127 t12901 t12763)
(.stop 127 t12901 t12764))
(.left false 906250000000000000000000000
(.stop 95 t12532 t12702)
(.stop 127 t12533 t12702)))))
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.left false 906250000000000000000000000
(.right false 165625000000000000000000000
(.stop 191 t12538 t12843)
(.stop 255 t12538 t12844))
(.right false 165625000000000000000000000
(.left true 902809143066406250000000000
(.stop 191 t12539 t12843)
(.stop 191 t12540 t12843))
(.left true 902809143066406250000000000
(.stop 255 t12539 t12844)
(.stop 255 t12540 t12844))))
(.left false 906250000000000000000000000
(.right false 165625000000000000000000000
(.stop 191 t12541 t12843)
(.stop 255 t12541 t12844))
(.right false 165625000000000000000000000
(.left true 968002014160156250000000000
(.stop 191 t12542 t12843)
(.stop 159 t12543 t12843))
(.left true 968002014160156250000000000
(.stop 255 t12542 t12844)
(.stop 159 t12543 t12844)))))
(.right true 102812500000000000000000000
(.left true 935103759765625000000000000
(.left false 906250000000000000000000000
(.stop 127 t12538 t12701)
(.stop 159 t12544 t12701))
(.left false 906250000000000000000000000
(.stop 127 t12541 t12701)
(.stop 127 t12547 t12701)))
(.left true 935103759765625000000000000
(.stop 127 t12911 t12702)
(.stop 95 t12912 t12702)))))
(.left true 871118164062500000000000000
(.right true 76250000000000000000000000
(.right false 165625000000000000000000000
(.left true 809547119140625000000000000
(.left false 968750000000000000000000000
(.stop 159 t12548 t12843)
(.stop 159 t12549 t12843))
(.left false 968750000000000000000000000
(.left true 840030822753906250000000000
(.stop 159 t12586 t12843)
(.stop 191 t12587 t12843))
(.left true 840030822753906250000000000
(.stop 159 t12554 t12843)
(.stop 191 t12555 t12843))))
(.left true 809547119140625000000000000
(.left false 968750000000000000000000000
(.stop 159 t12548 t12844)
(.stop 159 t12549 t12844))
(.left false 968750000000000000000000000
(.left true 840030822753906250000000000
(.stop 191 t12586 t12844)
(.stop 255 t12587 t12844))
(.left true 840030822753906250000000000
(.stop 191 t12554 t12844)
(.stop 255 t12555 t12844)))))
(.right true 102812500000000000000000000
(.right false 165625000000000000000000000
(.left true 809547119140625000000000000
(.stop 159 t12913 t12845)
(.left false 968750000000000000000000000
(.stop 127 t12550 t12845)
(.stop 127 t12553 t12845)))
(.left true 809547119140625000000000000
(.stop 191 t12913 t12846)
(.left false 968750000000000000000000000
(.stop 127 t12550 t12846)
(.stop 159 t12553 t12846))))
(.right false 165625000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t12914 t12763)
(.stop 159 t12915 t12763))
(.left false 968750000000000000000000000
(.stop 159 t12914 t12764)
(.stop 159 t12915 t12764)))))
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.left false 968750000000000000000000000
(.right false 165625000000000000000000000
(.left true 902809143066406250000000000
(.stop 319 t12556 t12843)
(.left false 953125000000000000000000000
(.stop 191 t12590 t12843)
(.stop 191 t12591 t12843)))
(.left true 902809143066406250000000000
(.stop 319 t12556 t12844)
(.left false 953125000000000000000000000
(.stop 191 t12590 t12844)
(.stop 255 t12591 t12844))))
(.right false 165625000000000000000000000
(.left true 902809143066406250000000000
(.left false 984375000000000000000000000
(.stop 191 t12592 t12843)
(.stop 191 t12593 t12843))
(.left false 984375000000000000000000000
(.stop 191 t12567 t12843)
(.stop 255 t12568 t12843)))
(.left true 902809143066406250000000000
(.left false 984375000000000000000000000
(.stop 255 t12592 t12844)
(.stop 255 t12593 t12844))
(.left false 984375000000000000000000000
(.stop 255 t12567 t12844)
(.stop 255 t12568 t12844)))))
(.left false 968750000000000000000000000
(.right false 165625000000000000000000000
(.left true 968002014160156250000000000
(.left false 953125000000000000000000000
(.stop 159 t12558 t12843)
(.stop 191 t12559 t12843))
(.stop 191 t12560 t12843))
(.left true 968002014160156250000000000
(.left false 953125000000000000000000000
(.stop 191 t12558 t12844)
(.stop 191 t12559 t12844))
(.stop 255 t12560 t12844)))
(.right false 165625000000000000000000000
(.left true 968002014160156250000000000
(.left false 984375000000000000000000000
(.stop 191 t12563 t12843)
(.stop 191 t12564 t12843))
(.stop 359 t12571 t12843))
(.left true 968002014160156250000000000
(.left false 984375000000000000000000000
(.stop 255 t12563 t12844)
(.stop 255 t12564 t12844))
(.stop 359 t12571 t12844)))))
(.right true 102812500000000000000000000
(.left false 968750000000000000000000000
(.left true 935103759765625000000000000
(.stop 319 t12905 t12701)
(.stop 127 t12906 t12701))
(.left true 935103759765625000000000000
(.right false 165625000000000000000000000
(.stop 127 t12907 t12845)
(.stop 127 t12907 t12846))
(.stop 159 t12908 t12701)))
(.left false 968750000000000000000000000
(.stop 159 t12909 t12702)
(.left true 935103759765625000000000000
(.stop 95 t12907 t12702)
(.stop 95 t12908 t12702)))))))
(.left false 937500000000000000000000000
(.left true 871118164062500000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.left false 906250000000000000000000000
(.stop 255 t12530 t12277)
(.right false 231875000000000000000000000
(.stop 191 t12531 t12892)
(.stop 191 t12531 t12893)))
(.left false 906250000000000000000000000
(.right false 231875000000000000000000000
(.stop 319 t12532 t12892)
(.stop 359 t12532 t12893))
(.right false 231875000000000000000000000
(.left true 840030822753906250000000000
(.stop 191 t12578 t12892)
(.stop 255 t12579 t12892))
(.left true 840030822753906250000000000
(.stop 191 t12578 t12893)
(.stop 255 t12579 t12893)))))
(.right true 102812500000000000000000000
(.left true 809547119140625000000000000
(.left false 906250000000000000000000000
(.stop 159 t12530 t12695)
(.stop 191 t12531 t12695))
(.left false 906250000000000000000000000
(.stop 159 t12532 t12695)
(.stop 191 t12533 t12695)))
(.left true 809547119140625000000000000
(.left false 906250000000000000000000000
(.stop 127 t12530 t12696)
(.stop 159 t12531 t12696))
(.stop 255 t12902 t12696))))
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.left false 906250000000000000000000000
(.right false 231875000000000000000000000
(.stop 319 t12538 t12892)
(.left true 902809143066406250000000000
(.stop 255 t12580 t12893)
(.stop 255 t12581 t12893)))
(.right false 231875000000000000000000000
(.left true 902809143066406250000000000
(.stop 319 t12539 t12892)
(.stop 255 t12540 t12892))
(.left true 902809143066406250000000000
(.stop 319 t12539 t12893)
(.stop 319 t12540 t12893))))
(.left false 906250000000000000000000000
(.right false 231875000000000000000000000
(.stop 255 t12541 t12892)
(.stop 319 t12541 t12893))
(.right false 231875000000000000000000000
(.left true 968002014160156250000000000
(.stop 255 t12542 t12892)
(.stop 191 t12543 t12892))
(.left true 968002014160156250000000000
(.stop 255 t12542 t12893)
(.stop 191 t12543 t12893)))))
(.right true 102812500000000000000000000
(.left true 935103759765625000000000000
(.left false 906250000000000000000000000
(.stop 159 t12538 t12695)
(.stop 159 t12544 t12695))
(.left false 906250000000000000000000000
(.stop 127 t12541 t12695)
(.stop 127 t12547 t12695)))
(.left true 935103759765625000000000000
(.stop 127 t12911 t12696)
(.stop 95 t12912 t12696)))))
(.left true 871118164062500000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.left false 968750000000000000000000000
(.right false 231875000000000000000000000
(.stop 191 t12548 t12892)
(.stop 191 t12548 t12893))
(.right false 231875000000000000000000000
(.stop 191 t12549 t12892)
(.stop 191 t12549 t12893)))
(.left false 968750000000000000000000000
(.right false 231875000000000000000000000
(.left true 840030822753906250000000000
(.stop 191 t12586 t12892)
(.stop 255 t12587 t12892))
(.left true 840030822753906250000000000
(.stop 191 t12586 t12893)
(.stop 255 t12587 t12893)))
(.right false 231875000000000000000000000
(.left true 840030822753906250000000000
(.stop 191 t12554 t12892)
(.stop 255 t12555 t12892))
(.left true 840030822753906250000000000
(.stop 191 t12554 t12893)
(.stop 319 t12555 t12893)))))
(.right true 102812500000000000000000000
(.left true 809547119140625000000000000
(.left false 968750000000000000000000000
(.stop 191 t12548 t12695)
(.stop 191 t12549 t12695))
(.left false 968750000000000000000000000
(.stop 255 t12550 t12695)
(.right false 231875000000000000000000000
(.stop 159 t12553 t12873)
(.stop 159 t12553 t12874))))
(.left true 809547119140625000000000000
(.left false 968750000000000000000000000
(.stop 159 t12548 t12696)
(.stop 159 t12549 t12696))
(.left false 968750000000000000000000000
(.stop 127 t12550 t12696)
(.stop 127 t12553 t12696)))))
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.left false 968750000000000000000000000
(.right false 231875000000000000000000000
(.left true 902809143066406250000000000
(.stop 359 t12556 t12892)
(.left false 953125000000000000000000000
(.stop 255 t12590 t12892)
(.stop 255 t12591 t12892)))
(.left true 902809143066406250000000000
(.stop 359 t12556 t12893)
(.left false 953125000000000000000000000
(.stop 255 t12590 t12893)
(.stop 255 t12591 t12893))))
(.right false 231875000000000000000000000
(.left true 902809143066406250000000000
(.left false 984375000000000000000000000
(.stop 255 t12592 t12892)
(.stop 255 t12593 t12892))
(.left false 984375000000000000000000000
(.stop 255 t12567 t12892)
(.stop 255 t12568 t12892)))
(.left true 902809143066406250000000000
(.left false 984375000000000000000000000
(.stop 255 t12592 t12893)
(.stop 255 t12593 t12893))
(.left false 984375000000000000000000000
(.stop 255 t12567 t12893)
(.stop 319 t12568 t12893)))))
(.left false 968750000000000000000000000
(.right false 231875000000000000000000000
(.left true 968002014160156250000000000
(.left false 953125000000000000000000000
(.stop 191 t12558 t12892)
(.stop 255 t12559 t12892))
(.stop 255 t12560 t12892))
(.left true 968002014160156250000000000
(.left false 953125000000000000000000000
(.stop 255 t12558 t12893)
(.stop 255 t12559 t12893))
(.stop 255 t12560 t12893)))
(.right false 231875000000000000000000000
(.left true 968002014160156250000000000
(.left false 984375000000000000000000000
(.stop 255 t12563 t12892)
(.stop 255 t12564 t12892))
(.stop 359 t12571 t12892))
(.left true 968002014160156250000000000
(.left false 984375000000000000000000000
(.stop 255 t12563 t12893)
(.stop 255 t12564 t12893))
(.stop 359 t12571 t12893)))))
(.right true 102812500000000000000000000
(.left true 935103759765625000000000000
(.left false 968750000000000000000000000
(.stop 191 t12905 t12695)
(.stop 255 t12907 t12695))
(.left false 968750000000000000000000000
(.stop 159 t12906 t12695)
(.stop 159 t12908 t12695)))
(.left false 968750000000000000000000000
(.stop 159 t12909 t12696)
(.stop 191 t12910 t12696))))))))
(.right false 132500000000000000000000000
(.left false 937500000000000000000000000
(.left true 1141547851562500000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.left false 906250000000000000000000000
(.left true 1070318603515625000000000000
(.stop 127 t12594 t12699)
(.stop 95 t12595 t12699))
(.left true 1070318603515625000000000000
(.stop 127 t12596 t12699)
(.stop 95 t12597 t12699)))
(.left false 906250000000000000000000000
(.stop 95 t12916 t12700)
(.stop 95 t12917 t12700)))
(.right true 76250000000000000000000000
(.left false 906250000000000000000000000
(.left true 1070318603515625000000000000
(.stop 127 t12594 t12269)
(.stop 95 t12595 t12269))
(.left true 1070318603515625000000000000
(.stop 191 t12596 t12269)
(.stop 95 t12597 t12269)))
(.left false 906250000000000000000000000
(.stop 95 t12916 t12270)
(.stop 159 t12917 t12270))))
(.right false 66250000000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t12599 t12267)
(.stop 95 t12600 t12267))
(.right true 76250000000000000000000000
(.stop 95 t12598 t12269)
(.stop 63 t12598 t12270))))
(.left true 1141547851562500000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.left false 968750000000000000000000000
(.left true 1070318603515625000000000000
(.stop 159 t12601 t12699)
(.stop 95 t12602 t12699))
(.left true 1070318603515625000000000000
(.right false 33125000000000000000000000
(.stop 159 t12605 t12899)
(.stop 159 t12605 t12900))
(.stop 127 t12606 t12699)))
(.left false 968750000000000000000000000
(.stop 127 t12918 t12700)
(.left true 1070318603515625000000000000
(.stop 95 t12605 t12700)
(.stop 95 t12606 t12700))))
(.right true 76250000000000000000000000
(.left false 968750000000000000000000000
(.left true 1070318603515625000000000000
(.right false 99375000000000000000000000
(.stop 159 t12601 t12865)
(.stop 159 t12601 t12866))
(.stop 127 t12602 t12269))
(.left true 1070318603515625000000000000
(.right false 99375000000000000000000000
(.stop 255 t12605 t12865)
(.left true 1035609436035156250000000000
(.stop 159 t12603 t12866)
(.stop 127 t12604 t12866)))
(.stop 127 t12606 t12269)))
(.left false 968750000000000000000000000
(.left true 1070318603515625000000000000
(.stop 95 t12601 t12270)
(.stop 95 t12602 t12270))
(.left true 1070318603515625000000000000
(.stop 127 t12605 t12270)
(.stop 95 t12606 t12270)))))
(.right false 66250000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t12611 t12267)
(.right true 76250000000000000000000000
(.stop 95 t12612 t12699)
(.stop 63 t12612 t12700)))
(.right true 76250000000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t12611 t12269)
(.stop 95 t12612 t12269))
(.stop 95 t12919 t12270)))))
(.left false 937500000000000000000000000
(.left true 1141547851562500000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.left true 1070318603515625000000000000
(.left false 906250000000000000000000000
(.stop 159 t12594 t12275)
(.right false 165625000000000000000000000
(.stop 159 t12596 t12843)
(.stop 159 t12596 t12844)))
(.stop 255 t12920 t12275))
(.left false 906250000000000000000000000
(.stop 127 t12916 t12276)
(.left true 1070318603515625000000000000
(.stop 127 t12596 t12276)
(.stop 95 t12597 t12276))))
(.right true 76250000000000000000000000
(.left true 1070318603515625000000000000
(.left false 906250000000000000000000000
(.stop 159 t12594 t12277)
(.right false 231875000000000000000000000
(.stop 159 t12596 t12892)
(.stop 191 t12596 t12893)))
(.stop 255 t12920 t12277))
(.left true 1070318603515625000000000000
(.left false 906250000000000000000000000
(.stop 95 t12594 t12278)
(.stop 127 t12596 t12278))
(.stop 95 t12920 t12278))))
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t12598 t12275)
(.stop 63 t12598 t12276))
(.right true 76250000000000000000000000
(.stop 127 t12598 t12277)
(.stop 95 t12598 t12278))))
(.left true 1141547851562500000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.left false 968750000000000000000000000
(.left true 1070318603515625000000000000
(.right false 165625000000000000000000000
(.stop 191 t12601 t12843)
(.stop 191 t12601 t12844))
(.stop 127 t12602 t12275))
(.left true 1070318603515625000000000000
(.right false 165625000000000000000000000
(.left true 1035609436035156250000000000
(.stop 159 t12603 t12843)
(.stop 127 t12604 t12843))
(.left true 1035609436035156250000000000
(.stop 191 t12603 t12844)
(.stop 159 t12604 t12844)))
(.stop 159 t12606 t12275)))
(.left false 968750000000000000000000000
(.left true 1070318603515625000000000000
(.stop 127 t12601 t12276)
(.stop 95 t12602 t12276))
(.left true 1070318603515625000000000000
(.right true 102812500000000000000000000
(.stop 95 t12605 t12701)
(.stop 63 t12605 t12702))
(.stop 95 t12606 t12276))))
(.right true 76250000000000000000000000
(.left true 1070318603515625000000000000
(.left false 968750000000000000000000000
(.right false 231875000000000000000000000
(.stop 255 t12601 t12892)
(.stop 255 t12601 t12893))
(.right false 231875000000000000000000000
(.left true 1035609436035156250000000000
(.stop 191 t12603 t12892)
(.stop 159 t12604 t12892))
(.left true 1035609436035156250000000000
(.stop 255 t12603 t12893)
(.stop 159 t12604 t12893))))
(.left false 968750000000000000000000000
(.stop 127 t12602 t12277)
(.stop 159 t12606 t12277)))
(.left false 968750000000000000000000000
(.left true 1070318603515625000000000000
(.stop 159 t12601 t12278)
(.stop 95 t12602 t12278))
(.left true 1070318603515625000000000000
(.stop 255 t12605 t12278)
(.stop 95 t12606 t12278)))))
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t12611 t12275)
(.stop 127 t12612 t12275))
(.stop 95 t12919 t12276))
(.right true 76250000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t12611 t12277)
(.stop 127 t12612 t12277))
(.stop 95 t12919 t12278)))))))
(.left true 1001503906250000000000000000
(.right false 397500000000000000000000000
(.left true 871118164062500000000000000
(.right false 331250000000000000000000000
(.left false 937500000000000000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.left false 906250000000000000000000000
(.stop 255 t12530 t12282)
(.stop 319 t12531 t12282))
(.left false 906250000000000000000000000
(.left true 840030822753906250000000000
(.stop 255 t12575 t12282)
(.right false 298125000000000000000000000
(.stop 255 t12577 t12921)
(.stop 255 t12577 t12922)))
(.left true 840030822753906250000000000
(.stop 319 t12578 t12282)
(.right false 298125000000000000000000000
(.stop 255 t12579 t12921)
(.stop 319 t12579 t12922)))))
(.right true 102812500000000000000000000
(.left true 809547119140625000000000000
(.left false 906250000000000000000000000
(.stop 191 t12530 t12721)
(.stop 191 t12531 t12721))
(.left false 906250000000000000000000000
(.stop 191 t12532 t12721)
(.stop 191 t12533 t12721)))
(.left true 809547119140625000000000000
(.left false 906250000000000000000000000
(.stop 159 t12530 t12722)
(.stop 159 t12531 t12722))
(.stop 255 t12902 t12722))))
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.left false 968750000000000000000000000
(.stop 319 t12548 t12282)
(.stop 319 t12549 t12282))
(.left false 968750000000000000000000000
(.right false 298125000000000000000000000
(.left true 840030822753906250000000000
(.stop 255 t12586 t12921)
(.stop 319 t12587 t12921))
(.left true 840030822753906250000000000
(.stop 255 t12586 t12922)
(.stop 319 t12587 t12922)))
(.right false 298125000000000000000000000
(.left true 840030822753906250000000000
(.stop 255 t12554 t12921)
(.stop 319 t12555 t12921))
(.left true 840030822753906250000000000
(.stop 255 t12554 t12922)
(.stop 319 t12555 t12922)))))
(.right true 102812500000000000000000000
(.left true 809547119140625000000000000
(.left false 968750000000000000000000000
(.stop 191 t12548 t12721)
(.stop 191 t12549 t12721))
(.left false 968750000000000000000000000
(.stop 255 t12550 t12721)
(.stop 255 t12553 t12721)))
(.left true 809547119140625000000000000
(.left false 968750000000000000000000000
(.stop 159 t12548 t12722)
(.stop 159 t12549 t12722))
(.left false 968750000000000000000000000
(.stop 127 t12550 t12722)
(.stop 127 t12553 t12722))))))
(.left false 937500000000000000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.left false 906250000000000000000000000
(.stop 255 t12530 t12284)
(.stop 319 t12531 t12284))
(.left false 906250000000000000000000000
(.left true 840030822753906250000000000
(.stop 255 t12575 t12284)
(.stop 359 t12577 t12284))
(.left true 840030822753906250000000000
(.stop 319 t12578 t12284)
(.left false 921875000000000000000000000
(.stop 319 t12923 t12284)
(.stop 319 t12924 t12284)))))
(.right true 102812500000000000000000000
(.left true 809547119140625000000000000
(.left false 906250000000000000000000000
(.stop 191 t12530 t12723)
(.stop 191 t12531 t12723))
(.left false 906250000000000000000000000
(.stop 191 t12532 t12723)
(.stop 255 t12533 t12723)))
(.left true 809547119140625000000000000
(.left false 906250000000000000000000000
(.stop 159 t12530 t12724)
(.stop 159 t12531 t12724))
(.stop 255 t12902 t12724))))
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.left false 968750000000000000000000000
(.stop 319 t12548 t12284)
(.stop 255 t12549 t12284))
(.left false 968750000000000000000000000
(.left true 840030822753906250000000000
(.stop 319 t12586 t12284)
(.left false 953125000000000000000000000
(.stop 319 t12925 t12284)
(.stop 319 t12926 t12284)))
(.left true 840030822753906250000000000
(.stop 319 t12554 t12284)
(.right false 364375000000000000000000000
(.stop 319 t12555 t12927)
(.stop 319 t12555 t12928)))))
(.right true 102812500000000000000000000
(.left true 809547119140625000000000000
(.left false 968750000000000000000000000
(.stop 191 t12548 t12723)
(.stop 191 t12549 t12723))
(.left false 968750000000000000000000000
(.stop 255 t12550 t12723)
(.stop 255 t12553 t12723)))
(.left true 809547119140625000000000000
(.left false 968750000000000000000000000
(.stop 159 t12548 t12724)
(.stop 159 t12549 t12724))
(.stop 319 t12929 t12724))))))
(.left false 937500000000000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.left false 906250000000000000000000000
(.left true 902809143066406250000000000
(.right false 298125000000000000000000000
(.stop 255 t12580 t12921)
(.stop 255 t12580 t12922))
(.right false 298125000000000000000000000
(.stop 255 t12581 t12921)
(.stop 255 t12581 t12922)))
(.left true 902809143066406250000000000
(.right false 298125000000000000000000000
(.stop 319 t12539 t12921)
(.stop 359 t12539 t12922))
(.right false 298125000000000000000000000
(.stop 319 t12540 t12921)
(.stop 359 t12540 t12922))))
(.left false 906250000000000000000000000
(.left true 968002014160156250000000000
(.left false 890625000000000000000000000
(.stop 191 t12930 t12282)
(.stop 255 t12931 t12282))
(.stop 255 t12583 t12282))
(.left true 968002014160156250000000000
(.right false 298125000000000000000000000
(.stop 319 t12542 t12921)
(.stop 319 t12542 t12922))
(.left false 921875000000000000000000000
(.stop 191 t12617 t12282)
(.stop 255 t12618 t12282)))))
(.right true 102812500000000000000000000
(.left true 935103759765625000000000000
(.left false 906250000000000000000000000
(.stop 159 t12538 t12721)
(.stop 191 t12544 t12721))
(.left false 906250000000000000000000000
(.stop 127 t12541 t12721)
(.stop 159 t12547 t12721)))
(.left true 935103759765625000000000000
(.stop 159 t12911 t12722)
(.stop 127 t12912 t12722))))
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.left false 906250000000000000000000000
(.left true 902809143066406250000000000
(.left false 890625000000000000000000000
(.stop 255 t12932 t12284)
(.stop 319 t12933 t12284))
(.left false 890625000000000000000000000
(.stop 255 t12934 t12284)
(.stop 255 t12935 t12284)))
(.left true 902809143066406250000000000
(.left false 921875000000000000000000000
(.stop 359 t12621 t12284)
(.right false 364375000000000000000000000
(.stop 255 t12622 t12927)
(.stop 319 t12622 t12928)))
(.left false 921875000000000000000000000
(.stop 319 t12623 t12284)
(.stop 359 t12624 t12284))))
(.left false 906250000000000000000000000
(.left true 968002014160156250000000000
(.stop 359 t12582 t12284)
(.stop 255 t12583 t12284))
(.left true 968002014160156250000000000
(.left false 921875000000000000000000000
(.stop 319 t12936 t12284)
(.stop 319 t12937 t12284))
(.stop 359 t12543 t12284))))
(.left true 935103759765625000000000000
(.right true 102812500000000000000000000
(.left false 906250000000000000000000000
(.stop 191 t12538 t12723)
(.stop 191 t12544 t12723))
(.stop 159 t12911 t12724))
(.left false 906250000000000000000000000
(.stop 319 t12541 t12285)
(.right true 102812500000000000000000000
(.stop 159 t12547 t12723)
(.stop 95 t12547 t12724))))))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.left false 968750000000000000000000000
(.left true 902809143066406250000000000
(.right false 298125000000000000000000000
(.left false 953125000000000000000000000
(.stop 255 t12619 t12921)
(.stop 255 t12620 t12921))
(.left false 953125000000000000000000000
(.stop 255 t12619 t12922)
(.stop 319 t12620 t12922)))
(.right false 298125000000000000000000000
(.left false 953125000000000000000000000
(.stop 255 t12590 t12921)
(.stop 319 t12591 t12921))
(.left false 953125000000000000000000000
(.stop 255 t12590 t12922)
(.stop 319 t12591 t12922))))
(.left true 902809143066406250000000000
(.right false 298125000000000000000000000
(.left false 984375000000000000000000000
(.stop 319 t12592 t12921)
(.stop 319 t12593 t12921))
(.left false 984375000000000000000000000
(.stop 319 t12592 t12922)
(.stop 319 t12593 t12922)))
(.right false 298125000000000000000000000
(.left false 984375000000000000000000000
(.stop 319 t12567 t12921)
(.stop 319 t12568 t12921))
(.left false 984375000000000000000000000
(.stop 319 t12567 t12922)
(.stop 319 t12568 t12922)))))
(.left false 968750000000000000000000000
(.left true 968002014160156250000000000
(.right false 298125000000000000000000000
(.left false 953125000000000000000000000
(.stop 255 t12558 t12921)
(.stop 255 t12559 t12921))
(.left false 953125000000000000000000000
(.stop 255 t12558 t12922)
(.stop 255 t12559 t12922)))
(.left false 953125000000000000000000000
(.stop 255 t12938 t12282)
(.stop 319 t12939 t12282)))
(.left true 968002014160156250000000000
(.right false 298125000000000000000000000
(.left false 984375000000000000000000000
(.stop 255 t12563 t12921)
(.stop 319 t12564 t12921))
(.left false 984375000000000000000000000
(.stop 319 t12563 t12922)
(.stop 319 t12564 t12922)))
(.right false 298125000000000000000000000
(.stop 359 t12571 t12921)
(.stop 359 t12571 t12922)))))
(.right true 102812500000000000000000000
(.left true 935103759765625000000000000
(.left false 968750000000000000000000000
(.stop 191 t12905 t12721)
(.stop 191 t12907 t12721))
(.left false 968750000000000000000000000
(.stop 159 t12906 t12721)
(.stop 159 t12908 t12721)))
(.left true 935103759765625000000000000
(.stop 191 t12940 t12722)
(.stop 127 t12941 t12722))))
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.left false 968750000000000000000000000
(.left true 902809143066406250000000000
(.left false 953125000000000000000000000
(.right false 364375000000000000000000000
(.stop 319 t12619 t12927)
(.stop 319 t12619 t12928))
(.right false 364375000000000000000000000
(.stop 319 t12620 t12927)
(.stop 319 t12620 t12928)))
(.left false 953125000000000000000000000
(.right false 364375000000000000000000000
(.stop 319 t12590 t12927)
(.stop 319 t12590 t12928))
(.right false 364375000000000000000000000
(.stop 319 t12591 t12927)
(.stop 319 t12591 t12928))))
(.left true 902809143066406250000000000
(.left false 984375000000000000000000000
(.right false 364375000000000000000000000
(.stop 319 t12592 t12927)
(.stop 319 t12592 t12928))
(.right false 364375000000000000000000000
(.stop 319 t12593 t12927)
(.stop 319 t12593 t12928)))
(.left false 984375000000000000000000000
(.right false 364375000000000000000000000
(.stop 319 t12567 t12927)
(.stop 319 t12567 t12928))
(.right false 364375000000000000000000000
(.stop 319 t12568 t12927)
(.stop 319 t12568 t12928)))))
(.left false 968750000000000000000000000
(.left true 968002014160156250000000000
(.left false 953125000000000000000000000
(.right false 364375000000000000000000000
(.stop 255 t12558 t12927)
(.stop 255 t12558 t12928))
(.right false 364375000000000000000000000
(.stop 319 t12559 t12927)
(.stop 319 t12559 t12928)))
(.left false 953125000000000000000000000
(.stop 255 t12938 t12284)
(.stop 319 t12939 t12284)))
(.left true 968002014160156250000000000
(.left false 984375000000000000000000000
(.right false 364375000000000000000000000
(.stop 319 t12563 t12927)
(.stop 319 t12563 t12928))
(.right false 364375000000000000000000000
(.stop 319 t12564 t12927)
(.stop 319 t12564 t12928)))
(.left false 984375000000000000000000000
(.stop 319 t12565 t12284)
(.stop 359 t12566 t12284)))))
(.left true 935103759765625000000000000
(.right true 102812500000000000000000000
(.left false 968750000000000000000000000
(.stop 191 t12905 t12723)
(.stop 255 t12907 t12723))
(.stop 255 t12940 t12724))
(.right true 102812500000000000000000000
(.left false 968750000000000000000000000
(.stop 159 t12906 t12723)
(.stop 191 t12908 t12723))
(.stop 159 t12941 t12724)))))))
(.left true 871118164062500000000000000
(.left false 937500000000000000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.right false 463750000000000000000000000
(.left false 906250000000000000000000000
(.stop 319 t12530 t12885)
(.stop 319 t12531 t12885))
(.left false 906250000000000000000000000
(.stop 319 t12530 t12886)
(.stop 319 t12531 t12886)))
(.left false 906250000000000000000000000
(.right false 463750000000000000000000000
(.left true 840030822753906250000000000
(.stop 255 t12575 t12885)
(.stop 359 t12577 t12885))
(.left true 840030822753906250000000000
(.stop 255 t12575 t12886)
(.stop 359 t12577 t12886)))
(.right false 463750000000000000000000000
(.left true 840030822753906250000000000
(.stop 319 t12578 t12885)
(.left false 921875000000000000000000000
(.stop 319 t12923 t12885)
(.stop 319 t12924 t12885)))
(.left true 840030822753906250000000000
(.stop 319 t12578 t12886)
(.left false 921875000000000000000000000
(.stop 319 t12923 t12886)
(.stop 319 t12924 t12886))))))
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.left true 809547119140625000000000000
(.left false 906250000000000000000000000
(.stop 191 t12530 t12771)
(.stop 255 t12531 t12771))
(.left false 906250000000000000000000000
(.stop 255 t12532 t12771)
(.stop 255 t12533 t12771)))
(.left true 809547119140625000000000000
(.left false 906250000000000000000000000
(.stop 159 t12530 t12769)
(.stop 191 t12531 t12769))
(.stop 319 t12902 t12769)))
(.left true 809547119140625000000000000
(.right true 102812500000000000000000000
(.left false 906250000000000000000000000
(.stop 255 t12530 t12798)
(.stop 255 t12531 t12798))
(.left false 906250000000000000000000000
(.stop 191 t12530 t12770)
(.stop 191 t12531 t12770)))
(.right true 102812500000000000000000000
(.left false 906250000000000000000000000
(.stop 255 t12532 t12798)
(.stop 255 t12533 t12798))
(.stop 319 t12902 t12770)))))
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.right false 463750000000000000000000000
(.left false 968750000000000000000000000
(.stop 319 t12548 t12885)
(.stop 319 t12549 t12885))
(.left false 968750000000000000000000000
(.stop 319 t12548 t12886)
(.stop 319 t12549 t12886)))
(.left false 968750000000000000000000000
(.right false 463750000000000000000000000
(.left true 840030822753906250000000000
(.stop 319 t12586 t12885)
(.left false 953125000000000000000000000
(.stop 319 t12925 t12885)
(.stop 319 t12926 t12885)))
(.left true 840030822753906250000000000
(.stop 319 t12586 t12886)
(.left false 953125000000000000000000000
(.stop 319 t12925 t12886)
(.stop 319 t12926 t12886))))
(.right false 463750000000000000000000000
(.left true 840030822753906250000000000
(.stop 319 t12554 t12885)
(.left false 984375000000000000000000000
(.stop 319 t12942 t12885)
(.stop 319 t12943 t12885)))
(.left true 840030822753906250000000000
(.stop 319 t12554 t12886)
(.left false 984375000000000000000000000
(.stop 319 t12942 t12886)
(.stop 319 t12943 t12886))))))
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.left true 809547119140625000000000000
(.left false 968750000000000000000000000
(.stop 255 t12548 t12771)
(.stop 191 t12549 t12771))
(.left false 968750000000000000000000000
(.stop 255 t12550 t12771)
(.stop 255 t12553 t12771)))
(.left true 809547119140625000000000000
(.stop 359 t12913 t12769)
(.stop 319 t12929 t12769)))
(.left true 809547119140625000000000000
(.right true 102812500000000000000000000
(.left false 968750000000000000000000000
(.stop 255 t12548 t12798)
(.stop 255 t12549 t12798))
(.stop 319 t12913 t12770))
(.right true 102812500000000000000000000
(.left false 968750000000000000000000000
(.stop 255 t12550 t12798)
(.stop 255 t12553 t12798))
(.stop 319 t12929 t12770))))))
(.left false 937500000000000000000000000
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.left false 906250000000000000000000000
(.right false 463750000000000000000000000
(.left true 902809143066406250000000000
(.left false 890625000000000000000000000
(.stop 255 t12932 t12885)
(.stop 319 t12933 t12885))
(.left false 890625000000000000000000000
(.stop 255 t12934 t12885)
(.stop 319 t12935 t12885)))
(.left true 902809143066406250000000000
(.left false 890625000000000000000000000
(.stop 319 t12932 t12886)
(.stop 319 t12933 t12886))
(.left false 890625000000000000000000000
(.stop 255 t12934 t12886)
(.stop 319 t12935 t12886))))
(.right false 463750000000000000000000000
(.left true 902809143066406250000000000
(.left false 921875000000000000000000000
(.stop 359 t12621 t12885)
(.stop 359 t12622 t12885))
(.left false 921875000000000000000000000
(.stop 319 t12623 t12885)
(.stop 359 t12624 t12885)))
(.left true 902809143066406250000000000
(.left false 921875000000000000000000000
(.stop 359 t12621 t12886)
(.stop 359 t12622 t12886))
(.left false 921875000000000000000000000
(.stop 319 t12623 t12886)
(.stop 359 t12624 t12886)))))
(.left false 906250000000000000000000000
(.right false 463750000000000000000000000
(.left true 968002014160156250000000000
(.stop 359 t12582 t12885)
(.stop 255 t12583 t12885))
(.left true 968002014160156250000000000
(.stop 359 t12582 t12886)
(.stop 255 t12583 t12886)))
(.right false 463750000000000000000000000
(.left true 968002014160156250000000000
(.left false 921875000000000000000000000
(.stop 319 t12936 t12885)
(.stop 319 t12937 t12885))
(.stop 359 t12543 t12885))
(.left true 968002014160156250000000000
(.left false 921875000000000000000000000
(.stop 319 t12936 t12886)
(.stop 319 t12937 t12886))
(.stop 359 t12543 t12886)))))
(.right false 463750000000000000000000000
(.left true 935103759765625000000000000
(.right true 102812500000000000000000000
(.left false 906250000000000000000000000
(.stop 191 t12538 t12771)
(.stop 191 t12544 t12771))
(.stop 191 t12911 t12769))
(.left false 906250000000000000000000000
(.stop 255 t12541 t12742)
(.right true 102812500000000000000000000
(.stop 159 t12547 t12771)
(.stop 127 t12547 t12769))))
(.left true 935103759765625000000000000
(.left false 906250000000000000000000000
(.right true 102812500000000000000000000
(.stop 191 t12538 t12798)
(.stop 159 t12538 t12770))
(.right true 102812500000000000000000000
(.stop 255 t12544 t12798)
(.stop 159 t12544 t12770)))
(.left false 906250000000000000000000000
(.stop 255 t12541 t12743)
(.right true 102812500000000000000000000
(.stop 159 t12547 t12798)
(.stop 127 t12547 t12770))))))
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.left false 968750000000000000000000000
(.right false 463750000000000000000000000
(.left true 902809143066406250000000000
(.left false 953125000000000000000000000
(.right true 60312500000000000000000000
(.stop 319 t12619 t12944)
(.stop 255 t12619 t12945))
(.right true 60312500000000000000000000
(.stop 319 t12620 t12944)
(.stop 255 t12620 t12945)))
(.left false 953125000000000000000000000
(.right true 60312500000000000000000000
(.stop 319 t12590 t12944)
(.stop 255 t12590 t12945))
(.right true 60312500000000000000000000
(.stop 319 t12591 t12944)
(.stop 255 t12591 t12945))))
(.left true 902809143066406250000000000
(.left false 953125000000000000000000000
(.right true 60312500000000000000000000
(.stop 319 t12619 t12946)
(.stop 255 t12619 t12947))
(.right true 60312500000000000000000000
(.stop 319 t12620 t12946)
(.stop 255 t12620 t12947)))
(.left false 953125000000000000000000000
(.stop 359 t12590 t12886)
(.right true 60312500000000000000000000
(.stop 319 t12591 t12946)
(.stop 255 t12591 t12947)))))
(.right false 463750000000000000000000000
(.left true 902809143066406250000000000
(.left false 984375000000000000000000000
(.right true 60312500000000000000000000
(.stop 319 t12592 t12944)
(.stop 255 t12592 t12945))
(.right true 60312500000000000000000000
(.stop 319 t12593 t12944)
(.stop 255 t12593 t12945)))
(.left false 984375000000000000000000000
(.right true 60312500000000000000000000
(.stop 319 t12567 t12944)
(.stop 255 t12567 t12945))
(.right true 60312500000000000000000000
(.stop 319 t12568 t12944)
(.stop 255 t12568 t12945))))
(.left true 902809143066406250000000000
(.left false 984375000000000000000000000
(.right true 60312500000000000000000000
(.stop 319 t12592 t12946)
(.stop 255 t12592 t12947))
(.stop 359 t12593 t12886))
(.left false 984375000000000000000000000
(.right true 60312500000000000000000000
(.stop 319 t12567 t12946)
(.stop 255 t12567 t12947))
(.right true 60312500000000000000000000
(.stop 319 t12568 t12946)
(.stop 255 t12568 t12947))))))
(.left false 968750000000000000000000000
(.right false 463750000000000000000000000
(.left true 968002014160156250000000000
(.left false 953125000000000000000000000
(.stop 359 t12558 t12885)
(.right true 60312500000000000000000000
(.stop 319 t12559 t12944)
(.stop 255 t12559 t12945)))
(.left false 953125000000000000000000000
(.stop 255 t12938 t12885)
(.stop 319 t12939 t12885)))
(.left true 968002014160156250000000000
(.left false 953125000000000000000000000
(.stop 359 t12558 t12886)
(.stop 359 t12559 t12886))
(.left false 953125000000000000000000000
(.stop 255 t12938 t12886)
(.stop 319 t12939 t12886))))
(.right false 463750000000000000000000000
(.left true 968002014160156250000000000
(.left false 984375000000000000000000000
(.right true 60312500000000000000000000
(.stop 319 t12563 t12944)
(.stop 255 t12563 t12945))
(.right true 60312500000000000000000000
(.stop 319 t12564 t12944)
(.stop 255 t12564 t12945)))
(.left false 984375000000000000000000000
(.stop 319 t12565 t12885)
(.stop 359 t12566 t12885)))
(.left true 968002014160156250000000000
(.left false 984375000000000000000000000
(.stop 359 t12563 t12886)
(.stop 359 t12564 t12886))
(.left false 984375000000000000000000000
(.stop 319 t12565 t12886)
(.stop 319 t12566 t12886))))))
(.right false 463750000000000000000000000
(.left true 935103759765625000000000000
(.right true 102812500000000000000000000
(.left false 968750000000000000000000000
(.stop 255 t12905 t12771)
(.stop 255 t12907 t12771))
(.stop 255 t12940 t12769))
(.left false 968750000000000000000000000
(.right true 102812500000000000000000000
(.stop 159 t12906 t12771)
(.stop 127 t12906 t12769))
(.right true 102812500000000000000000000
(.stop 191 t12908 t12771)
(.stop 127 t12908 t12769))))
(.left true 935103759765625000000000000
(.right true 102812500000000000000000000
(.left false 968750000000000000000000000
(.stop 255 t12905 t12798)
(.stop 255 t12907 t12798))
(.stop 255 t12940 t12770))
(.left false 968750000000000000000000000
(.right true 102812500000000000000000000
(.stop 191 t12906 t12798)
(.stop 127 t12906 t12770))
(.right true 102812500000000000000000000
(.stop 191 t12908 t12798)
(.stop 127 t12908 t12770)))))))))
(.right false 397500000000000000000000000
(.left false 937500000000000000000000000
(.left true 1141547851562500000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 1070318603515625000000000000
(.left false 906250000000000000000000000
(.stop 191 t12594 t12282)
(.stop 319 t12596 t12282))
(.stop 255 t12920 t12282))
(.left true 1070318603515625000000000000
(.left false 906250000000000000000000000
(.stop 127 t12594 t12283)
(.stop 127 t12596 t12283))
(.stop 95 t12920 t12283)))
(.right true 76250000000000000000000000
(.left true 1070318603515625000000000000
(.left false 906250000000000000000000000
(.stop 191 t12594 t12284)
(.stop 319 t12596 t12284))
(.stop 255 t12920 t12284))
(.left true 1070318603515625000000000000
(.left false 906250000000000000000000000
(.stop 127 t12594 t12285)
(.stop 127 t12596 t12285))
(.stop 127 t12920 t12285))))
(.right false 331250000000000000000000000
(.left true 1215191650390625000000000000
(.stop 127 t12631 t12280)
(.stop 95 t12632 t12280))
(.left true 1215191650390625000000000000
(.stop 127 t12631 t12281)
(.stop 95 t12632 t12281))))
(.left true 1141547851562500000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 1070318603515625000000000000
(.left false 968750000000000000000000000
(.left true 1035609436035156250000000000
(.stop 255 t12607 t12282)
(.stop 159 t12608 t12282))
(.left true 1035609436035156250000000000
(.left false 984375000000000000000000000
(.stop 255 t12609 t12282)
(.stop 255 t12610 t12282))
(.stop 191 t12604 t12282)))
(.left false 968750000000000000000000000
(.stop 159 t12602 t12282)
(.stop 159 t12606 t12282)))
(.left false 968750000000000000000000000
(.left true 1070318603515625000000000000
(.stop 159 t12601 t12283)
(.stop 95 t12602 t12283))
(.left true 1070318603515625000000000000
(.stop 159 t12605 t12283)
(.stop 95 t12606 t12283))))
(.right true 76250000000000000000000000
(.left true 1070318603515625000000000000
(.left false 968750000000000000000000000
(.left true 1035609436035156250000000000
(.stop 255 t12607 t12284)
(.stop 159 t12608 t12284))
(.left true 1035609436035156250000000000
(.stop 359 t12603 t12284)
(.stop 255 t12604 t12284)))
(.left false 968750000000000000000000000
(.stop 159 t12602 t12284)
(.stop 159 t12606 t12284)))
(.left true 1070318603515625000000000000
(.left false 968750000000000000000000000
(.stop 159 t12601 t12285)
(.stop 159 t12605 t12285))
(.stop 159 t12948 t12285))))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t12611 t12282)
(.stop 127 t12612 t12282))
(.stop 127 t12919 t12283))
(.left false 968750000000000000000000000
(.left true 1215191650390625000000000000
(.stop 127 t12633 t12281)
(.stop 95 t12634 t12281))
(.right true 76250000000000000000000000
(.stop 127 t12612 t12284)
(.stop 95 t12612 t12285))))))
(.left false 937500000000000000000000000
(.left true 1141547851562500000000000000
(.right true 76250000000000000000000000
(.left true 1070318603515625000000000000
(.left false 906250000000000000000000000
(.right false 463750000000000000000000000
(.stop 255 t12594 t12885)
(.stop 255 t12594 t12886))
(.right false 463750000000000000000000000
(.stop 319 t12596 t12885)
(.stop 359 t12596 t12886)))
(.left false 906250000000000000000000000
(.stop 127 t12595 t12290)
(.stop 159 t12597 t12290)))
(.left true 1070318603515625000000000000
(.right false 463750000000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t12594 t12742)
(.stop 127 t12596 t12742))
(.left false 906250000000000000000000000
(.stop 127 t12594 t12743)
(.stop 159 t12596 t12743)))
(.stop 159 t12920 t12291)))
(.left true 1215191650390625000000000000
(.left false 906250000000000000000000000
(.stop 127 t12949 t12286)
(.stop 127 t12950 t12286))
(.stop 95 t12632 t12286)))
(.left true 1141547851562500000000000000
(.right true 76250000000000000000000000
(.left true 1070318603515625000000000000
(.left false 968750000000000000000000000
(.right false 463750000000000000000000000
(.left true 1035609436035156250000000000
(.stop 255 t12607 t12885)
(.stop 191 t12608 t12885))
(.left true 1035609436035156250000000000
(.stop 255 t12607 t12886)
(.stop 191 t12608 t12886)))
(.right false 463750000000000000000000000
(.left true 1035609436035156250000000000
(.stop 319 t12603 t12885)
(.stop 255 t12604 t12885))
(.left true 1035609436035156250000000000
(.stop 319 t12603 t12886)
(.stop 255 t12604 t12886))))
(.left false 968750000000000000000000000
(.stop 255 t12602 t12290)
(.stop 319 t12606 t12290)))
(.left true 1070318603515625000000000000
(.right false 463750000000000000000000000
(.left false 968750000000000000000000000
(.stop 159 t12601 t12742)
(.stop 159 t12605 t12742))
(.left false 968750000000000000000000000
(.stop 159 t12601 t12743)
(.stop 159 t12605 t12743)))
(.left false 968750000000000000000000000
(.stop 127 t12602 t12291)
(.stop 159 t12606 t12291))))
(.left false 968750000000000000000000000
(.left true 1215191650390625000000000000
(.right true 76250000000000000000000000
(.stop 127 t12633 t12290)
(.stop 95 t12633 t12291))
(.stop 95 t12634 t12286))
(.right true 76250000000000000000000000
(.stop 191 t12612 t12290)
(.stop 127 t12612 t12291))))))))))))
(.left false 750000000000000000000000000
(.left true 2836562500000000000000000000
(.left true 1986640625000000000000000000
(.left false 625000000000000000000000000
(.left true 1619628906250000000000000000
(.right false 265000000000000000000000000
(.stop 47 t12951 t12688)
(.stop 47 t12951 t12694))
(.stop 31 t12639 t12750))
(.left true 1619628906250000000000000000
(.right false 265000000000000000000000000
(.left false 687500000000000000000000000
(.stop 47 t12640 t12688)
(.stop 47 t12641 t12688))
(.left false 687500000000000000000000000
(.stop 47 t12640 t12694)
(.stop 95 t12641 t12694)))
(.stop 47 t12642 t12750)))
(.left false 625000000000000000000000000
(.stop 31 t12643 t12750)
(.left true 2392285156250000000000000000
(.stop 23 t12952 t12750)
(.stop 23 t12953 t12750))))
(.left true 3841015625000000000000000000
(.left false 625000000000000000000000000
(.stop 23 t12645 t12750)
(.stop 23 t12646 t12750))
(.left false 625000000000000000000000000
(.stop 15 t12647 t12750)
(.stop 15 t12648 t12750))))
(.left true 2836562500000000000000000000
(.left true 1986640625000000000000000000
(.left false 875000000000000000000000000
(.left true 1619628906250000000000000000
(.right false 265000000000000000000000000
(.left false 812500000000000000000000000
(.left true 1450610351562500000000000000
(.stop 47 t12954 t12688)
(.stop 47 t12955 t12688))
(.left true 1450610351562500000000000000
(.stop 63 t12651 t12688)
(.stop 47 t12652 t12688)))
(.left false 812500000000000000000000000
(.left true 1450610351562500000000000000
(.stop 63 t12954 t12694)
(.stop 47 t12955 t12694))
(.right false 397500000000000000000000000
(.left true 1450610351562500000000000000
(.stop 63 t12651 t12279)
(.stop 47 t12652 t12279))
(.left true 1450610351562500000000000000
(.stop 63 t12651 t12286)
(.stop 47 t12652 t12286)))))
(.right false 265000000000000000000000000
(.stop 47 t12653 t12688)
(.stop 47 t12653 t12694)))
(.left true 1619628906250000000000000000
(.right false 265000000000000000000000000
(.left false 937500000000000000000000000
(.left true 1450610351562500000000000000
(.right false 132500000000000000000000000
(.stop 63 t12654 t12670)
(.stop 63 t12654 t12671))
(.stop 47 t12655 t12688))
(.left true 1450610351562500000000000000
(.right false 132500000000000000000000000
(.stop 95 t12656 t12670)
(.stop 127 t12656 t12671))
(.stop 47 t12657 t12688)))
(.left false 937500000000000000000000000
(.right false 397500000000000000000000000
(.left true 1450610351562500000000000000
(.stop 63 t12654 t12279)
(.stop 47 t12655 t12279))
(.left true 1450610351562500000000000000
(.stop 63 t12654 t12286)
(.stop 47 t12655 t12286)))
(.right false 397500000000000000000000000
(.left true 1450610351562500000000000000
(.stop 95 t12656 t12279)
(.stop 47 t12657 t12279))
(.left true 1450610351562500000000000000
(.stop 95 t12656 t12286)
(.stop 47 t12657 t12286)))))
(.right false 265000000000000000000000000
(.left false 937500000000000000000000000
(.stop 47 t12658 t12688)
(.stop 47 t12659 t12688))
(.left false 937500000000000000000000000
(.stop 47 t12658 t12694)
(.stop 47 t12659 t12694)))))
(.left false 875000000000000000000000000
(.left true 2392285156250000000000000000
(.stop 31 t12660 t12750)
(.stop 23 t12661 t12750))
(.left true 2392285156250000000000000000
(.stop 47 t12662 t12750)
(.stop 23 t12663 t12750))))
(.left false 875000000000000000000000000
(.left true 3841015625000000000000000000
(.stop 23 t12664 t12750)
(.stop 23 t12665 t12750))
(.left true 3841015625000000000000000000
(.left true 3319472656250000000000000000
(.stop 23 t12666 t12750)
(.stop 15 t12667 t12750))
(.left true 4401191406250000000000000000
(.stop 15 t12668 t12750)
(.stop 15 t12669 t12750))))))))

theorem tree00_ok : Route.test 92 359 60993174665737 tree00 x0 y0 = true := by
  decide +kernel

theorem proved (h : row ∈ pairs) : Packed.Proved (valid_wide row.band) (valid_narrow row.band)
    (pairForm row h) 92 359 row.intermediate := by
  intro i j hi hj
  cases i <;> cases j
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y0_ok tree00_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y1_ok tree01_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y0_ok tree10_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y1_ok tree11_ok

end Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R028
