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
import Subthree.Sides.Part177
import Subthree.Sides.Part178
import Subthree.Sides.Part179
import Subthree.Sides.Part180
import Subthree.Sides.Part181
import Subthree.Sides.Part182
import Subthree.Sides.Part184
import Subthree.Sides.Part188
import Subthree.Sides.Part189
import Subthree.Sides.Part190

/-! All 3857 leaves for one intermediate bound. -/
noncomputable section
namespace Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R031
open Curve Tables Kernel

set_option maxHeartbeats 1500000000
set_option maxRecDepth 100000

def row : PairRow := ⟨.b1,13,5,0,86735602,61034758472522⟩
theorem member : row ∈ pairs := by decide +kernel
def gx : Grid := ⟨260,92,0,0⟩
def gy : Grid := ⟨100,92,0,0⟩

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
def t13833 : Card gy true := ⟨Group177.side13833,Group177.side13833_sound⟩
def t12254 : Card gx false := ⟨Group152.side12254,Group152.side12254_sound⟩
def t13898 : Card gy true := ⟨Group179.side13898,Group179.side13898_sound⟩
def t13837 : Card gy true := ⟨Group178.side13837,Group178.side13837_sound⟩
def t12257 : Card gx false := ⟨Group152.side12257,Group152.side12257_sound⟩
def t13838 : Card gy true := ⟨Group178.side13838,Group178.side13838_sound⟩
def t12259 : Card gx false := ⟨Group152.side12259,Group152.side12259_sound⟩
def t12260 : Card gx false := ⟨Group152.side12260,Group152.side12260_sound⟩
def t13835 : Card gy true := ⟨Group178.side13835,Group178.side13835_sound⟩
def t12262 : Card gx false := ⟨Group152.side12262,Group152.side12262_sound⟩
def t13836 : Card gy true := ⟨Group178.side13836,Group178.side13836_sound⟩
def t12264 : Card gx false := ⟨Group152.side12264,Group152.side12264_sound⟩
def t13846 : Card gy true := ⟨Group178.side13846,Group178.side13846_sound⟩
def t13847 : Card gy true := ⟨Group178.side13847,Group178.side13847_sound⟩
def t14115 : Card gy true := ⟨Group181.side14115,Group181.side14115_sound⟩
def t13848 : Card gy true := ⟨Group178.side13848,Group178.side13848_sound⟩
def t14114 : Card gy true := ⟨Group181.side14114,Group181.side14114_sound⟩
def t13854 : Card gy true := ⟨Group178.side13854,Group178.side13854_sound⟩
def t12271 : Card gx false := ⟨Group152.side12271,Group152.side12271_sound⟩
def t13858 : Card gy true := ⟨Group178.side13858,Group178.side13858_sound⟩
def t12273 : Card gx false := ⟨Group152.side12273,Group152.side12273_sound⟩
def t13856 : Card gy true := ⟨Group178.side13856,Group178.side13856_sound⟩
def t13857 : Card gy true := ⟨Group178.side13857,Group178.side13857_sound⟩
def t13859 : Card gy true := ⟨Group178.side13859,Group178.side13859_sound⟩
def t13860 : Card gy true := ⟨Group178.side13860,Group178.side13860_sound⟩
def t14132 : Card gy true := ⟨Group181.side14132,Group181.side14132_sound⟩
def t13863 : Card gy true := ⟨Group178.side13863,Group178.side13863_sound⟩
def t13864 : Card gy true := ⟨Group178.side13864,Group178.side13864_sound⟩
def t13865 : Card gy true := ⟨Group178.side13865,Group178.side13865_sound⟩
def t13866 : Card gy true := ⟨Group178.side13866,Group178.side13866_sound⟩
def t13869 : Card gy true := ⟨Group178.side13869,Group178.side13869_sound⟩
def t13870 : Card gy true := ⟨Group178.side13870,Group178.side13870_sound⟩
def t13877 : Card gy true := ⟨Group178.side13877,Group178.side13877_sound⟩
def t12287 : Card gx false := ⟨Group152.side12287,Group152.side12287_sound⟩
def t12288 : Card gx false := ⟨Group152.side12288,Group152.side12288_sound⟩
def t12289 : Card gx false := ⟨Group152.side12289,Group152.side12289_sound⟩
def t12292 : Card gx false := ⟨Group152.side12292,Group152.side12292_sound⟩
def t12293 : Card gx false := ⟨Group152.side12293,Group152.side12293_sound⟩
def t13878 : Card gy true := ⟨Group178.side13878,Group178.side13878_sound⟩
def t13879 : Card gy true := ⟨Group178.side13879,Group178.side13879_sound⟩
def t12294 : Card gx false := ⟨Group152.side12294,Group152.side12294_sound⟩
def t12295 : Card gx false := ⟨Group152.side12295,Group152.side12295_sound⟩
def t12296 : Card gx false := ⟨Group152.side12296,Group152.side12296_sound⟩
def t12297 : Card gx false := ⟨Group152.side12297,Group152.side12297_sound⟩
def t12298 : Card gx false := ⟨Group152.side12298,Group152.side12298_sound⟩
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
def t13913 : Card gy true := ⟨Group179.side13913,Group179.side13913_sound⟩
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
def t13927 : Card gy true := ⟨Group179.side13927,Group179.side13927_sound⟩
def t13928 : Card gy true := ⟨Group179.side13928,Group179.side13928_sound⟩
def t13844 : Card gy true := ⟨Group178.side13844,Group178.side13844_sound⟩
def t13845 : Card gy true := ⟨Group178.side13845,Group178.side13845_sound⟩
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
def t13970 : Card gy true := ⟨Group179.side13970,Group179.side13970_sound⟩
def t13971 : Card gy true := ⟨Group179.side13971,Group179.side13971_sound⟩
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
def t12412 : Card gx false := ⟨Group154.side12412,Group154.side12412_sound⟩
def t12413 : Card gx false := ⟨Group154.side12413,Group154.side12413_sound⟩
def t14040 : Card gy true := ⟨Group180.side14040,Group180.side14040_sound⟩
def t14041 : Card gy true := ⟨Group180.side14041,Group180.side14041_sound⟩
def t12410 : Card gx false := ⟨Group154.side12410,Group154.side12410_sound⟩
def t12411 : Card gx false := ⟨Group154.side12411,Group154.side12411_sound⟩
def t12416 : Card gx false := ⟨Group154.side12416,Group154.side12416_sound⟩
def t12417 : Card gx false := ⟨Group154.side12417,Group154.side12417_sound⟩
def t12418 : Card gx false := ⟨Group154.side12418,Group154.side12418_sound⟩
def t12419 : Card gx false := ⟨Group154.side12419,Group154.side12419_sound⟩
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
def t14021 : Card gy true := ⟨Group180.side14021,Group180.side14021_sound⟩
def t14023 : Card gy true := ⟨Group180.side14023,Group180.side14023_sound⟩
def t12439 : Card gx false := ⟨Group154.side12439,Group154.side12439_sound⟩
def t12440 : Card gx false := ⟨Group154.side12440,Group154.side12440_sound⟩
def t12441 : Card gx false := ⟨Group154.side12441,Group154.side12441_sound⟩
def t12442 : Card gx false := ⟨Group154.side12442,Group154.side12442_sound⟩
def t12443 : Card gx false := ⟨Group154.side12443,Group154.side12443_sound⟩
def t12444 : Card gx false := ⟨Group154.side12444,Group154.side12444_sound⟩
def t12445 : Card gx false := ⟨Group154.side12445,Group154.side12445_sound⟩
def t12446 : Card gx false := ⟨Group154.side12446,Group154.side12446_sound⟩
def t14031 : Card gy true := ⟨Group180.side14031,Group180.side14031_sound⟩
def t14032 : Card gy true := ⟨Group180.side14032,Group180.side14032_sound⟩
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
def t14042 : Card gy true := ⟨Group180.side14042,Group180.side14042_sound⟩
def t14043 : Card gy true := ⟨Group180.side14043,Group180.side14043_sound⟩
def t14052 : Card gy true := ⟨Group181.side14052,Group181.side14052_sound⟩
def t14053 : Card gy true := ⟨Group181.side14053,Group181.side14053_sound⟩
def t12468 : Card gx false := ⟨Group155.side12468,Group155.side12468_sound⟩
def t12469 : Card gx false := ⟨Group155.side12469,Group155.side12469_sound⟩
def t14062 : Card gy true := ⟨Group181.side14062,Group181.side14062_sound⟩
def t14063 : Card gy true := ⟨Group181.side14063,Group181.side14063_sound⟩
def t12478 : Card gx false := ⟨Group155.side12478,Group155.side12478_sound⟩
def t12479 : Card gx false := ⟨Group155.side12479,Group155.side12479_sound⟩
def t12500 : Card gx false := ⟨Group155.side12500,Group155.side12500_sound⟩
def t12501 : Card gx false := ⟨Group155.side12501,Group155.side12501_sound⟩
def t12502 : Card gx false := ⟨Group155.side12502,Group155.side12502_sound⟩
def t12483 : Card gx false := ⟨Group155.side12483,Group155.side12483_sound⟩
def t12484 : Card gx false := ⟨Group155.side12484,Group155.side12484_sound⟩
def t12485 : Card gx false := ⟨Group155.side12485,Group155.side12485_sound⟩
def t12486 : Card gx false := ⟨Group155.side12486,Group155.side12486_sound⟩
def t12487 : Card gx false := ⟨Group155.side12487,Group155.side12487_sound⟩
def t14577 : Card gy true := ⟨Group188.side14577,Group188.side14577_sound⟩
def t14578 : Card gy true := ⟨Group188.side14578,Group188.side14578_sound⟩
def t12490 : Card gx false := ⟨Group155.side12490,Group155.side12490_sound⟩
def t12491 : Card gx false := ⟨Group155.side12491,Group155.side12491_sound⟩
def t12492 : Card gx false := ⟨Group155.side12492,Group155.side12492_sound⟩
def t12493 : Card gx false := ⟨Group155.side12493,Group155.side12493_sound⟩
def t12494 : Card gx false := ⟨Group155.side12494,Group155.side12494_sound⟩
def t12495 : Card gx false := ⟨Group155.side12495,Group155.side12495_sound⟩
def t14579 : Card gy true := ⟨Group188.side14579,Group188.side14579_sound⟩
def t14580 : Card gy true := ⟨Group188.side14580,Group188.side14580_sound⟩
def t12498 : Card gx false := ⟨Group155.side12498,Group155.side12498_sound⟩
def t12499 : Card gx false := ⟨Group155.side12499,Group155.side12499_sound⟩
def t14581 : Card gy true := ⟨Group188.side14581,Group188.side14581_sound⟩
def t14582 : Card gy true := ⟨Group188.side14582,Group188.side14582_sound⟩
def t12481 : Card gx false := ⟨Group155.side12481,Group155.side12481_sound⟩
def t12482 : Card gx false := ⟨Group155.side12482,Group155.side12482_sound⟩
def t12503 : Card gx false := ⟨Group155.side12503,Group155.side12503_sound⟩
def t12504 : Card gx false := ⟨Group155.side12504,Group155.side12504_sound⟩
def t14583 : Card gy true := ⟨Group188.side14583,Group188.side14583_sound⟩
def t14584 : Card gy true := ⟨Group188.side14584,Group188.side14584_sound⟩
def t14585 : Card gy true := ⟨Group188.side14585,Group188.side14585_sound⟩
def t14586 : Card gy true := ⟨Group188.side14586,Group188.side14586_sound⟩
def t14587 : Card gy true := ⟨Group188.side14587,Group188.side14587_sound⟩
def t14588 : Card gy true := ⟨Group188.side14588,Group188.side14588_sound⟩
def t14589 : Card gy true := ⟨Group188.side14589,Group188.side14589_sound⟩
def t14590 : Card gy true := ⟨Group188.side14590,Group188.side14590_sound⟩
def t14591 : Card gy true := ⟨Group189.side14591,Group189.side14591_sound⟩
def t14592 : Card gy true := ⟨Group189.side14592,Group189.side14592_sound⟩
def t14593 : Card gy true := ⟨Group189.side14593,Group189.side14593_sound⟩
def t14594 : Card gy true := ⟨Group189.side14594,Group189.side14594_sound⟩
def t12509 : Card gx false := ⟨Group155.side12509,Group155.side12509_sound⟩
def t12510 : Card gx false := ⟨Group155.side12510,Group155.side12510_sound⟩
def t12511 : Card gx false := ⟨Group155.side12511,Group155.side12511_sound⟩
def t12512 : Card gx false := ⟨Group156.side12512,Group156.side12512_sound⟩
def t12521 : Card gx false := ⟨Group156.side12521,Group156.side12521_sound⟩
def t12522 : Card gx false := ⟨Group156.side12522,Group156.side12522_sound⟩
def t12523 : Card gx false := ⟨Group156.side12523,Group156.side12523_sound⟩
def t12524 : Card gx false := ⟨Group156.side12524,Group156.side12524_sound⟩
def t12525 : Card gx false := ⟨Group156.side12525,Group156.side12525_sound⟩
def t12526 : Card gx false := ⟨Group156.side12526,Group156.side12526_sound⟩
def t12527 : Card gx false := ⟨Group156.side12527,Group156.side12527_sound⟩
def t12528 : Card gx false := ⟨Group156.side12528,Group156.side12528_sound⟩
def t12529 : Card gx false := ⟨Group156.side12529,Group156.side12529_sound⟩
def t14595 : Card gx false := ⟨Group189.side14595,Group189.side14595_sound⟩
def t14596 : Card gx false := ⟨Group189.side14596,Group189.side14596_sound⟩
def t14597 : Card gx false := ⟨Group189.side14597,Group189.side14597_sound⟩
def t14598 : Card gx false := ⟨Group189.side14598,Group189.side14598_sound⟩
def t12901 : Card gx false := ⟨Group162.side12901,Group162.side12901_sound⟩
def t12532 : Card gx false := ⟨Group156.side12532,Group156.side12532_sound⟩
def t12578 : Card gx false := ⟨Group157.side12578,Group157.side12578_sound⟩
def t12579 : Card gx false := ⟨Group157.side12579,Group157.side12579_sound⟩
def t12530 : Card gx false := ⟨Group156.side12530,Group156.side12530_sound⟩
def t12531 : Card gx false := ⟨Group156.side12531,Group156.side12531_sound⟩
def t14599 : Card gy true := ⟨Group189.side14599,Group189.side14599_sound⟩
def t14600 : Card gy true := ⟨Group189.side14600,Group189.side14600_sound⟩
def t14601 : Card gy true := ⟨Group189.side14601,Group189.side14601_sound⟩
def t12533 : Card gx false := ⟨Group156.side12533,Group156.side12533_sound⟩
def t14602 : Card gy true := ⟨Group189.side14602,Group189.side14602_sound⟩
def t14603 : Card gy true := ⟨Group189.side14603,Group189.side14603_sound⟩
def t12538 : Card gx false := ⟨Group156.side12538,Group156.side12538_sound⟩
def t12539 : Card gx false := ⟨Group156.side12539,Group156.side12539_sound⟩
def t12540 : Card gx false := ⟨Group156.side12540,Group156.side12540_sound⟩
def t12541 : Card gx false := ⟨Group156.side12541,Group156.side12541_sound⟩
def t12542 : Card gx false := ⟨Group156.side12542,Group156.side12542_sound⟩
def t12543 : Card gx false := ⟨Group156.side12543,Group156.side12543_sound⟩
def t12544 : Card gx false := ⟨Group156.side12544,Group156.side12544_sound⟩
def t12547 : Card gx false := ⟨Group156.side12547,Group156.side12547_sound⟩
def t12548 : Card gx false := ⟨Group156.side12548,Group156.side12548_sound⟩
def t12549 : Card gx false := ⟨Group156.side12549,Group156.side12549_sound⟩
def t12550 : Card gx false := ⟨Group156.side12550,Group156.side12550_sound⟩
def t14604 : Card gy true := ⟨Group189.side14604,Group189.side14604_sound⟩
def t14605 : Card gy true := ⟨Group189.side14605,Group189.side14605_sound⟩
def t12553 : Card gx false := ⟨Group156.side12553,Group156.side12553_sound⟩
def t14606 : Card gy true := ⟨Group189.side14606,Group189.side14606_sound⟩
def t12586 : Card gx false := ⟨Group157.side12586,Group157.side12586_sound⟩
def t12587 : Card gx false := ⟨Group157.side12587,Group157.side12587_sound⟩
def t12554 : Card gx false := ⟨Group156.side12554,Group156.side12554_sound⟩
def t12555 : Card gx false := ⟨Group156.side12555,Group156.side12555_sound⟩
def t12556 : Card gx false := ⟨Group156.side12556,Group156.side12556_sound⟩
def t12590 : Card gx false := ⟨Group157.side12590,Group157.side12590_sound⟩
def t12591 : Card gx false := ⟨Group157.side12591,Group157.side12591_sound⟩
def t12558 : Card gx false := ⟨Group157.side12558,Group157.side12558_sound⟩
def t12559 : Card gx false := ⟨Group157.side12559,Group157.side12559_sound⟩
def t12560 : Card gx false := ⟨Group157.side12560,Group157.side12560_sound⟩
def t12561 : Card gx false := ⟨Group157.side12561,Group157.side12561_sound⟩
def t12562 : Card gx false := ⟨Group157.side12562,Group157.side12562_sound⟩
def t12567 : Card gx false := ⟨Group157.side12567,Group157.side12567_sound⟩
def t12568 : Card gx false := ⟨Group157.side12568,Group157.side12568_sound⟩
def t12563 : Card gx false := ⟨Group157.side12563,Group157.side12563_sound⟩
def t12564 : Card gx false := ⟨Group157.side12564,Group157.side12564_sound⟩
def t12565 : Card gx false := ⟨Group157.side12565,Group157.side12565_sound⟩
def t12566 : Card gx false := ⟨Group157.side12566,Group157.side12566_sound⟩
def t12557 : Card gx false := ⟨Group157.side12557,Group157.side12557_sound⟩
def t12592 : Card gx false := ⟨Group157.side12592,Group157.side12592_sound⟩
def t12593 : Card gx false := ⟨Group157.side12593,Group157.side12593_sound⟩
def t12569 : Card gx false := ⟨Group157.side12569,Group157.side12569_sound⟩
def t12938 : Card gx false := ⟨Group162.side12938,Group162.side12938_sound⟩
def t12939 : Card gx false := ⟨Group162.side12939,Group162.side12939_sound⟩
def t12570 : Card gx false := ⟨Group157.side12570,Group157.side12570_sound⟩
def t12571 : Card gx false := ⟨Group157.side12571,Group157.side12571_sound⟩
def t14607 : Card gy true := ⟨Group189.side14607,Group189.side14607_sound⟩
def t14608 : Card gy true := ⟨Group189.side14608,Group189.side14608_sound⟩
def t12575 : Card gx false := ⟨Group157.side12575,Group157.side12575_sound⟩
def t12577 : Card gx false := ⟨Group157.side12577,Group157.side12577_sound⟩
def t14609 : Card gy true := ⟨Group189.side14609,Group189.side14609_sound⟩
def t14610 : Card gy true := ⟨Group189.side14610,Group189.side14610_sound⟩
def t12582 : Card gx false := ⟨Group157.side12582,Group157.side12582_sound⟩
def t12583 : Card gx false := ⟨Group157.side12583,Group157.side12583_sound⟩
def t12580 : Card gx false := ⟨Group157.side12580,Group157.side12580_sound⟩
def t12581 : Card gx false := ⟨Group157.side12581,Group157.side12581_sound⟩
def t14611 : Card gy true := ⟨Group189.side14611,Group189.side14611_sound⟩
def t14612 : Card gy true := ⟨Group189.side14612,Group189.side14612_sound⟩
def t14613 : Card gy true := ⟨Group189.side14613,Group189.side14613_sound⟩
def t14614 : Card gy true := ⟨Group189.side14614,Group189.side14614_sound⟩
def t12594 : Card gx false := ⟨Group157.side12594,Group157.side12594_sound⟩
def t12596 : Card gx false := ⟨Group158.side12596,Group158.side12596_sound⟩
def t12595 : Card gx false := ⟨Group157.side12595,Group157.side12595_sound⟩
def t12597 : Card gx false := ⟨Group158.side12597,Group158.side12597_sound⟩
def t12598 : Card gx false := ⟨Group158.side12598,Group158.side12598_sound⟩
def t12599 : Card gx false := ⟨Group158.side12599,Group158.side12599_sound⟩
def t12600 : Card gx false := ⟨Group158.side12600,Group158.side12600_sound⟩
def t12601 : Card gx false := ⟨Group158.side12601,Group158.side12601_sound⟩
def t12607 : Card gx false := ⟨Group158.side12607,Group158.side12607_sound⟩
def t12608 : Card gx false := ⟨Group158.side12608,Group158.side12608_sound⟩
def t12602 : Card gx false := ⟨Group158.side12602,Group158.side12602_sound⟩
def t12603 : Card gx false := ⟨Group158.side12603,Group158.side12603_sound⟩
def t12604 : Card gx false := ⟨Group158.side12604,Group158.side12604_sound⟩
def t12605 : Card gx false := ⟨Group158.side12605,Group158.side12605_sound⟩
def t12606 : Card gx false := ⟨Group158.side12606,Group158.side12606_sound⟩
def t12609 : Card gx false := ⟨Group158.side12609,Group158.side12609_sound⟩
def t12610 : Card gx false := ⟨Group158.side12610,Group158.side12610_sound⟩
def t12611 : Card gx false := ⟨Group158.side12611,Group158.side12611_sound⟩
def t12612 : Card gx false := ⟨Group158.side12612,Group158.side12612_sound⟩
def t14615 : Card gy true := ⟨Group189.side14615,Group189.side14615_sound⟩
def t14616 : Card gy true := ⟨Group189.side14616,Group189.side14616_sound⟩
def t14617 : Card gy true := ⟨Group189.side14617,Group189.side14617_sound⟩
def t14618 : Card gy true := ⟨Group189.side14618,Group189.side14618_sound⟩
def t12617 : Card gx false := ⟨Group158.side12617,Group158.side12617_sound⟩
def t12618 : Card gx false := ⟨Group158.side12618,Group158.side12618_sound⟩
def t12619 : Card gx false := ⟨Group158.side12619,Group158.side12619_sound⟩
def t12620 : Card gx false := ⟨Group158.side12620,Group158.side12620_sound⟩
def t12621 : Card gx false := ⟨Group158.side12621,Group158.side12621_sound⟩
def t12622 : Card gx false := ⟨Group158.side12622,Group158.side12622_sound⟩
def t12623 : Card gx false := ⟨Group158.side12623,Group158.side12623_sound⟩
def t12624 : Card gx false := ⟨Group158.side12624,Group158.side12624_sound⟩
def t14619 : Card gy true := ⟨Group189.side14619,Group189.side14619_sound⟩
def t14620 : Card gy true := ⟨Group189.side14620,Group189.side14620_sound⟩
def t12629 : Card gx false := ⟨Group158.side12629,Group158.side12629_sound⟩
def t12630 : Card gx false := ⟨Group158.side12630,Group158.side12630_sound⟩
def t12631 : Card gx false := ⟨Group158.side12631,Group158.side12631_sound⟩
def t12632 : Card gx false := ⟨Group158.side12632,Group158.side12632_sound⟩
def t12633 : Card gx false := ⟨Group158.side12633,Group158.side12633_sound⟩
def t12634 : Card gx false := ⟨Group158.side12634,Group158.side12634_sound⟩
def t14621 : Card gx false := ⟨Group189.side14621,Group189.side14621_sound⟩
def t14622 : Card gx false := ⟨Group189.side14622,Group189.side14622_sound⟩
def t12635 : Card gx false := ⟨Group158.side12635,Group158.side12635_sound⟩
def t12636 : Card gx false := ⟨Group158.side12636,Group158.side12636_sound⟩
def t12951 : Card gx false := ⟨Group163.side12951,Group163.side12951_sound⟩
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
def t14121 : Card gy true := ⟨Group181.side14121,Group181.side14121_sound⟩
def t12672 : Card gx false := ⟨Group158.side12672,Group158.side12672_sound⟩
def t12673 : Card gx false := ⟨Group158.side12673,Group158.side12673_sound⟩
def t12676 : Card gx false := ⟨Group158.side12676,Group158.side12676_sound⟩
def t12677 : Card gx false := ⟨Group158.side12677,Group158.side12677_sound⟩
def t12674 : Card gx false := ⟨Group158.side12674,Group158.side12674_sound⟩
def t12675 : Card gx false := ⟨Group158.side12675,Group158.side12675_sound⟩
def t12680 : Card gx false := ⟨Group159.side12680,Group159.side12680_sound⟩
def t12681 : Card gx false := ⟨Group159.side12681,Group159.side12681_sound⟩
def t12682 : Card gx false := ⟨Group159.side12682,Group159.side12682_sound⟩
def t12683 : Card gx false := ⟨Group159.side12683,Group159.side12683_sound⟩
def t12684 : Card gx false := ⟨Group159.side12684,Group159.side12684_sound⟩
def t12685 : Card gx false := ⟨Group159.side12685,Group159.side12685_sound⟩
def t14154 : Card gy true := ⟨Group182.side14154,Group182.side14154_sound⟩
def t12689 : Card gx false := ⟨Group159.side12689,Group159.side12689_sound⟩
def t12690 : Card gx false := ⟨Group159.side12690,Group159.side12690_sound⟩
def t12693 : Card gx false := ⟨Group159.side12693,Group159.side12693_sound⟩
def t14169 : Card gy true := ⟨Group182.side14169,Group182.side14169_sound⟩
def t13849 : Card gy true := ⟨Group178.side13849,Group178.side13849_sound⟩
def t13850 : Card gy true := ⟨Group178.side13850,Group178.side13850_sound⟩
def t12697 : Card gx false := ⟨Group159.side12697,Group159.side12697_sound⟩
def t12698 : Card gx false := ⟨Group159.side12698,Group159.side12698_sound⟩
def t13851 : Card gy true := ⟨Group178.side13851,Group178.side13851_sound⟩
def t13852 : Card gy true := ⟨Group178.side13852,Group178.side13852_sound⟩
def t12707 : Card gx false := ⟨Group159.side12707,Group159.side12707_sound⟩
def t12708 : Card gx false := ⟨Group159.side12708,Group159.side12708_sound⟩
def t12709 : Card gx false := ⟨Group159.side12709,Group159.side12709_sound⟩
def t12710 : Card gx false := ⟨Group159.side12710,Group159.side12710_sound⟩
def t12711 : Card gx false := ⟨Group159.side12711,Group159.side12711_sound⟩
def t12712 : Card gx false := ⟨Group159.side12712,Group159.side12712_sound⟩
def t12725 : Card gx false := ⟨Group159.side12725,Group159.side12725_sound⟩
def t12726 : Card gx false := ⟨Group159.side12726,Group159.side12726_sound⟩
def t12703 : Card gx false := ⟨Group159.side12703,Group159.side12703_sound⟩
def t12704 : Card gx false := ⟨Group159.side12704,Group159.side12704_sound⟩
def t12705 : Card gx false := ⟨Group159.side12705,Group159.side12705_sound⟩
def t12706 : Card gx false := ⟨Group159.side12706,Group159.side12706_sound⟩
def t14623 : Card gx false := ⟨Group189.side14623,Group189.side14623_sound⟩
def t14624 : Card gx false := ⟨Group189.side14624,Group189.side14624_sound⟩
def t12727 : Card gx false := ⟨Group159.side12727,Group159.side12727_sound⟩
def t14625 : Card gx false := ⟨Group189.side14625,Group189.side14625_sound⟩
def t12732 : Card gx false := ⟨Group159.side12732,Group159.side12732_sound⟩
def t12733 : Card gx false := ⟨Group159.side12733,Group159.side12733_sound⟩
def t12740 : Card gx false := ⟨Group159.side12740,Group159.side12740_sound⟩
def t12741 : Card gx false := ⟨Group159.side12741,Group159.side12741_sound⟩
def t12738 : Card gx false := ⟨Group159.side12738,Group159.side12738_sound⟩
def t12739 : Card gx false := ⟨Group159.side12739,Group159.side12739_sound⟩
def t14626 : Card gx false := ⟨Group189.side14626,Group189.side14626_sound⟩
def t12748 : Card gx false := ⟨Group159.side12748,Group159.side12748_sound⟩
def t12749 : Card gx false := ⟨Group159.side12749,Group159.side12749_sound⟩
def t14307 : Card gy true := ⟨Group184.side14307,Group184.side14307_sound⟩
def t12751 : Card gx false := ⟨Group159.side12751,Group159.side12751_sound⟩
def t12752 : Card gx false := ⟨Group159.side12752,Group159.side12752_sound⟩
def t14170 : Card gy true := ⟨Group182.side14170,Group182.side14170_sound⟩
def t14171 : Card gy true := ⟨Group182.side14171,Group182.side14171_sound⟩
def t12759 : Card gx false := ⟨Group159.side12759,Group159.side12759_sound⟩
def t12760 : Card gx false := ⟨Group159.side12760,Group159.side12760_sound⟩
def t13882 : Card gy true := ⟨Group178.side13882,Group178.side13882_sound⟩
def t13883 : Card gy true := ⟨Group178.side13883,Group178.side13883_sound⟩
def t12761 : Card gx false := ⟨Group159.side12761,Group159.side12761_sound⟩
def t12762 : Card gx false := ⟨Group159.side12762,Group159.side12762_sound⟩
def t13861 : Card gy true := ⟨Group178.side13861,Group178.side13861_sound⟩
def t13862 : Card gy true := ⟨Group178.side13862,Group178.side13862_sound⟩
def t13871 : Card gy true := ⟨Group178.side13871,Group178.side13871_sound⟩
def t13872 : Card gy true := ⟨Group178.side13872,Group178.side13872_sound⟩
def t12765 : Card gx false := ⟨Group159.side12765,Group159.side12765_sound⟩
def t12766 : Card gx false := ⟨Group159.side12766,Group159.side12766_sound⟩
def t13880 : Card gy true := ⟨Group178.side13880,Group178.side13880_sound⟩
def t13881 : Card gy true := ⟨Group178.side13881,Group178.side13881_sound⟩
def t14627 : Card gx false := ⟨Group189.side14627,Group189.side14627_sound⟩
def t14628 : Card gx false := ⟨Group189.side14628,Group189.side14628_sound⟩
def t14144 : Card gy true := ⟨Group181.side14144,Group181.side14144_sound⟩
def t14145 : Card gy true := ⟨Group182.side14145,Group182.side14145_sound⟩
def t12767 : Card gx false := ⟨Group159.side12767,Group159.side12767_sound⟩
def t12768 : Card gx false := ⟨Group159.side12768,Group159.side12768_sound⟩
def t14629 : Card gx false := ⟨Group189.side14629,Group189.side14629_sound⟩
def t12773 : Card gx false := ⟨Group160.side12773,Group160.side12773_sound⟩
def t12774 : Card gx false := ⟨Group160.side12774,Group160.side12774_sound⟩
def t12772 : Card gx false := ⟨Group160.side12772,Group160.side12772_sound⟩
def t12777 : Card gx false := ⟨Group160.side12777,Group160.side12777_sound⟩
def t12780 : Card gx false := ⟨Group160.side12780,Group160.side12780_sound⟩
def t12781 : Card gx false := ⟨Group160.side12781,Group160.side12781_sound⟩
def t14630 : Card gx false := ⟨Group189.side14630,Group189.side14630_sound⟩
def t12775 : Card gx false := ⟨Group160.side12775,Group160.side12775_sound⟩
def t12776 : Card gx false := ⟨Group160.side12776,Group160.side12776_sound⟩
def t12778 : Card gx false := ⟨Group160.side12778,Group160.side12778_sound⟩
def t12779 : Card gx false := ⟨Group160.side12779,Group160.side12779_sound⟩
def t13888 : Card gy true := ⟨Group178.side13888,Group178.side13888_sound⟩
def t13889 : Card gy true := ⟨Group178.side13889,Group178.side13889_sound⟩
def t14200 : Card gy true := ⟨Group182.side14200,Group182.side14200_sound⟩
def t13890 : Card gy true := ⟨Group178.side13890,Group178.side13890_sound⟩
def t12786 : Card gx false := ⟨Group160.side12786,Group160.side12786_sound⟩
def t12787 : Card gx false := ⟨Group160.side12787,Group160.side12787_sound⟩
def t12782 : Card gx false := ⟨Group160.side12782,Group160.side12782_sound⟩
def t12783 : Card gx false := ⟨Group160.side12783,Group160.side12783_sound⟩
def t12823 : Card gx false := ⟨Group160.side12823,Group160.side12823_sound⟩
def t12828 : Card gx false := ⟨Group160.side12828,Group160.side12828_sound⟩
def t12414 : Card gx false := ⟨Group154.side12414,Group154.side12414_sound⟩
def t12415 : Card gx false := ⟨Group154.side12415,Group154.side12415_sound⟩
def t12829 : Card gx false := ⟨Group160.side12829,Group160.side12829_sound⟩
def t12830 : Card gx false := ⟨Group160.side12830,Group160.side12830_sound⟩
def t12833 : Card gx false := ⟨Group160.side12833,Group160.side12833_sound⟩
def t12834 : Card gx false := ⟨Group160.side12834,Group160.side12834_sound⟩
def t14631 : Card gx false := ⟨Group189.side14631,Group189.side14631_sound⟩
def t14180 : Card gy true := ⟨Group182.side14180,Group182.side14180_sound⟩
def t14181 : Card gy true := ⟨Group182.side14181,Group182.side14181_sound⟩
def t14632 : Card gy true := ⟨Group189.side14632,Group189.side14632_sound⟩
def t14633 : Card gy true := ⟨Group189.side14633,Group189.side14633_sound⟩
def t14536 : Card gy true := ⟨Group188.side14536,Group188.side14536_sound⟩
def t14537 : Card gy true := ⟨Group188.side14537,Group188.side14537_sound⟩
def t12847 : Card gx false := ⟨Group161.side12847,Group161.side12847_sound⟩
def t12848 : Card gx false := ⟨Group161.side12848,Group161.side12848_sound⟩
def t12849 : Card gx false := ⟨Group161.side12849,Group161.side12849_sound⟩
def t12850 : Card gx false := ⟨Group161.side12850,Group161.side12850_sound⟩
def t12851 : Card gx false := ⟨Group161.side12851,Group161.side12851_sound⟩
def t12852 : Card gx false := ⟨Group161.side12852,Group161.side12852_sound⟩
def t14634 : Card gy true := ⟨Group189.side14634,Group189.side14634_sound⟩
def t14635 : Card gy true := ⟨Group189.side14635,Group189.side14635_sound⟩
def t14636 : Card gy true := ⟨Group189.side14636,Group189.side14636_sound⟩
def t14637 : Card gy true := ⟨Group189.side14637,Group189.side14637_sound⟩
def t14186 : Card gy true := ⟨Group182.side14186,Group182.side14186_sound⟩
def t14187 : Card gy true := ⟨Group182.side14187,Group182.side14187_sound⟩
def t14190 : Card gy true := ⟨Group182.side14190,Group182.side14190_sound⟩
def t14191 : Card gy true := ⟨Group182.side14191,Group182.side14191_sound⟩
def t13891 : Card gy true := ⟨Group179.side13891,Group179.side13891_sound⟩
def t14213 : Card gy true := ⟨Group182.side14213,Group182.side14213_sound⟩
def t14226 : Card gy true := ⟨Group182.side14226,Group182.side14226_sound⟩
def t14165 : Card gy true := ⟨Group182.side14165,Group182.side14165_sound⟩
def t12887 : Card gx false := ⟨Group161.side12887,Group161.side12887_sound⟩
def t12480 : Card gx false := ⟨Group155.side12480,Group155.side12480_sound⟩
def t14638 : Card gx false := ⟨Group189.side14638,Group189.side14638_sound⟩
def t12888 : Card gx false := ⟨Group161.side12888,Group161.side12888_sound⟩
def t14639 : Card gx false := ⟨Group189.side14639,Group189.side14639_sound⟩
def t12890 : Card gx false := ⟨Group161.side12890,Group161.side12890_sound⟩
def t12889 : Card gx false := ⟨Group161.side12889,Group161.side12889_sound⟩
def t14640 : Card gy true := ⟨Group189.side14640,Group189.side14640_sound⟩
def t14641 : Card gy true := ⟨Group189.side14641,Group189.side14641_sound⟩
def t12894 : Card gx false := ⟨Group161.side12894,Group161.side12894_sound⟩
def t12895 : Card gx false := ⟨Group161.side12895,Group161.side12895_sound⟩
def t12896 : Card gx false := ⟨Group161.side12896,Group161.side12896_sound⟩
def t12897 : Card gx false := ⟨Group161.side12897,Group161.side12897_sound⟩
def t12898 : Card gx false := ⟨Group161.side12898,Group161.side12898_sound⟩
def t14642 : Card gy true := ⟨Group189.side14642,Group189.side14642_sound⟩
def t14643 : Card gy true := ⟨Group189.side14643,Group189.side14643_sound⟩
def t12902 : Card gx false := ⟨Group162.side12902,Group162.side12902_sound⟩
def t14644 : Card gx false := ⟨Group189.side14644,Group189.side14644_sound⟩
def t12911 : Card gx false := ⟨Group162.side12911,Group162.side12911_sound⟩
def t12914 : Card gx false := ⟨Group162.side12914,Group162.side12914_sound⟩
def t14645 : Card gx false := ⟨Group189.side14645,Group189.side14645_sound⟩
def t12905 : Card gx false := ⟨Group162.side12905,Group162.side12905_sound⟩
def t12906 : Card gx false := ⟨Group162.side12906,Group162.side12906_sound⟩
def t12907 : Card gx false := ⟨Group162.side12907,Group162.side12907_sound⟩
def t12908 : Card gx false := ⟨Group162.side12908,Group162.side12908_sound⟩
def t14646 : Card gx false := ⟨Group189.side14646,Group189.side14646_sound⟩
def t12912 : Card gx false := ⟨Group162.side12912,Group162.side12912_sound⟩
def t14647 : Card gx false := ⟨Group189.side14647,Group189.side14647_sound⟩
def t12913 : Card gx false := ⟨Group162.side12913,Group162.side12913_sound⟩
def t12929 : Card gx false := ⟨Group162.side12929,Group162.side12929_sound⟩
def t12909 : Card gx false := ⟨Group162.side12909,Group162.side12909_sound⟩
def t12910 : Card gx false := ⟨Group162.side12910,Group162.side12910_sound⟩
def t12916 : Card gx false := ⟨Group162.side12916,Group162.side12916_sound⟩
def t12917 : Card gx false := ⟨Group162.side12917,Group162.side12917_sound⟩
def t12920 : Card gx false := ⟨Group162.side12920,Group162.side12920_sound⟩
def t12918 : Card gx false := ⟨Group162.side12918,Group162.side12918_sound⟩
def t14648 : Card gx false := ⟨Group189.side14648,Group189.side14648_sound⟩
def t12919 : Card gx false := ⟨Group162.side12919,Group162.side12919_sound⟩
def t14649 : Card gx false := ⟨Group189.side14649,Group189.side14649_sound⟩
def t14650 : Card gy true := ⟨Group189.side14650,Group189.side14650_sound⟩
def t14651 : Card gy true := ⟨Group190.side14651,Group190.side14651_sound⟩
def t12923 : Card gx false := ⟨Group162.side12923,Group162.side12923_sound⟩
def t12924 : Card gx false := ⟨Group162.side12924,Group162.side12924_sound⟩
def t12925 : Card gx false := ⟨Group162.side12925,Group162.side12925_sound⟩
def t12926 : Card gx false := ⟨Group162.side12926,Group162.side12926_sound⟩
def t12942 : Card gx false := ⟨Group162.side12942,Group162.side12942_sound⟩
def t12943 : Card gx false := ⟨Group162.side12943,Group162.side12943_sound⟩
def t12932 : Card gx false := ⟨Group162.side12932,Group162.side12932_sound⟩
def t12933 : Card gx false := ⟨Group162.side12933,Group162.side12933_sound⟩
def t12934 : Card gx false := ⟨Group162.side12934,Group162.side12934_sound⟩
def t12935 : Card gx false := ⟨Group162.side12935,Group162.side12935_sound⟩
def t14652 : Card gy true := ⟨Group190.side14652,Group190.side14652_sound⟩
def t14653 : Card gy true := ⟨Group190.side14653,Group190.side14653_sound⟩
def t12936 : Card gx false := ⟨Group162.side12936,Group162.side12936_sound⟩
def t12937 : Card gx false := ⟨Group162.side12937,Group162.side12937_sound⟩
def t12940 : Card gx false := ⟨Group162.side12940,Group162.side12940_sound⟩
def t14654 : Card gy true := ⟨Group190.side14654,Group190.side14654_sound⟩
def t14655 : Card gy true := ⟨Group190.side14655,Group190.side14655_sound⟩
def t14656 : Card gy true := ⟨Group190.side14656,Group190.side14656_sound⟩
def t14657 : Card gy true := ⟨Group190.side14657,Group190.side14657_sound⟩
def t14658 : Card gy true := ⟨Group190.side14658,Group190.side14658_sound⟩
def t14659 : Card gy true := ⟨Group190.side14659,Group190.side14659_sound⟩
def t12948 : Card gx false := ⟨Group162.side12948,Group162.side12948_sound⟩
def t12949 : Card gx false := ⟨Group163.side12949,Group163.side12949_sound⟩
def t12950 : Card gx false := ⟨Group163.side12950,Group163.side12950_sound⟩
def t12952 : Card gx false := ⟨Group163.side12952,Group163.side12952_sound⟩
def t12953 : Card gx false := ⟨Group163.side12953,Group163.side12953_sound⟩
def t12954 : Card gx false := ⟨Group163.side12954,Group163.side12954_sound⟩
def t12955 : Card gx false := ⟨Group163.side12955,Group163.side12955_sound⟩
def t12650 : Card gx false := ⟨Group158.side12650,Group158.side12650_sound⟩

def tree11 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 265000000000000000000000000
(.left false 250000000000000000000000000
(.stop 63 t12252 t13833)
(.stop 63 t12254 t13833))
(.left false 250000000000000000000000000
(.stop 63 t12252 t13898)
(.right false 397500000000000000000000000
(.stop 63 t12254 t13837)
(.left false 375000000000000000000000000
(.stop 63 t12257 t13838)
(.stop 63 t12259 t13838)))))
(.right false 265000000000000000000000000
(.right false 132500000000000000000000000
(.stop 63 t12260 t13835)
(.left false 750000000000000000000000000
(.stop 63 t12262 t13836)
(.stop 63 t12264 t13836)))
(.right false 397500000000000000000000000
(.left false 750000000000000000000000000
(.stop 63 t12262 t13837)
(.stop 63 t12264 t13837))
(.right true 41250000000000000000000000
(.stop 95 t12260 t13847)
(.left false 750000000000000000000000000
(.stop 63 t12262 t13846)
(.stop 63 t12264 t13846))))))

theorem tree11_ok : Route.test 92 359 61034758472522 tree11 x1 y1 = true := by
  decide +kernel

def tree10 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 265000000000000000000000000
(.right false 132500000000000000000000000
(.left false 250000000000000000000000000
(.stop 95 t12252 t14115)
(.right false 66250000000000000000000000
(.stop 95 t12254 t13848)
(.stop 95 t12254 t14114)))
(.left false 250000000000000000000000000
(.right false 198750000000000000000000000
(.stop 95 t12252 t13854)
(.left false 125000000000000000000000000
(.stop 95 t12271 t13858)
(.stop 95 t12273 t13858)))
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 63 t12254 t13856)
(.stop 95 t12254 t13857))
(.right true 76250000000000000000000000
(.stop 63 t12254 t13859)
(.left false 375000000000000000000000000
(.stop 95 t12257 t13860)
(.stop 95 t12259 t13860))))))
(.right false 397500000000000000000000000
(.left false 250000000000000000000000000
(.left false 125000000000000000000000000
(.stop 95 t12271 t14132)
(.right false 331250000000000000000000000
(.stop 95 t12273 t13863)
(.stop 95 t12273 t13864)))
(.right false 331250000000000000000000000
(.left false 375000000000000000000000000
(.right true 76250000000000000000000000
(.stop 63 t12257 t13865)
(.stop 95 t12257 t13866))
(.right true 76250000000000000000000000
(.stop 63 t12259 t13865)
(.stop 95 t12259 t13866)))
(.left false 375000000000000000000000000
(.right true 76250000000000000000000000
(.stop 63 t12257 t13869)
(.stop 95 t12257 t13870))
(.right true 76250000000000000000000000
(.stop 63 t12259 t13869)
(.stop 95 t12259 t13870)))))
(.left false 250000000000000000000000000
(.left false 125000000000000000000000000
(.stop 95 t12271 t13877)
(.left false 187500000000000000000000000
(.stop 95 t12287 t13877)
(.stop 95 t12288 t13877)))
(.left false 375000000000000000000000000
(.left true 41250000000000000000000000
(.stop 95 t12292 t13877)
(.stop 95 t12289 t13877))
(.left true 41250000000000000000000000
(.stop 95 t12294 t13877)
(.right true 76250000000000000000000000
(.stop 63 t12293 t13878)
(.stop 95 t12293 t13879)))))))
(.right false 265000000000000000000000000
(.right false 132500000000000000000000000
(.left false 750000000000000000000000000
(.right false 66250000000000000000000000
(.stop 95 t12262 t13848)
(.stop 95 t12262 t14114))
(.right false 66250000000000000000000000
(.stop 95 t12264 t13848)
(.stop 95 t12264 t14114)))
(.right false 198750000000000000000000000
(.left false 750000000000000000000000000
(.right true 76250000000000000000000000
(.stop 63 t12262 t13856)
(.stop 95 t12262 t13857))
(.right true 76250000000000000000000000
(.stop 63 t12264 t13856)
(.stop 95 t12264 t13857)))
(.left false 750000000000000000000000000
(.right true 76250000000000000000000000
(.stop 63 t12262 t13859)
(.stop 95 t12262 t13860))
(.right true 76250000000000000000000000
(.stop 63 t12264 t13859)
(.stop 95 t12264 t13860)))))
(.right false 397500000000000000000000000
(.right false 331250000000000000000000000
(.left false 750000000000000000000000000
(.right true 76250000000000000000000000
(.stop 63 t12262 t13865)
(.stop 95 t12262 t13866))
(.right true 76250000000000000000000000
(.stop 63 t12264 t13865)
(.stop 95 t12264 t13866)))
(.left false 750000000000000000000000000
(.left true 41250000000000000000000000
(.stop 95 t12296 t13864)
(.right true 76250000000000000000000000
(.stop 63 t12295 t13869)
(.stop 95 t12295 t13870)))
(.right true 76250000000000000000000000
(.stop 63 t12264 t13869)
(.left true 41250000000000000000000000
(.stop 95 t12298 t13870)
(.stop 95 t12297 t13870)))))
(.left false 750000000000000000000000000
(.left true 41250000000000000000000000
(.stop 127 t12296 t13877)
(.right true 76250000000000000000000000
(.stop 63 t12295 t13878)
(.stop 127 t12295 t13879)))
(.left true 41250000000000000000000000
(.stop 127 t12298 t13877)
(.right true 76250000000000000000000000
(.stop 63 t12297 t13878)
(.stop 127 t12297 t13879)))))))

theorem tree10_ok : Route.test 92 359 61034758472522 tree10 x1 y0 = true := by
  decide +kernel

def tree01 : Route gx gy :=
(.left false 500000000000000000000000000
(.left true 1291250000000000000000000000
(.left false 250000000000000000000000000
(.left true 364062500000000000000000000
(.right false 265000000000000000000000000
(.left false 125000000000000000000000000
(.left true 132265625000000000000000000
(.stop 63 t12301 t13833)
(.stop 95 t12302 t13833))
(.left true 132265625000000000000000000
(.stop 63 t12303 t13833)
(.left true 228847656250000000000000000
(.stop 63 t12304 t13833)
(.stop 63 t12305 t13833))))
(.left false 125000000000000000000000000
(.left true 132265625000000000000000000
(.stop 95 t12301 t13898)
(.left true 228847656250000000000000000
(.stop 63 t12306 t13898)
(.stop 63 t12307 t13898)))
(.left true 132265625000000000000000000
(.right false 397500000000000000000000000
(.stop 63 t12303 t13837)
(.stop 63 t12303 t13838))
(.left true 228847656250000000000000000
(.stop 95 t12304 t13898)
(.stop 63 t12305 t13898)))))
(.left true 750390625000000000000000000
(.left false 125000000000000000000000000
(.right false 265000000000000000000000000
(.stop 63 t12308 t13833)
(.left true 537910156250000000000000000
(.stop 63 t12309 t13898)
(.stop 47 t12310 t13898)))
(.left true 537910156250000000000000000
(.right false 265000000000000000000000000
(.stop 63 t12311 t13833)
(.stop 63 t12311 t13898))
(.right false 265000000000000000000000000
(.stop 47 t12312 t13833)
(.stop 63 t12312 t13898))))
(.left false 125000000000000000000000000
(.left true 1001503906250000000000000000
(.stop 47 t12313 t13913)
(.stop 47 t12315 t13913))
(.left true 1001503906250000000000000000
(.stop 47 t12316 t13913)
(.stop 47 t12317 t13913)))))
(.left true 364062500000000000000000000
(.left false 375000000000000000000000000
(.right false 265000000000000000000000000
(.left true 132265625000000000000000000
(.stop 63 t12318 t13833)
(.left true 228847656250000000000000000
(.stop 63 t12319 t13833)
(.stop 95 t12320 t13833)))
(.left true 132265625000000000000000000
(.right false 397500000000000000000000000
(.stop 63 t12318 t13837)
(.stop 95 t12318 t13838))
(.left true 228847656250000000000000000
(.right false 397500000000000000000000000
(.stop 63 t12319 t13837)
(.stop 63 t12319 t13838))
(.left false 312500000000000000000000000
(.stop 63 t12321 t13898)
(.stop 95 t12322 t13898)))))
(.right false 265000000000000000000000000
(.left true 132265625000000000000000000
(.stop 63 t12323 t13833)
(.right false 132500000000000000000000000
(.left true 228847656250000000000000000
(.stop 63 t12324 t13835)
(.stop 63 t12325 t13835))
(.left true 228847656250000000000000000
(.stop 63 t12324 t13836)
(.stop 95 t12325 t13836))))
(.left true 132265625000000000000000000
(.right false 397500000000000000000000000
(.stop 63 t12323 t13837)
(.stop 95 t12323 t13838))
(.left true 228847656250000000000000000
(.right false 397500000000000000000000000
(.stop 95 t12324 t13837)
(.stop 95 t12324 t13838))
(.right false 397500000000000000000000000
(.stop 95 t12325 t13837)
(.left false 437500000000000000000000000
(.stop 95 t12326 t13838)
(.stop 95 t12327 t13838)))))))
(.left true 750390625000000000000000000
(.left false 375000000000000000000000000
(.right false 265000000000000000000000000
(.left true 537910156250000000000000000
(.left false 312500000000000000000000000
(.stop 63 t12328 t13833)
(.stop 63 t12329 t13833))
(.stop 63 t12330 t13833))
(.left true 537910156250000000000000000
(.left false 312500000000000000000000000
(.stop 63 t12328 t13898)
(.stop 95 t12329 t13898))
(.left false 312500000000000000000000000
(.stop 63 t12331 t13898)
(.stop 63 t12332 t13898))))
(.right false 265000000000000000000000000
(.left true 537910156250000000000000000
(.right false 132500000000000000000000000
(.stop 95 t12333 t13835)
(.left false 437500000000000000000000000
(.stop 63 t12334 t13836)
(.stop 95 t12335 t13836)))
(.left false 437500000000000000000000000
(.stop 63 t12336 t13833)
(.left true 639321289062500000000000000
(.stop 63 t12337 t13833)
(.stop 63 t12338 t13833))))
(.left true 537910156250000000000000000
(.left false 437500000000000000000000000
(.right false 397500000000000000000000000
(.stop 95 t12334 t13837)
(.stop 95 t12334 t13838))
(.right false 397500000000000000000000000
(.stop 95 t12335 t13837)
(.stop 95 t12335 t13838)))
(.left false 437500000000000000000000000
(.left true 639321289062500000000000000
(.stop 63 t12339 t13898)
(.stop 63 t12340 t13898))
(.left true 639321289062500000000000000
(.stop 95 t12337 t13898)
(.stop 95 t12338 t13898))))))
(.left false 375000000000000000000000000
(.left true 1001503906250000000000000000
(.right false 265000000000000000000000000
(.stop 47 t12341 t13833)
(.stop 63 t12341 t13898))
(.stop 47 t12342 t13913))
(.left true 1001503906250000000000000000
(.right false 265000000000000000000000000
(.left false 437500000000000000000000000
(.stop 47 t12343 t13833)
(.stop 63 t12344 t13833))
(.left false 437500000000000000000000000
(.stop 63 t12343 t13898)
(.left true 871118164062500000000000000
(.stop 63 t12345 t13898)
(.stop 63 t12346 t13898))))
(.right false 265000000000000000000000000
(.stop 63 t12347 t13833)
(.left false 437500000000000000000000000
(.stop 47 t12348 t13898)
(.stop 47 t12349 t13898))))))))
(.left true 2836562500000000000000000000
(.left false 250000000000000000000000000
(.left true 1986640625000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t12350 t13913)
(.stop 47 t12351 t13913))
(.stop 31 t12352 t13913))
(.left true 1986640625000000000000000000
(.left false 375000000000000000000000000
(.left true 1619628906250000000000000000
(.stop 31 t12353 t13913)
(.stop 31 t12354 t13913))
(.left true 1619628906250000000000000000
(.stop 47 t12355 t13913)
(.stop 31 t12356 t13913)))
(.left false 375000000000000000000000000
(.stop 23 t12357 t13913)
(.stop 23 t12358 t13913))))
(.left false 250000000000000000000000000
(.left true 3841015625000000000000000000
(.stop 23 t12359 t13913)
(.stop 23 t12360 t13913))
(.left true 3841015625000000000000000000
(.stop 23 t12361 t13913)
(.stop 23 t12362 t13913)))))
(.left true 1291250000000000000000000000
(.left false 750000000000000000000000000
(.left true 364062500000000000000000000
(.right false 265000000000000000000000000
(.left true 132265625000000000000000000
(.right false 132500000000000000000000000
(.stop 63 t12363 t13835)
(.stop 95 t12363 t13836))
(.left false 625000000000000000000000000
(.right false 132500000000000000000000000
(.left true 228847656250000000000000000
(.stop 63 t12364 t13835)
(.stop 95 t12365 t13835))
(.left true 228847656250000000000000000
(.stop 63 t12364 t13836)
(.stop 95 t12365 t13836)))
(.right false 132500000000000000000000000
(.stop 127 t12366 t13835)
(.left true 228847656250000000000000000
(.stop 95 t12367 t13836)
(.right false 198750000000000000000000000
(.stop 95 t12368 t13927)
(.stop 95 t12368 t13928))))))
(.left true 132265625000000000000000000
(.right false 397500000000000000000000000
(.right true 41250000000000000000000000
(.stop 95 t12363 t13845)
(.stop 95 t12363 t13844))
(.right true 41250000000000000000000000
(.stop 95 t12363 t13847)
(.stop 95 t12363 t13846)))
(.left false 625000000000000000000000000
(.left true 228847656250000000000000000
(.right false 397500000000000000000000000
(.stop 95 t12364 t13837)
(.stop 95 t12364 t13838))
(.right false 397500000000000000000000000
(.right true 41250000000000000000000000
(.stop 95 t12365 t13845)
(.stop 95 t12365 t13844))
(.right true 41250000000000000000000000
(.stop 95 t12365 t13847)
(.stop 95 t12365 t13846))))
(.right false 397500000000000000000000000
(.left true 228847656250000000000000000
(.stop 95 t12367 t13837)
(.right true 41250000000000000000000000
(.stop 95 t12368 t13845)
(.stop 95 t12368 t13844)))
(.left true 228847656250000000000000000
(.stop 95 t12367 t13838)
(.right true 41250000000000000000000000
(.stop 95 t12368 t13847)
(.stop 95 t12368 t13846)))))))
(.left true 750390625000000000000000000
(.left false 625000000000000000000000000
(.right false 265000000000000000000000000
(.left true 537910156250000000000000000
(.right false 132500000000000000000000000
(.stop 127 t12373 t13835)
(.left true 446157226562500000000000000
(.stop 95 t12374 t13836)
(.stop 95 t12375 t13836)))
(.right false 132500000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t12376 t13835)
(.left true 639321289062500000000000000
(.stop 95 t12377 t13835)
(.stop 95 t12378 t13835)))
(.left false 562500000000000000000000000
(.left true 639321289062500000000000000
(.stop 95 t12379 t13836)
(.stop 63 t12380 t13836))
(.left true 639321289062500000000000000
(.stop 95 t12377 t13836)
(.stop 95 t12378 t13836)))))
(.left true 537910156250000000000000000
(.right false 397500000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t12374 t13837)
(.stop 95 t12375 t13837))
(.left true 446157226562500000000000000
(.stop 95 t12374 t13838)
(.left false 562500000000000000000000000
(.stop 95 t12381 t13838)
(.stop 95 t12382 t13838))))
(.left false 562500000000000000000000000
(.right false 397500000000000000000000000
(.left true 639321289062500000000000000
(.stop 95 t12379 t13837)
(.stop 95 t12380 t13837))
(.left true 639321289062500000000000000
(.stop 95 t12379 t13838)
(.stop 95 t12380 t13838)))
(.right false 397500000000000000000000000
(.left true 639321289062500000000000000
(.stop 95 t12377 t13837)
(.stop 127 t12378 t13837))
(.left true 639321289062500000000000000
(.stop 127 t12377 t13838)
(.stop 127 t12378 t13838))))))
(.right false 265000000000000000000000000
(.left true 537910156250000000000000000
(.right false 132500000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t12383 t13835)
(.stop 95 t12384 t13835))
(.right false 198750000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t12383 t13927)
(.stop 95 t12384 t13927))
(.left true 446157226562500000000000000
(.stop 95 t12383 t13928)
(.stop 95 t12384 t13928))))
(.right false 132500000000000000000000000
(.left true 639321289062500000000000000
(.left false 687500000000000000000000000
(.stop 95 t12385 t13835)
(.stop 95 t12386 t13835))
(.left false 687500000000000000000000000
(.stop 95 t12387 t13835)
(.stop 159 t12388 t13835)))
(.left true 639321289062500000000000000
(.left false 687500000000000000000000000
(.stop 127 t12385 t13836)
(.right false 198750000000000000000000000
(.stop 95 t12386 t13927)
(.stop 127 t12386 t13928)))
(.left false 687500000000000000000000000
(.right false 198750000000000000000000000
(.stop 95 t12387 t13927)
(.stop 127 t12387 t13928))
(.right false 198750000000000000000000000
(.stop 159 t12388 t13927)
(.right true 41250000000000000000000000
(.stop 127 t12388 t13971)
(.stop 159 t12388 t13970)))))))
(.left true 537910156250000000000000000
(.right false 397500000000000000000000000
(.right true 41250000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t12383 t13845)
(.stop 95 t12384 t13845))
(.left true 446157226562500000000000000
(.stop 95 t12383 t13844)
(.stop 127 t12384 t13844)))
(.right true 41250000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t12383 t13847)
(.stop 127 t12384 t13847))
(.left true 446157226562500000000000000
(.stop 95 t12383 t13846)
(.stop 127 t12384 t13846))))
(.right false 397500000000000000000000000
(.left true 639321289062500000000000000
(.left false 687500000000000000000000000
(.right true 41250000000000000000000000
(.stop 95 t12385 t13845)
(.stop 127 t12385 t13844))
(.right true 41250000000000000000000000
(.stop 127 t12386 t13845)
(.stop 127 t12386 t13844)))
(.left false 687500000000000000000000000
(.right true 41250000000000000000000000
(.stop 127 t12387 t13845)
(.stop 159 t12387 t13844))
(.right true 41250000000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t12391 t13845)
(.stop 127 t12392 t13845))
(.left true 693648681640625000000000000
(.stop 127 t12391 t13844)
(.stop 159 t12392 t13844)))))
(.left true 639321289062500000000000000
(.left false 687500000000000000000000000
(.right true 41250000000000000000000000
(.stop 95 t12385 t13847)
(.stop 127 t12385 t13846))
(.right true 41250000000000000000000000
(.stop 127 t12386 t13847)
(.stop 159 t12386 t13846)))
(.left false 687500000000000000000000000
(.right true 41250000000000000000000000
(.stop 127 t12387 t13847)
(.stop 191 t12387 t13846))
(.right true 41250000000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t12391 t13847)
(.stop 127 t12392 t13847))
(.left true 693648681640625000000000000
(.stop 127 t12391 t13846)
(.stop 159 t12392 t13846)))))))))
(.left false 625000000000000000000000000
(.left true 1001503906250000000000000000
(.right false 265000000000000000000000000
(.left false 562500000000000000000000000
(.left true 871118164062500000000000000
(.stop 63 t12393 t13833)
(.stop 63 t12394 t13833))
(.left true 871118164062500000000000000
(.stop 127 t12395 t13833)
(.stop 95 t12396 t13833)))
(.left false 562500000000000000000000000
(.left true 871118164062500000000000000
(.stop 127 t12393 t13898)
(.stop 63 t12394 t13898))
(.left true 871118164062500000000000000
(.right false 397500000000000000000000000
(.stop 95 t12395 t13837)
(.stop 95 t12395 t13838))
(.right false 397500000000000000000000000
(.stop 95 t12396 t13837)
(.stop 95 t12396 t13838)))))
(.right false 265000000000000000000000000
(.left false 562500000000000000000000000
(.stop 47 t12397 t13833)
(.stop 95 t12398 t13833))
(.left false 562500000000000000000000000
(.stop 63 t12397 t13898)
(.left true 1141547851562500000000000000
(.stop 63 t12399 t13898)
(.stop 47 t12400 t13898)))))
(.left true 1001503906250000000000000000
(.right false 265000000000000000000000000
(.left false 687500000000000000000000000
(.left true 871118164062500000000000000
(.right false 132500000000000000000000000
(.stop 95 t12401 t13835)
(.right false 198750000000000000000000000
(.stop 95 t12401 t13927)
(.stop 127 t12401 t13928)))
(.right false 132500000000000000000000000
(.stop 95 t12402 t13835)
(.stop 127 t12402 t13836)))
(.left true 871118164062500000000000000
(.right false 132500000000000000000000000
(.left true 809547119140625000000000000
(.stop 127 t12403 t13835)
(.stop 95 t12404 t13835))
(.right false 198750000000000000000000000
(.left true 809547119140625000000000000
(.stop 127 t12403 t13927)
(.stop 127 t12404 t13927))
(.left true 809547119140625000000000000
(.stop 159 t12403 t13928)
(.stop 127 t12404 t13928))))
(.right false 132500000000000000000000000
(.stop 159 t12405 t13835)
(.right false 198750000000000000000000000
(.left true 935103759765625000000000000
(.stop 95 t12406 t13927)
(.stop 95 t12407 t13927))
(.left true 935103759765625000000000000
(.stop 127 t12406 t13928)
(.stop 95 t12407 t13928))))))
(.left true 871118164062500000000000000
(.left false 687500000000000000000000000
(.right false 397500000000000000000000000
(.left true 809547119140625000000000000
(.stop 127 t12412 t13837)
(.stop 127 t12413 t13837))
(.right true 41250000000000000000000000
(.stop 127 t12401 t13847)
(.stop 191 t12401 t13846)))
(.right false 397500000000000000000000000
(.right true 41250000000000000000000000
(.left true 809547119140625000000000000
(.stop 159 t12403 t13845)
(.stop 127 t12404 t13845))
(.left true 809547119140625000000000000
(.right false 331250000000000000000000000
(.stop 127 t12403 t14040)
(.stop 159 t12403 t14041))
(.left false 718750000000000000000000000
(.stop 127 t12410 t13844)
(.stop 127 t12411 t13844))))
(.right true 41250000000000000000000000
(.left true 809547119140625000000000000
(.stop 159 t12403 t13847)
(.stop 159 t12404 t13847))
(.left true 809547119140625000000000000
(.stop 255 t12403 t13846)
(.left false 718750000000000000000000000
(.stop 127 t12410 t13846)
(.stop 159 t12411 t13846))))))
(.left false 687500000000000000000000000
(.right false 397500000000000000000000000
(.left true 935103759765625000000000000
(.stop 95 t12416 t13837)
(.stop 95 t12417 t13837))
(.left true 935103759765625000000000000
(.stop 127 t12416 t13838)
(.stop 95 t12417 t13838)))
(.right false 397500000000000000000000000
(.left true 935103759765625000000000000
(.right true 41250000000000000000000000
(.stop 127 t12406 t13845)
(.stop 191 t12406 t13844))
(.left false 718750000000000000000000000
(.stop 95 t12418 t13837)
(.stop 127 t12419 t13837)))
(.left true 935103759765625000000000000
(.right true 41250000000000000000000000
(.stop 127 t12406 t13847)
(.stop 255 t12406 t13846))
(.right true 41250000000000000000000000
(.stop 127 t12407 t13847)
(.stop 127 t12407 t13846)))))))
(.right false 265000000000000000000000000
(.left false 687500000000000000000000000
(.left true 1141547851562500000000000000
(.stop 63 t12422 t13833)
(.stop 47 t12423 t13833))
(.left true 1141547851562500000000000000
(.right false 132500000000000000000000000
(.stop 95 t12424 t13835)
(.stop 95 t12424 t13836))
(.stop 63 t12425 t13833)))
(.left false 687500000000000000000000000
(.left true 1141547851562500000000000000
(.right false 397500000000000000000000000
(.stop 63 t12422 t13837)
(.stop 95 t12422 t13838))
(.stop 47 t12423 t13898))
(.left true 1141547851562500000000000000
(.right false 397500000000000000000000000
(.stop 127 t12424 t13837)
(.left true 1070318603515625000000000000
(.stop 95 t12426 t13838)
(.stop 95 t12427 t13838)))
(.stop 63 t12425 t13898))))))))
(.left true 364062500000000000000000000
(.right false 265000000000000000000000000
(.right false 132500000000000000000000000
(.left true 132265625000000000000000000
(.stop 63 t12428 t13835)
(.left false 875000000000000000000000000
(.stop 95 t12429 t13835)
(.stop 95 t12430 t13835)))
(.left true 132265625000000000000000000
(.stop 63 t12428 t13836)
(.right false 198750000000000000000000000
(.left false 875000000000000000000000000
(.left true 228847656250000000000000000
(.stop 63 t12431 t13927)
(.stop 95 t12432 t13927))
(.stop 95 t12430 t13927))
(.left false 875000000000000000000000000
(.left true 228847656250000000000000000
(.stop 63 t12431 t13928)
(.stop 95 t12432 t13928))
(.left true 228847656250000000000000000
(.stop 63 t12433 t13928)
(.stop 95 t12434 t13928))))))
(.left true 132265625000000000000000000
(.right false 397500000000000000000000000
(.stop 95 t12428 t13837)
(.stop 95 t12428 t13838))
(.right false 397500000000000000000000000
(.left true 228847656250000000000000000
(.right true 41250000000000000000000000
(.stop 95 t12435 t13845)
(.stop 95 t12435 t13844))
(.left false 875000000000000000000000000
(.right true 41250000000000000000000000
(.stop 95 t12432 t13845)
(.stop 95 t12432 t13844))
(.right true 41250000000000000000000000
(.stop 95 t12434 t13845)
(.stop 95 t12434 t13844))))
(.left true 228847656250000000000000000
(.right true 41250000000000000000000000
(.stop 95 t12435 t13847)
(.stop 95 t12435 t13846))
(.left false 875000000000000000000000000
(.right true 41250000000000000000000000
(.stop 95 t12432 t13847)
(.stop 95 t12432 t13846))
(.right true 41250000000000000000000000
(.stop 95 t12434 t13847)
(.stop 95 t12434 t13846)))))))
(.left true 750390625000000000000000000
(.right false 265000000000000000000000000
(.left false 875000000000000000000000000
(.left true 537910156250000000000000000
(.right false 132500000000000000000000000
(.right false 66250000000000000000000000
(.stop 95 t12436 t14021)
(.stop 127 t12436 t14023))
(.right false 198750000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t12439 t13927)
(.stop 95 t12440 t13927))
(.left true 446157226562500000000000000
(.stop 95 t12439 t13928)
(.stop 127 t12440 t13928))))
(.right false 132500000000000000000000000
(.left true 639321289062500000000000000
(.left false 812500000000000000000000000
(.stop 95 t12441 t13835)
(.stop 127 t12442 t13835))
(.left false 812500000000000000000000000
(.right false 66250000000000000000000000
(.stop 127 t12443 t14021)
(.stop 159 t12443 t14023))
(.right false 66250000000000000000000000
(.stop 127 t12444 t14021)
(.left true 693648681640625000000000000
(.stop 95 t12445 t14023)
(.stop 127 t12446 t14023)))))
(.left true 639321289062500000000000000
(.right false 198750000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t12441 t13927)
(.stop 127 t12442 t13927))
(.left false 812500000000000000000000000
(.stop 127 t12441 t13928)
(.stop 159 t12442 t13928)))
(.left false 812500000000000000000000000
(.right false 198750000000000000000000000
(.right true 41250000000000000000000000
(.stop 159 t12443 t14032)
(.stop 191 t12443 t14031))
(.right true 41250000000000000000000000
(.stop 159 t12443 t13971)
(.left true 693648681640625000000000000
(.stop 127 t12449 t13970)
(.stop 159 t12450 t13970))))
(.right false 198750000000000000000000000
(.right true 41250000000000000000000000
(.stop 255 t12444 t14032)
(.left true 693648681640625000000000000
(.stop 127 t12445 t14031)
(.stop 159 t12446 t14031)))
(.right true 41250000000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t12445 t13971)
(.stop 127 t12446 t13971))
(.left true 693648681640625000000000000
(.stop 127 t12445 t13970)
(.stop 159 t12446 t13970))))))))
(.left true 537910156250000000000000000
(.right false 132500000000000000000000000
(.right false 66250000000000000000000000
(.stop 95 t12451 t14021)
(.stop 127 t12451 t14023))
(.right false 198750000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t12452 t13927)
(.stop 127 t12453 t13927))
(.right true 41250000000000000000000000
(.stop 159 t12451 t13971)
(.left true 446157226562500000000000000
(.stop 95 t12452 t13970)
(.stop 127 t12453 t13970)))))
(.right false 132500000000000000000000000
(.left false 937500000000000000000000000
(.left true 639321289062500000000000000
(.stop 127 t12454 t13835)
(.right false 66250000000000000000000000
(.stop 127 t12455 t14021)
(.left true 693648681640625000000000000
(.stop 127 t12456 t14023)
(.stop 159 t12457 t14023))))
(.left true 639321289062500000000000000
(.stop 127 t12458 t13835)
(.right false 66250000000000000000000000
(.stop 159 t12459 t14021)
(.left true 693648681640625000000000000
(.stop 127 t12460 t14023)
(.stop 191 t12461 t14023)))))
(.right false 198750000000000000000000000
(.left true 639321289062500000000000000
(.left false 937500000000000000000000000
(.stop 127 t12454 t13927)
(.stop 127 t12458 t13927))
(.left false 937500000000000000000000000
(.right true 41250000000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t12456 t14032)
(.stop 159 t12457 t14032))
(.left true 693648681640625000000000000
(.stop 127 t12456 t14031)
(.stop 159 t12457 t14031)))
(.right true 41250000000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t12460 t14032)
(.stop 159 t12461 t14032))
(.left true 693648681640625000000000000
(.stop 127 t12460 t14031)
(.stop 159 t12461 t14031)))))
(.left true 639321289062500000000000000
(.right true 41250000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t12454 t13971)
(.stop 127 t12458 t13971))
(.left false 937500000000000000000000000
(.stop 127 t12454 t13970)
(.stop 127 t12458 t13970)))
(.left false 937500000000000000000000000
(.right true 41250000000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t12456 t13971)
(.stop 159 t12457 t13971))
(.left true 693648681640625000000000000
(.stop 127 t12456 t13970)
(.stop 191 t12457 t13970)))
(.right true 41250000000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t12460 t13971)
(.stop 191 t12461 t13971))
(.left true 693648681640625000000000000
(.stop 127 t12460 t13970)
(.stop 191 t12461 t13970)))))))))
(.left false 875000000000000000000000000
(.left true 537910156250000000000000000
(.right false 397500000000000000000000000
(.right true 41250000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t12439 t13845)
(.stop 127 t12440 t13845))
(.left true 446157226562500000000000000
(.stop 95 t12439 t13844)
(.stop 159 t12440 t13844)))
(.right true 41250000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t12439 t13847)
(.stop 127 t12440 t13847))
(.left true 446157226562500000000000000
(.stop 95 t12439 t13846)
(.stop 159 t12440 t13846))))
(.right false 397500000000000000000000000
(.left true 639321289062500000000000000
(.right true 41250000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t12441 t13845)
(.stop 127 t12442 t13845))
(.left false 812500000000000000000000000
(.stop 159 t12441 t13844)
(.stop 191 t12442 t13844)))
(.left false 812500000000000000000000000
(.right true 41250000000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t12449 t13845)
(.stop 159 t12450 t13845))
(.right false 331250000000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t12449 t14040)
(.stop 159 t12450 t14040))
(.left true 693648681640625000000000000
(.stop 127 t12449 t14041)
(.stop 159 t12450 t14041))))
(.right true 41250000000000000000000000
(.right true 24062500000000000000000000
(.stop 159 t12444 t14043)
(.left true 693648681640625000000000000
(.stop 127 t12445 t14042)
(.stop 159 t12446 t14042)))
(.right false 331250000000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t12445 t14040)
(.stop 191 t12446 t14040))
(.left true 693648681640625000000000000
(.stop 159 t12445 t14041)
(.stop 191 t12446 t14041))))))
(.left true 639321289062500000000000000
(.right true 41250000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t12441 t13847)
(.stop 127 t12442 t13847))
(.left false 812500000000000000000000000
(.stop 159 t12441 t13846)
(.stop 191 t12442 t13846)))
(.left false 812500000000000000000000000
(.right true 41250000000000000000000000
(.right true 24062500000000000000000000
(.stop 127 t12443 t14053)
(.stop 191 t12443 t14052))
(.left true 693648681640625000000000000
(.stop 159 t12449 t13846)
(.stop 255 t12450 t13846)))
(.right true 41250000000000000000000000
(.right true 24062500000000000000000000
(.stop 159 t12444 t14053)
(.stop 319 t12444 t14052))
(.left true 693648681640625000000000000
(.stop 191 t12445 t13846)
(.left false 843750000000000000000000000
(.stop 191 t12468 t13846)
(.stop 191 t12469 t13846))))))))
(.left true 537910156250000000000000000
(.right false 397500000000000000000000000
(.right true 41250000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t12452 t13845)
(.stop 127 t12453 t13845))
(.left true 446157226562500000000000000
(.stop 95 t12452 t13844)
(.stop 159 t12453 t13844)))
(.right true 41250000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t12452 t13847)
(.stop 127 t12453 t13847))
(.left true 446157226562500000000000000
(.stop 95 t12452 t13846)
(.stop 159 t12453 t13846))))
(.right false 397500000000000000000000000
(.right true 41250000000000000000000000
(.left true 639321289062500000000000000
(.left false 937500000000000000000000000
(.stop 159 t12454 t13845)
(.stop 159 t12458 t13845))
(.left false 937500000000000000000000000
(.right true 24062500000000000000000000
(.stop 191 t12455 t14043)
(.left true 693648681640625000000000000
(.stop 127 t12456 t14042)
(.stop 191 t12457 t14042)))
(.right true 24062500000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t12460 t14043)
(.stop 159 t12461 t14043))
(.left true 693648681640625000000000000
(.stop 127 t12460 t14042)
(.stop 191 t12461 t14042)))))
(.left true 639321289062500000000000000
(.left false 937500000000000000000000000
(.right false 331250000000000000000000000
(.stop 127 t12454 t14040)
(.stop 159 t12454 t14041))
(.right false 331250000000000000000000000
(.stop 127 t12458 t14040)
(.stop 159 t12458 t14041)))
(.left false 937500000000000000000000000
(.right false 331250000000000000000000000
(.left true 693648681640625000000000000
(.stop 159 t12456 t14040)
(.stop 191 t12457 t14040))
(.left true 693648681640625000000000000
(.stop 159 t12456 t14041)
(.stop 255 t12457 t14041)))
(.right false 331250000000000000000000000
(.left true 693648681640625000000000000
(.stop 159 t12460 t14040)
(.stop 255 t12461 t14040))
(.left true 693648681640625000000000000
(.stop 159 t12460 t14041)
(.stop 255 t12461 t14041))))))
(.right true 41250000000000000000000000
(.left true 639321289062500000000000000
(.left false 937500000000000000000000000
(.stop 159 t12454 t13847)
(.stop 159 t12458 t13847))
(.left false 937500000000000000000000000
(.right true 24062500000000000000000000
(.stop 159 t12455 t14053)
(.left true 693648681640625000000000000
(.stop 127 t12456 t14052)
(.stop 159 t12457 t14052)))
(.right true 24062500000000000000000000
(.stop 191 t12459 t14053)
(.left true 693648681640625000000000000
(.stop 127 t12460 t14052)
(.stop 159 t12461 t14052)))))
(.left true 639321289062500000000000000
(.left false 937500000000000000000000000
(.stop 191 t12454 t13846)
(.stop 191 t12458 t13846))
(.left false 937500000000000000000000000
(.left true 693648681640625000000000000
(.stop 191 t12456 t13846)
(.right true 51562500000000000000000000
(.stop 255 t12457 t14063)
(.stop 359 t12457 t14062)))
(.left true 693648681640625000000000000
(.stop 191 t12460 t13846)
(.right true 51562500000000000000000000
(.stop 255 t12461 t14063)
(.stop 319 t12461 t14062))))))))))
(.left false 875000000000000000000000000
(.left true 1001503906250000000000000000
(.right false 265000000000000000000000000
(.right false 132500000000000000000000000
(.left false 812500000000000000000000000
(.left true 871118164062500000000000000
(.right false 66250000000000000000000000
(.left true 809547119140625000000000000
(.stop 127 t12478 t14021)
(.stop 127 t12479 t14021))
(.left true 809547119140625000000000000
(.stop 127 t12478 t14023)
(.stop 159 t12479 t14023)))
(.left true 935103759765625000000000000
(.left false 781250000000000000000000000
(.stop 95 t12500 t13835)
(.stop 127 t12501 t13835))
(.stop 255 t12502 t13835)))
(.left true 871118164062500000000000000
(.right false 66250000000000000000000000
(.left true 809547119140625000000000000
(.stop 127 t12483 t14021)
(.left false 843750000000000000000000000
(.stop 127 t12484 t14021)
(.stop 127 t12485 t14021)))
(.left true 809547119140625000000000000
(.left false 843750000000000000000000000
(.stop 127 t12486 t14023)
(.stop 159 t12487 t14023))
(.left false 843750000000000000000000000
(.stop 159 t12484 t14023)
(.right false 99375000000000000000000000
(.stop 127 t12485 t14577)
(.stop 159 t12485 t14578)))))
(.left true 935103759765625000000000000
(.right false 66250000000000000000000000
(.left false 843750000000000000000000000
(.stop 127 t12490 t14021)
(.stop 127 t12491 t14021))
(.left false 843750000000000000000000000
(.stop 127 t12490 t14023)
(.stop 191 t12491 t14023)))
(.left false 843750000000000000000000000
(.stop 159 t12492 t13835)
(.right false 66250000000000000000000000
(.stop 127 t12493 t14021)
(.stop 159 t12493 t14023))))))
(.left true 871118164062500000000000000
(.left false 812500000000000000000000000
(.right false 198750000000000000000000000
(.left true 809547119140625000000000000
(.right true 41250000000000000000000000
(.stop 127 t12478 t14032)
(.stop 159 t12478 t14031))
(.left false 781250000000000000000000000
(.stop 127 t12494 t13927)
(.stop 159 t12495 t13927)))
(.right true 41250000000000000000000000
(.left true 809547119140625000000000000
(.stop 159 t12478 t13971)
(.stop 191 t12479 t13971))
(.left true 809547119140625000000000000
(.stop 191 t12478 t13970)
(.left false 781250000000000000000000000
(.stop 127 t12494 t13970)
(.stop 159 t12495 t13970)))))
(.right false 198750000000000000000000000
(.left true 809547119140625000000000000
(.right true 41250000000000000000000000
(.left false 843750000000000000000000000
(.stop 127 t12486 t14032)
(.stop 159 t12487 t14032))
(.left false 843750000000000000000000000
(.stop 159 t12486 t14031)
(.stop 159 t12487 t14031)))
(.right true 41250000000000000000000000
(.left false 843750000000000000000000000
(.stop 127 t12484 t14032)
(.stop 191 t12485 t14032))
(.left false 843750000000000000000000000
(.stop 159 t12484 t14031)
(.right false 165625000000000000000000000
(.stop 159 t12485 t14579)
(.stop 159 t12485 t14580)))))
(.right true 41250000000000000000000000
(.left true 809547119140625000000000000
(.left false 843750000000000000000000000
(.stop 127 t12486 t13971)
(.stop 159 t12487 t13971))
(.left false 843750000000000000000000000
(.stop 159 t12484 t13971)
(.right true 24062500000000000000000000
(.stop 127 t12485 t14582)
(.stop 159 t12485 t14581))))
(.left true 809547119140625000000000000
(.left false 843750000000000000000000000
(.stop 159 t12486 t13970)
(.stop 191 t12487 t13970))
(.left false 843750000000000000000000000
(.stop 191 t12484 t13970)
(.left true 840030822753906250000000000
(.stop 159 t12498 t13970)
(.stop 191 t12499 t13970)))))))
(.left false 812500000000000000000000000
(.right false 198750000000000000000000000
(.left true 935103759765625000000000000
(.left false 781250000000000000000000000
(.stop 127 t12500 t13927)
(.stop 127 t12501 t13927))
(.stop 191 t12502 t13927))
(.left true 935103759765625000000000000
(.left false 781250000000000000000000000
(.stop 127 t12500 t13928)
(.stop 255 t12501 t13928))
(.left false 781250000000000000000000000
(.stop 95 t12481 t13928)
(.stop 127 t12482 t13928))))
(.right false 198750000000000000000000000
(.left true 935103759765625000000000000
(.left false 843750000000000000000000000
(.right true 41250000000000000000000000
(.stop 127 t12490 t14032)
(.stop 159 t12490 t14031))
(.right true 41250000000000000000000000
(.stop 159 t12491 t14032)
(.stop 191 t12491 t14031)))
(.left false 843750000000000000000000000
(.stop 159 t12492 t13927)
(.right true 41250000000000000000000000
(.stop 159 t12493 t14032)
(.stop 159 t12493 t14031))))
(.left true 935103759765625000000000000
(.right true 41250000000000000000000000
(.left false 843750000000000000000000000
(.stop 159 t12490 t13971)
(.stop 191 t12491 t13971))
(.left false 843750000000000000000000000
(.stop 159 t12490 t13970)
(.stop 255 t12491 t13970)))
(.left false 843750000000000000000000000
(.right true 41250000000000000000000000
(.stop 127 t12492 t13971)
(.stop 159 t12492 t13970))
(.right true 41250000000000000000000000
(.stop 159 t12493 t13971)
(.stop 191 t12493 t13970))))))))
(.left true 871118164062500000000000000
(.right false 397500000000000000000000000
(.left false 812500000000000000000000000
(.right true 41250000000000000000000000
(.left true 809547119140625000000000000
(.left false 781250000000000000000000000
(.stop 159 t12503 t13845)
(.stop 191 t12504 t13845))
(.left false 781250000000000000000000000
(.stop 127 t12494 t13845)
(.right true 24062500000000000000000000
(.stop 127 t12495 t14043)
(.stop 159 t12495 t14042))))
(.left true 809547119140625000000000000
(.right false 331250000000000000000000000
(.stop 255 t12478 t14040)
(.left false 781250000000000000000000000
(.stop 159 t12503 t14041)
(.stop 159 t12504 t14041)))
(.right false 331250000000000000000000000
(.left false 781250000000000000000000000
(.stop 127 t12494 t14040)
(.stop 159 t12495 t14040))
(.left false 781250000000000000000000000
(.stop 159 t12494 t14041)
(.stop 191 t12495 t14041)))))
(.right true 41250000000000000000000000
(.left true 809547119140625000000000000
(.right true 24062500000000000000000000
(.stop 191 t12483 t14043)
(.left false 843750000000000000000000000
(.stop 159 t12486 t14042)
(.stop 191 t12487 t14042)))
(.left false 843750000000000000000000000
(.right true 24062500000000000000000000
(.stop 127 t12484 t14043)
(.stop 255 t12484 t14042))
(.right true 24062500000000000000000000
(.stop 159 t12485 t14043)
(.right false 331250000000000000000000000
(.stop 159 t12485 t14585)
(.stop 191 t12485 t14586)))))
(.left true 809547119140625000000000000
(.right false 331250000000000000000000000
(.left false 843750000000000000000000000
(.stop 159 t12486 t14040)
(.stop 191 t12487 t14040))
(.left false 843750000000000000000000000
(.stop 191 t12486 t14041)
(.stop 255 t12487 t14041)))
(.right false 331250000000000000000000000
(.left false 843750000000000000000000000
(.stop 255 t12484 t14040)
(.left true 840030822753906250000000000
(.stop 191 t12498 t14040)
(.stop 255 t12499 t14040)))
(.left false 843750000000000000000000000
(.stop 359 t12484 t14041)
(.right true 51562500000000000000000000
(.stop 255 t12485 t14584)
(.stop 319 t12485 t14583)))))))
(.left false 812500000000000000000000000
(.right true 41250000000000000000000000
(.left true 809547119140625000000000000
(.right true 24062500000000000000000000
(.stop 127 t12478 t14053)
(.stop 191 t12478 t14052))
(.left false 781250000000000000000000000
(.stop 159 t12494 t13847)
(.right true 24062500000000000000000000
(.stop 127 t12495 t14053)
(.stop 159 t12495 t14052))))
(.left true 809547119140625000000000000
(.left false 781250000000000000000000000
(.stop 191 t12503 t13846)
(.right false 463750000000000000000000000
(.stop 191 t12504 t14587)
(.stop 191 t12504 t14588)))
(.left false 781250000000000000000000000
(.stop 255 t12494 t13846)
(.right false 463750000000000000000000000
(.stop 255 t12495 t14587)
(.stop 255 t12495 t14588)))))
(.right true 41250000000000000000000000
(.left true 809547119140625000000000000
(.right true 24062500000000000000000000
(.stop 159 t12483 t14053)
(.left false 843750000000000000000000000
(.stop 159 t12486 t14052)
(.stop 159 t12487 t14052)))
(.left false 843750000000000000000000000
(.right true 24062500000000000000000000
(.stop 127 t12484 t14053)
(.stop 191 t12484 t14052))
(.right true 24062500000000000000000000
(.stop 159 t12485 t14053)
(.right false 463750000000000000000000000
(.stop 191 t12485 t14593)
(.stop 191 t12485 t14594)))))
(.left true 809547119140625000000000000
(.left false 843750000000000000000000000
(.right false 463750000000000000000000000
(.stop 255 t12486 t14587)
(.stop 255 t12486 t14588))
(.right true 51562500000000000000000000
(.stop 255 t12487 t14063)
(.stop 359 t12487 t14062)))
(.left false 843750000000000000000000000
(.right false 463750000000000000000000000
(.right true 51562500000000000000000000
(.stop 255 t12484 t14590)
(.stop 255 t12484 t14589))
(.right true 51562500000000000000000000
(.stop 255 t12484 t14592)
(.stop 319 t12484 t14591)))
(.right false 463750000000000000000000000
(.right true 51562500000000000000000000
(.stop 255 t12485 t14590)
(.stop 359 t12485 t14589))
(.right true 51562500000000000000000000
(.stop 319 t12485 t14592)
(.left true 840030822753906250000000000
(.stop 255 t12498 t14591)
(.stop 255 t12499 t14591)))))))))
(.left false 812500000000000000000000000
(.right false 397500000000000000000000000
(.right true 41250000000000000000000000
(.left true 935103759765625000000000000
(.left false 781250000000000000000000000
(.stop 127 t12500 t13845)
(.stop 191 t12501 t13845))
(.left false 781250000000000000000000000
(.stop 127 t12481 t13845)
(.stop 127 t12482 t13845)))
(.left true 935103759765625000000000000
(.left false 781250000000000000000000000
(.stop 159 t12500 t13844)
(.right false 331250000000000000000000000
(.stop 159 t12501 t14040)
(.stop 159 t12501 t14041)))
(.left false 781250000000000000000000000
(.stop 127 t12481 t13844)
(.stop 191 t12482 t13844))))
(.right true 41250000000000000000000000
(.left true 935103759765625000000000000
(.left false 781250000000000000000000000
(.stop 127 t12500 t13847)
(.stop 191 t12501 t13847))
(.left false 781250000000000000000000000
(.stop 127 t12481 t13847)
(.stop 127 t12482 t13847)))
(.left true 935103759765625000000000000
(.left false 781250000000000000000000000
(.stop 159 t12500 t13846)
(.right false 463750000000000000000000000
(.stop 159 t12501 t14587)
(.stop 191 t12501 t14588)))
(.left false 781250000000000000000000000
(.stop 127 t12481 t13846)
(.stop 191 t12482 t13846)))))
(.right false 397500000000000000000000000
(.right true 41250000000000000000000000
(.left true 935103759765625000000000000
(.left false 843750000000000000000000000
(.right true 24062500000000000000000000
(.stop 127 t12490 t14043)
(.stop 191 t12490 t14042))
(.right true 24062500000000000000000000
(.stop 159 t12491 t14043)
(.right false 331250000000000000000000000
(.stop 159 t12491 t14585)
(.stop 159 t12491 t14586))))
(.left false 843750000000000000000000000
(.right true 24062500000000000000000000
(.stop 127 t12492 t14043)
(.stop 159 t12492 t14042))
(.right true 24062500000000000000000000
(.stop 127 t12493 t14043)
(.right false 331250000000000000000000000
(.stop 159 t12493 t14585)
(.stop 159 t12493 t14586)))))
(.left true 935103759765625000000000000
(.left false 843750000000000000000000000
(.right false 331250000000000000000000000
(.stop 191 t12490 t14040)
(.stop 255 t12490 t14041))
(.right false 331250000000000000000000000
(.left true 902809143066406250000000000
(.stop 255 t12509 t14040)
(.stop 191 t12510 t14040))
(.left true 902809143066406250000000000
(.stop 255 t12509 t14041)
(.stop 255 t12510 t14041))))
(.left false 843750000000000000000000000
(.right false 331250000000000000000000000
(.stop 159 t12492 t14040)
(.stop 159 t12492 t14041))
(.right false 331250000000000000000000000
(.stop 255 t12493 t14040)
(.left true 968002014160156250000000000
(.stop 255 t12511 t14041)
(.stop 159 t12512 t14041))))))
(.right true 41250000000000000000000000
(.left true 935103759765625000000000000
(.left false 843750000000000000000000000
(.right true 24062500000000000000000000
(.stop 127 t12490 t14053)
(.stop 159 t12490 t14052))
(.right true 24062500000000000000000000
(.stop 159 t12491 t14053)
(.stop 255 t12491 t14052)))
(.left false 843750000000000000000000000
(.right true 24062500000000000000000000
(.stop 127 t12492 t14053)
(.stop 159 t12492 t14052))
(.right true 24062500000000000000000000
(.stop 127 t12493 t14053)
(.stop 255 t12493 t14052))))
(.left true 935103759765625000000000000
(.left false 843750000000000000000000000
(.right false 463750000000000000000000000
(.stop 255 t12490 t14587)
(.left true 902809143066406250000000000
(.stop 255 t12521 t14588)
(.stop 255 t12522 t14588)))
(.right false 463750000000000000000000000
(.left true 902809143066406250000000000
(.right true 51562500000000000000000000
(.stop 255 t12509 t14590)
(.stop 255 t12509 t14589))
(.stop 359 t12510 t14587))
(.right true 51562500000000000000000000
(.stop 255 t12491 t14592)
(.left true 902809143066406250000000000
(.stop 255 t12509 t14591)
(.stop 255 t12510 t14591)))))
(.left false 843750000000000000000000000
(.right false 463750000000000000000000000
(.stop 191 t12492 t14587)
(.stop 255 t12492 t14588))
(.right false 463750000000000000000000000
(.left true 968002014160156250000000000
(.stop 255 t12511 t14587)
(.stop 159 t12512 t14587))
(.left true 968002014160156250000000000
(.stop 255 t12511 t14588)
(.stop 191 t12512 t14588))))))))))
(.right false 265000000000000000000000000
(.left false 812500000000000000000000000
(.left true 1141547851562500000000000000
(.right false 132500000000000000000000000
(.left true 1070318603515625000000000000
(.stop 95 t12523 t13835)
(.stop 95 t12524 t13835))
(.left true 1070318603515625000000000000
(.right false 198750000000000000000000000
(.stop 95 t12523 t13927)
(.stop 127 t12523 t13928))
(.stop 95 t12524 t13836)))
(.stop 95 t12525 t13833))
(.left true 1141547851562500000000000000
(.right false 132500000000000000000000000
(.left true 1070318603515625000000000000
(.left false 843750000000000000000000000
(.stop 95 t12526 t13835)
(.stop 127 t12527 t13835))
(.stop 95 t12528 t13835))
(.right false 198750000000000000000000000
(.left true 1070318603515625000000000000
(.left false 843750000000000000000000000
(.stop 95 t12526 t13927)
(.stop 127 t12527 t13927))
(.stop 95 t12528 t13927))
(.left true 1070318603515625000000000000
(.left false 843750000000000000000000000
(.stop 127 t12526 t13928)
(.stop 159 t12527 t13928))
(.stop 127 t12528 t13928))))
(.right false 132500000000000000000000000
(.stop 95 t12529 t13835)
(.stop 95 t12529 t13836))))
(.left false 812500000000000000000000000
(.left true 1141547851562500000000000000
(.right false 397500000000000000000000000
(.left true 1070318603515625000000000000
(.left false 781250000000000000000000000
(.stop 95 t14595 t13837)
(.stop 127 t14596 t13837))
(.stop 95 t12524 t13837))
(.left true 1070318603515625000000000000
(.right true 41250000000000000000000000
(.stop 127 t12523 t13847)
(.stop 159 t12523 t13846))
(.stop 95 t12524 t13838)))
(.right false 397500000000000000000000000
(.stop 95 t12525 t13837)
(.stop 95 t12525 t13838)))
(.left true 1141547851562500000000000000
(.right false 397500000000000000000000000
(.left true 1070318603515625000000000000
(.right true 41250000000000000000000000
(.left false 843750000000000000000000000
(.stop 127 t12526 t13845)
(.stop 159 t12527 t13845))
(.left false 843750000000000000000000000
(.stop 127 t12526 t13844)
(.right false 331250000000000000000000000
(.stop 127 t12527 t14040)
(.stop 159 t12527 t14041))))
(.left false 843750000000000000000000000
(.stop 95 t14597 t13837)
(.stop 127 t14598 t13837)))
(.right true 41250000000000000000000000
(.left true 1070318603515625000000000000
(.left false 843750000000000000000000000
(.stop 127 t12526 t13847)
(.stop 159 t12527 t13847))
(.stop 127 t12528 t13847))
(.left true 1070318603515625000000000000
(.left false 843750000000000000000000000
(.stop 159 t12526 t13846)
(.stop 255 t12527 t13846))
(.stop 159 t12528 t13846))))
(.right false 397500000000000000000000000
(.stop 127 t12529 t13837)
(.stop 127 t12529 t13838))))))
(.right false 265000000000000000000000000
(.left true 1001503906250000000000000000
(.right false 132500000000000000000000000
(.left false 937500000000000000000000000
(.left true 871118164062500000000000000
(.right false 66250000000000000000000000
(.left true 809547119140625000000000000
(.stop 255 t12901 t14021)
(.left false 906250000000000000000000000
(.stop 159 t12532 t14021)
(.left true 840030822753906250000000000
(.stop 127 t12578 t14021)
(.stop 159 t12579 t14021))))
(.left true 809547119140625000000000000
(.left false 906250000000000000000000000
(.stop 159 t12530 t14023)
(.stop 255 t12531 t14023))
(.left false 906250000000000000000000000
(.right true 41250000000000000000000000
(.stop 191 t12532 t14601)
(.right false 99375000000000000000000000
(.stop 159 t12532 t14599)
(.stop 159 t12532 t14600)))
(.right true 41250000000000000000000000
(.right false 99375000000000000000000000
(.stop 159 t12533 t14602)
(.stop 191 t12533 t14603))
(.right false 99375000000000000000000000
(.stop 159 t12533 t14599)
(.stop 191 t12533 t14600))))))
(.right false 66250000000000000000000000
(.left true 935103759765625000000000000
(.left false 906250000000000000000000000
(.stop 159 t12538 t14021)
(.left true 902809143066406250000000000
(.stop 159 t12539 t14021)
(.stop 159 t12540 t14021)))
(.left false 906250000000000000000000000
(.stop 127 t12541 t14021)
(.left true 968002014160156250000000000
(.stop 159 t12542 t14021)
(.stop 127 t12543 t14021))))
(.left true 935103759765625000000000000
(.left false 906250000000000000000000000
(.right false 99375000000000000000000000
(.stop 159 t12538 t14577)
(.right true 41250000000000000000000000
(.stop 159 t12538 t14603)
(.stop 159 t12538 t14600)))
(.right true 41250000000000000000000000
(.left true 902809143066406250000000000
(.right false 99375000000000000000000000
(.stop 159 t12539 t14602)
(.stop 159 t12539 t14603))
(.stop 255 t12540 t14601))
(.right false 99375000000000000000000000
(.stop 191 t12544 t14599)
(.stop 255 t12544 t14600))))
(.left false 906250000000000000000000000
(.right false 99375000000000000000000000
(.stop 159 t12541 t14577)
(.stop 191 t12541 t14578))
(.right false 99375000000000000000000000
(.left true 968002014160156250000000000
(.stop 159 t12542 t14577)
(.stop 127 t12543 t14577))
(.right true 41250000000000000000000000
(.left true 968002014160156250000000000
(.stop 159 t12542 t14603)
(.stop 127 t12543 t14603))
(.stop 255 t12547 t14600)))))))
(.left true 871118164062500000000000000
(.right false 66250000000000000000000000
(.left true 809547119140625000000000000
(.left false 968750000000000000000000000
(.stop 127 t12548 t14021)
(.stop 127 t12549 t14021))
(.left false 968750000000000000000000000
(.right false 33125000000000000000000000
(.stop 159 t12550 t14604)
(.stop 159 t12550 t14605))
(.right false 33125000000000000000000000
(.stop 159 t12553 t14604)
(.stop 191 t12553 t14605))))
(.left true 809547119140625000000000000
(.left false 968750000000000000000000000
(.right true 41250000000000000000000000
(.stop 159 t12548 t14601)
(.stop 159 t12548 t14606))
(.right true 41250000000000000000000000
(.stop 159 t12549 t14601)
(.stop 159 t12549 t14606)))
(.left false 968750000000000000000000000
(.right true 41250000000000000000000000
(.right false 99375000000000000000000000
(.stop 191 t12550 t14602)
(.left true 840030822753906250000000000
(.stop 127 t12586 t14603)
(.stop 159 t12587 t14603)))
(.right false 99375000000000000000000000
(.stop 159 t12550 t14599)
(.stop 191 t12550 t14600)))
(.right true 41250000000000000000000000
(.right false 99375000000000000000000000
(.stop 191 t12553 t14602)
(.left true 840030822753906250000000000
(.stop 159 t12554 t14603)
(.stop 159 t12555 t14603)))
(.right false 99375000000000000000000000
(.stop 191 t12553 t14599)
(.stop 255 t12553 t14600))))))
(.right false 66250000000000000000000000
(.left false 968750000000000000000000000
(.left true 935103759765625000000000000
(.left true 902809143066406250000000000
(.right false 33125000000000000000000000
(.stop 159 t12556 t14604)
(.stop 159 t12556 t14605))
(.left false 953125000000000000000000000
(.stop 159 t12590 t14021)
(.stop 159 t12591 t14021)))
(.left true 968002014160156250000000000
(.left false 953125000000000000000000000
(.stop 159 t12558 t14021)
(.stop 159 t12559 t14021))
(.stop 159 t12560 t14021)))
(.left true 935103759765625000000000000
(.left true 902809143066406250000000000
(.right false 33125000000000000000000000
(.stop 159 t12561 t14604)
(.stop 191 t12561 t14605))
(.right false 33125000000000000000000000
(.stop 159 t12562 t14604)
(.left false 984375000000000000000000000
(.stop 159 t12567 t14605)
(.stop 159 t12568 t14605))))
(.left true 968002014160156250000000000
(.left false 984375000000000000000000000
(.stop 191 t12563 t14021)
(.right false 33125000000000000000000000
(.stop 127 t12564 t14604)
(.stop 159 t12564 t14605)))
(.left false 984375000000000000000000000
(.stop 159 t12565 t14021)
(.stop 159 t12566 t14021)))))
(.left true 935103759765625000000000000
(.left false 968750000000000000000000000
(.right true 41250000000000000000000000
(.left true 902809143066406250000000000
(.right false 99375000000000000000000000
(.stop 159 t12556 t14602)
(.stop 191 t12556 t14603))
(.right false 99375000000000000000000000
(.stop 159 t12557 t14602)
(.stop 255 t12557 t14603)))
(.right false 99375000000000000000000000
(.left true 902809143066406250000000000
(.stop 159 t12556 t14599)
(.stop 159 t12557 t14599))
(.left true 902809143066406250000000000
(.stop 191 t12556 t14600)
(.stop 191 t12557 t14600))))
(.right true 41250000000000000000000000
(.left true 902809143066406250000000000
(.right false 99375000000000000000000000
(.stop 191 t12561 t14602)
(.left false 984375000000000000000000000
(.stop 159 t12592 t14603)
(.stop 159 t12593 t14603)))
(.right false 99375000000000000000000000
(.left false 984375000000000000000000000
(.stop 159 t12567 t14602)
(.stop 159 t12568 t14602))
(.left false 984375000000000000000000000
(.stop 159 t12567 t14603)
(.stop 191 t12568 t14603))))
(.right false 99375000000000000000000000
(.left true 902809143066406250000000000
(.stop 159 t12561 t14599)
(.stop 191 t12562 t14599))
(.left true 902809143066406250000000000
(.stop 191 t12561 t14600)
(.stop 255 t12562 t14600)))))
(.left false 968750000000000000000000000
(.right true 41250000000000000000000000
(.left true 968002014160156250000000000
(.left false 953125000000000000000000000
(.stop 159 t12558 t14601)
(.stop 255 t12559 t14601))
(.left false 953125000000000000000000000
(.stop 159 t12938 t14601)
(.stop 159 t12939 t14601)))
(.right false 99375000000000000000000000
(.left true 968002014160156250000000000
(.stop 159 t12569 t14599)
(.stop 159 t12560 t14599))
(.left true 968002014160156250000000000
(.stop 191 t12569 t14600)
(.stop 159 t12560 t14600))))
(.right true 41250000000000000000000000
(.left true 968002014160156250000000000
(.left false 984375000000000000000000000
(.right false 99375000000000000000000000
(.stop 159 t12563 t14602)
(.stop 159 t12563 t14603))
(.right false 99375000000000000000000000
(.stop 159 t12564 t14602)
(.stop 191 t12564 t14603)))
(.left false 984375000000000000000000000
(.stop 191 t12565 t14601)
(.right false 99375000000000000000000000
(.stop 159 t12566 t14602)
(.stop 159 t12566 t14603))))
(.right false 99375000000000000000000000
(.left true 968002014160156250000000000
(.stop 191 t12570 t14599)
(.stop 191 t12571 t14599))
(.left true 968002014160156250000000000
(.stop 255 t12570 t14600)
(.stop 191 t12571 t14600)))))))))
(.left false 937500000000000000000000000
(.left true 871118164062500000000000000
(.right false 198750000000000000000000000
(.right true 41250000000000000000000000
(.left true 809547119140625000000000000
(.left false 906250000000000000000000000
(.stop 159 t12530 t14032)
(.stop 159 t12531 t14032))
(.left false 906250000000000000000000000
(.right true 24062500000000000000000000
(.stop 159 t12532 t14608)
(.stop 191 t12532 t14607))
(.right true 24062500000000000000000000
(.stop 159 t12533 t14608)
(.left true 840030822753906250000000000
(.stop 159 t12578 t14607)
(.stop 159 t12579 t14607)))))
(.left true 809547119140625000000000000
(.left false 906250000000000000000000000
(.stop 191 t12530 t14031)
(.stop 191 t12531 t14031))
(.left false 906250000000000000000000000
(.right false 165625000000000000000000000
(.stop 191 t12532 t14579)
(.stop 191 t12532 t14580))
(.right false 165625000000000000000000000
(.stop 191 t12533 t14579)
(.stop 255 t12533 t14580)))))
(.right true 41250000000000000000000000
(.left true 809547119140625000000000000
(.left false 906250000000000000000000000
(.stop 159 t12530 t13971)
(.stop 191 t12531 t13971))
(.left false 906250000000000000000000000
(.right true 24062500000000000000000000
(.stop 159 t12532 t14582)
(.stop 191 t12532 t14581))
(.right true 24062500000000000000000000
(.stop 159 t12533 t14582)
(.stop 255 t12533 t14581))))
(.left true 809547119140625000000000000
(.left false 906250000000000000000000000
(.stop 191 t12530 t13970)
(.stop 255 t12531 t13970))
(.left false 906250000000000000000000000
(.left true 840030822753906250000000000
(.stop 191 t12575 t13970)
(.stop 255 t12577 t13970))
(.right false 231875000000000000000000000
(.left true 840030822753906250000000000
(.stop 159 t12578 t14609)
(.stop 191 t12579 t14609))
(.left true 840030822753906250000000000
(.stop 191 t12578 t14610)
(.stop 255 t12579 t14610)))))))
(.right false 198750000000000000000000000
(.left true 935103759765625000000000000
(.left false 906250000000000000000000000
(.right true 41250000000000000000000000
(.right true 24062500000000000000000000
(.stop 159 t12538 t14608)
(.stop 191 t12538 t14607))
(.right false 165625000000000000000000000
(.stop 191 t12538 t14579)
(.stop 191 t12538 t14580)))
(.right true 41250000000000000000000000
(.right true 24062500000000000000000000
(.stop 255 t12544 t14608)
(.left true 902809143066406250000000000
(.stop 191 t12539 t14607)
(.stop 191 t12540 t14607)))
(.right false 165625000000000000000000000
(.left true 902809143066406250000000000
(.stop 191 t12539 t14579)
(.stop 191 t12540 t14579))
(.left true 902809143066406250000000000
(.stop 191 t12539 t14580)
(.stop 191 t12540 t14580)))))
(.left false 906250000000000000000000000
(.right true 41250000000000000000000000
(.left true 968002014160156250000000000
(.stop 159 t12582 t14032)
(.stop 127 t12583 t14032))
(.right false 165625000000000000000000000
(.stop 159 t12541 t14579)
(.stop 191 t12541 t14580)))
(.right true 41250000000000000000000000
(.right true 24062500000000000000000000
(.stop 255 t12547 t14608)
(.left true 968002014160156250000000000
(.stop 191 t12542 t14607)
(.stop 159 t12543 t14607)))
(.right false 165625000000000000000000000
(.left true 968002014160156250000000000
(.stop 159 t12542 t14579)
(.stop 159 t12543 t14579))
(.left true 968002014160156250000000000
(.stop 191 t12542 t14580)
(.stop 159 t12543 t14580))))))
(.right true 41250000000000000000000000
(.left true 935103759765625000000000000
(.left false 906250000000000000000000000
(.right true 24062500000000000000000000
(.stop 159 t12538 t14582)
(.stop 191 t12538 t14581))
(.right true 24062500000000000000000000
(.stop 255 t12544 t14582)
(.left true 902809143066406250000000000
(.stop 191 t12539 t14581)
(.stop 191 t12540 t14581))))
(.left false 906250000000000000000000000
(.right true 24062500000000000000000000
(.stop 159 t12541 t14582)
(.stop 191 t12541 t14581))
(.right true 24062500000000000000000000
(.stop 255 t12547 t14582)
(.left true 968002014160156250000000000
(.stop 191 t12542 t14581)
(.stop 159 t12543 t14581)))))
(.left true 935103759765625000000000000
(.left false 906250000000000000000000000
(.left true 902809143066406250000000000
(.right false 231875000000000000000000000
(.stop 191 t12580 t14609)
(.stop 191 t12580 t14610))
(.stop 319 t12581 t13970))
(.left true 902809143066406250000000000
(.right false 231875000000000000000000000
(.stop 255 t12539 t14609)
(.stop 319 t12539 t14610))
(.right false 231875000000000000000000000
(.stop 255 t12540 t14609)
(.stop 319 t12540 t14610))))
(.left false 906250000000000000000000000
(.left true 968002014160156250000000000
(.stop 255 t12582 t13970)
(.stop 159 t12583 t13970))
(.left true 968002014160156250000000000
(.right false 231875000000000000000000000
(.stop 255 t12542 t14609)
(.stop 255 t12542 t14610))
(.stop 255 t12543 t13970)))))))
(.left true 871118164062500000000000000
(.right false 198750000000000000000000000
(.right true 41250000000000000000000000
(.left true 809547119140625000000000000
(.left false 968750000000000000000000000
(.stop 191 t12548 t14032)
(.stop 191 t12549 t14032))
(.left false 968750000000000000000000000
(.right true 24062500000000000000000000
(.stop 255 t12550 t14608)
(.left true 840030822753906250000000000
(.stop 159 t12586 t14607)
(.stop 191 t12587 t14607)))
(.right true 24062500000000000000000000
(.left true 840030822753906250000000000
(.stop 127 t12554 t14608)
(.stop 159 t12555 t14608))
(.right false 165625000000000000000000000
(.stop 191 t12553 t14611)
(.stop 191 t12553 t14612)))))
(.left true 809547119140625000000000000
(.left false 968750000000000000000000000
(.stop 255 t12548 t14031)
(.stop 255 t12549 t14031))
(.left false 968750000000000000000000000
(.right false 165625000000000000000000000
(.stop 255 t12550 t14579)
(.stop 319 t12550 t14580))
(.right false 165625000000000000000000000
(.stop 255 t12553 t14579)
(.left true 840030822753906250000000000
(.stop 159 t12554 t14580)
(.stop 255 t12555 t14580))))))
(.right true 41250000000000000000000000
(.left true 809547119140625000000000000
(.left false 968750000000000000000000000
(.stop 255 t12548 t13971)
(.stop 319 t12549 t13971))
(.left false 968750000000000000000000000
(.right true 24062500000000000000000000
(.stop 255 t12550 t14582)
(.left true 840030822753906250000000000
(.stop 159 t12586 t14581)
(.stop 191 t12587 t14581)))
(.right true 24062500000000000000000000
(.left true 840030822753906250000000000
(.stop 159 t12554 t14582)
(.stop 159 t12555 t14582))
(.left true 840030822753906250000000000
(.stop 159 t12554 t14581)
(.stop 191 t12555 t14581)))))
(.left true 809547119140625000000000000
(.left false 968750000000000000000000000
(.stop 255 t12548 t13970)
(.stop 255 t12549 t13970))
(.left false 968750000000000000000000000
(.right false 231875000000000000000000000
(.left true 840030822753906250000000000
(.stop 191 t12586 t14609)
(.stop 255 t12587 t14609))
(.left true 840030822753906250000000000
(.stop 191 t12586 t14610)
(.stop 255 t12587 t14610)))
(.right false 231875000000000000000000000
(.left true 840030822753906250000000000
(.stop 191 t12554 t14609)
(.stop 255 t12555 t14609))
(.right true 51562500000000000000000000
(.stop 319 t12553 t14614)
(.stop 319 t12553 t14613)))))))
(.right false 198750000000000000000000000
(.left true 935103759765625000000000000
(.right true 41250000000000000000000000
(.left false 968750000000000000000000000
(.right true 24062500000000000000000000
(.left true 902809143066406250000000000
(.stop 191 t12556 t14608)
(.stop 191 t12557 t14608))
(.left true 902809143066406250000000000
(.right false 165625000000000000000000000
(.stop 159 t12556 t14611)
(.stop 191 t12556 t14612))
(.left false 953125000000000000000000000
(.stop 159 t12590 t14607)
(.stop 191 t12591 t14607))))
(.right true 24062500000000000000000000
(.left true 902809143066406250000000000
(.left false 984375000000000000000000000
(.stop 159 t12592 t14608)
(.stop 159 t12593 t14608))
(.left false 984375000000000000000000000
(.stop 159 t12567 t14608)
(.stop 159 t12568 t14608)))
(.left true 902809143066406250000000000
(.right false 165625000000000000000000000
(.stop 191 t12561 t14611)
(.stop 191 t12561 t14612))
(.left false 984375000000000000000000000
(.stop 255 t12567 t14607)
(.stop 255 t12568 t14607)))))
(.left false 968750000000000000000000000
(.right false 165625000000000000000000000
(.left true 902809143066406250000000000
(.stop 255 t12556 t14579)
(.stop 255 t12557 t14579))
(.left true 902809143066406250000000000
(.stop 255 t12556 t14580)
(.stop 319 t12557 t14580)))
(.right false 165625000000000000000000000
(.left true 902809143066406250000000000
(.stop 255 t12561 t14579)
(.stop 359 t12562 t14579))
(.left true 902809143066406250000000000
(.stop 319 t12561 t14580)
(.left false 984375000000000000000000000
(.stop 255 t12567 t14580)
(.stop 255 t12568 t14580))))))
(.left false 968750000000000000000000000
(.right true 41250000000000000000000000
(.right true 24062500000000000000000000
(.left true 968002014160156250000000000
(.stop 191 t12569 t14608)
(.stop 159 t12560 t14608))
(.left true 968002014160156250000000000
(.left false 953125000000000000000000000
(.stop 159 t12558 t14607)
(.stop 191 t12559 t14607))
(.stop 191 t12560 t14607)))
(.right false 165625000000000000000000000
(.left true 968002014160156250000000000
(.stop 255 t12569 t14579)
(.stop 191 t12560 t14579))
(.left true 968002014160156250000000000
(.stop 255 t12569 t14580)
(.stop 191 t12560 t14580))))
(.right true 41250000000000000000000000
(.right true 24062500000000000000000000
(.left true 968002014160156250000000000
(.left false 984375000000000000000000000
(.stop 159 t12563 t14608)
(.stop 159 t12564 t14608))
(.left false 984375000000000000000000000
(.stop 159 t12565 t14608)
(.stop 159 t12566 t14608)))
(.left true 968002014160156250000000000
(.left false 984375000000000000000000000
(.stop 191 t12563 t14607)
(.stop 255 t12564 t14607))
(.left false 984375000000000000000000000
(.stop 159 t12565 t14607)
(.stop 191 t12566 t14607))))
(.right false 165625000000000000000000000
(.left true 968002014160156250000000000
(.stop 319 t12570 t14579)
(.stop 255 t12571 t14579))
(.left true 968002014160156250000000000
(.left false 984375000000000000000000000
(.stop 191 t12563 t14580)
(.stop 255 t12564 t14580))
(.stop 319 t12571 t14580))))))
(.right true 41250000000000000000000000
(.left true 935103759765625000000000000
(.left false 968750000000000000000000000
(.right true 24062500000000000000000000
(.left true 902809143066406250000000000
(.stop 191 t12556 t14582)
(.stop 191 t12557 t14582))
(.left true 902809143066406250000000000
(.stop 255 t12556 t14581)
(.left false 953125000000000000000000000
(.stop 191 t12590 t14581)
(.stop 191 t12591 t14581))))
(.right true 24062500000000000000000000
(.left true 902809143066406250000000000
(.left false 984375000000000000000000000
(.stop 159 t12592 t14582)
(.stop 159 t12593 t14582))
(.left false 984375000000000000000000000
(.stop 159 t12567 t14582)
(.stop 191 t12568 t14582)))
(.left true 902809143066406250000000000
(.left false 984375000000000000000000000
(.stop 191 t12592 t14581)
(.stop 191 t12593 t14581))
(.left false 984375000000000000000000000
(.stop 191 t12567 t14581)
(.stop 255 t12568 t14581)))))
(.left false 968750000000000000000000000
(.right true 24062500000000000000000000
(.left true 968002014160156250000000000
(.stop 191 t12569 t14582)
(.stop 159 t12560 t14582))
(.left true 968002014160156250000000000
(.left false 953125000000000000000000000
(.stop 159 t12558 t14581)
(.stop 191 t12559 t14581))
(.stop 191 t12560 t14581)))
(.right true 24062500000000000000000000
(.left true 968002014160156250000000000
(.left false 984375000000000000000000000
(.stop 159 t12563 t14582)
(.stop 159 t12564 t14582))
(.left false 984375000000000000000000000
(.stop 159 t12565 t14582)
(.stop 159 t12566 t14582)))
(.left true 968002014160156250000000000
(.left false 984375000000000000000000000
(.stop 191 t12563 t14581)
(.stop 191 t12564 t14581))
(.left false 984375000000000000000000000
(.stop 191 t12565 t14581)
(.stop 191 t12566 t14581))))))
(.left true 935103759765625000000000000
(.left false 968750000000000000000000000
(.left true 902809143066406250000000000
(.right false 231875000000000000000000000
(.stop 359 t12556 t14609)
(.right true 51562500000000000000000000
(.stop 255 t12556 t14614)
(.stop 255 t12556 t14613)))
(.right false 231875000000000000000000000
(.left false 953125000000000000000000000
(.stop 191 t12590 t14609)
(.stop 255 t12591 t14609))
(.left false 953125000000000000000000000
(.stop 255 t12590 t14610)
(.stop 255 t12591 t14610))))
(.right false 231875000000000000000000000
(.left true 902809143066406250000000000
(.left false 984375000000000000000000000
(.stop 255 t12592 t14609)
(.stop 255 t12593 t14609))
(.left false 984375000000000000000000000
(.stop 255 t12567 t14609)
(.stop 255 t12568 t14609)))
(.left true 902809143066406250000000000
(.right true 51562500000000000000000000
(.stop 255 t12561 t14614)
(.stop 319 t12561 t14613))
(.left false 984375000000000000000000000
(.stop 319 t12567 t14610)
(.stop 359 t12568 t14610)))))
(.left false 968750000000000000000000000
(.left true 968002014160156250000000000
(.right false 231875000000000000000000000
(.left false 953125000000000000000000000
(.stop 191 t12558 t14609)
(.stop 255 t12559 t14609))
(.left false 953125000000000000000000000
(.stop 255 t12558 t14610)
(.stop 255 t12559 t14610)))
(.left false 953125000000000000000000000
(.stop 255 t12938 t13970)
(.stop 319 t12939 t13970)))
(.left true 968002014160156250000000000
(.right false 231875000000000000000000000
(.left false 984375000000000000000000000
(.stop 255 t12563 t14609)
(.stop 255 t12564 t14609))
(.left false 984375000000000000000000000
(.stop 255 t12563 t14610)
(.stop 319 t12564 t14610)))
(.right false 231875000000000000000000000
(.left false 984375000000000000000000000
(.stop 191 t12565 t14609)
(.stop 255 t12566 t14609))
(.left false 984375000000000000000000000
(.stop 255 t12565 t14610)
(.stop 255 t12566 t14610)))))))))))
(.left false 937500000000000000000000000
(.left true 1141547851562500000000000000
(.right false 132500000000000000000000000
(.left true 1070318603515625000000000000
(.left false 906250000000000000000000000
(.right false 66250000000000000000000000
(.stop 127 t12594 t14021)
(.stop 127 t12594 t14023))
(.right false 66250000000000000000000000
(.stop 127 t12596 t14021)
(.stop 191 t12596 t14023)))
(.left false 906250000000000000000000000
(.stop 95 t12595 t13835)
(.stop 127 t12597 t13835)))
(.right false 198750000000000000000000000
(.left true 1070318603515625000000000000
(.left false 906250000000000000000000000
(.stop 255 t12594 t13927)
(.right true 41250000000000000000000000
(.stop 159 t12596 t14032)
(.stop 191 t12596 t14031)))
(.left false 906250000000000000000000000
(.stop 95 t12595 t13927)
(.stop 127 t12597 t13927)))
(.left true 1070318603515625000000000000
(.left false 906250000000000000000000000
(.right true 41250000000000000000000000
(.stop 127 t12594 t13971)
(.stop 159 t12594 t13970))
(.right true 41250000000000000000000000
(.stop 191 t12596 t13971)
(.stop 255 t12596 t13970)))
(.left false 906250000000000000000000000
(.stop 127 t12595 t13928)
(.stop 127 t12597 t13928)))))
(.right false 132500000000000000000000000
(.stop 127 t12598 t13835)
(.left false 906250000000000000000000000
(.stop 95 t12599 t13836)
(.stop 127 t12600 t13836))))
(.left true 1141547851562500000000000000
(.right false 132500000000000000000000000
(.left false 968750000000000000000000000
(.left true 1070318603515625000000000000
(.right false 66250000000000000000000000
(.stop 159 t12601 t14021)
(.right false 99375000000000000000000000
(.stop 159 t12601 t14577)
(.left true 1035609436035156250000000000
(.stop 159 t12607 t14578)
(.stop 127 t12608 t14578))))
(.stop 159 t12602 t13835))
(.left true 1070318603515625000000000000
(.right false 66250000000000000000000000
(.left true 1035609436035156250000000000
(.stop 159 t12603 t14021)
(.stop 127 t12604 t14021))
(.right true 41250000000000000000000000
(.left true 1035609436035156250000000000
(.stop 255 t12603 t14601)
(.stop 127 t12604 t14601))
(.right false 99375000000000000000000000
(.stop 191 t12605 t14599)
(.stop 255 t12605 t14600))))
(.right false 66250000000000000000000000
(.stop 127 t12606 t14021)
(.stop 127 t12606 t14023))))
(.right false 198750000000000000000000000
(.left false 968750000000000000000000000
(.left true 1070318603515625000000000000
(.right true 41250000000000000000000000
(.left true 1035609436035156250000000000
(.stop 191 t12607 t14032)
(.stop 127 t12608 t14032))
(.right false 165625000000000000000000000
(.stop 159 t12601 t14579)
(.stop 191 t12601 t14580)))
(.stop 127 t12602 t13927))
(.left true 1070318603515625000000000000
(.right true 41250000000000000000000000
(.right true 24062500000000000000000000
(.left true 1035609436035156250000000000
(.stop 159 t12603 t14608)
(.stop 127 t12604 t14608))
(.left true 1035609436035156250000000000
(.stop 191 t12603 t14607)
(.stop 127 t12604 t14607)))
(.right false 165625000000000000000000000
(.stop 319 t12605 t14579)
(.left true 1035609436035156250000000000
(.stop 191 t12603 t14580)
(.stop 159 t12604 t14580))))
(.right true 41250000000000000000000000
(.stop 127 t12606 t14032)
(.stop 127 t12606 t14031))))
(.left true 1070318603515625000000000000
(.left false 968750000000000000000000000
(.right true 41250000000000000000000000
(.right true 24062500000000000000000000
(.stop 159 t12601 t14582)
(.stop 191 t12601 t14581))
(.left true 1035609436035156250000000000
(.stop 255 t12607 t13970)
(.stop 159 t12608 t13970)))
(.right true 41250000000000000000000000
(.right true 24062500000000000000000000
(.left true 1035609436035156250000000000
(.stop 159 t12603 t14582)
(.stop 127 t12604 t14582))
(.left true 1035609436035156250000000000
(.stop 191 t12603 t14581)
(.stop 159 t12604 t14581)))
(.left true 1035609436035156250000000000
(.left false 984375000000000000000000000
(.stop 191 t12609 t13970)
(.stop 255 t12610 t13970))
(.stop 191 t12604 t13970))))
(.left false 968750000000000000000000000
(.stop 255 t12602 t13928)
(.right true 41250000000000000000000000
(.stop 127 t12606 t13971)
(.stop 159 t12606 t13970))))))
(.right false 132500000000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t12611 t13835)
(.stop 127 t12612 t13835))
(.right false 198750000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t12611 t13927)
(.stop 127 t12612 t13927))
(.left false 968750000000000000000000000
(.stop 127 t12611 t13928)
(.stop 159 t12612 t13928)))))))
(.left true 1001503906250000000000000000
(.right false 397500000000000000000000000
(.left true 871118164062500000000000000
(.left false 937500000000000000000000000
(.right true 41250000000000000000000000
(.left true 809547119140625000000000000
(.right true 24062500000000000000000000
(.left false 906250000000000000000000000
(.stop 159 t12530 t14043)
(.stop 159 t12531 t14043))
(.left false 906250000000000000000000000
(.stop 191 t12530 t14042)
(.stop 255 t12531 t14042)))
(.right true 24062500000000000000000000
(.left false 906250000000000000000000000
(.right false 331250000000000000000000000
(.stop 159 t12532 t14617)
(.stop 159 t12532 t14618))
(.right false 331250000000000000000000000
(.stop 191 t12533 t14617)
(.stop 191 t12533 t14618)))
(.left false 906250000000000000000000000
(.right false 331250000000000000000000000
(.stop 191 t12532 t14585)
(.stop 191 t12532 t14586))
(.right false 331250000000000000000000000
(.stop 255 t12533 t14585)
(.stop 255 t12533 t14586)))))
(.right false 331250000000000000000000000
(.left true 809547119140625000000000000
(.left false 906250000000000000000000000
(.stop 255 t12530 t14040)
(.stop 255 t12531 t14040))
(.left false 906250000000000000000000000
(.right true 51562500000000000000000000
(.stop 319 t12532 t14616)
(.left true 840030822753906250000000000
(.stop 191 t12575 t14615)
(.stop 255 t12577 t14615)))
(.right true 51562500000000000000000000
(.left true 840030822753906250000000000
(.stop 191 t12578 t14616)
(.stop 255 t12579 t14616))
(.left true 840030822753906250000000000
(.stop 255 t12578 t14615)
(.stop 319 t12579 t14615)))))
(.left true 809547119140625000000000000
(.left false 906250000000000000000000000
(.stop 255 t12530 t14041)
(.right true 51562500000000000000000000
(.stop 191 t12531 t14584)
(.stop 255 t12531 t14583)))
(.left false 906250000000000000000000000
(.right true 51562500000000000000000000
(.stop 319 t12532 t14584)
(.left true 840030822753906250000000000
(.stop 255 t12575 t14583)
(.stop 255 t12577 t14583)))
(.right true 51562500000000000000000000
(.left true 840030822753906250000000000
(.stop 191 t12578 t14584)
(.stop 255 t12579 t14584))
(.left true 840030822753906250000000000
(.stop 255 t12578 t14583)
(.stop 319 t12579 t14583)))))))
(.right true 41250000000000000000000000
(.right true 24062500000000000000000000
(.left true 809547119140625000000000000
(.left false 968750000000000000000000000
(.stop 159 t12548 t14043)
(.stop 159 t12549 t14043))
(.left false 968750000000000000000000000
(.right false 331250000000000000000000000
(.stop 255 t12550 t14617)
(.stop 255 t12550 t14618))
(.right false 331250000000000000000000000
(.left true 840030822753906250000000000
(.stop 159 t12554 t14617)
(.stop 159 t12555 t14617))
(.left true 840030822753906250000000000
(.stop 159 t12554 t14618)
(.stop 159 t12555 t14618)))))
(.left true 809547119140625000000000000
(.left false 968750000000000000000000000
(.stop 319 t12548 t14042)
(.stop 319 t12549 t14042))
(.left false 968750000000000000000000000
(.right false 331250000000000000000000000
(.stop 319 t12550 t14585)
(.stop 319 t12550 t14586))
(.right false 331250000000000000000000000
(.left true 840030822753906250000000000
(.stop 159 t12554 t14585)
(.stop 191 t12555 t14585))
(.left true 840030822753906250000000000
(.stop 159 t12554 t14586)
(.stop 191 t12555 t14586))))))
(.right false 331250000000000000000000000
(.left true 809547119140625000000000000
(.left false 968750000000000000000000000
(.right true 51562500000000000000000000
(.stop 191 t12548 t14616)
(.stop 255 t12548 t14615))
(.right true 51562500000000000000000000
(.stop 191 t12549 t14616)
(.stop 255 t12549 t14615)))
(.left false 968750000000000000000000000
(.right true 51562500000000000000000000
(.left true 840030822753906250000000000
(.stop 191 t12586 t14616)
(.stop 255 t12587 t14616))
(.left true 840030822753906250000000000
(.stop 255 t12586 t14615)
(.stop 319 t12587 t14615)))
(.right true 51562500000000000000000000
(.left true 840030822753906250000000000
(.stop 255 t12554 t14616)
(.stop 255 t12555 t14616))
(.left true 840030822753906250000000000
(.stop 255 t12554 t14615)
(.stop 319 t12555 t14615)))))
(.left true 809547119140625000000000000
(.left false 968750000000000000000000000
(.right true 51562500000000000000000000
(.stop 191 t12548 t14584)
(.stop 255 t12548 t14583))
(.right true 51562500000000000000000000
(.stop 191 t12549 t14584)
(.stop 255 t12549 t14583)))
(.left false 968750000000000000000000000
(.right true 51562500000000000000000000
(.left true 840030822753906250000000000
(.stop 255 t12586 t14584)
(.stop 255 t12587 t14584))
(.left true 840030822753906250000000000
(.stop 255 t12586 t14583)
(.stop 319 t12587 t14583)))
(.right true 51562500000000000000000000
(.left true 840030822753906250000000000
(.stop 255 t12554 t14584)
(.stop 255 t12555 t14584))
(.left true 840030822753906250000000000
(.stop 255 t12554 t14583)
(.stop 319 t12555 t14583))))))))
(.left false 937500000000000000000000000
(.right true 41250000000000000000000000
(.left true 935103759765625000000000000
(.left false 906250000000000000000000000
(.right true 24062500000000000000000000
(.left true 902809143066406250000000000
(.stop 159 t12580 t14043)
(.stop 159 t12581 t14043))
(.right false 331250000000000000000000000
(.stop 191 t12538 t14585)
(.stop 255 t12538 t14586)))
(.right true 24062500000000000000000000
(.left true 902809143066406250000000000
(.right false 331250000000000000000000000
(.stop 159 t12539 t14617)
(.stop 159 t12539 t14618))
(.right false 331250000000000000000000000
(.stop 159 t12540 t14617)
(.stop 159 t12540 t14618)))
(.right false 331250000000000000000000000
(.left true 902809143066406250000000000
(.stop 191 t12539 t14585)
(.stop 191 t12540 t14585))
(.left true 902809143066406250000000000
(.stop 191 t12539 t14586)
(.stop 191 t12540 t14586)))))
(.left false 906250000000000000000000000
(.right true 24062500000000000000000000
(.left true 968002014160156250000000000
(.stop 159 t12582 t14043)
(.stop 127 t12583 t14043))
(.right false 331250000000000000000000000
(.stop 191 t12541 t14585)
(.stop 191 t12541 t14586)))
(.right true 24062500000000000000000000
(.left true 968002014160156250000000000
(.right false 331250000000000000000000000
(.stop 159 t12542 t14617)
(.stop 159 t12542 t14618))
(.stop 159 t12543 t14043))
(.right false 331250000000000000000000000
(.left true 968002014160156250000000000
(.stop 191 t12542 t14585)
(.stop 159 t12543 t14585))
(.left true 968002014160156250000000000
(.stop 191 t12542 t14586)
(.stop 159 t12543 t14586))))))
(.left true 935103759765625000000000000
(.right false 331250000000000000000000000
(.left false 906250000000000000000000000
(.left true 902809143066406250000000000
(.right true 51562500000000000000000000
(.stop 255 t12580 t14616)
(.stop 255 t12580 t14615))
(.right true 51562500000000000000000000
(.stop 255 t12581 t14616)
(.stop 255 t12581 t14615)))
(.left true 902809143066406250000000000
(.right true 51562500000000000000000000
(.stop 319 t12539 t14616)
(.stop 359 t12539 t14615))
(.right true 51562500000000000000000000
(.stop 319 t12540 t14616)
(.stop 359 t12540 t14615))))
(.left false 906250000000000000000000000
(.left true 902809143066406250000000000
(.right true 51562500000000000000000000
(.stop 255 t12580 t14584)
(.stop 319 t12580 t14583))
(.right true 51562500000000000000000000
(.stop 255 t12581 t14584)
(.stop 255 t12581 t14583)))
(.right true 51562500000000000000000000
(.left true 902809143066406250000000000
(.stop 319 t12539 t14584)
(.stop 319 t12540 t14584))
(.left true 902809143066406250000000000
(.stop 359 t12539 t14583)
(.stop 359 t12540 t14583)))))
(.left false 906250000000000000000000000
(.right false 331250000000000000000000000
(.left true 968002014160156250000000000
(.stop 319 t12582 t14040)
(.stop 191 t12583 t14040))
(.left true 968002014160156250000000000
(.right true 51562500000000000000000000
(.stop 255 t12582 t14584)
(.stop 255 t12582 t14583))
(.stop 255 t12583 t14041)))
(.right false 331250000000000000000000000
(.left true 968002014160156250000000000
(.right true 51562500000000000000000000
(.stop 255 t12542 t14616)
(.stop 319 t12542 t14615))
(.left false 921875000000000000000000000
(.stop 191 t12617 t14040)
(.stop 255 t12618 t14040)))
(.left true 968002014160156250000000000
(.right true 51562500000000000000000000
(.stop 255 t12542 t14584)
(.stop 359 t12542 t14583))
(.right true 51562500000000000000000000
(.stop 255 t12543 t14584)
(.stop 255 t12543 t14583)))))))
(.right true 41250000000000000000000000
(.left true 935103759765625000000000000
(.left false 968750000000000000000000000
(.right true 24062500000000000000000000
(.right false 331250000000000000000000000
(.left true 902809143066406250000000000
(.stop 191 t12556 t14617)
(.stop 191 t12557 t14617))
(.left true 902809143066406250000000000
(.stop 191 t12556 t14618)
(.stop 255 t12557 t14618)))
(.right false 331250000000000000000000000
(.left true 902809143066406250000000000
(.stop 255 t12556 t14585)
(.stop 319 t12557 t14585))
(.left true 902809143066406250000000000
(.stop 255 t12556 t14586)
(.stop 255 t12557 t14586))))
(.right true 24062500000000000000000000
(.right false 331250000000000000000000000
(.left true 902809143066406250000000000
(.left false 984375000000000000000000000
(.stop 159 t12592 t14617)
(.stop 159 t12593 t14617))
(.left false 984375000000000000000000000
(.stop 159 t12567 t14617)
(.stop 191 t12568 t14617)))
(.left true 902809143066406250000000000
(.left false 984375000000000000000000000
(.stop 159 t12592 t14618)
(.stop 159 t12593 t14618))
(.left false 984375000000000000000000000
(.stop 159 t12567 t14618)
(.stop 191 t12568 t14618))))
(.right false 331250000000000000000000000
(.left true 902809143066406250000000000
(.stop 319 t12561 t14585)
(.left false 984375000000000000000000000
(.stop 191 t12567 t14585)
(.stop 255 t12568 t14585)))
(.left true 902809143066406250000000000
(.stop 255 t12561 t14586)
(.left false 984375000000000000000000000
(.stop 191 t12567 t14586)
(.stop 255 t12568 t14586))))))
(.left false 968750000000000000000000000
(.right true 24062500000000000000000000
(.left true 968002014160156250000000000
(.right false 331250000000000000000000000
(.stop 191 t12569 t14617)
(.stop 191 t12569 t14618))
(.left false 953125000000000000000000000
(.stop 159 t12938 t14043)
(.stop 159 t12939 t14043)))
(.right false 331250000000000000000000000
(.left true 968002014160156250000000000
(.stop 255 t12569 t14585)
(.stop 191 t12560 t14585))
(.left true 968002014160156250000000000
(.stop 255 t12569 t14586)
(.stop 191 t12560 t14586))))
(.right true 24062500000000000000000000
(.left true 968002014160156250000000000
(.right false 331250000000000000000000000
(.left false 984375000000000000000000000
(.stop 159 t12563 t14617)
(.stop 191 t12564 t14617))
(.left false 984375000000000000000000000
(.stop 159 t12563 t14618)
(.stop 191 t12564 t14618)))
(.left false 984375000000000000000000000
(.right false 331250000000000000000000000
(.stop 159 t12565 t14617)
(.stop 159 t12565 t14618))
(.right false 331250000000000000000000000
(.stop 159 t12566 t14617)
(.stop 159 t12566 t14618))))
(.right false 331250000000000000000000000
(.left true 968002014160156250000000000
(.left false 984375000000000000000000000
(.stop 191 t12563 t14585)
(.stop 191 t12564 t14585))
(.left false 984375000000000000000000000
(.stop 191 t12565 t14585)
(.stop 191 t12566 t14585)))
(.left true 968002014160156250000000000
(.left false 984375000000000000000000000
(.stop 191 t12563 t14586)
(.stop 191 t12564 t14586))
(.stop 319 t12571 t14586))))))
(.left true 935103759765625000000000000
(.right false 331250000000000000000000000
(.left false 968750000000000000000000000
(.right true 51562500000000000000000000
(.left true 902809143066406250000000000
(.left false 953125000000000000000000000
(.stop 255 t12619 t14616)
(.stop 255 t12620 t14616))
(.left false 953125000000000000000000000
(.stop 255 t12590 t14616)
(.stop 255 t12591 t14616)))
(.left true 902809143066406250000000000
(.left false 953125000000000000000000000
(.stop 319 t12619 t14615)
(.stop 319 t12620 t14615))
(.left false 953125000000000000000000000
(.stop 319 t12590 t14615)
(.stop 319 t12591 t14615))))
(.right true 51562500000000000000000000
(.left true 902809143066406250000000000
(.left false 984375000000000000000000000
(.stop 255 t12592 t14616)
(.stop 255 t12593 t14616))
(.left false 984375000000000000000000000
(.stop 255 t12567 t14616)
(.stop 319 t12568 t14616)))
(.left true 902809143066406250000000000
(.left false 984375000000000000000000000
(.stop 319 t12592 t14615)
(.stop 319 t12593 t14615))
(.left false 984375000000000000000000000
(.stop 319 t12567 t14615)
(.stop 359 t12568 t14615)))))
(.left false 968750000000000000000000000
(.right true 51562500000000000000000000
(.left true 902809143066406250000000000
(.stop 359 t12556 t14584)
(.left false 953125000000000000000000000
(.stop 255 t12590 t14584)
(.stop 255 t12591 t14584)))
(.left true 902809143066406250000000000
(.left false 953125000000000000000000000
(.stop 319 t12619 t14583)
(.stop 319 t12620 t14583))
(.left false 953125000000000000000000000
(.stop 319 t12590 t14583)
(.stop 319 t12591 t14583))))
(.right true 51562500000000000000000000
(.left true 902809143066406250000000000
(.left false 984375000000000000000000000
(.stop 255 t12592 t14584)
(.stop 255 t12593 t14584))
(.left false 984375000000000000000000000
(.stop 255 t12567 t14584)
(.stop 319 t12568 t14584)))
(.left true 902809143066406250000000000
(.left false 984375000000000000000000000
(.stop 319 t12592 t14583)
(.stop 319 t12593 t14583))
(.left false 984375000000000000000000000
(.stop 319 t12567 t14583)
(.stop 319 t12568 t14583))))))
(.left false 968750000000000000000000000
(.right false 331250000000000000000000000
(.left true 968002014160156250000000000
(.right true 51562500000000000000000000
(.left false 953125000000000000000000000
(.stop 255 t12558 t14616)
(.stop 255 t12559 t14616))
(.left false 953125000000000000000000000
(.stop 255 t12558 t14615)
(.stop 319 t12559 t14615)))
(.right true 51562500000000000000000000
(.stop 319 t12560 t14616)
(.stop 359 t12560 t14615)))
(.right true 51562500000000000000000000
(.left true 968002014160156250000000000
(.left false 953125000000000000000000000
(.stop 255 t12558 t14584)
(.stop 255 t12559 t14584))
(.stop 319 t12560 t14584))
(.left true 968002014160156250000000000
(.left false 953125000000000000000000000
(.stop 255 t12558 t14583)
(.stop 319 t12559 t14583))
(.stop 359 t12560 t14583))))
(.right false 331250000000000000000000000
(.left true 968002014160156250000000000
(.right true 51562500000000000000000000
(.left false 984375000000000000000000000
(.stop 255 t12563 t14616)
(.stop 255 t12564 t14616))
(.left false 984375000000000000000000000
(.stop 319 t12563 t14615)
(.stop 319 t12564 t14615)))
(.right true 51562500000000000000000000
(.left false 984375000000000000000000000
(.stop 255 t12565 t14616)
(.stop 255 t12566 t14616))
(.left false 984375000000000000000000000
(.stop 255 t12565 t14615)
(.stop 255 t12566 t14615))))
(.right true 51562500000000000000000000
(.left true 968002014160156250000000000
(.left false 984375000000000000000000000
(.stop 255 t12563 t14584)
(.stop 255 t12564 t14584))
(.left false 984375000000000000000000000
(.stop 255 t12565 t14584)
(.stop 255 t12566 t14584)))
(.left true 968002014160156250000000000
(.left false 984375000000000000000000000
(.stop 319 t12563 t14583)
(.stop 319 t12564 t14583))
(.left false 984375000000000000000000000
(.stop 255 t12565 t14583)
(.stop 319 t12566 t14583))))))))))
(.left true 871118164062500000000000000
(.left false 937500000000000000000000000
(.right true 41250000000000000000000000
(.right true 24062500000000000000000000
(.left true 809547119140625000000000000
(.left false 906250000000000000000000000
(.stop 127 t12530 t14053)
(.stop 159 t12531 t14053))
(.left false 906250000000000000000000000
(.stop 191 t12532 t14053)
(.left true 840030822753906250000000000
(.stop 159 t12578 t14053)
(.stop 159 t12579 t14053))))
(.left true 809547119140625000000000000
(.left false 906250000000000000000000000
(.stop 191 t12530 t14052)
(.stop 191 t12531 t14052))
(.left false 906250000000000000000000000
(.right false 463750000000000000000000000
(.stop 255 t12532 t14593)
(.stop 255 t12532 t14594))
(.right false 463750000000000000000000000
(.stop 255 t12533 t14593)
(.stop 255 t12533 t14594)))))
(.left true 809547119140625000000000000
(.left false 906250000000000000000000000
(.right true 51562500000000000000000000
(.stop 319 t12530 t14063)
(.right false 463750000000000000000000000
(.stop 255 t12530 t14589)
(.stop 255 t12530 t14591)))
(.right true 51562500000000000000000000
(.stop 319 t12531 t14063)
(.right false 463750000000000000000000000
(.stop 255 t12531 t14589)
(.stop 255 t12531 t14591))))
(.left false 906250000000000000000000000
(.right true 51562500000000000000000000
(.right false 463750000000000000000000000
(.left true 840030822753906250000000000
(.stop 191 t12575 t14590)
(.stop 255 t12577 t14590))
(.left true 840030822753906250000000000
(.stop 191 t12575 t14592)
(.stop 255 t12577 t14592)))
(.right false 463750000000000000000000000
(.left true 840030822753906250000000000
(.stop 255 t12575 t14589)
(.stop 255 t12577 t14589))
(.left true 840030822753906250000000000
(.stop 255 t12575 t14591)
(.stop 319 t12577 t14591))))
(.right true 51562500000000000000000000
(.right false 463750000000000000000000000
(.left true 840030822753906250000000000
(.stop 255 t12578 t14590)
(.stop 255 t12579 t14590))
(.left true 840030822753906250000000000
(.stop 255 t12578 t14592)
(.stop 255 t12579 t14592)))
(.right false 463750000000000000000000000
(.left true 840030822753906250000000000
(.stop 255 t12578 t14589)
(.stop 319 t12579 t14589))
(.left true 840030822753906250000000000
(.stop 255 t12578 t14591)
(.stop 319 t12579 t14591)))))))
(.right true 41250000000000000000000000
(.right true 24062500000000000000000000
(.left true 809547119140625000000000000
(.left false 968750000000000000000000000
(.stop 159 t12548 t14053)
(.stop 159 t12549 t14053))
(.left false 968750000000000000000000000
(.left true 840030822753906250000000000
(.stop 159 t12586 t14053)
(.stop 191 t12587 t14053))
(.left true 840030822753906250000000000
(.stop 159 t12554 t14053)
(.stop 255 t12555 t14053))))
(.left true 809547119140625000000000000
(.left false 968750000000000000000000000
(.stop 191 t12548 t14052)
(.stop 191 t12549 t14052))
(.left false 968750000000000000000000000
(.right false 463750000000000000000000000
(.stop 319 t12550 t14593)
(.stop 319 t12550 t14594))
(.right false 463750000000000000000000000
(.left true 840030822753906250000000000
(.stop 191 t12554 t14593)
(.stop 191 t12555 t14593))
(.left true 840030822753906250000000000
(.stop 191 t12554 t14594)
(.stop 191 t12555 t14594))))))
(.left true 809547119140625000000000000
(.left false 968750000000000000000000000
(.right true 51562500000000000000000000
(.stop 319 t12548 t14063)
(.right false 463750000000000000000000000
(.stop 255 t12548 t14589)
(.stop 255 t12548 t14591)))
(.right true 51562500000000000000000000
(.stop 319 t12549 t14063)
(.right false 463750000000000000000000000
(.stop 255 t12549 t14589)
(.stop 255 t12549 t14591))))
(.left false 968750000000000000000000000
(.right true 51562500000000000000000000
(.right false 463750000000000000000000000
(.left true 840030822753906250000000000
(.stop 255 t12586 t14590)
(.stop 255 t12587 t14590))
(.left true 840030822753906250000000000
(.stop 255 t12586 t14592)
(.stop 319 t12587 t14592)))
(.right false 463750000000000000000000000
(.left true 840030822753906250000000000
(.stop 255 t12586 t14589)
(.stop 319 t12587 t14589))
(.left true 840030822753906250000000000
(.stop 255 t12586 t14591)
(.stop 359 t12587 t14591))))
(.right true 51562500000000000000000000
(.right false 463750000000000000000000000
(.left true 840030822753906250000000000
(.stop 255 t12554 t14590)
(.stop 319 t12555 t14590))
(.left true 840030822753906250000000000
(.stop 255 t12554 t14592)
(.stop 319 t12555 t14592)))
(.right false 463750000000000000000000000
(.left true 840030822753906250000000000
(.stop 255 t12554 t14589)
(.stop 319 t12555 t14589))
(.left true 840030822753906250000000000
(.stop 255 t12554 t14591)
(.stop 319 t12555 t14591))))))))
(.left false 937500000000000000000000000
(.right true 41250000000000000000000000
(.left true 935103759765625000000000000
(.left false 906250000000000000000000000
(.right true 24062500000000000000000000
(.stop 191 t12538 t14053)
(.left true 902809143066406250000000000
(.stop 319 t12580 t14052)
(.stop 255 t12581 t14052)))
(.right true 24062500000000000000000000
(.left true 902809143066406250000000000
(.stop 191 t12539 t14053)
(.stop 191 t12540 t14053))
(.left true 902809143066406250000000000
(.right false 463750000000000000000000000
(.stop 191 t12539 t14593)
(.stop 255 t12539 t14594))
(.right false 463750000000000000000000000
(.stop 191 t12540 t14593)
(.stop 255 t12540 t14594)))))
(.left false 906250000000000000000000000
(.right true 24062500000000000000000000
(.stop 191 t12541 t14053)
(.left true 968002014160156250000000000
(.stop 255 t12582 t14052)
(.stop 159 t12583 t14052)))
(.right true 24062500000000000000000000
(.left true 968002014160156250000000000
(.stop 191 t12542 t14053)
(.stop 159 t12543 t14053))
(.left true 968002014160156250000000000
(.right false 463750000000000000000000000
(.stop 191 t12542 t14593)
(.stop 191 t12542 t14594))
(.stop 255 t12543 t14052)))))
(.left true 935103759765625000000000000
(.left false 906250000000000000000000000
(.right false 463750000000000000000000000
(.right true 51562500000000000000000000
(.left true 902809143066406250000000000
(.stop 255 t12580 t14590)
(.stop 255 t12581 t14590))
(.left true 902809143066406250000000000
(.stop 319 t12580 t14589)
(.stop 319 t12581 t14589)))
(.right true 51562500000000000000000000
(.left true 902809143066406250000000000
(.stop 255 t12580 t14592)
(.stop 255 t12581 t14592))
(.left true 902809143066406250000000000
(.stop 319 t12580 t14591)
(.stop 319 t12581 t14591))))
(.right true 51562500000000000000000000
(.right false 463750000000000000000000000
(.left true 902809143066406250000000000
(.stop 319 t12539 t14590)
(.stop 319 t12540 t14590))
(.left true 902809143066406250000000000
(.stop 319 t12539 t14592)
(.stop 319 t12540 t14592)))
(.right false 463750000000000000000000000
(.left true 902809143066406250000000000
(.left false 921875000000000000000000000
(.stop 255 t12621 t14589)
(.stop 319 t12622 t14589))
(.left false 921875000000000000000000000
(.stop 255 t12623 t14589)
(.stop 319 t12624 t14589)))
(.left true 902809143066406250000000000
(.left false 921875000000000000000000000
(.stop 319 t12621 t14591)
(.stop 319 t12622 t14591))
(.left false 921875000000000000000000000
(.stop 255 t12623 t14591)
(.stop 319 t12624 t14591))))))
(.left false 906250000000000000000000000
(.right false 463750000000000000000000000
(.left true 968002014160156250000000000
(.right true 51562500000000000000000000
(.stop 255 t12582 t14590)
(.stop 255 t12582 t14589))
(.stop 255 t12583 t14587))
(.left true 968002014160156250000000000
(.right true 51562500000000000000000000
(.stop 255 t12582 t14592)
(.stop 319 t12582 t14591))
(.stop 319 t12583 t14588)))
(.right false 463750000000000000000000000
(.right true 51562500000000000000000000
(.left true 968002014160156250000000000
(.stop 319 t12542 t14590)
(.stop 255 t12543 t14590))
(.left true 968002014160156250000000000
(.stop 359 t12542 t14589)
(.stop 255 t12543 t14589)))
(.right true 51562500000000000000000000
(.left true 968002014160156250000000000
(.stop 319 t12542 t14592)
(.stop 255 t12543 t14592))
(.left true 968002014160156250000000000
(.stop 359 t12542 t14591)
(.stop 319 t12543 t14591)))))))
(.right true 41250000000000000000000000
(.left true 935103759765625000000000000
(.left false 968750000000000000000000000
(.right true 24062500000000000000000000
(.left true 902809143066406250000000000
(.left false 953125000000000000000000000
(.stop 191 t12619 t14053)
(.stop 191 t12620 t14053))
(.left false 953125000000000000000000000
(.stop 159 t12590 t14053)
(.stop 191 t12591 t14053)))
(.right false 463750000000000000000000000
(.left true 902809143066406250000000000
(.stop 255 t12556 t14593)
(.stop 255 t12557 t14593))
(.left true 902809143066406250000000000
(.stop 255 t12556 t14594)
(.stop 255 t12557 t14594))))
(.right true 24062500000000000000000000
(.left true 902809143066406250000000000
(.left false 984375000000000000000000000
(.stop 255 t12592 t14053)
(.right true 12890625000000000000000000
(.stop 159 t12593 t14620)
(.stop 159 t12593 t14619)))
(.left false 984375000000000000000000000
(.right true 12890625000000000000000000
(.stop 159 t12567 t14620)
(.stop 159 t12567 t14619))
(.right true 12890625000000000000000000
(.stop 159 t12568 t14620)
(.stop 191 t12568 t14619))))
(.right false 463750000000000000000000000
(.left true 902809143066406250000000000
(.stop 255 t12561 t14593)
(.left false 984375000000000000000000000
(.stop 255 t12567 t14593)
(.stop 255 t12568 t14593)))
(.left true 902809143066406250000000000
(.stop 255 t12561 t14594)
(.left false 984375000000000000000000000
(.stop 255 t12567 t14594)
(.stop 255 t12568 t14594))))))
(.left false 968750000000000000000000000
(.right true 24062500000000000000000000
(.left true 968002014160156250000000000
(.left false 953125000000000000000000000
(.stop 159 t12558 t14053)
(.stop 191 t12559 t14053))
(.left false 953125000000000000000000000
(.stop 159 t12938 t14053)
(.stop 159 t12939 t14053)))
(.left true 968002014160156250000000000
(.right false 463750000000000000000000000
(.stop 255 t12569 t14593)
(.stop 255 t12569 t14594))
(.right false 463750000000000000000000000
(.stop 191 t12560 t14593)
(.stop 255 t12560 t14594))))
(.right true 24062500000000000000000000
(.left true 968002014160156250000000000
(.left false 984375000000000000000000000
(.right true 12890625000000000000000000
(.stop 159 t12563 t14620)
(.stop 159 t12563 t14619))
(.right true 12890625000000000000000000
(.stop 159 t12564 t14620)
(.stop 159 t12564 t14619)))
(.left false 984375000000000000000000000
(.stop 191 t12565 t14053)
(.stop 255 t12566 t14053)))
(.left true 968002014160156250000000000
(.right false 463750000000000000000000000
(.left false 984375000000000000000000000
(.stop 191 t12563 t14593)
(.stop 191 t12564 t14593))
(.left false 984375000000000000000000000
(.stop 191 t12563 t14594)
(.stop 191 t12564 t14594)))
(.right false 463750000000000000000000000
(.stop 255 t12571 t14593)
(.stop 255 t12571 t14594))))))
(.left true 935103759765625000000000000
(.left false 968750000000000000000000000
(.right true 51562500000000000000000000
(.right false 463750000000000000000000000
(.left true 902809143066406250000000000
(.stop 359 t12556 t14590)
(.left false 953125000000000000000000000
(.stop 255 t12590 t14590)
(.stop 255 t12591 t14590)))
(.left true 902809143066406250000000000
(.stop 359 t12556 t14592)
(.left false 953125000000000000000000000
(.stop 255 t12590 t14592)
(.stop 255 t12591 t14592))))
(.right false 463750000000000000000000000
(.left true 902809143066406250000000000
(.left false 953125000000000000000000000
(.stop 319 t12619 t14589)
(.stop 319 t12620 t14589))
(.left false 953125000000000000000000000
(.stop 319 t12590 t14589)
(.stop 319 t12591 t14589)))
(.left true 902809143066406250000000000
(.left false 953125000000000000000000000
(.stop 319 t12619 t14591)
(.stop 319 t12620 t14591))
(.left false 953125000000000000000000000
(.stop 319 t12590 t14591)
(.stop 319 t12591 t14591)))))
(.right true 51562500000000000000000000
(.right false 463750000000000000000000000
(.left true 902809143066406250000000000
(.left false 984375000000000000000000000
(.stop 255 t12592 t14590)
(.stop 255 t12593 t14590))
(.left false 984375000000000000000000000
(.stop 319 t12567 t14590)
(.stop 319 t12568 t14590)))
(.left true 902809143066406250000000000
(.left false 984375000000000000000000000
(.stop 255 t12592 t14592)
(.stop 255 t12593 t14592))
(.left false 984375000000000000000000000
(.stop 319 t12567 t14592)
(.stop 319 t12568 t14592))))
(.right false 463750000000000000000000000
(.left true 902809143066406250000000000
(.left false 984375000000000000000000000
(.stop 319 t12592 t14589)
(.stop 319 t12593 t14589))
(.left false 984375000000000000000000000
(.stop 319 t12567 t14589)
(.stop 359 t12568 t14589)))
(.left true 902809143066406250000000000
(.left false 984375000000000000000000000
(.stop 319 t12592 t14591)
(.stop 319 t12593 t14591))
(.left false 984375000000000000000000000
(.stop 359 t12567 t14591)
(.stop 359 t12568 t14591))))))
(.left false 968750000000000000000000000
(.right true 51562500000000000000000000
(.right false 463750000000000000000000000
(.left true 968002014160156250000000000
(.left false 953125000000000000000000000
(.stop 255 t12558 t14590)
(.stop 255 t12559 t14590))
(.stop 319 t12560 t14590))
(.left true 968002014160156250000000000
(.left false 953125000000000000000000000
(.stop 255 t12558 t14592)
(.stop 255 t12559 t14592))
(.stop 319 t12560 t14592)))
(.right false 463750000000000000000000000
(.left true 968002014160156250000000000
(.left false 953125000000000000000000000
(.stop 319 t12558 t14589)
(.stop 319 t12559 t14589))
(.stop 359 t12560 t14589))
(.left true 968002014160156250000000000
(.left false 953125000000000000000000000
(.stop 319 t12558 t14591)
(.stop 319 t12559 t14591))
(.stop 359 t12560 t14591))))
(.right true 51562500000000000000000000
(.right false 463750000000000000000000000
(.left true 968002014160156250000000000
(.left false 984375000000000000000000000
(.stop 255 t12563 t14590)
(.stop 255 t12564 t14590))
(.stop 359 t12571 t14590))
(.left true 968002014160156250000000000
(.left false 984375000000000000000000000
(.stop 255 t12563 t14592)
(.stop 255 t12564 t14592))
(.stop 359 t12571 t14592)))
(.right false 463750000000000000000000000
(.left true 968002014160156250000000000
(.left false 984375000000000000000000000
(.stop 319 t12563 t14589)
(.stop 319 t12564 t14589))
(.left false 984375000000000000000000000
(.stop 255 t12565 t14589)
(.stop 319 t12566 t14589)))
(.left true 968002014160156250000000000
(.left false 984375000000000000000000000
(.stop 319 t12563 t14591)
(.stop 319 t12564 t14591))
(.left false 984375000000000000000000000
(.stop 255 t12565 t14591)
(.stop 319 t12566 t14591)))))))))))
(.left false 937500000000000000000000000
(.left true 1141547851562500000000000000
(.right false 397500000000000000000000000
(.right true 41250000000000000000000000
(.left true 1070318603515625000000000000
(.left false 906250000000000000000000000
(.right true 24062500000000000000000000
(.stop 127 t12594 t14043)
(.stop 159 t12594 t14042))
(.right true 24062500000000000000000000
(.stop 159 t12596 t14043)
(.right false 331250000000000000000000000
(.stop 159 t12596 t14585)
(.stop 159 t12596 t14586))))
(.left false 906250000000000000000000000
(.stop 127 t12595 t13845)
(.stop 127 t12597 t13845)))
(.left true 1070318603515625000000000000
(.left false 906250000000000000000000000
(.right false 331250000000000000000000000
(.stop 159 t12594 t14040)
(.stop 191 t12594 t14041))
(.right false 331250000000000000000000000
(.stop 255 t12596 t14040)
(.left true 1035609436035156250000000000
(.stop 255 t12629 t14041)
(.stop 159 t12630 t14041))))
(.left false 906250000000000000000000000
(.stop 127 t12595 t13844)
(.stop 159 t12597 t13844))))
(.right true 41250000000000000000000000
(.left true 1070318603515625000000000000
(.left false 906250000000000000000000000
(.right true 24062500000000000000000000
(.stop 127 t12594 t14053)
(.stop 159 t12594 t14052))
(.right true 24062500000000000000000000
(.stop 159 t12596 t14053)
(.stop 255 t12596 t14052)))
(.left false 906250000000000000000000000
(.stop 127 t12595 t13847)
(.stop 127 t12597 t13847)))
(.left true 1070318603515625000000000000
(.left false 906250000000000000000000000
(.right false 463750000000000000000000000
(.stop 255 t12594 t14587)
(.stop 255 t12594 t14588))
(.right false 463750000000000000000000000
(.left true 1035609436035156250000000000
(.stop 255 t12629 t14587)
(.stop 159 t12630 t14587))
(.left true 1035609436035156250000000000
(.stop 255 t12629 t14588)
(.stop 159 t12630 t14588))))
(.left false 906250000000000000000000000
(.stop 127 t12595 t13846)
(.stop 159 t12597 t13846)))))
(.right false 397500000000000000000000000
(.left true 1215191650390625000000000000
(.stop 127 t12631 t13837)
(.stop 95 t12632 t13837))
(.left true 1215191650390625000000000000
(.stop 127 t12631 t13838)
(.stop 95 t12632 t13838))))
(.left true 1141547851562500000000000000
(.right false 397500000000000000000000000
(.right true 41250000000000000000000000
(.left false 968750000000000000000000000
(.left true 1070318603515625000000000000
(.right true 24062500000000000000000000
(.left true 1035609436035156250000000000
(.stop 159 t12607 t14043)
(.stop 127 t12608 t14043))
(.right false 331250000000000000000000000
(.stop 191 t12601 t14585)
(.stop 191 t12601 t14586)))
(.stop 159 t12602 t13845))
(.left true 1070318603515625000000000000
(.right true 24062500000000000000000000
(.left true 1035609436035156250000000000
(.left false 984375000000000000000000000
(.stop 159 t12609 t14043)
(.stop 159 t12610 t14043))
(.stop 159 t12604 t14043))
(.right false 331250000000000000000000000
(.left true 1035609436035156250000000000
(.stop 191 t12603 t14585)
(.stop 159 t12604 t14585))
(.left true 1035609436035156250000000000
(.stop 191 t12603 t14586)
(.stop 159 t12604 t14586))))
(.right true 24062500000000000000000000
(.stop 127 t12606 t14043)
(.stop 159 t12606 t14042))))
(.left true 1070318603515625000000000000
(.left false 968750000000000000000000000
(.right false 331250000000000000000000000
(.left true 1035609436035156250000000000
(.stop 255 t12607 t14040)
(.stop 159 t12608 t14040))
(.left true 1035609436035156250000000000
(.stop 359 t12607 t14041)
(.stop 191 t12608 t14041)))
(.right false 331250000000000000000000000
(.left true 1035609436035156250000000000
(.left false 984375000000000000000000000
(.stop 255 t12609 t14040)
(.stop 255 t12610 t14040))
(.stop 191 t12604 t14040))
(.left true 1035609436035156250000000000
(.right true 51562500000000000000000000
(.stop 255 t12603 t14584)
(.stop 255 t12603 t14583))
(.stop 255 t12604 t14041))))
(.left false 968750000000000000000000000
(.right false 331250000000000000000000000
(.stop 159 t12602 t14040)
(.stop 159 t12602 t14041))
(.right false 331250000000000000000000000
(.stop 159 t12606 t14040)
(.stop 159 t12606 t14041)))))
(.right true 41250000000000000000000000
(.left false 968750000000000000000000000
(.left true 1070318603515625000000000000
(.right true 24062500000000000000000000
(.stop 191 t12601 t14053)
(.left true 1035609436035156250000000000
(.stop 191 t12607 t14052)
(.stop 159 t12608 t14052)))
(.stop 159 t12602 t13847))
(.left true 1070318603515625000000000000
(.right true 24062500000000000000000000
(.left true 1035609436035156250000000000
(.stop 191 t12603 t14053)
(.stop 127 t12604 t14053))
(.left true 1035609436035156250000000000
(.left false 984375000000000000000000000
(.stop 191 t12609 t14052)
(.stop 191 t12610 t14052))
(.stop 159 t12604 t14052)))
(.right true 24062500000000000000000000
(.stop 127 t12606 t14053)
(.stop 159 t12606 t14052))))
(.left true 1070318603515625000000000000
(.left false 968750000000000000000000000
(.right false 463750000000000000000000000
(.left true 1035609436035156250000000000
(.right true 51562500000000000000000000
(.stop 255 t12607 t14590)
(.stop 255 t12607 t14589))
(.stop 191 t12608 t14587))
(.right true 51562500000000000000000000
(.stop 319 t12601 t14592)
(.left true 1035609436035156250000000000
(.stop 255 t12607 t14591)
(.stop 191 t12608 t14591))))
(.right true 51562500000000000000000000
(.right false 463750000000000000000000000
(.left true 1035609436035156250000000000
(.stop 255 t12603 t14590)
(.stop 191 t12604 t14590))
(.left true 1035609436035156250000000000
(.stop 255 t12603 t14592)
(.stop 191 t12604 t14592)))
(.right false 463750000000000000000000000
(.left true 1035609436035156250000000000
(.stop 319 t12603 t14589)
(.stop 191 t12604 t14589))
(.left true 1035609436035156250000000000
(.stop 319 t12603 t14591)
(.stop 255 t12604 t14591)))))
(.left false 968750000000000000000000000
(.stop 191 t12602 t13846)
(.right false 463750000000000000000000000
(.stop 191 t12606 t14587)
(.stop 191 t12606 t14588))))))
(.right false 397500000000000000000000000
(.left false 968750000000000000000000000
(.left true 1215191650390625000000000000
(.stop 127 t12633 t13837)
(.stop 95 t12634 t13837))
(.right true 41250000000000000000000000
(.stop 159 t12612 t13845)
(.left true 1215191650390625000000000000
(.stop 127 t14621 t13844)
(.stop 95 t14622 t13844))))
(.right true 41250000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t12611 t13847)
(.stop 159 t12612 t13847))
(.left true 1215191650390625000000000000
(.stop 191 t12635 t13846)
(.stop 95 t12636 t13846))))))))))))
(.left false 750000000000000000000000000
(.left true 2836562500000000000000000000
(.left true 1986640625000000000000000000
(.left false 625000000000000000000000000
(.left true 1619628906250000000000000000
(.stop 63 t12951 t13913)
(.stop 31 t12639 t13913))
(.left true 1619628906250000000000000000
(.left false 687500000000000000000000000
(.stop 47 t12640 t13913)
(.right false 265000000000000000000000000
(.stop 47 t12641 t13833)
(.stop 47 t12641 t13898)))
(.stop 31 t12642 t13913)))
(.left false 625000000000000000000000000
(.stop 31 t12643 t13913)
(.stop 47 t12644 t13913)))
(.left true 3841015625000000000000000000
(.left false 625000000000000000000000000
(.stop 23 t12645 t13913)
(.stop 23 t12646 t13913))
(.left false 625000000000000000000000000
(.stop 15 t12647 t13913)
(.stop 15 t12648 t13913))))
(.left true 2836562500000000000000000000
(.left true 1986640625000000000000000000
(.left false 875000000000000000000000000
(.left true 1619628906250000000000000000
(.right false 265000000000000000000000000
(.left false 812500000000000000000000000
(.stop 63 t12649 t13833)
(.left true 1450610351562500000000000000
(.stop 47 t12651 t13833)
(.stop 47 t12652 t13833)))
(.left false 812500000000000000000000000
(.stop 95 t12649 t13898)
(.left true 1450610351562500000000000000
(.stop 63 t12651 t13898)
(.stop 47 t12652 t13898))))
(.stop 47 t12653 t13913))
(.left true 1619628906250000000000000000
(.right false 265000000000000000000000000
(.left false 937500000000000000000000000
(.left true 1450610351562500000000000000
(.stop 63 t12654 t13833)
(.stop 47 t12655 t13833))
(.left true 1450610351562500000000000000
(.stop 95 t12656 t13833)
(.stop 47 t12657 t13833)))
(.left false 937500000000000000000000000
(.left true 1450610351562500000000000000
(.stop 95 t12654 t13898)
(.stop 47 t12655 t13898))
(.left true 1450610351562500000000000000
(.right false 397500000000000000000000000
(.stop 95 t12656 t13837)
(.stop 95 t12656 t13838))
(.stop 47 t12657 t13898))))
(.left false 937500000000000000000000000
(.stop 47 t12658 t13913)
(.stop 47 t12659 t13913))))
(.left false 875000000000000000000000000
(.left true 2392285156250000000000000000
(.stop 23 t12660 t13913)
(.stop 23 t12661 t13913))
(.left true 2392285156250000000000000000
(.stop 31 t12662 t13913)
(.stop 23 t12663 t13913))))
(.left false 875000000000000000000000000
(.left true 3841015625000000000000000000
(.stop 23 t12664 t13913)
(.stop 23 t12665 t13913))
(.left true 3841015625000000000000000000
(.left true 3319472656250000000000000000
(.stop 23 t12666 t13913)
(.stop 15 t12667 t13913))
(.left true 4401191406250000000000000000
(.stop 15 t12668 t13913)
(.stop 11 t12669 t13913))))))))

theorem tree01_ok : Route.test 92 359 61034758472522 tree01 x0 y1 = true := by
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
(.stop 95 t12301 t14115)
(.right false 198750000000000000000000000
(.stop 95 t12301 t13854)
(.stop 95 t12301 t13858)))
(.right false 132500000000000000000000000
(.left true 228847656250000000000000000
(.stop 63 t12306 t14115)
(.stop 63 t12307 t14115))
(.left true 228847656250000000000000000
(.stop 95 t12306 t14121)
(.stop 63 t12307 t14121))))
(.left true 132265625000000000000000000
(.right false 132500000000000000000000000
(.right false 66250000000000000000000000
(.stop 95 t12303 t13848)
(.stop 95 t12303 t14114))
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 63 t12303 t13856)
(.stop 95 t12303 t13857))
(.left false 187500000000000000000000000
(.stop 95 t12672 t13858)
(.stop 127 t12673 t13858))))
(.right false 132500000000000000000000000
(.left true 228847656250000000000000000
(.stop 127 t12304 t14115)
(.stop 95 t12305 t14115))
(.left true 228847656250000000000000000
(.right false 198750000000000000000000000
(.stop 127 t12304 t13854)
(.left false 187500000000000000000000000
(.stop 95 t12676 t13858)
(.stop 95 t12677 t13858)))
(.left false 187500000000000000000000000
(.stop 95 t12674 t14121)
(.stop 95 t12675 t14121))))))
(.left false 125000000000000000000000000
(.right false 397500000000000000000000000
(.left true 132265625000000000000000000
(.right false 331250000000000000000000000
(.stop 95 t12301 t13863)
(.stop 127 t12301 t13864))
(.left true 228847656250000000000000000
(.stop 95 t12306 t14132)
(.stop 95 t12307 t14132)))
(.left true 132265625000000000000000000
(.left false 62500000000000000000000000
(.stop 95 t12680 t13877)
(.stop 127 t12681 t13877))
(.left true 228847656250000000000000000
(.stop 95 t12306 t13877)
(.stop 95 t12307 t13877))))
(.left true 132265625000000000000000000
(.right false 397500000000000000000000000
(.left false 187500000000000000000000000
(.right false 331250000000000000000000000
(.stop 95 t12672 t13863)
(.stop 95 t12672 t13864))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 63 t12673 t13865)
(.stop 95 t12673 t13866))
(.right true 76250000000000000000000000
(.stop 63 t12673 t13869)
(.stop 95 t12673 t13870))))
(.left false 187500000000000000000000000
(.left true 74316406250000000000000000
(.stop 95 t12682 t13877)
(.stop 95 t12683 t13877))
(.left true 74316406250000000000000000
(.stop 95 t12684 t13877)
(.stop 95 t12685 t13877))))
(.right false 397500000000000000000000000
(.left true 228847656250000000000000000
(.left false 187500000000000000000000000
(.stop 95 t12676 t14132)
(.right false 331250000000000000000000000
(.stop 95 t12677 t13863)
(.stop 95 t12677 t13864)))
(.left false 187500000000000000000000000
(.stop 95 t12674 t14132)
(.stop 127 t12675 t14132)))
(.left true 228847656250000000000000000
(.left false 187500000000000000000000000
(.stop 95 t12676 t13877)
(.stop 95 t12677 t13877))
(.left false 187500000000000000000000000
(.stop 95 t12674 t13877)
(.stop 95 t12675 t13877)))))))
(.left true 750390625000000000000000000
(.right false 265000000000000000000000000
(.left false 125000000000000000000000000
(.left true 537910156250000000000000000
(.stop 63 t12309 t14154)
(.stop 47 t12310 t14154))
(.left true 537910156250000000000000000
(.right false 132500000000000000000000000
(.stop 63 t12311 t14115)
(.stop 95 t12311 t14121))
(.stop 63 t12312 t14154)))
(.left false 125000000000000000000000000
(.left true 537910156250000000000000000
(.right false 397500000000000000000000000
(.stop 63 t12309 t14132)
(.stop 63 t12309 t13877))
(.right false 397500000000000000000000000
(.stop 47 t12310 t14132)
(.stop 63 t12310 t13877)))
(.left true 537910156250000000000000000
(.right false 397500000000000000000000000
(.left false 187500000000000000000000000
(.stop 63 t12689 t14132)
(.stop 63 t12690 t14132))
(.left false 187500000000000000000000000
(.stop 63 t12689 t13877)
(.stop 95 t12690 t13877)))
(.right false 397500000000000000000000000
(.stop 63 t12312 t14132)
(.stop 95 t12312 t13877)))))
(.left false 125000000000000000000000000
(.right false 265000000000000000000000000
(.stop 47 t12693 t14154)
(.left true 1001503906250000000000000000
(.stop 47 t12313 t14169)
(.stop 47 t12315 t14169)))
(.right false 265000000000000000000000000
(.left true 1001503906250000000000000000
(.stop 47 t12316 t14154)
(.stop 47 t12317 t14154))
(.left true 1001503906250000000000000000
(.stop 63 t12316 t14169)
(.stop 47 t12317 t14169))))))
(.left true 364062500000000000000000000
(.right false 265000000000000000000000000
(.left false 375000000000000000000000000
(.right false 132500000000000000000000000
(.left true 132265625000000000000000000
(.right false 66250000000000000000000000
(.stop 95 t12318 t13848)
(.stop 127 t12318 t14114))
(.left true 228847656250000000000000000
(.right false 66250000000000000000000000
(.stop 95 t12319 t13848)
(.right true 76250000000000000000000000
(.stop 63 t12319 t13849)
(.stop 95 t12319 t13850)))
(.left false 312500000000000000000000000
(.stop 95 t12321 t14115)
(.stop 127 t12322 t14115))))
(.left true 132265625000000000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 63 t12318 t13856)
(.stop 95 t12318 t13857))
(.right true 76250000000000000000000000
(.stop 63 t12318 t13859)
(.stop 95 t12318 t13860)))
(.left true 228847656250000000000000000
(.right false 198750000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t12697 t13854)
(.stop 95 t12698 t13854))
(.left false 312500000000000000000000000
(.stop 95 t12697 t13858)
(.stop 127 t12698 t13858)))
(.left false 312500000000000000000000000
(.right false 198750000000000000000000000
(.stop 95 t12321 t13854)
(.stop 95 t12321 t13858))
(.right false 198750000000000000000000000
(.stop 95 t12322 t13854)
(.stop 127 t12322 t13858))))))
(.right false 132500000000000000000000000
(.left true 132265625000000000000000000
(.right false 66250000000000000000000000
(.stop 95 t12323 t13848)
(.stop 127 t12323 t14114))
(.left true 228847656250000000000000000
(.right false 66250000000000000000000000
(.stop 95 t12324 t13848)
(.right true 76250000000000000000000000
(.stop 63 t12324 t13849)
(.stop 95 t12324 t13850)))
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12325 t13851)
(.stop 95 t12325 t13852))
(.right true 76250000000000000000000000
(.stop 95 t12325 t13849)
(.stop 127 t12325 t13850)))))
(.left true 132265625000000000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 63 t12323 t13856)
(.stop 95 t12323 t13857))
(.right true 76250000000000000000000000
(.stop 95 t12323 t13859)
(.stop 95 t12323 t13860)))
(.right false 198750000000000000000000000
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 63 t12324 t13856)
(.stop 95 t12324 t13857))
(.right true 76250000000000000000000000
(.stop 95 t12325 t13856)
(.left false 437500000000000000000000000
(.stop 95 t12326 t13857)
(.stop 95 t12327 t13857))))
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12324 t13859)
(.stop 127 t12324 t13860))
(.left false 437500000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12326 t13859)
(.stop 95 t12326 t13860))
(.right true 76250000000000000000000000
(.stop 95 t12327 t13859)
(.stop 127 t12327 t13860))))))))
(.left false 375000000000000000000000000
(.right false 397500000000000000000000000
(.left true 132265625000000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12318 t13865)
(.left false 312500000000000000000000000
(.stop 95 t12707 t13866)
(.stop 95 t12708 t13866)))
(.left false 312500000000000000000000000
(.right true 76250000000000000000000000
(.stop 63 t12707 t13869)
(.stop 95 t12707 t13870))
(.right true 76250000000000000000000000
(.stop 95 t12708 t13869)
(.stop 95 t12708 t13870))))
(.left true 228847656250000000000000000
(.left false 312500000000000000000000000
(.right false 331250000000000000000000000
(.stop 95 t12697 t13863)
(.stop 95 t12697 t13864))
(.right false 331250000000000000000000000
(.stop 127 t12698 t13863)
(.stop 127 t12698 t13864)))
(.left false 312500000000000000000000000
(.left true 291625976562500000000000000
(.stop 95 t12709 t14132)
(.stop 95 t12710 t14132))
(.right false 331250000000000000000000000
(.left true 291625976562500000000000000
(.stop 95 t12711 t13863)
(.stop 95 t12712 t13863))
(.left true 291625976562500000000000000
(.stop 95 t12711 t13864)
(.stop 95 t12712 t13864))))))
(.left true 132265625000000000000000000
(.left false 312500000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12707 t13878)
(.stop 127 t12707 t13879))
(.right true 76250000000000000000000000
(.stop 95 t12708 t13878)
(.stop 127 t12708 t13879)))
(.left true 228847656250000000000000000
(.left false 312500000000000000000000000
(.stop 127 t12697 t13877)
(.right true 76250000000000000000000000
(.stop 95 t12698 t13878)
(.stop 127 t12698 t13879)))
(.left false 312500000000000000000000000
(.left true 291625976562500000000000000
(.stop 95 t12709 t13877)
(.stop 95 t12710 t13877))
(.left true 291625976562500000000000000
(.stop 95 t12711 t13877)
(.stop 95 t12712 t13877))))))
(.right false 397500000000000000000000000
(.left true 132265625000000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12323 t13865)
(.stop 127 t12323 t13866))
(.right true 76250000000000000000000000
(.stop 95 t12323 t13869)
(.stop 127 t12323 t13870)))
(.left true 228847656250000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12324 t13865)
(.left false 437500000000000000000000000
(.stop 95 t12725 t13866)
(.stop 95 t12726 t13866)))
(.right true 76250000000000000000000000
(.stop 95 t12324 t13869)
(.left false 437500000000000000000000000
(.stop 95 t12725 t13870)
(.stop 127 t12726 t13870))))
(.right false 331250000000000000000000000
(.left false 437500000000000000000000000
(.left true 291625976562500000000000000
(.stop 95 t12703 t13863)
(.stop 95 t12704 t13863))
(.right true 76250000000000000000000000
(.stop 95 t12327 t13865)
(.stop 127 t12327 t13866)))
(.left false 437500000000000000000000000
(.left true 291625976562500000000000000
(.stop 95 t12703 t13864)
(.stop 95 t12704 t13864))
(.left true 291625976562500000000000000
(.stop 95 t12705 t13864)
(.stop 127 t12706 t13864))))))
(.left true 132265625000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12323 t13878)
(.left true 74316406250000000000000000
(.stop 95 t14623 t13879)
(.stop 127 t14624 t13879)))
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12324 t13878)
(.left true 175727539062500000000000000
(.stop 127 t12727 t13879)
(.stop 127 t14625 t13879)))
(.left false 437500000000000000000000000
(.left true 291625976562500000000000000
(.stop 127 t12703 t13877)
(.stop 127 t12704 t13877))
(.left true 291625976562500000000000000
(.stop 127 t12705 t13877)
(.stop 127 t12706 t13877))))))))
(.left true 750390625000000000000000000
(.left false 375000000000000000000000000
(.right false 265000000000000000000000000
(.left true 537910156250000000000000000
(.right false 132500000000000000000000000
(.left false 312500000000000000000000000
(.stop 63 t12328 t14115)
(.stop 63 t12329 t14115))
(.left false 312500000000000000000000000
(.stop 95 t12328 t14121)
(.right false 198750000000000000000000000
(.stop 95 t12329 t13854)
(.stop 95 t12329 t13858))))
(.left false 312500000000000000000000000
(.stop 63 t12331 t14154)
(.right false 132500000000000000000000000
(.stop 63 t12332 t14115)
(.stop 63 t12332 t14121))))
(.left true 537910156250000000000000000
(.right false 397500000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t12328 t14132)
(.left true 446157226562500000000000000
(.stop 95 t12732 t14132)
(.stop 95 t12733 t14132)))
(.left false 312500000000000000000000000
(.stop 127 t12328 t13877)
(.left true 446157226562500000000000000
(.stop 95 t12732 t13877)
(.stop 95 t12733 t13877))))
(.right false 397500000000000000000000000
(.left false 312500000000000000000000000
(.stop 63 t12331 t14132)
(.stop 95 t12332 t14132))
(.left false 312500000000000000000000000
(.stop 63 t12331 t13877)
(.stop 127 t12332 t13877)))))
(.right false 265000000000000000000000000
(.left true 537910156250000000000000000
(.right false 132500000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t12334 t14115)
(.right false 66250000000000000000000000
(.stop 95 t12335 t13848)
(.left true 446157226562500000000000000
(.stop 95 t12740 t14114)
(.stop 95 t12741 t14114))))
(.right false 198750000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t12334 t13854)
(.left true 446157226562500000000000000
(.stop 95 t12740 t13854)
(.stop 95 t12741 t13854)))
(.left false 437500000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t12738 t13858)
(.stop 95 t12739 t13858))
(.left true 446157226562500000000000000
(.stop 95 t12740 t13858)
(.stop 95 t12741 t13858)))))
(.right false 132500000000000000000000000
(.left false 437500000000000000000000000
(.stop 63 t12336 t14115)
(.stop 95 t14626 t14115))
(.left false 437500000000000000000000000
(.left true 639321289062500000000000000
(.stop 63 t12339 t14121)
(.stop 63 t12340 t14121))
(.left true 639321289062500000000000000
(.stop 127 t12337 t14121)
(.stop 63 t12338 t14121)))))
(.left true 537910156250000000000000000
(.right false 397500000000000000000000000
(.left false 437500000000000000000000000
(.left true 446157226562500000000000000
(.right false 331250000000000000000000000
(.stop 95 t12738 t13863)
(.stop 95 t12738 t13864))
(.stop 127 t12739 t14132))
(.left true 446157226562500000000000000
(.right false 331250000000000000000000000
(.stop 127 t12740 t13863)
(.stop 127 t12740 t13864))
(.right false 331250000000000000000000000
(.stop 95 t12741 t13863)
(.stop 127 t12741 t13864))))
(.left false 437500000000000000000000000
(.left true 446157226562500000000000000
(.stop 127 t12738 t13877)
(.stop 127 t12739 t13877))
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.stop 95 t12740 t13878)
(.stop 127 t12740 t13879))
(.right true 76250000000000000000000000
(.stop 95 t12741 t13878)
(.stop 159 t12741 t13879)))))
(.right false 397500000000000000000000000
(.left false 437500000000000000000000000
(.left true 639321289062500000000000000
(.stop 95 t12339 t14132)
(.stop 63 t12340 t14132))
(.left true 639321289062500000000000000
(.right false 331250000000000000000000000
(.stop 95 t12337 t13863)
(.stop 95 t12337 t13864))
(.stop 95 t12338 t14132)))
(.left false 437500000000000000000000000
(.left true 639321289062500000000000000
(.stop 95 t12339 t13877)
(.stop 63 t12340 t13877))
(.left true 639321289062500000000000000
(.stop 127 t12337 t13877)
(.stop 95 t12338 t13877)))))))
(.left false 375000000000000000000000000
(.right false 265000000000000000000000000
(.left true 1001503906250000000000000000
(.stop 63 t12341 t14154)
(.stop 47 t12342 t14154))
(.left true 1001503906250000000000000000
(.left false 312500000000000000000000000
(.stop 63 t12748 t14169)
(.right false 397500000000000000000000000
(.stop 47 t12749 t14132)
(.stop 47 t12749 t13877)))
(.stop 47 t12342 t14169)))
(.right false 265000000000000000000000000
(.left true 1001503906250000000000000000
(.left false 437500000000000000000000000
(.stop 63 t12343 t14154)
(.right false 132500000000000000000000000
(.stop 63 t12344 t14115)
(.stop 63 t12344 t14121)))
(.left false 437500000000000000000000000
(.stop 47 t12348 t14154)
(.stop 47 t12349 t14154)))
(.left true 1001503906250000000000000000
(.right false 397500000000000000000000000
(.left false 437500000000000000000000000
(.stop 63 t12343 t14132)
(.stop 95 t12344 t14132))
(.left false 437500000000000000000000000
(.stop 63 t12343 t13877)
(.stop 95 t12344 t13877)))
(.left false 437500000000000000000000000
(.stop 47 t12348 t14169)
(.stop 63 t12349 t14169))))))))
(.left true 2836562500000000000000000000
(.left false 250000000000000000000000000
(.left true 1986640625000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t12350 t14307)
(.left true 1619628906250000000000000000
(.stop 31 t12751 t14307)
(.stop 31 t12752 t14307)))
(.stop 31 t12352 t14307))
(.left true 1986640625000000000000000000
(.left false 375000000000000000000000000
(.left true 1619628906250000000000000000
(.stop 47 t12353 t14307)
(.stop 31 t12354 t14307))
(.left true 1619628906250000000000000000
(.stop 47 t12355 t14307)
(.stop 31 t12356 t14307)))
(.left false 375000000000000000000000000
(.stop 23 t12357 t14307)
(.stop 23 t12358 t14307))))
(.left false 250000000000000000000000000
(.left true 3841015625000000000000000000
(.stop 23 t12359 t14307)
(.stop 23 t12360 t14307))
(.left true 3841015625000000000000000000
(.stop 23 t12361 t14307)
(.stop 23 t12362 t14307)))))
(.left true 1291250000000000000000000000
(.left false 750000000000000000000000000
(.left true 364062500000000000000000000
(.right false 265000000000000000000000000
(.right false 132500000000000000000000000
(.left true 132265625000000000000000000
(.right false 66250000000000000000000000
(.stop 127 t12363 t13848)
(.right true 76250000000000000000000000
(.stop 95 t12363 t13849)
(.stop 95 t12363 t13850)))
(.left false 625000000000000000000000000
(.right false 66250000000000000000000000
(.left true 228847656250000000000000000
(.stop 95 t12364 t13848)
(.right true 76250000000000000000000000
(.stop 95 t12365 t13851)
(.stop 95 t12365 t13852)))
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 63 t12364 t13849)
(.stop 95 t12364 t13850))
(.right true 76250000000000000000000000
(.stop 95 t12365 t13849)
(.right true 102812500000000000000000000
(.stop 95 t12365 t14170)
(.stop 95 t12365 t14171)))))
(.right false 66250000000000000000000000
(.left true 228847656250000000000000000
(.stop 127 t12367 t13848)
(.right true 76250000000000000000000000
(.stop 95 t12368 t13851)
(.stop 127 t12368 t13852)))
(.right true 76250000000000000000000000
(.stop 127 t12366 t13849)
(.left true 228847656250000000000000000
(.stop 95 t12367 t13850)
(.right true 102812500000000000000000000
(.stop 95 t12368 t14170)
(.stop 95 t12368 t14171)))))))
(.left true 132265625000000000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12363 t13856)
(.left false 625000000000000000000000000
(.stop 95 t12759 t13857)
(.stop 95 t12760 t13857)))
(.right true 76250000000000000000000000
(.stop 95 t12363 t13859)
(.left false 625000000000000000000000000
(.stop 95 t12759 t13860)
(.stop 95 t12760 t13860))))
(.left false 625000000000000000000000000
(.right false 198750000000000000000000000
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12364 t13856)
(.stop 95 t12364 t13857))
(.right true 76250000000000000000000000
(.stop 95 t12365 t13856)
(.right true 102812500000000000000000000
(.stop 95 t12365 t13882)
(.stop 95 t12365 t13883))))
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12364 t13859)
(.stop 127 t12364 t13860))
(.right true 76250000000000000000000000
(.stop 95 t12365 t13859)
(.left true 291625976562500000000000000
(.stop 95 t12761 t13860)
(.stop 127 t12762 t13860)))))
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.left true 228847656250000000000000000
(.stop 95 t12367 t13856)
(.stop 95 t12368 t13856))
(.left true 228847656250000000000000000
(.stop 127 t12367 t13857)
(.right true 102812500000000000000000000
(.stop 95 t12368 t13882)
(.stop 127 t12368 t13883))))
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12367 t13859)
(.stop 127 t12367 t13860))
(.right true 76250000000000000000000000
(.stop 95 t12368 t13859)
(.right true 102812500000000000000000000
(.stop 95 t12368 t13861)
(.stop 127 t12368 t13862))))))))
(.right false 397500000000000000000000000
(.left true 132265625000000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12363 t13865)
(.left false 625000000000000000000000000
(.stop 127 t12759 t13866)
(.stop 95 t12760 t13866)))
(.right true 76250000000000000000000000
(.stop 95 t12363 t13869)
(.left false 625000000000000000000000000
(.stop 127 t12759 t13870)
(.stop 127 t12760 t13870))))
(.left false 625000000000000000000000000
(.left true 228847656250000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12364 t13865)
(.stop 127 t12364 t13866))
(.right true 76250000000000000000000000
(.stop 95 t12364 t13869)
(.stop 127 t12364 t13870)))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12365 t13865)
(.left true 291625976562500000000000000
(.stop 127 t12761 t13866)
(.stop 127 t12762 t13866)))
(.right true 76250000000000000000000000
(.stop 95 t12365 t13869)
(.left true 291625976562500000000000000
(.stop 127 t12761 t13870)
(.stop 159 t12762 t13870)))))
(.left true 228847656250000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12367 t13865)
(.stop 127 t12367 t13866))
(.right true 76250000000000000000000000
(.stop 95 t12367 t13869)
(.stop 127 t12367 t13870)))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12368 t13865)
(.right true 102812500000000000000000000
(.stop 127 t12368 t13871)
(.stop 159 t12368 t13872)))
(.right true 76250000000000000000000000
(.stop 95 t12368 t13869)
(.left true 291625976562500000000000000
(.stop 127 t12765 t13870)
(.stop 159 t12766 t13870)))))))
(.left true 132265625000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12363 t13878)
(.left false 625000000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t12759 t13880)
(.stop 127 t12759 t13881))
(.right true 102812500000000000000000000
(.stop 95 t12760 t13880)
(.stop 95 t12760 t13881))))
(.left false 625000000000000000000000000
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12364 t13878)
(.left true 175727539062500000000000000
(.stop 127 t14627 t13879)
(.stop 127 t14628 t13879)))
(.left true 291625976562500000000000000
(.right true 76250000000000000000000000
(.stop 95 t12761 t13878)
(.right false 463750000000000000000000000
(.stop 127 t12761 t14144)
(.stop 127 t12761 t14145)))
(.right true 76250000000000000000000000
(.stop 95 t12762 t13878)
(.left false 562500000000000000000000000
(.stop 127 t12767 t13879)
(.stop 127 t12768 t13879)))))
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12367 t13878)
(.right true 102812500000000000000000000
(.stop 95 t12367 t13880)
(.stop 127 t12367 t13881)))
(.right true 76250000000000000000000000
(.stop 127 t12368 t13878)
(.left true 291625976562500000000000000
(.stop 159 t12765 t13879)
(.right false 463750000000000000000000000
(.stop 159 t12766 t14144)
(.stop 127 t12766 t14145)))))))))
(.left true 750390625000000000000000000
(.right false 265000000000000000000000000
(.left false 625000000000000000000000000
(.left true 537910156250000000000000000
(.right false 132500000000000000000000000
(.right false 66250000000000000000000000
(.left false 562500000000000000000000000
(.stop 159 t14629 t13848)
(.right true 76250000000000000000000000
(.stop 95 t12773 t13851)
(.stop 95 t12773 t13852)))
(.right true 76250000000000000000000000
(.stop 127 t12373 t13849)
(.left false 562500000000000000000000000
(.stop 127 t14629 t13850)
(.left true 446157226562500000000000000
(.stop 95 t12774 t13850)
(.stop 95 t12382 t13850)))))
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t12374 t13856)
(.stop 95 t12375 t13856))
(.left true 446157226562500000000000000
(.left false 562500000000000000000000000
(.stop 95 t12772 t13857)
(.stop 95 t12774 t13857))
(.left false 562500000000000000000000000
(.stop 95 t12381 t13857)
(.stop 95 t12382 t13857))))
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.stop 95 t12374 t13859)
(.left false 562500000000000000000000000
(.stop 95 t12772 t13860)
(.stop 127 t12774 t13860)))
(.left false 562500000000000000000000000
(.stop 127 t12381 t13858)
(.right true 76250000000000000000000000
(.stop 95 t12382 t13859)
(.stop 127 t12382 t13860))))))
(.right false 132500000000000000000000000
(.left false 562500000000000000000000000
(.left true 639321289062500000000000000
(.stop 95 t12379 t14115)
(.stop 63 t12380 t14115))
(.left true 639321289062500000000000000
(.right false 66250000000000000000000000
(.stop 95 t12377 t13848)
(.stop 95 t12377 t14114))
(.stop 127 t12378 t14115)))
(.right false 198750000000000000000000000
(.left false 562500000000000000000000000
(.left true 639321289062500000000000000
(.stop 95 t12379 t13854)
(.stop 95 t12380 t13854))
(.left true 639321289062500000000000000
(.stop 159 t12377 t13854)
(.stop 95 t12378 t13854)))
(.left false 562500000000000000000000000
(.left true 639321289062500000000000000
(.stop 95 t12379 t13858)
(.stop 95 t12380 t13858))
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.stop 95 t12377 t13859)
(.stop 95 t12377 t13860))
(.stop 95 t12378 t13858))))))
(.right false 132500000000000000000000000
(.left true 537910156250000000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t12777 t13851)
(.left true 446157226562500000000000000
(.stop 95 t12383 t13852)
(.left false 687500000000000000000000000
(.stop 95 t12780 t13852)
(.stop 95 t12781 t13852))))
(.right true 76250000000000000000000000
(.stop 191 t12777 t13849)
(.left true 446157226562500000000000000
(.stop 191 t12383 t13850)
(.left false 687500000000000000000000000
(.stop 95 t12780 t13850)
(.stop 127 t12781 t13850)))))
(.left true 639321289062500000000000000
(.right false 66250000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t12385 t13848)
(.right true 76250000000000000000000000
(.stop 95 t12386 t13851)
(.stop 95 t12386 t13852)))
(.right true 76250000000000000000000000
(.stop 159 t14630 t13849)
(.left false 687500000000000000000000000
(.stop 95 t12385 t13850)
(.stop 127 t12386 t13850))))
(.left false 687500000000000000000000000
(.right false 66250000000000000000000000
(.stop 95 t12387 t13848)
(.right true 76250000000000000000000000
(.stop 95 t12387 t13849)
(.stop 95 t12387 t13850)))
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12388 t13851)
(.stop 95 t12388 t13852))
(.right true 76250000000000000000000000
(.stop 127 t12388 t13849)
(.stop 127 t12388 t13850))))))
(.left true 537910156250000000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t12383 t13856)
(.stop 95 t12384 t13856))
(.left true 446157226562500000000000000
(.right true 102812500000000000000000000
(.stop 95 t12383 t13882)
(.stop 95 t12383 t13883))
(.left false 687500000000000000000000000
(.stop 127 t12780 t13857)
(.right true 102812500000000000000000000
(.stop 95 t12781 t13882)
(.stop 95 t12781 t13883)))))
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t12383 t13859)
(.stop 127 t12384 t13859))
(.left true 446157226562500000000000000
(.right true 102812500000000000000000000
(.stop 95 t12383 t13861)
(.stop 127 t12383 t13862))
(.left false 687500000000000000000000000
(.stop 159 t12780 t13860)
(.right true 102812500000000000000000000
(.stop 95 t12781 t13861)
(.stop 127 t12781 t13862))))))
(.right false 198750000000000000000000000
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t12385 t13856)
(.stop 95 t12386 t13856))
(.left false 687500000000000000000000000
(.stop 127 t12385 t13857)
(.right true 102812500000000000000000000
(.stop 95 t12386 t13882)
(.stop 95 t12386 t13883))))
(.left false 687500000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12387 t13856)
(.stop 95 t12387 t13857))
(.right true 76250000000000000000000000
(.stop 159 t12388 t13856)
(.right true 102812500000000000000000000
(.stop 127 t12388 t13882)
(.stop 95 t12388 t13883)))))
(.left true 639321289062500000000000000
(.left false 687500000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12385 t13859)
(.stop 159 t12385 t13860))
(.right true 76250000000000000000000000
(.stop 127 t12386 t13859)
(.right true 102812500000000000000000000
(.stop 127 t12386 t13861)
(.stop 127 t12386 t13862))))
(.left false 687500000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t12387 t13859)
(.stop 127 t12387 t13860))
(.right true 76250000000000000000000000
(.stop 159 t12388 t13859)
(.right true 102812500000000000000000000
(.stop 127 t12388 t13861)
(.stop 95 t12388 t13862)))))))))
(.left false 625000000000000000000000000
(.right false 397500000000000000000000000
(.left true 537910156250000000000000000
(.right false 331250000000000000000000000
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.stop 95 t12374 t13865)
(.left false 562500000000000000000000000
(.stop 95 t12772 t13866)
(.stop 127 t12774 t13866)))
(.left false 562500000000000000000000000
(.stop 159 t12381 t13863)
(.right true 76250000000000000000000000
(.stop 95 t12382 t13865)
(.stop 127 t12382 t13866))))
(.left true 446157226562500000000000000
(.left false 562500000000000000000000000
(.stop 127 t12772 t13864)
(.right true 76250000000000000000000000
(.stop 95 t12774 t13869)
(.stop 127 t12774 t13870)))
(.left false 562500000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12381 t13869)
(.stop 127 t12381 t13870))
(.right true 76250000000000000000000000
(.stop 95 t12382 t13869)
(.stop 127 t12382 t13870)))))
(.left false 562500000000000000000000000
(.left true 639321289062500000000000000
(.right false 331250000000000000000000000
(.stop 95 t12379 t13863)
(.stop 127 t12379 t13864))
(.right false 331250000000000000000000000
(.stop 95 t12380 t13863)
(.stop 95 t12380 t13864)))
(.left true 639321289062500000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12377 t13865)
(.stop 127 t12377 t13866))
(.right true 76250000000000000000000000
(.stop 95 t12377 t13869)
(.stop 127 t12377 t13870)))
(.right false 331250000000000000000000000
(.stop 127 t12378 t13863)
(.stop 159 t12378 t13864)))))
(.left true 537910156250000000000000000
(.left true 446157226562500000000000000
(.left false 562500000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12772 t13878)
(.stop 159 t12772 t13879))
(.right true 76250000000000000000000000
(.stop 95 t12774 t13878)
(.right false 463750000000000000000000000
(.stop 127 t12774 t14144)
(.stop 127 t12774 t14145))))
(.left false 562500000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12381 t13878)
(.right false 463750000000000000000000000
(.stop 127 t12381 t14144)
(.stop 127 t12381 t14145)))
(.right true 76250000000000000000000000
(.stop 95 t12382 t13878)
(.right false 463750000000000000000000000
(.stop 159 t12382 t14144)
(.stop 159 t12382 t14145)))))
(.left false 562500000000000000000000000
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.stop 95 t12379 t13878)
(.right false 463750000000000000000000000
(.stop 127 t12379 t14144)
(.stop 127 t12379 t14145)))
(.right true 76250000000000000000000000
(.stop 95 t12380 t13878)
(.stop 127 t12380 t13879)))
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.stop 127 t12377 t13878)
(.right false 463750000000000000000000000
(.stop 159 t12377 t14144)
(.stop 191 t12377 t14145)))
(.right true 76250000000000000000000000
(.stop 127 t12378 t13878)
(.left true 693648681640625000000000000
(.stop 159 t12775 t13879)
(.stop 127 t12776 t13879)))))))
(.right false 397500000000000000000000000
(.left true 537910156250000000000000000
(.right false 331250000000000000000000000
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.stop 95 t12383 t13865)
(.right true 102812500000000000000000000
(.stop 95 t12383 t13871)
(.stop 127 t12383 t13872)))
(.right true 76250000000000000000000000
(.stop 127 t12384 t13865)
(.left false 687500000000000000000000000
(.stop 159 t12780 t13866)
(.right true 102812500000000000000000000
(.stop 95 t12781 t13871)
(.stop 127 t12781 t13872)))))
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.stop 95 t12383 t13869)
(.left false 687500000000000000000000000
(.stop 127 t12778 t13870)
(.stop 127 t12779 t13870)))
(.right true 76250000000000000000000000
(.stop 127 t12384 t13869)
(.left false 687500000000000000000000000
(.stop 191 t12780 t13870)
(.right true 102812500000000000000000000
(.stop 127 t12781 t13888)
(.stop 127 t12781 t13889))))))
(.left true 639321289062500000000000000
(.right false 331250000000000000000000000
(.left false 687500000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12385 t13865)
(.right true 102812500000000000000000000
(.stop 95 t12385 t13871)
(.stop 127 t12385 t13872)))
(.right true 76250000000000000000000000
(.stop 127 t12386 t13865)
(.right true 102812500000000000000000000
(.stop 127 t12386 t13871)
(.stop 127 t12386 t13872))))
(.left false 687500000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t12385 t13869)
(.right true 102812500000000000000000000
(.stop 127 t12385 t13888)
(.stop 127 t12385 t13889)))
(.right true 76250000000000000000000000
(.stop 127 t12386 t13869)
(.right true 102812500000000000000000000
(.stop 127 t12386 t13888)
(.stop 159 t12386 t13889)))))
(.left false 687500000000000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t12387 t13865)
(.stop 127 t12387 t13866))
(.right true 76250000000000000000000000
(.stop 127 t12387 t13869)
(.stop 159 t12387 t13870)))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 191 t12388 t13865)
(.right true 102812500000000000000000000
(.stop 159 t12388 t13871)
(.stop 127 t12388 t13872)))
(.right true 76250000000000000000000000
(.stop 255 t12388 t13869)
(.left true 693648681640625000000000000
(.stop 159 t12391 t13870)
(.stop 159 t12392 t13870)))))))
(.left true 537910156250000000000000000
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.stop 127 t12383 t13878)
(.left false 687500000000000000000000000
(.right false 463750000000000000000000000
(.stop 127 t12778 t14144)
(.stop 127 t12778 t14145))
(.right false 463750000000000000000000000
(.stop 127 t12779 t14144)
(.stop 127 t12779 t14145))))
(.right true 76250000000000000000000000
(.stop 191 t12384 t13878)
(.left false 687500000000000000000000000
(.right false 463750000000000000000000000
(.stop 191 t12780 t14144)
(.stop 255 t12780 t14145))
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t12781 t14200)
(.stop 127 t12781 t13890))
(.stop 255 t12781 t14145)))))
(.left true 639321289062500000000000000
(.left false 687500000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t12385 t13878)
(.right false 463750000000000000000000000
(.left true 587408447265625000000000000
(.stop 127 t12786 t14144)
(.stop 127 t12787 t14144))
(.left true 587408447265625000000000000
(.stop 159 t12786 t14145)
(.stop 159 t12787 t14145))))
(.right true 76250000000000000000000000
(.stop 159 t12386 t13878)
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 159 t12386 t14200)
(.stop 191 t12386 t13890))
(.left true 587408447265625000000000000
(.stop 159 t12782 t14145)
(.stop 191 t12783 t14145)))))
(.left false 687500000000000000000000000
(.right true 76250000000000000000000000
(.stop 255 t12387 t13878)
(.right false 463750000000000000000000000
(.stop 159 t12387 t14144)
(.stop 191 t12387 t14145)))
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.stop 159 t12391 t13878)
(.stop 159 t12392 t13878))
(.right false 463750000000000000000000000
(.left true 693648681640625000000000000
(.stop 159 t12391 t14144)
(.stop 159 t12392 t14144))
(.left true 693648681640625000000000000
(.stop 159 t12391 t14145)
(.stop 159 t12392 t14145))))))))))
(.left false 625000000000000000000000000
(.right false 265000000000000000000000000
(.left true 1001503906250000000000000000
(.right false 132500000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t12823 t14115)
(.left true 871118164062500000000000000
(.stop 95 t12395 t14115)
(.stop 63 t12396 t14115)))
(.left false 562500000000000000000000000
(.left true 871118164062500000000000000
(.stop 63 t12393 t14121)
(.stop 63 t12394 t14121))
(.left true 871118164062500000000000000
(.right false 198750000000000000000000000
(.stop 95 t12395 t13854)
(.stop 95 t12395 t13858))
(.stop 95 t12396 t14121))))
(.left false 562500000000000000000000000
(.stop 63 t12397 t14154)
(.left true 1141547851562500000000000000
(.stop 63 t12399 t14154)
(.stop 47 t12400 t14154))))
(.left true 1001503906250000000000000000
(.right false 397500000000000000000000000
(.left false 562500000000000000000000000
(.left true 871118164062500000000000000
(.stop 95 t12393 t14132)
(.stop 63 t12394 t14132))
(.left true 871118164062500000000000000
(.right false 331250000000000000000000000
(.stop 95 t12395 t13863)
(.stop 95 t12395 t13864))
(.stop 95 t12396 t14132)))
(.left false 562500000000000000000000000
(.left true 871118164062500000000000000
(.stop 95 t12393 t13877)
(.stop 63 t12394 t13877))
(.left true 871118164062500000000000000
(.stop 159 t12395 t13877)
(.stop 95 t12396 t13877))))
(.left false 562500000000000000000000000
(.right false 397500000000000000000000000
(.stop 63 t12397 t14132)
(.stop 63 t12397 t13877))
(.right false 397500000000000000000000000
(.left true 1141547851562500000000000000
(.stop 63 t12399 t14132)
(.stop 47 t12400 t14132))
(.left true 1141547851562500000000000000
(.stop 63 t12399 t13877)
(.stop 47 t12400 t13877))))))
(.right false 265000000000000000000000000
(.left true 1001503906250000000000000000
(.right false 132500000000000000000000000
(.left false 687500000000000000000000000
(.left true 871118164062500000000000000
(.right false 66250000000000000000000000
(.stop 95 t12401 t13848)
(.stop 127 t12401 t14114))
(.right false 66250000000000000000000000
(.stop 95 t12402 t13848)
(.stop 95 t12402 t14114)))
(.left true 871118164062500000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t12828 t13851)
(.stop 95 t12828 t13852))
(.right true 76250000000000000000000000
(.stop 127 t12828 t13849)
(.stop 95 t12828 t13850)))
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12405 t13851)
(.stop 95 t12405 t13852))
(.right true 76250000000000000000000000
(.stop 127 t12405 t13849)
(.stop 95 t12405 t13850)))))
(.left false 687500000000000000000000000
(.left true 871118164062500000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12401 t13856)
(.stop 95 t12401 t13857))
(.right true 76250000000000000000000000
(.stop 95 t12401 t13859)
(.stop 95 t12401 t13860)))
(.right false 198750000000000000000000000
(.stop 127 t12402 t13854)
(.stop 127 t12402 t13858)))
(.left true 871118164062500000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.stop 127 t12403 t13856)
(.stop 127 t12404 t13856))
(.stop 127 t12828 t13857))
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.stop 127 t12403 t13859)
(.stop 127 t12404 t13859))
(.stop 159 t12828 t13860)))
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 159 t12405 t13856)
(.stop 95 t12405 t13857))
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.stop 127 t12406 t13859)
(.stop 95 t12407 t13859))
(.stop 127 t12405 t13860))))))
(.left false 687500000000000000000000000
(.left true 1141547851562500000000000000
(.right false 132500000000000000000000000
(.stop 63 t12422 t14115)
(.stop 95 t12422 t14121))
(.stop 47 t12423 t14154))
(.right false 132500000000000000000000000
(.left true 1141547851562500000000000000
(.stop 159 t12424 t14115)
(.stop 63 t12425 t14115))
(.left true 1141547851562500000000000000
(.right false 198750000000000000000000000
(.stop 95 t12424 t13854)
(.stop 127 t12424 t13858))
(.stop 63 t12425 t14121)))))
(.left true 1001503906250000000000000000
(.right false 397500000000000000000000000
(.left true 871118164062500000000000000
(.left false 687500000000000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t12401 t13865)
(.stop 95 t12401 t13866))
(.right true 76250000000000000000000000
(.stop 127 t12401 t13869)
(.stop 127 t12401 t13870)))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.stop 159 t12403 t13865)
(.stop 127 t12404 t13865))
(.stop 159 t12828 t13866))
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.stop 159 t12403 t13869)
(.stop 159 t12404 t13869))
(.left true 809547119140625000000000000
(.stop 159 t12403 t13870)
(.stop 127 t12404 t13870)))))
(.left false 687500000000000000000000000
(.right false 331250000000000000000000000
(.stop 159 t12402 t13863)
(.left true 935103759765625000000000000
(.stop 127 t12416 t13864)
(.stop 95 t12417 t13864)))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.stop 127 t12406 t13865)
(.stop 95 t12407 t13865))
(.stop 127 t12405 t13866))
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.stop 127 t12406 t13869)
(.stop 127 t12407 t13869))
(.stop 159 t12405 t13870)))))
(.left true 871118164062500000000000000
(.left false 687500000000000000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.stop 127 t12412 t13878)
(.stop 127 t12413 t13878))
(.left true 809547119140625000000000000
(.stop 127 t12412 t13879)
(.stop 127 t12413 t13879)))
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.left false 718750000000000000000000000
(.stop 127 t12414 t13878)
(.stop 159 t12415 t13878))
(.left false 718750000000000000000000000
(.stop 127 t12410 t13878)
(.stop 159 t12411 t13878)))
(.left true 809547119140625000000000000
(.right false 463750000000000000000000000
(.stop 159 t12403 t14144)
(.stop 159 t12403 t14145))
(.right false 463750000000000000000000000
(.stop 127 t12404 t14144)
(.stop 159 t12404 t14145)))))
(.left false 687500000000000000000000000
(.left true 935103759765625000000000000
(.right true 76250000000000000000000000
(.stop 127 t12416 t13878)
(.stop 95 t12416 t13879))
(.stop 127 t12417 t13877))
(.left true 935103759765625000000000000
(.right true 76250000000000000000000000
(.stop 319 t12406 t13878)
(.stop 255 t12406 t13879))
(.right true 76250000000000000000000000
(.stop 159 t12407 t13878)
(.stop 127 t12407 t13879))))))
(.right false 397500000000000000000000000
(.left false 687500000000000000000000000
(.left true 1141547851562500000000000000
(.stop 95 t12422 t14132)
(.stop 47 t12423 t14132))
(.left true 1141547851562500000000000000
(.right false 331250000000000000000000000
(.stop 127 t12424 t13863)
(.stop 127 t12424 t13864))
(.stop 63 t12425 t14132)))
(.left false 687500000000000000000000000
(.left true 1141547851562500000000000000
(.stop 95 t12422 t13877)
(.stop 47 t12423 t13877))
(.left true 1141547851562500000000000000
(.left true 1070318603515625000000000000
(.stop 127 t12426 t13877)
(.stop 95 t12427 t13877))
(.stop 63 t12425 t13877)))))))))
(.left true 364062500000000000000000000
(.right false 265000000000000000000000000
(.right false 132500000000000000000000000
(.left true 132265625000000000000000000
(.right false 66250000000000000000000000
(.stop 95 t12428 t13848)
(.right true 76250000000000000000000000
(.stop 63 t12428 t13849)
(.stop 95 t12428 t13850)))
(.right false 66250000000000000000000000
(.left false 875000000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12429 t13851)
(.left true 228847656250000000000000000
(.stop 95 t12431 t13852)
(.stop 127 t12432 t13852)))
(.right true 76250000000000000000000000
(.stop 95 t12430 t13851)
(.left true 228847656250000000000000000
(.stop 95 t12433 t13852)
(.stop 127 t12434 t13852))))
(.left false 875000000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t12429 t13849)
(.left true 228847656250000000000000000
(.stop 95 t12431 t13850)
(.right true 102812500000000000000000000
(.stop 95 t12432 t14170)
(.stop 95 t12432 t14171))))
(.right true 76250000000000000000000000
(.stop 95 t12430 t13849)
(.left true 228847656250000000000000000
(.stop 95 t12433 t13850)
(.right true 102812500000000000000000000
(.stop 95 t12434 t14170)
(.stop 95 t12434 t14171)))))))
(.right false 198750000000000000000000000
(.left true 132265625000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12428 t13856)
(.stop 95 t12428 t13857))
(.left false 875000000000000000000000000
(.right true 76250000000000000000000000
(.left true 228847656250000000000000000
(.stop 95 t12431 t13856)
(.stop 95 t12432 t13856))
(.left true 228847656250000000000000000
(.stop 127 t12431 t13857)
(.right true 102812500000000000000000000
(.stop 95 t12432 t13882)
(.stop 127 t12432 t13883))))
(.right true 76250000000000000000000000
(.stop 127 t12430 t13856)
(.left true 228847656250000000000000000
(.stop 95 t12433 t13857)
(.right true 102812500000000000000000000
(.stop 95 t12434 t13882)
(.stop 127 t12434 t13883))))))
(.left true 132265625000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12428 t13859)
(.stop 127 t12428 t13860))
(.left false 875000000000000000000000000
(.right true 76250000000000000000000000
(.left true 228847656250000000000000000
(.stop 95 t12431 t13859)
(.stop 95 t12432 t13859))
(.left true 228847656250000000000000000
(.stop 127 t12431 t13860)
(.right true 102812500000000000000000000
(.stop 95 t12432 t13861)
(.stop 127 t12432 t13862))))
(.right true 76250000000000000000000000
(.stop 127 t12430 t13859)
(.left true 228847656250000000000000000
(.stop 127 t12433 t13860)
(.right true 102812500000000000000000000
(.stop 95 t12434 t13861)
(.stop 127 t12434 t13862))))))))
(.right false 397500000000000000000000000
(.left true 132265625000000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12428 t13865)
(.stop 127 t12428 t13866))
(.right true 76250000000000000000000000
(.stop 95 t12428 t13869)
(.stop 127 t12428 t13870)))
(.right false 331250000000000000000000000
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12435 t13865)
(.left false 875000000000000000000000000
(.stop 127 t12431 t13866)
(.stop 127 t12433 t13866)))
(.left false 875000000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12432 t13865)
(.right true 102812500000000000000000000
(.stop 95 t12432 t13871)
(.stop 127 t12432 t13872)))
(.right true 76250000000000000000000000
(.stop 95 t12434 t13865)
(.right true 102812500000000000000000000
(.stop 95 t12434 t13871)
(.stop 127 t12434 t13872)))))
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12435 t13869)
(.left false 875000000000000000000000000
(.stop 127 t12431 t13870)
(.stop 127 t12433 t13870)))
(.left false 875000000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12432 t13869)
(.right true 102812500000000000000000000
(.stop 127 t12432 t13888)
(.stop 127 t12432 t13889)))
(.right true 76250000000000000000000000
(.stop 95 t12434 t13869)
(.right true 102812500000000000000000000
(.stop 95 t12434 t13888)
(.stop 127 t12434 t13889)))))))
(.left true 132265625000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12428 t13878)
(.right true 102812500000000000000000000
(.stop 95 t12428 t13880)
(.stop 127 t12428 t13881)))
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12435 t13878)
(.left false 875000000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t12431 t13880)
(.stop 127 t12431 t13881))
(.stop 127 t12433 t13879)))
(.left false 875000000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t12432 t13878)
(.left true 291625976562500000000000000
(.stop 127 t12829 t13879)
(.right true 102812500000000000000000000
(.stop 95 t12830 t13880)
(.stop 127 t12830 t13881))))
(.right true 76250000000000000000000000
(.stop 95 t12434 t13878)
(.right true 102812500000000000000000000
(.stop 127 t12434 t13880)
(.stop 159 t12434 t13881))))))))
(.left true 750390625000000000000000000
(.right false 265000000000000000000000000
(.left false 875000000000000000000000000
(.right false 132500000000000000000000000
(.left true 537910156250000000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t12436 t13851)
(.left true 446157226562500000000000000
(.stop 127 t12439 t13852)
(.left false 812500000000000000000000000
(.stop 127 t12833 t13852)
(.stop 127 t12834 t13852))))
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t12439 t13849)
(.stop 95 t12440 t13849))
(.left true 446157226562500000000000000
(.right true 102812500000000000000000000
(.stop 95 t12439 t14170)
(.stop 95 t12439 t14171))
(.left false 812500000000000000000000000
(.stop 191 t12833 t13850)
(.right true 102812500000000000000000000
(.stop 95 t12834 t14170)
(.stop 95 t12834 t14171))))))
(.right false 66250000000000000000000000
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.stop 127 t14631 t13851)
(.left false 812500000000000000000000000
(.stop 127 t12441 t13852)
(.right true 102812500000000000000000000
(.stop 95 t12442 t14180)
(.stop 95 t12442 t14181))))
(.left false 812500000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t12443 t13851)
(.stop 127 t12443 t13852))
(.right true 76250000000000000000000000
(.stop 127 t12444 t13851)
(.right true 102812500000000000000000000
(.stop 127 t12444 t14180)
(.stop 95 t12444 t14181)))))
(.right true 76250000000000000000000000
(.left true 639321289062500000000000000
(.left false 812500000000000000000000000
(.stop 95 t12441 t13849)
(.stop 127 t12442 t13849))
(.left false 812500000000000000000000000
(.stop 159 t12443 t13849)
(.left true 693648681640625000000000000
(.stop 95 t12445 t13849)
(.stop 127 t12446 t13849))))
(.left true 639321289062500000000000000
(.left false 812500000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t12441 t14170)
(.stop 95 t12441 t14171))
(.right true 102812500000000000000000000
(.stop 95 t12442 t14170)
(.stop 127 t12442 t14171)))
(.left false 812500000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t12443 t14170)
(.stop 95 t12443 t14171))
(.right true 102812500000000000000000000
(.stop 127 t12444 t14170)
(.stop 95 t12444 t14171)))))))
(.left true 537910156250000000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t12439 t13856)
(.stop 127 t12440 t13856))
(.right true 102812500000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t12439 t13882)
(.stop 127 t12440 t13882))
(.left true 446157226562500000000000000
(.stop 127 t12439 t13883)
(.left false 812500000000000000000000000
(.stop 95 t12833 t13883)
(.stop 127 t12834 t13883)))))
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t12439 t13859)
(.stop 127 t12440 t13859))
(.left true 446157226562500000000000000
(.right true 102812500000000000000000000
(.stop 95 t12439 t13861)
(.stop 127 t12439 t13862))
(.right true 102812500000000000000000000
(.stop 127 t12440 t13861)
(.left false 812500000000000000000000000
(.stop 127 t12833 t13862)
(.stop 127 t12834 t13862))))))
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.left true 639321289062500000000000000
(.left false 812500000000000000000000000
(.stop 127 t12441 t13856)
(.stop 127 t12442 t13856))
(.left false 812500000000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t12449 t13856)
(.stop 127 t12450 t13856))
(.right false 165625000000000000000000000
(.stop 159 t12444 t14632)
(.stop 191 t12444 t14633))))
(.left true 639321289062500000000000000
(.left false 812500000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t12441 t13882)
(.stop 127 t12441 t13883))
(.right true 102812500000000000000000000
(.stop 127 t12442 t13882)
(.stop 127 t12442 t13883)))
(.left false 812500000000000000000000000
(.right true 102812500000000000000000000
(.stop 159 t12443 t13882)
(.stop 95 t12443 t13883))
(.right true 102812500000000000000000000
(.right false 165625000000000000000000000
(.stop 127 t12444 t14536)
(.stop 127 t12444 t14537))
(.stop 127 t12444 t13883)))))
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t12441 t13859)
(.stop 127 t12442 t13859))
(.left false 812500000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t12441 t13861)
(.stop 127 t12441 t13862))
(.right true 102812500000000000000000000
(.stop 127 t12442 t13861)
(.stop 159 t12442 t13862))))
(.left false 812500000000000000000000000
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t12449 t13859)
(.stop 159 t12450 t13859))
(.right true 102812500000000000000000000
(.stop 191 t12443 t13861)
(.stop 127 t12443 t13862)))
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t12445 t13859)
(.stop 159 t12446 t13859))
(.right true 102812500000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t12445 t13861)
(.stop 127 t12446 t13861))
(.stop 159 t12444 t13862))))))))
(.right false 132500000000000000000000000
(.left true 537910156250000000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t12451 t13851)
(.left false 937500000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t12847 t13852)
(.stop 127 t12848 t13852))
(.left true 446157226562500000000000000
(.stop 95 t12849 t13852)
(.stop 127 t12850 t13852))))
(.right true 76250000000000000000000000
(.stop 191 t12451 t13849)
(.right true 102812500000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t12851 t14170)
(.stop 127 t12852 t14170))
(.left false 937500000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t12847 t14171)
(.stop 95 t12848 t14171))
(.left true 446157226562500000000000000
(.stop 95 t12849 t14171)
(.stop 95 t12850 t14171))))))
(.right false 66250000000000000000000000
(.left false 937500000000000000000000000
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.stop 95 t12454 t13851)
(.right true 102812500000000000000000000
(.stop 95 t12454 t14180)
(.stop 95 t12454 t14181)))
(.right true 76250000000000000000000000
(.stop 159 t12455 t13851)
(.right true 102812500000000000000000000
(.stop 127 t12455 t14180)
(.stop 95 t12455 t14181))))
(.right true 76250000000000000000000000
(.left true 639321289062500000000000000
(.stop 95 t12458 t13851)
(.stop 255 t12459 t13851))
(.left true 639321289062500000000000000
(.right true 102812500000000000000000000
(.stop 95 t12458 t14180)
(.stop 95 t12458 t14181))
(.right true 102812500000000000000000000
(.stop 127 t12459 t14180)
(.stop 127 t12459 t14181)))))
(.right true 76250000000000000000000000
(.left false 937500000000000000000000000
(.left true 639321289062500000000000000
(.stop 127 t12454 t13849)
(.right false 99375000000000000000000000
(.stop 159 t12455 t14634)
(.stop 159 t12455 t14635)))
(.left true 639321289062500000000000000
(.stop 127 t12458 t13849)
(.right false 99375000000000000000000000
(.stop 159 t12459 t14634)
(.stop 191 t12459 t14635))))
(.left false 937500000000000000000000000
(.left true 639321289062500000000000000
(.right true 102812500000000000000000000
(.stop 127 t12454 t14170)
(.stop 127 t12454 t14171))
(.right true 102812500000000000000000000
(.stop 191 t12455 t14170)
(.stop 127 t12455 t14171)))
(.left true 639321289062500000000000000
(.right true 102812500000000000000000000
(.stop 127 t12458 t14170)
(.stop 127 t12458 t14171))
(.right true 102812500000000000000000000
(.right false 99375000000000000000000000
(.stop 127 t12459 t14636)
(.stop 127 t12459 t14637))
(.stop 127 t12459 t14171)))))))
(.left true 537910156250000000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t12452 t13856)
(.stop 127 t12453 t13856))
(.right true 102812500000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t12452 t13882)
(.stop 127 t12453 t13882))
(.left false 937500000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t12847 t13883)
(.stop 127 t12848 t13883))
(.left true 446157226562500000000000000
(.stop 95 t12849 t13883)
(.stop 127 t12850 t13883)))))
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t12452 t13859)
(.stop 127 t12453 t13859))
(.right true 102812500000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t12452 t13861)
(.stop 127 t12453 t13861))
(.left true 446157226562500000000000000
(.stop 127 t12452 t13862)
(.left false 937500000000000000000000000
(.stop 127 t12848 t13862)
(.stop 127 t12850 t13862))))))
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.left true 639321289062500000000000000
(.left false 937500000000000000000000000
(.stop 127 t12454 t13856)
(.stop 127 t12458 t13856))
(.left false 937500000000000000000000000
(.right false 165625000000000000000000000
(.stop 191 t12455 t14632)
(.stop 255 t12455 t14633))
(.right false 165625000000000000000000000
(.stop 191 t12459 t14632)
(.stop 255 t12459 t14633))))
(.left false 937500000000000000000000000
(.left true 639321289062500000000000000
(.right true 102812500000000000000000000
(.stop 127 t12454 t13882)
(.stop 191 t12454 t13883))
(.right true 102812500000000000000000000
(.right false 165625000000000000000000000
(.stop 127 t12455 t14536)
(.stop 159 t12455 t14537))
(.stop 191 t12455 t13883)))
(.left true 639321289062500000000000000
(.right true 102812500000000000000000000
(.stop 127 t12458 t13882)
(.right false 165625000000000000000000000
(.stop 127 t12458 t14186)
(.stop 127 t12458 t14187)))
(.right true 102812500000000000000000000
(.right false 165625000000000000000000000
(.stop 159 t12459 t14536)
(.stop 159 t12459 t14537))
(.right false 165625000000000000000000000
(.stop 127 t12459 t14186)
(.stop 127 t12459 t14187))))))
(.right true 76250000000000000000000000
(.left true 639321289062500000000000000
(.left false 937500000000000000000000000
(.stop 127 t12454 t13859)
(.stop 127 t12458 t13859))
(.left false 937500000000000000000000000
(.left true 693648681640625000000000000
(.stop 159 t12456 t13859)
(.stop 191 t12457 t13859))
(.left true 693648681640625000000000000
(.stop 159 t12460 t13859)
(.stop 255 t12461 t13859))))
(.left true 639321289062500000000000000
(.left false 937500000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t12454 t13861)
(.stop 159 t12454 t13862))
(.right true 102812500000000000000000000
(.stop 127 t12458 t13861)
(.stop 159 t12458 t13862)))
(.left false 937500000000000000000000000
(.right true 102812500000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t12456 t13861)
(.stop 159 t12457 t13861))
(.stop 255 t12455 t13862))
(.right true 102812500000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t12460 t13861)
(.stop 159 t12461 t13861))
(.right false 231875000000000000000000000
(.stop 127 t12459 t14190)
(.stop 127 t12459 t14191))))))))))
(.right false 397500000000000000000000000
(.left false 875000000000000000000000000
(.left true 537910156250000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t12439 t13865)
(.stop 127 t12440 t13865))
(.left true 446157226562500000000000000
(.right true 102812500000000000000000000
(.stop 95 t12439 t13871)
(.stop 127 t12439 t13872))
(.right true 102812500000000000000000000
(.stop 159 t12440 t13871)
(.left false 812500000000000000000000000
(.stop 127 t12833 t13872)
(.stop 127 t12834 t13872)))))
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t12439 t13869)
(.stop 159 t12440 t13869))
(.left true 446157226562500000000000000
(.right true 102812500000000000000000000
(.stop 127 t12439 t13888)
(.stop 127 t12439 t13889))
(.left false 812500000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t12833 t13888)
(.stop 127 t12833 t13889))
(.right true 102812500000000000000000000
(.stop 127 t12834 t13888)
(.stop 127 t12834 t13889))))))
(.right false 331250000000000000000000000
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t12441 t13865)
(.stop 159 t12442 t13865))
(.left false 812500000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t12441 t13871)
(.stop 159 t12441 t13872))
(.right true 102812500000000000000000000
(.stop 159 t12442 t13871)
(.stop 159 t12442 t13872))))
(.left false 812500000000000000000000000
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t12449 t13865)
(.stop 159 t12450 t13865))
(.right true 102812500000000000000000000
(.stop 191 t12443 t13871)
(.stop 159 t12443 t13872)))
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.stop 159 t12445 t13865)
(.stop 191 t12446 t13865))
(.right true 102812500000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t12445 t13871)
(.stop 159 t12446 t13871))
(.stop 191 t12444 t13872)))))
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t12441 t13869)
(.stop 159 t12442 t13869))
(.left false 812500000000000000000000000
(.right true 102812500000000000000000000
(.stop 159 t12441 t13888)
(.stop 191 t12441 t13889))
(.right true 102812500000000000000000000
(.stop 159 t12442 t13888)
(.stop 191 t12442 t13889))))
(.left false 812500000000000000000000000
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t12449 t13869)
(.stop 159 t12450 t13869))
(.right true 102812500000000000000000000
(.stop 255 t12443 t13888)
(.stop 159 t12443 t13889)))
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.stop 159 t12445 t13869)
(.stop 191 t12446 t13869))
(.right true 102812500000000000000000000
(.left true 693648681640625000000000000
(.stop 159 t12445 t13888)
(.stop 159 t12446 t13888))
(.stop 255 t12444 t13889)))))))
(.left true 537910156250000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t12452 t13865)
(.stop 127 t12453 t13865))
(.left true 446157226562500000000000000
(.right true 102812500000000000000000000
(.stop 95 t12452 t13871)
(.stop 127 t12452 t13872))
(.right true 102812500000000000000000000
(.stop 127 t12453 t13871)
(.left false 937500000000000000000000000
(.stop 127 t12848 t13872)
(.stop 127 t12850 t13872)))))
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t12452 t13869)
(.stop 127 t12453 t13869))
(.left true 446157226562500000000000000
(.stop 191 t12452 t13870)
(.right true 102812500000000000000000000
(.stop 159 t12453 t13888)
(.stop 255 t12453 t13889)))))
(.right false 331250000000000000000000000
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t12454 t13865)
(.stop 159 t12458 t13865))
(.left false 937500000000000000000000000
(.right true 102812500000000000000000000
(.stop 159 t12454 t13871)
(.stop 159 t12454 t13872))
(.right true 102812500000000000000000000
(.stop 127 t12458 t13871)
(.stop 159 t12458 t13872))))
(.right true 76250000000000000000000000
(.left false 937500000000000000000000000
(.left true 693648681640625000000000000
(.stop 159 t12456 t13865)
(.stop 255 t12457 t13865))
(.left true 693648681640625000000000000
(.stop 159 t12460 t13865)
(.stop 255 t12461 t13865)))
(.left false 937500000000000000000000000
(.right true 102812500000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t12456 t13871)
(.stop 159 t12457 t13871))
(.stop 255 t12455 t13872))
(.right true 102812500000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t12460 t13871)
(.stop 191 t12461 t13871))
(.stop 255 t12459 t13872)))))
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t12454 t13869)
(.stop 159 t12458 t13869))
(.left false 937500000000000000000000000
(.right true 102812500000000000000000000
(.stop 159 t12454 t13888)
(.stop 159 t12454 t13889))
(.right true 102812500000000000000000000
(.stop 159 t12458 t13888)
(.stop 159 t12458 t13889))))
(.left false 937500000000000000000000000
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.stop 159 t12456 t13869)
(.stop 255 t12457 t13869))
(.right true 102812500000000000000000000
(.left true 693648681640625000000000000
(.stop 159 t12456 t13888)
(.stop 191 t12457 t13888))
(.stop 319 t12455 t13889)))
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.stop 159 t12460 t13869)
(.stop 255 t12461 t13869))
(.right true 102812500000000000000000000
(.left true 693648681640625000000000000
(.stop 159 t12460 t13888)
(.stop 191 t12461 t13888))
(.stop 255 t12459 t13889))))))))
(.left false 875000000000000000000000000
(.left true 537910156250000000000000000
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.stop 127 t12439 t13878)
(.right true 102812500000000000000000000
(.stop 127 t12439 t13880)
(.right false 463750000000000000000000000
(.stop 127 t12439 t13890)
(.stop 127 t12439 t13891))))
(.right true 76250000000000000000000000
(.stop 255 t12440 t13878)
(.left false 812500000000000000000000000
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t12833 t14200)
(.stop 127 t12833 t13890))
(.stop 255 t12833 t14145))
(.right false 463750000000000000000000000
(.stop 191 t12834 t14144)
(.stop 191 t12834 t14145)))))
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.left false 812500000000000000000000000
(.stop 191 t12441 t13878)
(.stop 255 t12442 t13878))
(.left false 812500000000000000000000000
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 159 t12441 t14200)
(.stop 191 t12441 t13890))
(.right true 102812500000000000000000000
(.stop 191 t12441 t14213)
(.stop 255 t12441 t13891)))
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 159 t12442 t14200)
(.stop 191 t12442 t13890))
(.right true 102812500000000000000000000
(.stop 191 t12442 t14213)
(.stop 255 t12442 t13891)))))
(.left false 812500000000000000000000000
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.stop 159 t12449 t13878)
(.stop 319 t12450 t13878))
(.right false 463750000000000000000000000
(.left true 693648681640625000000000000
(.stop 191 t12449 t14144)
(.stop 191 t12450 t14144))
(.left true 693648681640625000000000000
(.stop 191 t12449 t14145)
(.stop 191 t12450 t14145))))
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.stop 191 t12445 t13878)
(.right false 463750000000000000000000000
(.stop 191 t12446 t14226)
(.stop 255 t12446 t14165)))
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.left true 693648681640625000000000000
(.stop 159 t12445 t14200)
(.stop 191 t12446 t14200))
(.stop 319 t12444 t13890))
(.left true 693648681640625000000000000
(.stop 255 t12445 t14145)
(.right true 102812500000000000000000000
(.stop 191 t12446 t14213)
(.stop 159 t12446 t13891))))))))
(.left true 537910156250000000000000000
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.stop 127 t12452 t13878)
(.stop 191 t12453 t13878))
(.left true 446157226562500000000000000
(.right true 102812500000000000000000000
(.stop 127 t12452 t13880)
(.stop 159 t12452 t13881))
(.right true 102812500000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t12848 t13880)
(.stop 127 t12850 t13880))
(.right false 463750000000000000000000000
(.stop 255 t12453 t13890)
(.stop 255 t12453 t13891)))))
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.left false 937500000000000000000000000
(.stop 255 t12454 t13878)
(.stop 255 t12458 t13878))
(.left false 937500000000000000000000000
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 159 t12454 t14200)
(.stop 191 t12454 t13890))
(.right true 102812500000000000000000000
(.stop 191 t12454 t14213)
(.stop 191 t12454 t13891)))
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 159 t12458 t14200)
(.stop 159 t12458 t13890))
(.right true 102812500000000000000000000
(.stop 159 t12458 t14213)
(.stop 159 t12458 t13891)))))
(.left false 937500000000000000000000000
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.stop 255 t12456 t13878)
(.right false 463750000000000000000000000
(.stop 255 t12457 t14226)
(.stop 255 t12457 t14165)))
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.left true 693648681640625000000000000
(.stop 159 t12456 t14200)
(.stop 191 t12457 t14200))
(.left true 693648681640625000000000000
(.stop 159 t12456 t13890)
(.stop 159 t12457 t13890)))
(.right true 102812500000000000000000000
(.left true 693648681640625000000000000
(.stop 159 t12456 t14213)
(.stop 191 t12457 t14213))
(.left true 693648681640625000000000000
(.stop 159 t12456 t13891)
(.stop 159 t12457 t13891)))))
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.stop 255 t12460 t13878)
(.right false 463750000000000000000000000
(.stop 255 t12461 t14226)
(.stop 255 t12461 t14165)))
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.left true 693648681640625000000000000
(.stop 159 t12460 t14200)
(.stop 191 t12461 t14200))
(.stop 255 t12459 t13890))
(.right true 102812500000000000000000000
(.left true 693648681640625000000000000
(.stop 159 t12460 t14213)
(.stop 191 t12461 t14213))
(.stop 319 t12459 t13891))))))))))
(.left false 875000000000000000000000000
(.right false 265000000000000000000000000
(.left true 1001503906250000000000000000
(.right false 132500000000000000000000000
(.left false 812500000000000000000000000
(.left true 871118164062500000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.stop 127 t12478 t13851)
(.stop 127 t12479 t13851))
(.stop 127 t12887 t13852))
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.stop 159 t12478 t13849)
(.stop 191 t12479 t13849))
(.right true 102812500000000000000000000
(.stop 127 t12887 t14170)
(.stop 95 t12887 t14171))))
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.stop 127 t12480 t13851)
(.stop 95 t12502 t13851))
(.stop 95 t14638 t13852))
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.stop 159 t12480 t13849)
(.stop 127 t12502 t13849))
(.left true 935103759765625000000000000
(.stop 95 t12480 t13850)
(.stop 95 t12502 t13850)))))
(.left true 871118164062500000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.stop 159 t12483 t13851)
(.left false 843750000000000000000000000
(.stop 127 t12484 t13851)
(.stop 127 t12485 t13851)))
(.left true 809547119140625000000000000
(.stop 159 t12483 t13852)
(.stop 127 t12888 t13852)))
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.left false 843750000000000000000000000
(.stop 127 t12486 t13849)
(.stop 159 t12487 t13849))
(.left false 843750000000000000000000000
(.stop 159 t12484 t13849)
(.right false 99375000000000000000000000
(.stop 127 t12485 t14634)
(.stop 159 t12485 t14635))))
(.right true 102812500000000000000000000
(.left true 809547119140625000000000000
(.stop 127 t12483 t14170)
(.stop 127 t12888 t14170))
(.stop 95 t14639 t14171))))
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.left false 843750000000000000000000000
(.stop 127 t12490 t13851)
(.stop 127 t12491 t13851))
(.left false 843750000000000000000000000
(.stop 95 t12492 t13851)
(.stop 127 t12493 t13851)))
(.left true 935103759765625000000000000
(.stop 127 t12890 t13852)
(.stop 95 t12889 t13852)))
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.left false 843750000000000000000000000
(.stop 127 t12490 t13849)
(.right false 99375000000000000000000000
(.stop 127 t12491 t14634)
(.stop 159 t12491 t14635)))
(.left false 843750000000000000000000000
(.stop 127 t12492 t13849)
(.stop 159 t12493 t13849)))
(.left true 935103759765625000000000000
(.right true 102812500000000000000000000
(.stop 127 t12890 t14170)
(.stop 95 t12890 t14171))
(.stop 127 t12889 t13850))))))
(.right false 198750000000000000000000000
(.left false 812500000000000000000000000
(.left true 871118164062500000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.stop 319 t12478 t13856)
(.left false 781250000000000000000000000
(.stop 127 t12494 t13856)
(.stop 159 t12495 t13856)))
(.right true 102812500000000000000000000
(.stop 159 t12887 t13882)
(.stop 95 t12887 t13883)))
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.left false 781250000000000000000000000
(.stop 127 t12500 t13856)
(.stop 127 t12501 t13856))
(.stop 159 t12502 t13856))
(.left true 935103759765625000000000000
(.stop 127 t12480 t13857)
(.stop 95 t12502 t13857))))
(.left true 871118164062500000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.right false 165625000000000000000000000
(.stop 191 t12483 t14632)
(.stop 255 t12483 t14633))
(.left false 843750000000000000000000000
(.right false 165625000000000000000000000
(.stop 127 t12484 t14632)
(.stop 159 t12484 t14633))
(.right false 165625000000000000000000000
(.stop 159 t12485 t14632)
(.stop 191 t12485 t14633))))
(.right true 102812500000000000000000000
(.left true 809547119140625000000000000
(.stop 159 t12483 t13882)
(.stop 159 t12888 t13882))
(.stop 127 t14639 t13883)))
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.left false 843750000000000000000000000
(.stop 159 t12490 t13856)
(.right false 165625000000000000000000000
(.stop 159 t12491 t14632)
(.stop 159 t12491 t14633)))
(.left false 843750000000000000000000000
(.stop 127 t12492 t13856)
(.right false 165625000000000000000000000
(.stop 159 t12493 t14632)
(.stop 159 t12493 t14633))))
(.left true 935103759765625000000000000
(.right true 102812500000000000000000000
(.stop 127 t12890 t13882)
(.stop 95 t12890 t13883))
(.stop 255 t12889 t13857)))))
(.left true 871118164062500000000000000
(.left false 812500000000000000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.stop 255 t12478 t13859)
(.left false 781250000000000000000000000
(.stop 127 t12494 t13859)
(.stop 159 t12495 t13859)))
(.right true 102812500000000000000000000
(.stop 191 t12887 t13861)
(.stop 95 t12887 t13862)))
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.left false 843750000000000000000000000
(.stop 159 t12486 t13859)
(.stop 191 t12487 t13859))
(.left false 843750000000000000000000000
(.stop 255 t12484 t13859)
(.right false 231875000000000000000000000
(.stop 191 t12485 t14640)
(.stop 255 t12485 t14641))))
(.right true 102812500000000000000000000
(.left true 809547119140625000000000000
(.stop 159 t12483 t13861)
(.stop 159 t12888 t13861))
(.stop 127 t14639 t13862))))
(.left false 812500000000000000000000000
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.left false 781250000000000000000000000
(.stop 127 t12500 t13859)
(.stop 159 t12501 t13859))
(.stop 191 t12502 t13859))
(.left true 935103759765625000000000000
(.stop 159 t12480 t13860)
(.stop 95 t12502 t13860)))
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.left false 843750000000000000000000000
(.stop 191 t12490 t13859)
(.right false 231875000000000000000000000
(.stop 191 t12491 t14640)
(.stop 191 t12491 t14641)))
(.left false 843750000000000000000000000
(.stop 159 t12492 t13859)
(.stop 359 t12493 t13859)))
(.left true 935103759765625000000000000
(.right true 102812500000000000000000000
(.stop 159 t12890 t13861)
(.stop 95 t12890 t13862))
(.left false 843750000000000000000000000
(.stop 95 t12492 t13860)
(.stop 127 t12493 t13860))))))))
(.right false 132500000000000000000000000
(.left false 812500000000000000000000000
(.left true 1141547851562500000000000000
(.right false 66250000000000000000000000
(.left true 1070318603515625000000000000
(.stop 95 t12523 t13848)
(.stop 95 t12524 t13848))
(.right true 76250000000000000000000000
(.stop 127 t12894 t13849)
(.stop 63 t12894 t13850)))
(.stop 63 t12525 t14115))
(.left true 1141547851562500000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.left true 1070318603515625000000000000
(.stop 127 t12895 t13851)
(.stop 95 t12528 t13851))
(.stop 95 t12896 t13852))
(.right true 76250000000000000000000000
(.left true 1070318603515625000000000000
(.stop 191 t12895 t13849)
(.stop 95 t12528 t13849))
(.stop 95 t12896 t13850)))
(.right false 66250000000000000000000000
(.stop 95 t12529 t13848)
(.stop 95 t12529 t14114))))
(.left false 812500000000000000000000000
(.left true 1141547851562500000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 159 t12894 t13856)
(.stop 95 t12894 t13857))
(.right true 76250000000000000000000000
(.left true 1070318603515625000000000000
(.stop 127 t12523 t13859)
(.stop 95 t12524 t13859))
(.stop 95 t12894 t13860)))
(.stop 95 t12525 t14121))
(.left true 1141547851562500000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.left true 1070318603515625000000000000
(.left false 843750000000000000000000000
(.stop 95 t12526 t13856)
(.stop 127 t12527 t13856))
(.stop 95 t12528 t13856))
(.stop 127 t12896 t13857))
(.right true 76250000000000000000000000
(.left true 1070318603515625000000000000
(.left false 843750000000000000000000000
(.stop 127 t12526 t13859)
(.stop 127 t12527 t13859))
(.stop 127 t12528 t13859))
(.stop 159 t12896 t13860)))
(.right false 198750000000000000000000000
(.stop 127 t12529 t13854)
(.stop 127 t12529 t13858))))))
(.left true 1001503906250000000000000000
(.right false 397500000000000000000000000
(.left true 871118164062500000000000000
(.left false 812500000000000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.stop 255 t12478 t13865)
(.left false 781250000000000000000000000
(.stop 127 t12494 t13865)
(.stop 159 t12495 t13865)))
(.left true 809547119140625000000000000
(.right true 102812500000000000000000000
(.stop 159 t12478 t13871)
(.stop 95 t12478 t13872))
(.right true 102812500000000000000000000
(.stop 127 t12479 t13871)
(.stop 95 t12479 t13872))))
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.stop 319 t12478 t13869)
(.left false 781250000000000000000000000
(.stop 159 t12494 t13869)
(.stop 191 t12495 t13869)))
(.left true 809547119140625000000000000
(.right true 102812500000000000000000000
(.stop 159 t12478 t13888)
(.stop 127 t12478 t13889))
(.right true 102812500000000000000000000
(.stop 159 t12479 t13888)
(.stop 95 t12479 t13889)))))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.left false 843750000000000000000000000
(.stop 191 t12486 t13865)
(.stop 191 t12487 t13865))
(.left false 843750000000000000000000000
(.stop 255 t12484 t13865)
(.left true 840030822753906250000000000
(.stop 191 t12498 t13865)
(.stop 255 t12499 t13865))))
(.right true 102812500000000000000000000
(.left true 809547119140625000000000000
(.stop 191 t12483 t13871)
(.stop 191 t12888 t13871))
(.stop 159 t14639 t13872)))
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.left false 843750000000000000000000000
(.stop 191 t12486 t13869)
(.stop 255 t12487 t13869))
(.left false 843750000000000000000000000
(.stop 255 t12484 t13869)
(.left true 840030822753906250000000000
(.stop 255 t12498 t13869)
(.stop 255 t12499 t13869))))
(.left true 809547119140625000000000000
(.right true 102812500000000000000000000
(.stop 191 t12483 t13888)
(.stop 127 t12483 t13889))
(.right true 102812500000000000000000000
(.stop 191 t12888 t13888)
(.stop 127 t12888 t13889))))))
(.left false 812500000000000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.left false 781250000000000000000000000
(.stop 127 t12500 t13865)
(.stop 159 t12501 t13865))
(.stop 255 t12502 t13865))
(.left true 935103759765625000000000000
(.stop 159 t12480 t13866)
(.stop 127 t12502 t13866)))
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.left false 781250000000000000000000000
(.stop 127 t12500 t13869)
(.stop 159 t12501 t13869))
(.left false 781250000000000000000000000
(.stop 127 t12481 t13869)
(.stop 127 t12482 t13869)))
(.left true 935103759765625000000000000
(.stop 159 t12480 t13870)
(.stop 127 t12502 t13870))))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.left false 843750000000000000000000000
(.stop 255 t12490 t13865)
(.left true 902809143066406250000000000
(.stop 255 t12509 t13865)
(.stop 255 t12510 t13865)))
(.left false 843750000000000000000000000
(.stop 159 t12492 t13865)
(.stop 319 t12493 t13865)))
(.left true 935103759765625000000000000
(.right true 102812500000000000000000000
(.stop 159 t12890 t13871)
(.stop 95 t12890 t13872))
(.left false 843750000000000000000000000
(.stop 127 t12492 t13866)
(.stop 127 t12493 t13866))))
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.left false 843750000000000000000000000
(.stop 255 t12490 t13869)
(.left true 902809143066406250000000000
(.stop 255 t12509 t13869)
(.stop 255 t12510 t13869)))
(.left false 843750000000000000000000000
(.stop 191 t12492 t13869)
(.stop 359 t12493 t13869)))
(.left true 935103759765625000000000000
(.right true 102812500000000000000000000
(.stop 191 t12890 t13888)
(.stop 95 t12890 t13889))
(.stop 255 t12889 t13870))))))
(.left true 871118164062500000000000000
(.left false 812500000000000000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.left false 781250000000000000000000000
(.stop 255 t12503 t13878)
(.right false 463750000000000000000000000
(.stop 191 t12504 t14226)
(.stop 191 t12504 t14165)))
(.left false 781250000000000000000000000
(.stop 255 t12494 t13878)
(.right false 463750000000000000000000000
(.stop 255 t12495 t14226)
(.stop 255 t12495 t14165))))
(.right false 463750000000000000000000000
(.left true 809547119140625000000000000
(.right true 102812500000000000000000000
(.stop 159 t12478 t14200)
(.stop 127 t12478 t13890))
(.left false 781250000000000000000000000
(.stop 127 t12494 t14144)
(.stop 159 t12495 t14144)))
(.left true 809547119140625000000000000
(.right true 102812500000000000000000000
(.stop 191 t12478 t14213)
(.stop 127 t12478 t13891))
(.left false 781250000000000000000000000
(.stop 127 t12494 t14145)
(.stop 159 t12495 t14145)))))
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.left false 843750000000000000000000000
(.right false 463750000000000000000000000
(.stop 255 t12486 t14226)
(.stop 255 t12486 t14165))
(.right false 463750000000000000000000000
(.stop 255 t12487 t14226)
(.stop 255 t12487 t14165)))
(.left false 843750000000000000000000000
(.right false 463750000000000000000000000
(.stop 319 t12484 t14226)
(.stop 359 t12484 t14165))
(.right false 463750000000000000000000000
(.left true 840030822753906250000000000
(.stop 255 t12498 t14226)
(.stop 255 t12499 t14226))
(.left true 840030822753906250000000000
(.stop 255 t12498 t14165)
(.stop 319 t12499 t14165)))))
(.right false 463750000000000000000000000
(.left true 809547119140625000000000000
(.right true 102812500000000000000000000
(.stop 191 t12483 t14200)
(.stop 159 t12483 t13890))
(.right true 102812500000000000000000000
(.stop 255 t12888 t14200)
(.stop 127 t12888 t13890)))
(.left true 809547119140625000000000000
(.right true 102812500000000000000000000
(.stop 255 t12483 t14213)
(.stop 159 t12483 t13891))
(.left false 843750000000000000000000000
(.stop 191 t12484 t14145)
(.stop 255 t12485 t14145))))))
(.left false 812500000000000000000000000
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.left false 781250000000000000000000000
(.stop 191 t12500 t13878)
(.right false 463750000000000000000000000
(.stop 191 t12501 t14226)
(.stop 191 t12501 t14165)))
(.left false 781250000000000000000000000
(.stop 159 t12481 t13878)
(.stop 255 t12482 t13878)))
(.left true 935103759765625000000000000
(.right false 463750000000000000000000000
(.stop 191 t12480 t14144)
(.stop 255 t12480 t14145))
(.right false 463750000000000000000000000
(.stop 127 t12502 t14144)
(.stop 127 t12502 t14145))))
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.left false 843750000000000000000000000
(.right false 463750000000000000000000000
(.stop 255 t12490 t14226)
(.stop 255 t12490 t14165))
(.right false 463750000000000000000000000
(.left true 902809143066406250000000000
(.stop 319 t12509 t14226)
(.stop 255 t12510 t14226))
(.left true 902809143066406250000000000
(.stop 319 t12509 t14165)
(.stop 255 t12510 t14165))))
(.left false 843750000000000000000000000
(.right false 463750000000000000000000000
(.stop 255 t12492 t14226)
(.stop 255 t12492 t14165))
(.right false 463750000000000000000000000
(.left true 968002014160156250000000000
(.stop 255 t12511 t14226)
(.stop 191 t12512 t14226))
(.left true 968002014160156250000000000
(.stop 255 t12511 t14165)
(.stop 191 t12512 t14165)))))
(.left true 935103759765625000000000000
(.right false 463750000000000000000000000
(.left false 843750000000000000000000000
(.stop 159 t12490 t14144)
(.stop 191 t12491 t14144))
(.left false 843750000000000000000000000
(.stop 159 t12490 t14145)
(.stop 191 t12491 t14145)))
(.right false 463750000000000000000000000
(.stop 255 t12889 t14144)
(.stop 255 t12889 t14145)))))))
(.right false 397500000000000000000000000
(.left false 812500000000000000000000000
(.left true 1141547851562500000000000000
(.right false 331250000000000000000000000
(.left true 1070318603515625000000000000
(.right true 76250000000000000000000000
(.stop 127 t12523 t13865)
(.stop 95 t12523 t13866))
(.stop 95 t12524 t13863))
(.left true 1070318603515625000000000000
(.right true 76250000000000000000000000
(.stop 127 t12523 t13869)
(.stop 95 t12523 t13870))
(.stop 95 t12524 t13864)))
(.stop 95 t12525 t14132))
(.left true 1141547851562500000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 1070318603515625000000000000
(.left false 843750000000000000000000000
(.stop 127 t12526 t13865)
(.stop 127 t12527 t13865))
(.stop 127 t12528 t13865))
(.stop 159 t12896 t13866))
(.left true 1070318603515625000000000000
(.right true 76250000000000000000000000
(.left false 843750000000000000000000000
(.stop 127 t12526 t13869)
(.stop 159 t12527 t13869))
(.stop 127 t12895 t13870))
(.right true 76250000000000000000000000
(.stop 127 t12528 t13869)
(.stop 95 t12528 t13870))))
(.right false 331250000000000000000000000
(.stop 127 t12529 t13863)
(.stop 127 t12529 t13864))))
(.left false 812500000000000000000000000
(.left true 1141547851562500000000000000
(.left true 1070318603515625000000000000
(.right true 76250000000000000000000000
(.stop 191 t12523 t13878)
(.stop 127 t12523 t13879))
(.stop 127 t12524 t13877))
(.stop 95 t12525 t13877))
(.left true 1141547851562500000000000000
(.left true 1070318603515625000000000000
(.right true 76250000000000000000000000
(.left false 843750000000000000000000000
(.stop 159 t12526 t13878)
(.stop 255 t12527 t13878))
(.stop 191 t12895 t13879))
(.right true 76250000000000000000000000
(.stop 159 t12528 t13878)
(.stop 95 t12528 t13879)))
(.left true 1215191650390625000000000000
(.stop 127 t12897 t13877)
(.stop 63 t12898 t13877)))))))
(.right false 265000000000000000000000000
(.left true 1001503906250000000000000000
(.right false 132500000000000000000000000
(.left false 937500000000000000000000000
(.left true 871118164062500000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.left false 906250000000000000000000000
(.stop 127 t12530 t13851)
(.stop 127 t12531 t13851))
(.left false 906250000000000000000000000
(.right false 33125000000000000000000000
(.stop 127 t12532 t14642)
(.stop 159 t12532 t14643))
(.right false 33125000000000000000000000
(.stop 159 t12533 t14642)
(.stop 159 t12533 t14643))))
(.right true 102812500000000000000000000
(.left true 809547119140625000000000000
(.stop 127 t12901 t14180)
(.stop 127 t12902 t14180))
(.stop 95 t14644 t14181)))
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.left false 906250000000000000000000000
(.stop 191 t12530 t13849)
(.stop 255 t12531 t13849))
(.left false 906250000000000000000000000
(.right false 99375000000000000000000000
(.stop 159 t12532 t14634)
(.stop 191 t12532 t14635))
(.right false 99375000000000000000000000
(.stop 191 t12533 t14634)
(.stop 319 t12533 t14635))))
(.right true 102812500000000000000000000
(.left true 809547119140625000000000000
(.stop 159 t12901 t14170)
(.stop 255 t12902 t14170))
(.stop 127 t14644 t14171))))
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.left false 906250000000000000000000000
(.stop 191 t12538 t13851)
(.right false 33125000000000000000000000
(.stop 191 t12544 t14642)
(.left true 902809143066406250000000000
(.stop 159 t12539 t14643)
(.stop 159 t12540 t14643))))
(.left false 906250000000000000000000000
(.stop 159 t12541 t13851)
(.right false 33125000000000000000000000
(.stop 191 t12547 t14642)
(.left true 968002014160156250000000000
(.stop 159 t12542 t14643)
(.stop 127 t12543 t14643)))))
(.left true 935103759765625000000000000
(.left false 906250000000000000000000000
(.stop 95 t12538 t13852)
(.stop 127 t12544 t13852))
(.left false 906250000000000000000000000
(.stop 95 t12541 t13852)
(.stop 95 t12547 t13852))))
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.left false 906250000000000000000000000
(.right false 99375000000000000000000000
(.stop 159 t12538 t14634)
(.stop 191 t12538 t14635))
(.right false 99375000000000000000000000
(.left true 902809143066406250000000000
(.stop 159 t12539 t14634)
(.stop 159 t12540 t14634))
(.left true 902809143066406250000000000
(.stop 191 t12539 t14635)
(.stop 191 t12540 t14635))))
(.left false 906250000000000000000000000
(.right false 99375000000000000000000000
(.stop 159 t12541 t14634)
(.stop 159 t12541 t14635))
(.right false 99375000000000000000000000
(.left true 968002014160156250000000000
(.stop 159 t12542 t14634)
(.stop 127 t12543 t14634))
(.left true 968002014160156250000000000
(.stop 191 t12542 t14635)
(.stop 159 t12543 t14635)))))
(.left true 935103759765625000000000000
(.right true 102812500000000000000000000
(.stop 191 t12911 t14170)
(.stop 95 t12911 t14171))
(.left false 906250000000000000000000000
(.stop 95 t12541 t13850)
(.stop 127 t12547 t13850))))))
(.left true 871118164062500000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.left false 968750000000000000000000000
(.stop 127 t12548 t13851)
(.stop 127 t12549 t13851))
(.left false 968750000000000000000000000
(.right false 33125000000000000000000000
(.stop 191 t12550 t14642)
(.stop 319 t12550 t14643))
(.right false 33125000000000000000000000
(.left true 840030822753906250000000000
(.stop 127 t12554 t14642)
(.stop 159 t12555 t14642))
(.left true 840030822753906250000000000
(.stop 127 t12554 t14643)
(.stop 159 t12555 t14643)))))
(.right true 102812500000000000000000000
(.left false 968750000000000000000000000
(.stop 159 t12914 t14180)
(.left true 809547119140625000000000000
(.stop 127 t12549 t14180)
(.stop 127 t12553 t14180)))
(.stop 127 t14645 t14181)))
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.right false 99375000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t12548 t14634)
(.stop 127 t12549 t14634))
(.left false 968750000000000000000000000
(.stop 159 t12548 t14635)
(.stop 159 t12549 t14635)))
(.left false 968750000000000000000000000
(.right false 99375000000000000000000000
(.left true 840030822753906250000000000
(.stop 127 t12586 t14634)
(.stop 159 t12587 t14634))
(.left true 840030822753906250000000000
(.stop 159 t12586 t14635)
(.stop 191 t12587 t14635)))
(.right false 99375000000000000000000000
(.left true 840030822753906250000000000
(.stop 159 t12554 t14634)
(.stop 159 t12555 t14634))
(.left true 840030822753906250000000000
(.stop 159 t12554 t14635)
(.stop 191 t12555 t14635)))))
(.right true 102812500000000000000000000
(.left true 809547119140625000000000000
(.left false 968750000000000000000000000
(.stop 127 t12548 t14170)
(.stop 127 t12549 t14170))
(.left false 968750000000000000000000000
(.stop 127 t12550 t14170)
(.stop 127 t12553 t14170)))
(.stop 127 t14645 t14171))))
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.left false 968750000000000000000000000
(.left true 935103759765625000000000000
(.right false 33125000000000000000000000
(.left true 902809143066406250000000000
(.stop 159 t12556 t14642)
(.stop 191 t12557 t14642))
(.left true 902809143066406250000000000
(.stop 191 t12556 t14643)
(.left false 953125000000000000000000000
(.stop 127 t12590 t14643)
(.stop 159 t12591 t14643))))
(.right false 33125000000000000000000000
(.left true 968002014160156250000000000
(.stop 191 t12569 t14642)
(.stop 159 t12560 t14642))
(.left true 968002014160156250000000000
(.stop 255 t12569 t14643)
(.stop 159 t12560 t14643))))
(.left true 935103759765625000000000000
(.right false 33125000000000000000000000
(.left true 902809143066406250000000000
(.left false 984375000000000000000000000
(.stop 159 t12592 t14642)
(.stop 159 t12593 t14642))
(.left false 984375000000000000000000000
(.stop 159 t12567 t14642)
(.stop 159 t12568 t14642)))
(.left true 902809143066406250000000000
(.left false 984375000000000000000000000
(.stop 159 t12592 t14643)
(.stop 159 t12593 t14643))
(.left false 984375000000000000000000000
(.stop 159 t12567 t14643)
(.stop 159 t12568 t14643))))
(.right false 33125000000000000000000000
(.left true 968002014160156250000000000
(.left false 984375000000000000000000000
(.stop 159 t12563 t14642)
(.stop 159 t12564 t14642))
(.left false 984375000000000000000000000
(.stop 127 t12565 t14642)
(.stop 127 t12566 t14642)))
(.left true 968002014160156250000000000
(.left false 984375000000000000000000000
(.stop 159 t12563 t14643)
(.stop 159 t12564 t14643))
(.left false 984375000000000000000000000
(.stop 127 t12565 t14643)
(.stop 159 t12566 t14643))))))
(.left false 968750000000000000000000000
(.left true 935103759765625000000000000
(.stop 159 t12905 t13852)
(.stop 127 t12906 t13852))
(.left true 935103759765625000000000000
(.right true 102812500000000000000000000
(.stop 127 t12907 t14180)
(.stop 95 t12907 t14181))
(.stop 127 t12908 t13852))))
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.left false 968750000000000000000000000
(.right false 99375000000000000000000000
(.left true 902809143066406250000000000
(.left false 953125000000000000000000000
(.stop 159 t12619 t14634)
(.stop 159 t12620 t14634))
(.left false 953125000000000000000000000
(.stop 159 t12590 t14634)
(.stop 159 t12591 t14634)))
(.left true 902809143066406250000000000
(.left false 953125000000000000000000000
(.stop 159 t12619 t14635)
(.stop 191 t12620 t14635))
(.left false 953125000000000000000000000
(.stop 159 t12590 t14635)
(.stop 191 t12591 t14635))))
(.right false 99375000000000000000000000
(.left true 902809143066406250000000000
(.left false 984375000000000000000000000
(.stop 159 t12592 t14634)
(.stop 159 t12593 t14634))
(.left false 984375000000000000000000000
(.stop 191 t12567 t14634)
(.stop 191 t12568 t14634)))
(.left true 902809143066406250000000000
(.left false 984375000000000000000000000
(.stop 191 t12592 t14635)
(.stop 191 t12593 t14635))
(.left false 984375000000000000000000000
(.stop 191 t12567 t14635)
(.stop 255 t12568 t14635)))))
(.left false 968750000000000000000000000
(.right false 99375000000000000000000000
(.left true 968002014160156250000000000
(.left false 953125000000000000000000000
(.stop 159 t12558 t14634)
(.stop 159 t12559 t14634))
(.stop 159 t12560 t14634))
(.left true 968002014160156250000000000
(.left false 953125000000000000000000000
(.stop 159 t12558 t14635)
(.stop 191 t12559 t14635))
(.stop 191 t12560 t14635)))
(.right false 99375000000000000000000000
(.left true 968002014160156250000000000
(.left false 984375000000000000000000000
(.stop 159 t12563 t14634)
(.stop 191 t12564 t14634))
(.left false 984375000000000000000000000
(.stop 159 t12565 t14634)
(.stop 159 t12566 t14634)))
(.left true 968002014160156250000000000
(.left false 984375000000000000000000000
(.stop 191 t12563 t14635)
(.stop 191 t12564 t14635))
(.left false 984375000000000000000000000
(.stop 159 t12565 t14635)
(.stop 191 t12566 t14635))))))
(.right true 102812500000000000000000000
(.left false 968750000000000000000000000
(.left true 935103759765625000000000000
(.stop 127 t12905 t14170)
(.stop 95 t12906 t14170))
(.left true 935103759765625000000000000
(.stop 127 t12907 t14170)
(.stop 127 t12908 t14170)))
(.stop 127 t14646 t14171))))))
(.right false 198750000000000000000000000
(.left false 937500000000000000000000000
(.left true 871118164062500000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.right false 165625000000000000000000000
(.stop 255 t12901 t14632)
(.left false 906250000000000000000000000
(.stop 159 t12530 t14633)
(.stop 159 t12531 t14633)))
(.left false 906250000000000000000000000
(.right false 165625000000000000000000000
(.stop 191 t12532 t14632)
(.stop 255 t12532 t14633))
(.right false 165625000000000000000000000
(.left true 840030822753906250000000000
(.stop 159 t12578 t14632)
(.stop 191 t12579 t14632))
(.left true 840030822753906250000000000
(.stop 159 t12578 t14633)
(.stop 191 t12579 t14633)))))
(.right true 102812500000000000000000000
(.left true 809547119140625000000000000
(.right false 165625000000000000000000000
(.stop 127 t12901 t14536)
(.stop 127 t12901 t14537))
(.left false 906250000000000000000000000
(.stop 127 t12532 t13882)
(.stop 127 t12533 t13882)))
(.stop 127 t14644 t13883)))
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.left false 906250000000000000000000000
(.right false 165625000000000000000000000
(.stop 255 t12538 t14632)
(.stop 255 t12538 t14633))
(.right false 165625000000000000000000000
(.left true 902809143066406250000000000
(.stop 255 t12539 t14632)
(.stop 255 t12540 t14632))
(.left true 902809143066406250000000000
(.stop 255 t12539 t14633)
(.stop 255 t12540 t14633))))
(.left false 906250000000000000000000000
(.right false 165625000000000000000000000
(.stop 191 t12541 t14632)
(.stop 255 t12541 t14633))
(.right false 165625000000000000000000000
(.left true 968002014160156250000000000
(.stop 191 t12542 t14632)
(.stop 159 t12543 t14632))
(.left true 968002014160156250000000000
(.stop 255 t12542 t14633)
(.stop 191 t12543 t14633)))))
(.right true 102812500000000000000000000
(.left true 935103759765625000000000000
(.left false 906250000000000000000000000
(.stop 127 t12538 t13882)
(.stop 127 t12544 t13882))
(.stop 159 t12912 t13882))
(.stop 127 t14647 t13883))))
(.left true 871118164062500000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.right false 165625000000000000000000000
(.left false 968750000000000000000000000
(.stop 159 t12548 t14632)
(.stop 159 t12549 t14632))
(.left false 968750000000000000000000000
(.stop 159 t12548 t14633)
(.stop 159 t12549 t14633)))
(.right false 165625000000000000000000000
(.left false 968750000000000000000000000
(.left true 840030822753906250000000000
(.stop 159 t12586 t14632)
(.stop 191 t12587 t14632))
(.left true 840030822753906250000000000
(.stop 159 t12554 t14632)
(.stop 255 t12555 t14632)))
(.left false 968750000000000000000000000
(.left true 840030822753906250000000000
(.stop 191 t12586 t14633)
(.stop 255 t12587 t14633))
(.left true 840030822753906250000000000
(.stop 191 t12554 t14633)
(.stop 255 t12555 t14633)))))
(.right true 102812500000000000000000000
(.right false 165625000000000000000000000
(.left true 809547119140625000000000000
(.stop 127 t12913 t14536)
(.stop 159 t12929 t14536))
(.left true 809547119140625000000000000
(.stop 159 t12913 t14537)
(.stop 191 t12929 t14537)))
(.right false 165625000000000000000000000
(.stop 127 t14645 t14186)
(.stop 127 t14645 t14187))))
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.left false 968750000000000000000000000
(.right false 165625000000000000000000000
(.left true 902809143066406250000000000
(.left false 953125000000000000000000000
(.stop 191 t12619 t14632)
(.stop 191 t12620 t14632))
(.left false 953125000000000000000000000
(.stop 191 t12590 t14632)
(.stop 191 t12591 t14632)))
(.left true 902809143066406250000000000
(.left false 953125000000000000000000000
(.stop 191 t12619 t14633)
(.stop 255 t12620 t14633))
(.left false 953125000000000000000000000
(.stop 191 t12590 t14633)
(.stop 255 t12591 t14633))))
(.right false 165625000000000000000000000
(.left true 902809143066406250000000000
(.left false 984375000000000000000000000
(.stop 191 t12592 t14632)
(.stop 255 t12593 t14632))
(.left false 984375000000000000000000000
(.stop 255 t12567 t14632)
(.stop 255 t12568 t14632)))
(.left true 902809143066406250000000000
(.left false 984375000000000000000000000
(.stop 255 t12592 t14633)
(.stop 255 t12593 t14633))
(.left false 984375000000000000000000000
(.stop 255 t12567 t14633)
(.stop 255 t12568 t14633)))))
(.left false 968750000000000000000000000
(.right false 165625000000000000000000000
(.left true 968002014160156250000000000
(.left false 953125000000000000000000000
(.stop 191 t12558 t14632)
(.stop 191 t12559 t14632))
(.stop 255 t12560 t14632))
(.left true 968002014160156250000000000
(.left false 953125000000000000000000000
(.stop 191 t12558 t14633)
(.stop 255 t12559 t14633))
(.stop 255 t12560 t14633)))
(.right false 165625000000000000000000000
(.left true 968002014160156250000000000
(.left false 984375000000000000000000000
(.stop 255 t12563 t14632)
(.stop 255 t12564 t14632))
(.left false 984375000000000000000000000
(.stop 191 t12565 t14632)
(.stop 191 t12566 t14632)))
(.left true 968002014160156250000000000
(.left false 984375000000000000000000000
(.stop 255 t12563 t14633)
(.stop 255 t12564 t14633))
(.left false 984375000000000000000000000
(.stop 191 t12565 t14633)
(.stop 255 t12566 t14633))))))
(.right true 102812500000000000000000000
(.left false 968750000000000000000000000
(.left true 935103759765625000000000000
(.stop 127 t12905 t13882)
(.stop 127 t12906 t13882))
(.left true 935103759765625000000000000
(.stop 159 t12907 t13882)
(.stop 127 t12908 t13882)))
(.left false 968750000000000000000000000
(.stop 95 t12909 t13883)
(.stop 95 t12910 t13883))))))
(.left false 937500000000000000000000000
(.left true 871118164062500000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.left false 906250000000000000000000000
(.stop 255 t12530 t13859)
(.stop 359 t12531 t13859))
(.left false 906250000000000000000000000
(.right false 231875000000000000000000000
(.stop 319 t12532 t14640)
(.stop 319 t12532 t14641))
(.right false 231875000000000000000000000
(.left true 840030822753906250000000000
(.stop 191 t12578 t14640)
(.stop 255 t12579 t14640))
(.left true 840030822753906250000000000
(.stop 191 t12578 t14641)
(.stop 255 t12579 t14641)))))
(.right true 102812500000000000000000000
(.left true 809547119140625000000000000
(.stop 255 t12901 t13861)
(.left false 906250000000000000000000000
(.stop 159 t12532 t13861)
(.stop 159 t12533 t13861)))
(.stop 159 t14644 t13862)))
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.left false 906250000000000000000000000
(.right false 231875000000000000000000000
(.stop 359 t12538 t14640)
(.left true 902809143066406250000000000
(.stop 255 t12580 t14641)
(.stop 255 t12581 t14641)))
(.right false 231875000000000000000000000
(.left true 902809143066406250000000000
(.stop 319 t12539 t14640)
(.stop 319 t12540 t14640))
(.left true 902809143066406250000000000
(.stop 319 t12539 t14641)
(.stop 319 t12540 t14641))))
(.left false 906250000000000000000000000
(.right false 231875000000000000000000000
(.stop 319 t12541 t14640)
(.stop 359 t12541 t14641))
(.right false 231875000000000000000000000
(.left true 968002014160156250000000000
(.stop 255 t12542 t14640)
(.stop 191 t12543 t14640))
(.left true 968002014160156250000000000
(.stop 319 t12542 t14641)
(.stop 255 t12543 t14641)))))
(.right true 102812500000000000000000000
(.left true 935103759765625000000000000
(.left false 906250000000000000000000000
(.stop 127 t12538 t13861)
(.stop 159 t12544 t13861))
(.stop 159 t12912 t13861))
(.stop 127 t14647 t13862))))
(.left true 871118164062500000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.left false 968750000000000000000000000
(.right false 231875000000000000000000000
(.stop 191 t12548 t14640)
(.stop 191 t12548 t14641))
(.right false 231875000000000000000000000
(.stop 191 t12549 t14640)
(.stop 191 t12549 t14641)))
(.left false 968750000000000000000000000
(.right false 231875000000000000000000000
(.left true 840030822753906250000000000
(.stop 191 t12586 t14640)
(.stop 255 t12587 t14640))
(.left true 840030822753906250000000000
(.stop 191 t12586 t14641)
(.stop 255 t12587 t14641)))
(.right false 231875000000000000000000000
(.left true 840030822753906250000000000
(.stop 191 t12554 t14640)
(.stop 255 t12555 t14640))
(.left true 840030822753906250000000000
(.stop 191 t12554 t14641)
(.stop 319 t12555 t14641)))))
(.right true 102812500000000000000000000
(.left true 809547119140625000000000000
(.left false 968750000000000000000000000
(.stop 159 t12548 t13861)
(.stop 159 t12549 t13861))
(.left false 968750000000000000000000000
(.stop 159 t12550 t13861)
(.stop 191 t12553 t13861)))
(.left true 809547119140625000000000000
(.stop 127 t12913 t13862)
(.stop 127 t12929 t13862))))
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.left false 968750000000000000000000000
(.right false 231875000000000000000000000
(.left true 902809143066406250000000000
(.left false 953125000000000000000000000
(.stop 255 t12619 t14640)
(.stop 255 t12620 t14640))
(.left false 953125000000000000000000000
(.stop 255 t12590 t14640)
(.stop 255 t12591 t14640)))
(.left true 902809143066406250000000000
(.left false 953125000000000000000000000
(.stop 255 t12619 t14641)
(.stop 255 t12620 t14641))
(.left false 953125000000000000000000000
(.stop 255 t12590 t14641)
(.stop 319 t12591 t14641))))
(.right false 231875000000000000000000000
(.left true 902809143066406250000000000
(.left false 984375000000000000000000000
(.stop 255 t12592 t14640)
(.stop 255 t12593 t14640))
(.left false 984375000000000000000000000
(.stop 319 t12567 t14640)
(.stop 319 t12568 t14640)))
(.left true 902809143066406250000000000
(.left false 984375000000000000000000000
(.stop 319 t12592 t14641)
(.stop 319 t12593 t14641))
(.left false 984375000000000000000000000
(.stop 319 t12567 t14641)
(.stop 319 t12568 t14641)))))
(.left false 968750000000000000000000000
(.right false 231875000000000000000000000
(.left true 968002014160156250000000000
(.left false 953125000000000000000000000
(.stop 255 t12558 t14640)
(.stop 255 t12559 t14640))
(.stop 319 t12560 t14640))
(.left true 968002014160156250000000000
(.left false 953125000000000000000000000
(.stop 255 t12558 t14641)
(.stop 255 t12559 t14641))
(.stop 319 t12560 t14641)))
(.right false 231875000000000000000000000
(.left true 968002014160156250000000000
(.left false 984375000000000000000000000
(.stop 255 t12563 t14640)
(.stop 255 t12564 t14640))
(.left false 984375000000000000000000000
(.stop 255 t12565 t14640)
(.stop 255 t12566 t14640)))
(.left true 968002014160156250000000000
(.left false 984375000000000000000000000
(.stop 255 t12563 t14641)
(.stop 319 t12564 t14641))
(.left false 984375000000000000000000000
(.stop 255 t12565 t14641)
(.stop 255 t12566 t14641))))))
(.right true 102812500000000000000000000
(.left true 935103759765625000000000000
(.left false 968750000000000000000000000
(.stop 159 t12905 t13861)
(.stop 159 t12907 t13861))
(.left false 968750000000000000000000000
(.stop 127 t12906 t13861)
(.stop 127 t12908 t13861)))
(.stop 191 t14646 t13862)))))))
(.right false 132500000000000000000000000
(.left false 937500000000000000000000000
(.left true 1141547851562500000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.left false 906250000000000000000000000
(.left true 1070318603515625000000000000
(.stop 127 t12594 t13851)
(.stop 95 t12595 t13851))
(.left true 1070318603515625000000000000
(.stop 127 t12596 t13851)
(.stop 95 t12597 t13851)))
(.left false 906250000000000000000000000
(.stop 95 t12916 t13852)
(.stop 95 t12917 t13852)))
(.right true 76250000000000000000000000
(.left true 1070318603515625000000000000
(.left false 906250000000000000000000000
(.stop 127 t12594 t13849)
(.right false 99375000000000000000000000
(.stop 127 t12596 t14634)
(.stop 159 t12596 t14635)))
(.stop 159 t12920 t13849))
(.left false 906250000000000000000000000
(.stop 95 t12916 t13850)
(.stop 127 t12917 t13850))))
(.right false 66250000000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t12599 t13848)
(.stop 95 t12600 t13848))
(.left false 906250000000000000000000000
(.stop 95 t12599 t14114)
(.stop 127 t12600 t14114))))
(.left true 1141547851562500000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.left false 968750000000000000000000000
(.left true 1070318603515625000000000000
(.left true 1035609436035156250000000000
(.stop 127 t12607 t13851)
(.stop 127 t12608 t13851))
(.stop 95 t12602 t13851))
(.left true 1070318603515625000000000000
(.right false 33125000000000000000000000
(.left true 1035609436035156250000000000
(.stop 127 t12603 t14642)
(.stop 127 t12604 t14642))
(.left true 1035609436035156250000000000
(.stop 159 t12603 t14643)
(.stop 127 t12604 t14643)))
(.stop 127 t12606 t13851)))
(.left false 968750000000000000000000000
(.stop 95 t12918 t13852)
(.stop 127 t14648 t13852)))
(.right true 76250000000000000000000000
(.left false 968750000000000000000000000
(.left true 1070318603515625000000000000
(.right false 99375000000000000000000000
(.stop 159 t12601 t14634)
(.stop 191 t12601 t14635))
(.stop 127 t12602 t13849))
(.left true 1070318603515625000000000000
(.right false 99375000000000000000000000
(.left true 1035609436035156250000000000
(.stop 159 t12603 t14634)
(.stop 127 t12604 t14634))
(.left true 1035609436035156250000000000
(.stop 159 t12603 t14635)
(.stop 127 t12604 t14635)))
(.stop 127 t12606 t13849)))
(.left false 968750000000000000000000000
(.stop 159 t12918 t13850)
(.left true 1070318603515625000000000000
(.stop 95 t12605 t13850)
(.stop 95 t12606 t13850)))))
(.right false 66250000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t12611 t13848)
(.left true 1215191650390625000000000000
(.stop 95 t14621 t13848)
(.stop 95 t14622 t13848)))
(.right true 76250000000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t12611 t13849)
(.stop 127 t12612 t13849))
(.stop 95 t12919 t13850)))))
(.left false 937500000000000000000000000
(.left true 1141547851562500000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.left true 1070318603515625000000000000
(.left false 906250000000000000000000000
(.stop 159 t12594 t13856)
(.right false 165625000000000000000000000
(.stop 159 t12596 t14632)
(.stop 159 t12596 t14633)))
(.left false 906250000000000000000000000
(.stop 95 t12595 t13856)
(.stop 127 t12597 t13856)))
(.left false 906250000000000000000000000
(.stop 127 t12916 t13857)
(.stop 159 t12917 t13857)))
(.right true 76250000000000000000000000
(.left true 1070318603515625000000000000
(.left false 906250000000000000000000000
(.stop 159 t12594 t13859)
(.left true 1035609436035156250000000000
(.stop 191 t12629 t13859)
(.stop 127 t12630 t13859)))
(.stop 255 t12920 t13859))
(.left true 1070318603515625000000000000
(.stop 159 t14649 t13860)
(.stop 95 t12920 t13860))))
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t12598 t13856)
(.stop 63 t12598 t13857))
(.right true 76250000000000000000000000
(.stop 127 t12598 t13859)
(.stop 95 t12598 t13860))))
(.left true 1141547851562500000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.left false 968750000000000000000000000
(.left true 1070318603515625000000000000
(.right false 165625000000000000000000000
(.stop 255 t12601 t14632)
(.stop 255 t12601 t14633))
(.stop 127 t12602 t13856))
(.left true 1070318603515625000000000000
(.right false 165625000000000000000000000
(.left true 1035609436035156250000000000
(.stop 191 t12603 t14632)
(.stop 159 t12604 t14632))
(.left true 1035609436035156250000000000
(.stop 191 t12603 t14633)
(.stop 159 t12604 t14633)))
(.stop 159 t12606 t13856)))
(.left false 968750000000000000000000000
(.left true 1070318603515625000000000000
(.stop 127 t12601 t13857)
(.stop 95 t12602 t13857))
(.left true 1070318603515625000000000000
(.stop 127 t12605 t13857)
(.stop 95 t12606 t13857))))
(.right true 76250000000000000000000000
(.left true 1070318603515625000000000000
(.left false 968750000000000000000000000
(.right false 231875000000000000000000000
(.stop 319 t12601 t14640)
(.stop 319 t12601 t14641))
(.right false 231875000000000000000000000
(.left true 1035609436035156250000000000
(.stop 255 t12603 t14640)
(.stop 159 t12604 t14640))
(.left true 1035609436035156250000000000
(.stop 255 t12603 t14641)
(.stop 159 t12604 t14641))))
(.left false 968750000000000000000000000
(.stop 127 t12602 t13859)
(.stop 159 t12606 t13859)))
(.left false 968750000000000000000000000
(.left true 1070318603515625000000000000
(.stop 127 t12601 t13860)
(.stop 95 t12602 t13860))
(.left true 1070318603515625000000000000
(.stop 127 t12605 t13860)
(.stop 95 t12606 t13860)))))
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t12611 t13856)
(.stop 127 t12612 t13856))
(.stop 95 t12919 t13857))
(.right true 76250000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t12611 t13859)
(.stop 127 t12612 t13859))
(.stop 95 t12919 t13860)))))))
(.left true 1001503906250000000000000000
(.right false 397500000000000000000000000
(.left true 871118164062500000000000000
(.right false 331250000000000000000000000
(.left false 937500000000000000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.left false 906250000000000000000000000
(.stop 255 t12530 t13865)
(.stop 319 t12531 t13865))
(.left false 906250000000000000000000000
(.left true 840030822753906250000000000
(.stop 255 t12575 t13865)
(.right false 298125000000000000000000000
(.stop 255 t12577 t14650)
(.stop 255 t12577 t14651)))
(.left true 840030822753906250000000000
(.stop 319 t12578 t13865)
(.right false 298125000000000000000000000
(.stop 255 t12579 t14650)
(.stop 319 t12579 t14651)))))
(.right true 102812500000000000000000000
(.left true 809547119140625000000000000
(.stop 255 t12901 t13871)
(.left false 906250000000000000000000000
(.stop 159 t12532 t13871)
(.stop 159 t12533 t13871)))
(.stop 191 t14644 t13872)))
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.left false 968750000000000000000000000
(.stop 319 t12548 t13865)
(.stop 255 t12549 t13865))
(.left false 968750000000000000000000000
(.left true 840030822753906250000000000
(.stop 319 t12586 t13865)
(.right false 298125000000000000000000000
(.stop 319 t12587 t14650)
(.stop 319 t12587 t14651)))
(.right false 298125000000000000000000000
(.left true 840030822753906250000000000
(.stop 255 t12554 t14650)
(.stop 319 t12555 t14650))
(.left true 840030822753906250000000000
(.stop 255 t12554 t14651)
(.stop 319 t12555 t14651)))))
(.right true 102812500000000000000000000
(.left true 809547119140625000000000000
(.left false 968750000000000000000000000
(.stop 159 t12548 t13871)
(.stop 159 t12549 t13871))
(.left false 968750000000000000000000000
(.stop 191 t12550 t13871)
(.stop 191 t12553 t13871)))
(.left true 809547119140625000000000000
(.stop 159 t12913 t13872)
(.stop 127 t12929 t13872)))))
(.left false 937500000000000000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.left false 906250000000000000000000000
(.stop 255 t12530 t13869)
(.stop 319 t12531 t13869))
(.left false 906250000000000000000000000
(.left true 840030822753906250000000000
(.stop 255 t12575 t13869)
(.stop 359 t12577 t13869))
(.left true 840030822753906250000000000
(.stop 319 t12578 t13869)
(.left false 921875000000000000000000000
(.stop 319 t12923 t13869)
(.stop 319 t12924 t13869)))))
(.right true 102812500000000000000000000
(.left true 809547119140625000000000000
(.stop 255 t12901 t13888)
(.stop 319 t12902 t13888))
(.stop 191 t14644 t13889)))
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.left false 968750000000000000000000000
(.stop 319 t12548 t13869)
(.stop 255 t12549 t13869))
(.left false 968750000000000000000000000
(.left true 840030822753906250000000000
(.stop 319 t12586 t13869)
(.left false 953125000000000000000000000
(.stop 319 t12925 t13869)
(.stop 319 t12926 t13869)))
(.left true 840030822753906250000000000
(.stop 319 t12554 t13869)
(.left false 984375000000000000000000000
(.stop 319 t12942 t13869)
(.stop 319 t12943 t13869)))))
(.right true 102812500000000000000000000
(.left true 809547119140625000000000000
(.stop 319 t12913 t13888)
(.left false 968750000000000000000000000
(.stop 191 t12550 t13888)
(.stop 191 t12553 t13888)))
(.left true 809547119140625000000000000
(.stop 159 t12913 t13889)
(.stop 159 t12929 t13889))))))
(.left false 937500000000000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.left false 906250000000000000000000000
(.left true 902809143066406250000000000
(.right false 298125000000000000000000000
(.stop 255 t12580 t14650)
(.stop 255 t12580 t14651))
(.right false 298125000000000000000000000
(.stop 255 t12581 t14650)
(.stop 255 t12581 t14651)))
(.left true 902809143066406250000000000
(.right false 298125000000000000000000000
(.stop 319 t12539 t14650)
(.stop 359 t12539 t14651))
(.right false 298125000000000000000000000
(.stop 319 t12540 t14650)
(.stop 359 t12540 t14651))))
(.left false 906250000000000000000000000
(.left true 968002014160156250000000000
(.stop 359 t12582 t13865)
(.stop 255 t12583 t13865))
(.left true 968002014160156250000000000
(.right false 298125000000000000000000000
(.stop 319 t12542 t14650)
(.stop 319 t12542 t14651))
(.left false 921875000000000000000000000
(.stop 255 t12617 t13865)
(.stop 255 t12618 t13865)))))
(.left true 935103759765625000000000000
(.right true 102812500000000000000000000
(.stop 319 t12911 t13871)
(.stop 127 t12911 t13872))
(.right true 102812500000000000000000000
(.stop 191 t12912 t13871)
(.stop 95 t12912 t13872))))
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.left false 906250000000000000000000000
(.left true 902809143066406250000000000
(.left false 890625000000000000000000000
(.stop 255 t12932 t13869)
(.stop 319 t12933 t13869))
(.left false 890625000000000000000000000
(.stop 255 t12934 t13869)
(.stop 255 t12935 t13869)))
(.left true 902809143066406250000000000
(.left false 921875000000000000000000000
(.stop 319 t12621 t13869)
(.right false 364375000000000000000000000
(.stop 255 t12622 t14652)
(.stop 319 t12622 t14653)))
(.left false 921875000000000000000000000
(.stop 319 t12623 t13869)
(.stop 359 t12624 t13869))))
(.left false 906250000000000000000000000
(.left true 968002014160156250000000000
(.stop 359 t12582 t13869)
(.stop 255 t12583 t13869))
(.left true 968002014160156250000000000
(.left false 921875000000000000000000000
(.stop 255 t12936 t13869)
(.stop 319 t12937 t13869))
(.stop 359 t12543 t13869))))
(.left true 935103759765625000000000000
(.right true 102812500000000000000000000
(.stop 319 t12911 t13888)
(.stop 127 t12911 t13889))
(.left false 906250000000000000000000000
(.stop 159 t12541 t13870)
(.stop 191 t12547 t13870)))))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.left false 968750000000000000000000000
(.left true 902809143066406250000000000
(.right false 298125000000000000000000000
(.left false 953125000000000000000000000
(.stop 255 t12619 t14650)
(.stop 319 t12620 t14650))
(.left false 953125000000000000000000000
(.stop 319 t12619 t14651)
(.stop 319 t12620 t14651)))
(.right false 298125000000000000000000000
(.left false 953125000000000000000000000
(.stop 255 t12590 t14650)
(.stop 319 t12591 t14650))
(.left false 953125000000000000000000000
(.stop 319 t12590 t14651)
(.stop 319 t12591 t14651))))
(.left true 902809143066406250000000000
(.right false 298125000000000000000000000
(.left false 984375000000000000000000000
(.stop 319 t12592 t14650)
(.stop 319 t12593 t14650))
(.left false 984375000000000000000000000
(.stop 319 t12592 t14651)
(.stop 319 t12593 t14651)))
(.right false 298125000000000000000000000
(.left false 984375000000000000000000000
(.stop 319 t12567 t14650)
(.stop 319 t12568 t14650))
(.left false 984375000000000000000000000
(.stop 319 t12567 t14651)
(.stop 319 t12568 t14651)))))
(.left false 968750000000000000000000000
(.left true 968002014160156250000000000
(.right false 298125000000000000000000000
(.left false 953125000000000000000000000
(.stop 255 t12558 t14650)
(.stop 255 t12559 t14650))
(.left false 953125000000000000000000000
(.stop 255 t12558 t14651)
(.stop 319 t12559 t14651)))
(.left false 953125000000000000000000000
(.stop 319 t12938 t13865)
(.right false 298125000000000000000000000
(.stop 255 t12939 t14650)
(.stop 255 t12939 t14651))))
(.left true 968002014160156250000000000
(.right false 298125000000000000000000000
(.left false 984375000000000000000000000
(.stop 319 t12563 t14650)
(.stop 319 t12564 t14650))
(.left false 984375000000000000000000000
(.stop 319 t12563 t14651)
(.stop 319 t12564 t14651)))
(.left false 984375000000000000000000000
(.right false 298125000000000000000000000
(.stop 255 t12565 t14650)
(.stop 255 t12565 t14651))
(.right false 298125000000000000000000000
(.stop 255 t12566 t14650)
(.stop 255 t12566 t14651))))))
(.right true 102812500000000000000000000
(.left true 935103759765625000000000000
(.left false 968750000000000000000000000
(.stop 159 t12905 t13871)
(.stop 159 t12907 t13871))
(.left false 968750000000000000000000000
(.stop 159 t12906 t13871)
(.stop 159 t12908 t13871)))
(.stop 255 t14646 t13872)))
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.left false 968750000000000000000000000
(.left true 902809143066406250000000000
(.left false 953125000000000000000000000
(.right false 364375000000000000000000000
(.stop 319 t12619 t14652)
(.stop 319 t12619 t14653))
(.right false 364375000000000000000000000
(.stop 319 t12620 t14652)
(.stop 319 t12620 t14653)))
(.left false 953125000000000000000000000
(.right false 364375000000000000000000000
(.stop 319 t12590 t14652)
(.stop 319 t12590 t14653))
(.right false 364375000000000000000000000
(.stop 319 t12591 t14652)
(.stop 319 t12591 t14653))))
(.left true 902809143066406250000000000
(.left false 984375000000000000000000000
(.right false 364375000000000000000000000
(.stop 319 t12592 t14652)
(.stop 319 t12592 t14653))
(.right false 364375000000000000000000000
(.stop 319 t12593 t14652)
(.stop 319 t12593 t14653)))
(.left false 984375000000000000000000000
(.right false 364375000000000000000000000
(.stop 319 t12567 t14652)
(.stop 319 t12567 t14653))
(.right false 364375000000000000000000000
(.stop 319 t12568 t14652)
(.stop 319 t12568 t14653)))))
(.left false 968750000000000000000000000
(.left true 968002014160156250000000000
(.left false 953125000000000000000000000
(.right false 364375000000000000000000000
(.stop 255 t12558 t14652)
(.stop 319 t12558 t14653))
(.right false 364375000000000000000000000
(.stop 319 t12559 t14652)
(.stop 319 t12559 t14653)))
(.left false 953125000000000000000000000
(.stop 255 t12938 t13869)
(.stop 319 t12939 t13869)))
(.left true 968002014160156250000000000
(.left false 984375000000000000000000000
(.right false 364375000000000000000000000
(.stop 319 t12563 t14652)
(.stop 319 t12563 t14653))
(.right false 364375000000000000000000000
(.stop 319 t12564 t14652)
(.stop 319 t12564 t14653)))
(.left false 984375000000000000000000000
(.stop 359 t12565 t13869)
(.right false 364375000000000000000000000
(.stop 255 t12566 t14652)
(.stop 319 t12566 t14653))))))
(.left true 935103759765625000000000000
(.right true 102812500000000000000000000
(.left false 968750000000000000000000000
(.stop 159 t12905 t13888)
(.stop 191 t12907 t13888))
(.stop 159 t12940 t13889))
(.left false 968750000000000000000000000
(.stop 255 t12906 t13870)
(.right true 102812500000000000000000000
(.stop 159 t12908 t13888)
(.stop 95 t12908 t13889))))))))
(.left true 871118164062500000000000000
(.left false 937500000000000000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.left false 906250000000000000000000000
(.right false 463750000000000000000000000
(.stop 255 t12530 t14226)
(.stop 319 t12530 t14165))
(.right false 463750000000000000000000000
(.stop 319 t12531 t14226)
(.stop 319 t12531 t14165)))
(.left false 906250000000000000000000000
(.right false 463750000000000000000000000
(.left true 840030822753906250000000000
(.stop 255 t12575 t14226)
(.stop 319 t12577 t14226))
(.left true 840030822753906250000000000
(.stop 255 t12575 t14165)
(.stop 359 t12577 t14165)))
(.right false 463750000000000000000000000
(.left true 840030822753906250000000000
(.stop 319 t12578 t14226)
(.left false 921875000000000000000000000
(.stop 319 t12923 t14226)
(.stop 319 t12924 t14226)))
(.left true 840030822753906250000000000
(.stop 319 t12578 t14165)
(.left false 921875000000000000000000000
(.stop 319 t12923 t14165)
(.stop 319 t12924 t14165))))))
(.right false 463750000000000000000000000
(.left true 809547119140625000000000000
(.right true 102812500000000000000000000
(.stop 319 t12901 t14200)
(.stop 159 t12901 t13890))
(.right true 102812500000000000000000000
(.stop 359 t12902 t14200)
(.stop 159 t12902 t13890)))
(.left true 809547119140625000000000000
(.right true 102812500000000000000000000
(.stop 319 t12901 t14213)
(.stop 159 t12901 t13891))
(.right true 102812500000000000000000000
(.left false 906250000000000000000000000
(.stop 191 t12532 t14213)
(.stop 191 t12533 t14213))
(.stop 159 t12902 t13891)))))
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.right false 463750000000000000000000000
(.left false 968750000000000000000000000
(.stop 319 t12548 t14226)
(.stop 319 t12549 t14226))
(.left false 968750000000000000000000000
(.stop 319 t12548 t14165)
(.stop 319 t12549 t14165)))
(.left false 968750000000000000000000000
(.right false 463750000000000000000000000
(.left true 840030822753906250000000000
(.stop 319 t12586 t14226)
(.left false 953125000000000000000000000
(.stop 319 t12925 t14226)
(.stop 319 t12926 t14226)))
(.left true 840030822753906250000000000
(.stop 319 t12586 t14165)
(.left false 953125000000000000000000000
(.stop 319 t12925 t14165)
(.stop 319 t12926 t14165))))
(.right false 463750000000000000000000000
(.left true 840030822753906250000000000
(.stop 319 t12554 t14226)
(.left false 984375000000000000000000000
(.stop 319 t12942 t14226)
(.stop 319 t12943 t14226)))
(.left true 840030822753906250000000000
(.stop 319 t12554 t14165)
(.left false 984375000000000000000000000
(.stop 319 t12942 t14165)
(.stop 319 t12943 t14165))))))
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.left true 809547119140625000000000000
(.stop 319 t12913 t14200)
(.left false 968750000000000000000000000
(.stop 191 t12550 t14200)
(.stop 191 t12553 t14200)))
(.left true 809547119140625000000000000
(.stop 191 t12913 t13890)
(.stop 159 t12929 t13890)))
(.left true 809547119140625000000000000
(.right true 102812500000000000000000000
(.stop 319 t12913 t14213)
(.stop 191 t12913 t13891))
(.right true 102812500000000000000000000
(.left false 968750000000000000000000000
(.stop 191 t12550 t14213)
(.stop 191 t12553 t14213))
(.stop 159 t12929 t13891))))))
(.left false 937500000000000000000000000
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.left false 906250000000000000000000000
(.right false 463750000000000000000000000
(.left true 902809143066406250000000000
(.left false 890625000000000000000000000
(.stop 255 t12932 t14226)
(.stop 319 t12933 t14226))
(.left false 890625000000000000000000000
(.stop 255 t12934 t14226)
(.stop 255 t12935 t14226)))
(.left true 902809143066406250000000000
(.left false 890625000000000000000000000
(.stop 255 t12932 t14165)
(.stop 319 t12933 t14165))
(.left false 890625000000000000000000000
(.stop 255 t12934 t14165)
(.stop 255 t12935 t14165))))
(.right false 463750000000000000000000000
(.left true 902809143066406250000000000
(.left false 921875000000000000000000000
(.stop 319 t12621 t14226)
(.stop 359 t12622 t14226))
(.left false 921875000000000000000000000
(.stop 319 t12623 t14226)
(.stop 359 t12624 t14226)))
(.left true 902809143066406250000000000
(.left false 921875000000000000000000000
(.stop 319 t12621 t14165)
(.stop 359 t12622 t14165))
(.left false 921875000000000000000000000
(.stop 319 t12623 t14165)
(.stop 359 t12624 t14165)))))
(.left false 906250000000000000000000000
(.right false 463750000000000000000000000
(.left true 968002014160156250000000000
(.stop 359 t12582 t14226)
(.stop 255 t12583 t14226))
(.left true 968002014160156250000000000
(.stop 359 t12582 t14165)
(.stop 255 t12583 t14165)))
(.right false 463750000000000000000000000
(.left true 968002014160156250000000000
(.left false 921875000000000000000000000
(.stop 319 t12936 t14226)
(.stop 319 t12937 t14226))
(.stop 359 t12543 t14226))
(.left true 968002014160156250000000000
(.left false 921875000000000000000000000
(.stop 319 t12936 t14165)
(.stop 319 t12937 t14165))
(.stop 359 t12543 t14165)))))
(.left true 935103759765625000000000000
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 319 t12911 t14200)
(.stop 127 t12911 t13890))
(.left false 906250000000000000000000000
(.stop 255 t12538 t14145)
(.stop 319 t12544 t14145)))
(.right false 463750000000000000000000000
(.left false 906250000000000000000000000
(.stop 159 t12541 t14144)
(.stop 191 t12547 t14144))
(.left false 906250000000000000000000000
(.stop 159 t12541 t14145)
(.stop 191 t12547 t14145)))))
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.left false 968750000000000000000000000
(.right false 463750000000000000000000000
(.left true 902809143066406250000000000
(.left false 953125000000000000000000000
(.right true 60312500000000000000000000
(.stop 319 t12619 t14654)
(.stop 255 t12619 t14655))
(.right true 60312500000000000000000000
(.stop 319 t12620 t14654)
(.stop 255 t12620 t14655)))
(.left false 953125000000000000000000000
(.right false 430625000000000000000000000
(.stop 319 t12590 t14656)
(.stop 319 t12590 t14657))
(.right true 60312500000000000000000000
(.stop 319 t12591 t14654)
(.stop 255 t12591 t14655))))
(.left true 902809143066406250000000000
(.left false 953125000000000000000000000
(.stop 359 t12619 t14165)
(.right true 60312500000000000000000000
(.stop 319 t12620 t14658)
(.stop 255 t12620 t14659)))
(.left false 953125000000000000000000000
(.stop 359 t12590 t14165)
(.right true 60312500000000000000000000
(.stop 319 t12591 t14658)
(.stop 255 t12591 t14659)))))
(.right false 463750000000000000000000000
(.left true 902809143066406250000000000
(.left false 984375000000000000000000000
(.right true 60312500000000000000000000
(.stop 319 t12592 t14654)
(.stop 255 t12592 t14655))
(.right true 60312500000000000000000000
(.stop 319 t12593 t14654)
(.stop 255 t12593 t14655)))
(.left false 984375000000000000000000000
(.right true 60312500000000000000000000
(.stop 319 t12567 t14654)
(.stop 255 t12567 t14655))
(.right true 60312500000000000000000000
(.stop 319 t12568 t14654)
(.stop 255 t12568 t14655))))
(.left true 902809143066406250000000000
(.left false 984375000000000000000000000
(.right true 60312500000000000000000000
(.stop 319 t12592 t14658)
(.stop 255 t12592 t14659))
(.stop 359 t12593 t14165))
(.left false 984375000000000000000000000
(.right true 60312500000000000000000000
(.stop 319 t12567 t14658)
(.stop 255 t12567 t14659))
(.right true 60312500000000000000000000
(.stop 319 t12568 t14658)
(.stop 255 t12568 t14659))))))
(.left false 968750000000000000000000000
(.right false 463750000000000000000000000
(.left true 968002014160156250000000000
(.left false 953125000000000000000000000
(.stop 359 t12558 t14226)
(.right false 430625000000000000000000000
(.stop 319 t12559 t14656)
(.stop 319 t12559 t14657)))
(.left false 953125000000000000000000000
(.stop 255 t12938 t14226)
(.stop 319 t12939 t14226)))
(.left true 968002014160156250000000000
(.left false 953125000000000000000000000
(.stop 359 t12558 t14165)
(.stop 359 t12559 t14165))
(.left false 953125000000000000000000000
(.stop 255 t12938 t14165)
(.stop 319 t12939 t14165))))
(.right false 463750000000000000000000000
(.left true 968002014160156250000000000
(.left false 984375000000000000000000000
(.right true 60312500000000000000000000
(.stop 319 t12563 t14654)
(.stop 255 t12563 t14655))
(.right true 60312500000000000000000000
(.stop 319 t12564 t14654)
(.stop 255 t12564 t14655)))
(.left false 984375000000000000000000000
(.stop 319 t12565 t14226)
(.stop 359 t12566 t14226)))
(.left true 968002014160156250000000000
(.left false 984375000000000000000000000
(.stop 359 t12563 t14165)
(.stop 359 t12564 t14165))
(.left false 984375000000000000000000000
(.stop 319 t12565 t14165)
(.stop 319 t12566 t14165))))))
(.right false 463750000000000000000000000
(.left true 935103759765625000000000000
(.right true 102812500000000000000000000
(.left false 968750000000000000000000000
(.stop 191 t12905 t14200)
(.stop 191 t12907 t14200))
(.stop 159 t12940 t13890))
(.left false 968750000000000000000000000
(.stop 255 t12906 t14144)
(.right true 102812500000000000000000000
(.stop 159 t12908 t14200)
(.stop 95 t12908 t13890))))
(.left true 935103759765625000000000000
(.left false 968750000000000000000000000
(.right true 102812500000000000000000000
(.stop 191 t12905 t14213)
(.stop 127 t12905 t13891))
(.right true 102812500000000000000000000
(.stop 191 t12907 t14213)
(.stop 127 t12907 t13891)))
(.left false 968750000000000000000000000
(.stop 191 t12906 t14145)
(.stop 255 t12908 t14145))))))))
(.right false 397500000000000000000000000
(.left false 937500000000000000000000000
(.left true 1141547851562500000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 1070318603515625000000000000
(.left false 906250000000000000000000000
(.stop 191 t12594 t13865)
(.stop 359 t12596 t13865))
(.stop 255 t12920 t13865))
(.left true 1070318603515625000000000000
(.stop 159 t14649 t13866)
(.stop 95 t12920 t13866)))
(.right true 76250000000000000000000000
(.left true 1070318603515625000000000000
(.left false 906250000000000000000000000
(.stop 191 t12594 t13869)
(.stop 319 t12596 t13869))
(.stop 255 t12920 t13869))
(.left true 1070318603515625000000000000
(.stop 159 t14649 t13870)
(.stop 95 t12920 t13870))))
(.right false 331250000000000000000000000
(.left true 1215191650390625000000000000
(.stop 127 t12631 t13863)
(.stop 95 t12632 t13863))
(.left true 1215191650390625000000000000
(.stop 127 t12631 t13864)
(.stop 95 t12632 t13864))))
(.left true 1141547851562500000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 1070318603515625000000000000
(.left false 968750000000000000000000000
(.left true 1035609436035156250000000000
(.stop 319 t12607 t13865)
(.stop 159 t12608 t13865))
(.left true 1035609436035156250000000000
(.left false 984375000000000000000000000
(.stop 255 t12609 t13865)
(.stop 255 t12610 t13865))
(.stop 255 t12604 t13865)))
(.left false 968750000000000000000000000
(.stop 159 t12602 t13865)
(.stop 159 t12606 t13865)))
(.left false 968750000000000000000000000
(.left true 1070318603515625000000000000
(.stop 127 t12601 t13866)
(.stop 95 t12602 t13866))
(.left true 1070318603515625000000000000
(.stop 159 t12605 t13866)
(.stop 95 t12606 t13866))))
(.right true 76250000000000000000000000
(.left true 1070318603515625000000000000
(.left false 968750000000000000000000000
(.left true 1035609436035156250000000000
(.stop 255 t12607 t13869)
(.stop 191 t12608 t13869))
(.left true 1035609436035156250000000000
(.left false 984375000000000000000000000
(.stop 255 t12609 t13869)
(.stop 255 t12610 t13869))
(.stop 255 t12604 t13869)))
(.left false 968750000000000000000000000
(.stop 159 t12602 t13869)
(.stop 159 t12606 t13869)))
(.left true 1070318603515625000000000000
(.left false 968750000000000000000000000
(.stop 127 t12601 t13870)
(.stop 159 t12605 t13870))
(.stop 127 t12948 t13870))))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t12611 t13865)
(.stop 127 t12612 t13865))
(.stop 95 t12919 t13866))
(.left false 968750000000000000000000000
(.left true 1215191650390625000000000000
(.stop 127 t12633 t13864)
(.stop 95 t12634 t13864))
(.left true 1215191650390625000000000000
(.stop 159 t14621 t13864)
(.stop 95 t14622 t13864))))))
(.left false 937500000000000000000000000
(.left true 1141547851562500000000000000
(.right true 76250000000000000000000000
(.left true 1070318603515625000000000000
(.left false 906250000000000000000000000
(.right false 463750000000000000000000000
(.stop 255 t12594 t14226)
(.stop 255 t12594 t14165))
(.right false 463750000000000000000000000
(.stop 319 t12596 t14226)
(.stop 319 t12596 t14165)))
(.left false 906250000000000000000000000
(.stop 127 t12595 t13878)
(.stop 159 t12597 t13878)))
(.left true 1070318603515625000000000000
(.left false 906250000000000000000000000
(.stop 159 t12594 t13879)
(.stop 159 t12596 t13879))
(.stop 127 t12920 t13879)))
(.left true 1215191650390625000000000000
(.left false 906250000000000000000000000
(.stop 127 t12949 t13877)
(.stop 127 t12950 t13877))
(.stop 95 t12632 t13877)))
(.left true 1141547851562500000000000000
(.right true 76250000000000000000000000
(.left true 1070318603515625000000000000
(.left false 968750000000000000000000000
(.right false 463750000000000000000000000
(.left true 1035609436035156250000000000
(.stop 255 t12607 t14226)
(.stop 191 t12608 t14226))
(.left true 1035609436035156250000000000
(.stop 255 t12607 t14165)
(.stop 191 t12608 t14165)))
(.right false 463750000000000000000000000
(.left true 1035609436035156250000000000
(.stop 359 t12603 t14226)
(.stop 255 t12604 t14226))
(.left true 1035609436035156250000000000
(.stop 319 t12603 t14165)
(.stop 255 t12604 t14165))))
(.left false 968750000000000000000000000
(.stop 255 t12602 t13878)
(.stop 319 t12606 t13878)))
(.left true 1070318603515625000000000000
(.right false 463750000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t12601 t14144)
(.stop 159 t12605 t14144))
(.left false 968750000000000000000000000
(.stop 127 t12601 t14145)
(.stop 159 t12605 t14145)))
(.left false 968750000000000000000000000
(.stop 127 t12602 t13879)
(.stop 127 t12606 t13879))))
(.left false 968750000000000000000000000
(.left true 1215191650390625000000000000
(.stop 255 t12633 t13877)
(.stop 95 t12634 t13877))
(.left true 1215191650390625000000000000
(.right true 76250000000000000000000000
(.stop 127 t14621 t13878)
(.stop 95 t14621 t13879))
(.stop 95 t14622 t13877))))))))))))
(.left false 750000000000000000000000000
(.left true 2836562500000000000000000000
(.left true 1986640625000000000000000000
(.left false 625000000000000000000000000
(.left true 1619628906250000000000000000
(.right false 265000000000000000000000000
(.stop 47 t12951 t14154)
(.stop 47 t12951 t14169))
(.stop 31 t12639 t14307))
(.left true 1619628906250000000000000000
(.right false 265000000000000000000000000
(.left false 687500000000000000000000000
(.stop 47 t12640 t14154)
(.stop 47 t12641 t14154))
(.left false 687500000000000000000000000
(.stop 47 t12640 t14169)
(.stop 95 t12641 t14169)))
(.stop 47 t12642 t14307)))
(.left false 625000000000000000000000000
(.stop 31 t12643 t14307)
(.left true 2392285156250000000000000000
(.stop 23 t12952 t14307)
(.stop 23 t12953 t14307))))
(.left true 3841015625000000000000000000
(.left false 625000000000000000000000000
(.stop 23 t12645 t14307)
(.stop 23 t12646 t14307))
(.left false 625000000000000000000000000
(.stop 15 t12647 t14307)
(.stop 15 t12648 t14307))))
(.left true 2836562500000000000000000000
(.left true 1986640625000000000000000000
(.left false 875000000000000000000000000
(.left true 1619628906250000000000000000
(.right false 265000000000000000000000000
(.left false 812500000000000000000000000
(.left true 1450610351562500000000000000
(.stop 47 t12954 t14154)
(.stop 47 t12955 t14154))
(.left true 1450610351562500000000000000
(.stop 63 t12651 t14154)
(.stop 47 t12652 t14154)))
(.left false 812500000000000000000000000
(.left true 1450610351562500000000000000
(.stop 63 t12954 t14169)
(.stop 47 t12955 t14169))
(.right false 397500000000000000000000000
(.left true 1450610351562500000000000000
(.stop 63 t12651 t14132)
(.stop 47 t12652 t14132))
(.stop 127 t12650 t13877))))
(.right false 265000000000000000000000000
(.stop 47 t12653 t14154)
(.stop 47 t12653 t14169)))
(.left true 1619628906250000000000000000
(.right false 265000000000000000000000000
(.left false 937500000000000000000000000
(.left true 1450610351562500000000000000
(.right false 132500000000000000000000000
(.stop 63 t12654 t14115)
(.stop 63 t12654 t14121))
(.stop 47 t12655 t14154))
(.left true 1450610351562500000000000000
(.right false 132500000000000000000000000
(.stop 95 t12656 t14115)
(.stop 127 t12656 t14121))
(.stop 47 t12657 t14154)))
(.left false 937500000000000000000000000
(.right false 397500000000000000000000000
(.left true 1450610351562500000000000000
(.stop 63 t12654 t14132)
(.stop 47 t12655 t14132))
(.left true 1450610351562500000000000000
(.stop 63 t12654 t13877)
(.stop 47 t12655 t13877)))
(.right false 397500000000000000000000000
(.left true 1450610351562500000000000000
(.stop 95 t12656 t14132)
(.stop 47 t12657 t14132))
(.left true 1450610351562500000000000000
(.stop 95 t12656 t13877)
(.stop 47 t12657 t13877)))))
(.right false 265000000000000000000000000
(.left false 937500000000000000000000000
(.stop 47 t12658 t14154)
(.stop 47 t12659 t14154))
(.left false 937500000000000000000000000
(.stop 47 t12658 t14169)
(.stop 47 t12659 t14169)))))
(.left false 875000000000000000000000000
(.left true 2392285156250000000000000000
(.stop 31 t12660 t14307)
(.stop 23 t12661 t14307))
(.left true 2392285156250000000000000000
(.stop 47 t12662 t14307)
(.stop 23 t12663 t14307))))
(.left false 875000000000000000000000000
(.left true 3841015625000000000000000000
(.stop 23 t12664 t14307)
(.stop 23 t12665 t14307))
(.left true 3841015625000000000000000000
(.left true 3319472656250000000000000000
(.stop 23 t12666 t14307)
(.stop 15 t12667 t14307))
(.left true 4401191406250000000000000000
(.stop 15 t12668 t14307)
(.stop 15 t12669 t14307))))))))

theorem tree00_ok : Route.test 92 359 61034758472522 tree00 x0 y0 = true := by
  decide +kernel

theorem proved (h : row ∈ pairs) : Packed.Proved (valid_wide row.band) (valid_narrow row.band)
    (pairForm row h) 92 359 row.intermediate := by
  intro i j hi hj
  cases i <;> cases j
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y0_ok tree00_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y1_ok tree01_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y0_ok tree10_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y1_ok tree11_ok

end Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R031
