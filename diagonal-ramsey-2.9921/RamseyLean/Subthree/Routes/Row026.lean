import Subthree.CheckedTree
import Subthree.Sides.Part144
import Subthree.Sides.Part145
import Subthree.Sides.Part146

/-! All 926 leaves for one intermediate bound. -/
noncomputable section
namespace Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R026
open Curve Tables Kernel

set_option maxHeartbeats 1500000000
set_option maxRecDepth 100000

def row : PairRow := ⟨.b1,8,0,-62,67555675,47538083451067⟩
theorem member : row ∈ pairs := by decide +kernel
def gx : Grid := ⟨160,92,0,620⟩
def gy : Grid := ⟨0,92,0,0⟩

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

def t11201 : Card gx false := ⟨Group144.side11201,Group144.side11201_sound⟩
def t11202 : Card gy true := ⟨Group144.side11202,Group144.side11202_sound⟩
def t11203 : Card gx false := ⟨Group144.side11203,Group144.side11203_sound⟩
def t11204 : Card gy true := ⟨Group144.side11204,Group144.side11204_sound⟩
def t11205 : Card gy true := ⟨Group144.side11205,Group144.side11205_sound⟩
def t11206 : Card gy true := ⟨Group144.side11206,Group144.side11206_sound⟩
def t11207 : Card gx false := ⟨Group144.side11207,Group144.side11207_sound⟩
def t11208 : Card gy true := ⟨Group144.side11208,Group144.side11208_sound⟩
def t11209 : Card gy true := ⟨Group144.side11209,Group144.side11209_sound⟩
def t11210 : Card gy true := ⟨Group144.side11210,Group144.side11210_sound⟩
def t11211 : Card gy true := ⟨Group144.side11211,Group144.side11211_sound⟩
def t11212 : Card gx false := ⟨Group144.side11212,Group144.side11212_sound⟩
def t11213 : Card gy true := ⟨Group144.side11213,Group144.side11213_sound⟩
def t11214 : Card gy true := ⟨Group144.side11214,Group144.side11214_sound⟩
def t11215 : Card gy true := ⟨Group144.side11215,Group144.side11215_sound⟩
def t11216 : Card gy true := ⟨Group144.side11216,Group144.side11216_sound⟩
def t11217 : Card gy true := ⟨Group144.side11217,Group144.side11217_sound⟩
def t11218 : Card gy true := ⟨Group144.side11218,Group144.side11218_sound⟩
def t11219 : Card gx false := ⟨Group144.side11219,Group144.side11219_sound⟩
def t11220 : Card gx false := ⟨Group144.side11220,Group144.side11220_sound⟩
def t11221 : Card gx false := ⟨Group144.side11221,Group144.side11221_sound⟩
def t11222 : Card gx false := ⟨Group144.side11222,Group144.side11222_sound⟩
def t11223 : Card gx false := ⟨Group144.side11223,Group144.side11223_sound⟩
def t11224 : Card gx false := ⟨Group144.side11224,Group144.side11224_sound⟩
def t11225 : Card gx false := ⟨Group144.side11225,Group144.side11225_sound⟩
def t11226 : Card gx false := ⟨Group144.side11226,Group144.side11226_sound⟩
def t11227 : Card gy true := ⟨Group144.side11227,Group144.side11227_sound⟩
def t11228 : Card gx false := ⟨Group144.side11228,Group144.side11228_sound⟩
def t11229 : Card gx false := ⟨Group144.side11229,Group144.side11229_sound⟩
def t11230 : Card gx false := ⟨Group144.side11230,Group144.side11230_sound⟩
def t11231 : Card gx false := ⟨Group144.side11231,Group144.side11231_sound⟩
def t11232 : Card gx false := ⟨Group144.side11232,Group144.side11232_sound⟩
def t11233 : Card gx false := ⟨Group144.side11233,Group144.side11233_sound⟩
def t11234 : Card gx false := ⟨Group144.side11234,Group144.side11234_sound⟩
def t11235 : Card gx false := ⟨Group144.side11235,Group144.side11235_sound⟩
def t11236 : Card gx false := ⟨Group144.side11236,Group144.side11236_sound⟩
def t11237 : Card gx false := ⟨Group144.side11237,Group144.side11237_sound⟩
def t11238 : Card gx false := ⟨Group144.side11238,Group144.side11238_sound⟩
def t11239 : Card gx false := ⟨Group144.side11239,Group144.side11239_sound⟩
def t11240 : Card gx false := ⟨Group144.side11240,Group144.side11240_sound⟩
def t11241 : Card gx false := ⟨Group144.side11241,Group144.side11241_sound⟩
def t11242 : Card gx false := ⟨Group144.side11242,Group144.side11242_sound⟩
def t11243 : Card gx false := ⟨Group144.side11243,Group144.side11243_sound⟩
def t11244 : Card gx false := ⟨Group144.side11244,Group144.side11244_sound⟩
def t11245 : Card gx false := ⟨Group144.side11245,Group144.side11245_sound⟩
def t11246 : Card gx false := ⟨Group144.side11246,Group144.side11246_sound⟩
def t11247 : Card gx false := ⟨Group144.side11247,Group144.side11247_sound⟩
def t11248 : Card gx false := ⟨Group144.side11248,Group144.side11248_sound⟩
def t11249 : Card gx false := ⟨Group144.side11249,Group144.side11249_sound⟩
def t11250 : Card gx false := ⟨Group144.side11250,Group144.side11250_sound⟩
def t11251 : Card gx false := ⟨Group144.side11251,Group144.side11251_sound⟩
def t11252 : Card gx false := ⟨Group144.side11252,Group144.side11252_sound⟩
def t11253 : Card gx false := ⟨Group144.side11253,Group144.side11253_sound⟩
def t11254 : Card gx false := ⟨Group144.side11254,Group144.side11254_sound⟩
def t11255 : Card gx false := ⟨Group144.side11255,Group144.side11255_sound⟩
def t11256 : Card gx false := ⟨Group144.side11256,Group144.side11256_sound⟩
def t11257 : Card gx false := ⟨Group144.side11257,Group144.side11257_sound⟩
def t11258 : Card gx false := ⟨Group144.side11258,Group144.side11258_sound⟩
def t11259 : Card gx false := ⟨Group144.side11259,Group144.side11259_sound⟩
def t11260 : Card gx false := ⟨Group144.side11260,Group144.side11260_sound⟩
def t11261 : Card gx false := ⟨Group144.side11261,Group144.side11261_sound⟩
def t11262 : Card gx false := ⟨Group144.side11262,Group144.side11262_sound⟩
def t11263 : Card gx false := ⟨Group144.side11263,Group144.side11263_sound⟩
def t11264 : Card gx false := ⟨Group144.side11264,Group144.side11264_sound⟩
def t11265 : Card gx false := ⟨Group144.side11265,Group144.side11265_sound⟩
def t11266 : Card gx false := ⟨Group144.side11266,Group144.side11266_sound⟩
def t11267 : Card gx false := ⟨Group144.side11267,Group144.side11267_sound⟩
def t11268 : Card gx false := ⟨Group144.side11268,Group144.side11268_sound⟩
def t11269 : Card gx false := ⟨Group144.side11269,Group144.side11269_sound⟩
def t11270 : Card gx false := ⟨Group144.side11270,Group144.side11270_sound⟩
def t11271 : Card gx false := ⟨Group144.side11271,Group144.side11271_sound⟩
def t11272 : Card gx false := ⟨Group144.side11272,Group144.side11272_sound⟩
def t11273 : Card gx false := ⟨Group144.side11273,Group144.side11273_sound⟩
def t11274 : Card gx false := ⟨Group144.side11274,Group144.side11274_sound⟩
def t11275 : Card gx false := ⟨Group144.side11275,Group144.side11275_sound⟩
def t11276 : Card gx false := ⟨Group144.side11276,Group144.side11276_sound⟩
def t11277 : Card gx false := ⟨Group144.side11277,Group144.side11277_sound⟩
def t11278 : Card gx false := ⟨Group144.side11278,Group144.side11278_sound⟩
def t11279 : Card gx false := ⟨Group144.side11279,Group144.side11279_sound⟩
def t11280 : Card gx false := ⟨Group144.side11280,Group144.side11280_sound⟩
def t11281 : Card gx false := ⟨Group144.side11281,Group144.side11281_sound⟩
def t11282 : Card gx false := ⟨Group144.side11282,Group144.side11282_sound⟩
def t11283 : Card gx false := ⟨Group144.side11283,Group144.side11283_sound⟩
def t11284 : Card gx false := ⟨Group144.side11284,Group144.side11284_sound⟩
def t11285 : Card gx false := ⟨Group144.side11285,Group144.side11285_sound⟩
def t11286 : Card gx false := ⟨Group144.side11286,Group144.side11286_sound⟩
def t11287 : Card gx false := ⟨Group144.side11287,Group144.side11287_sound⟩
def t11288 : Card gx false := ⟨Group144.side11288,Group144.side11288_sound⟩
def t11289 : Card gx false := ⟨Group144.side11289,Group144.side11289_sound⟩
def t11290 : Card gx false := ⟨Group144.side11290,Group144.side11290_sound⟩
def t11291 : Card gx false := ⟨Group144.side11291,Group144.side11291_sound⟩
def t11292 : Card gx false := ⟨Group144.side11292,Group144.side11292_sound⟩
def t11293 : Card gx false := ⟨Group144.side11293,Group144.side11293_sound⟩
def t11294 : Card gx false := ⟨Group144.side11294,Group144.side11294_sound⟩
def t11295 : Card gx false := ⟨Group144.side11295,Group144.side11295_sound⟩
def t11296 : Card gx false := ⟨Group144.side11296,Group144.side11296_sound⟩
def t11297 : Card gy true := ⟨Group144.side11297,Group144.side11297_sound⟩
def t11298 : Card gy true := ⟨Group144.side11298,Group144.side11298_sound⟩
def t11299 : Card gx false := ⟨Group144.side11299,Group144.side11299_sound⟩
def t11300 : Card gx false := ⟨Group144.side11300,Group144.side11300_sound⟩
def t11301 : Card gx false := ⟨Group144.side11301,Group144.side11301_sound⟩
def t11302 : Card gx false := ⟨Group145.side11302,Group145.side11302_sound⟩
def t11303 : Card gx false := ⟨Group145.side11303,Group145.side11303_sound⟩
def t11304 : Card gx false := ⟨Group145.side11304,Group145.side11304_sound⟩
def t11305 : Card gx false := ⟨Group145.side11305,Group145.side11305_sound⟩
def t11306 : Card gx false := ⟨Group145.side11306,Group145.side11306_sound⟩
def t11307 : Card gx false := ⟨Group145.side11307,Group145.side11307_sound⟩
def t11308 : Card gx false := ⟨Group145.side11308,Group145.side11308_sound⟩
def t11309 : Card gx false := ⟨Group145.side11309,Group145.side11309_sound⟩
def t11310 : Card gx false := ⟨Group145.side11310,Group145.side11310_sound⟩
def t11311 : Card gx false := ⟨Group145.side11311,Group145.side11311_sound⟩
def t11312 : Card gx false := ⟨Group145.side11312,Group145.side11312_sound⟩
def t11313 : Card gx false := ⟨Group145.side11313,Group145.side11313_sound⟩
def t11314 : Card gx false := ⟨Group145.side11314,Group145.side11314_sound⟩
def t11315 : Card gx false := ⟨Group145.side11315,Group145.side11315_sound⟩
def t11316 : Card gx false := ⟨Group145.side11316,Group145.side11316_sound⟩
def t11317 : Card gx false := ⟨Group145.side11317,Group145.side11317_sound⟩
def t11318 : Card gx false := ⟨Group145.side11318,Group145.side11318_sound⟩
def t11319 : Card gx false := ⟨Group145.side11319,Group145.side11319_sound⟩
def t11320 : Card gx false := ⟨Group145.side11320,Group145.side11320_sound⟩
def t11321 : Card gx false := ⟨Group145.side11321,Group145.side11321_sound⟩
def t11322 : Card gx false := ⟨Group145.side11322,Group145.side11322_sound⟩
def t11323 : Card gx false := ⟨Group145.side11323,Group145.side11323_sound⟩
def t11324 : Card gx false := ⟨Group145.side11324,Group145.side11324_sound⟩
def t11325 : Card gx false := ⟨Group145.side11325,Group145.side11325_sound⟩
def t11326 : Card gx false := ⟨Group145.side11326,Group145.side11326_sound⟩
def t11327 : Card gx false := ⟨Group145.side11327,Group145.side11327_sound⟩
def t11328 : Card gx false := ⟨Group145.side11328,Group145.side11328_sound⟩
def t11329 : Card gx false := ⟨Group145.side11329,Group145.side11329_sound⟩
def t11330 : Card gx false := ⟨Group145.side11330,Group145.side11330_sound⟩
def t11331 : Card gx false := ⟨Group145.side11331,Group145.side11331_sound⟩
def t11332 : Card gx false := ⟨Group145.side11332,Group145.side11332_sound⟩
def t11333 : Card gx false := ⟨Group145.side11333,Group145.side11333_sound⟩
def t11334 : Card gx false := ⟨Group145.side11334,Group145.side11334_sound⟩
def t11335 : Card gx false := ⟨Group145.side11335,Group145.side11335_sound⟩
def t11336 : Card gx false := ⟨Group145.side11336,Group145.side11336_sound⟩
def t11337 : Card gx false := ⟨Group145.side11337,Group145.side11337_sound⟩
def t11338 : Card gx false := ⟨Group145.side11338,Group145.side11338_sound⟩
def t11339 : Card gx false := ⟨Group145.side11339,Group145.side11339_sound⟩
def t11340 : Card gx false := ⟨Group145.side11340,Group145.side11340_sound⟩
def t11341 : Card gx false := ⟨Group145.side11341,Group145.side11341_sound⟩
def t11342 : Card gx false := ⟨Group145.side11342,Group145.side11342_sound⟩
def t11343 : Card gx false := ⟨Group145.side11343,Group145.side11343_sound⟩
def t11344 : Card gx false := ⟨Group145.side11344,Group145.side11344_sound⟩
def t11345 : Card gx false := ⟨Group145.side11345,Group145.side11345_sound⟩
def t11346 : Card gx false := ⟨Group145.side11346,Group145.side11346_sound⟩
def t11347 : Card gx false := ⟨Group145.side11347,Group145.side11347_sound⟩
def t11348 : Card gx false := ⟨Group145.side11348,Group145.side11348_sound⟩
def t11349 : Card gx false := ⟨Group145.side11349,Group145.side11349_sound⟩
def t11350 : Card gx false := ⟨Group145.side11350,Group145.side11350_sound⟩
def t11351 : Card gx false := ⟨Group145.side11351,Group145.side11351_sound⟩
def t11352 : Card gx false := ⟨Group145.side11352,Group145.side11352_sound⟩
def t11353 : Card gx false := ⟨Group145.side11353,Group145.side11353_sound⟩
def t11354 : Card gx false := ⟨Group145.side11354,Group145.side11354_sound⟩
def t11355 : Card gx false := ⟨Group145.side11355,Group145.side11355_sound⟩
def t11356 : Card gx false := ⟨Group145.side11356,Group145.side11356_sound⟩
def t11357 : Card gx false := ⟨Group145.side11357,Group145.side11357_sound⟩
def t11358 : Card gx false := ⟨Group145.side11358,Group145.side11358_sound⟩
def t11359 : Card gx false := ⟨Group145.side11359,Group145.side11359_sound⟩
def t11360 : Card gx false := ⟨Group145.side11360,Group145.side11360_sound⟩
def t11361 : Card gx false := ⟨Group145.side11361,Group145.side11361_sound⟩
def t11362 : Card gx false := ⟨Group145.side11362,Group145.side11362_sound⟩
def t11363 : Card gx false := ⟨Group145.side11363,Group145.side11363_sound⟩
def t11364 : Card gx false := ⟨Group145.side11364,Group145.side11364_sound⟩
def t11365 : Card gx false := ⟨Group145.side11365,Group145.side11365_sound⟩
def t11366 : Card gx false := ⟨Group145.side11366,Group145.side11366_sound⟩
def t11367 : Card gx false := ⟨Group145.side11367,Group145.side11367_sound⟩
def t11368 : Card gx false := ⟨Group145.side11368,Group145.side11368_sound⟩
def t11369 : Card gx false := ⟨Group145.side11369,Group145.side11369_sound⟩
def t11370 : Card gx false := ⟨Group145.side11370,Group145.side11370_sound⟩
def t11371 : Card gx false := ⟨Group145.side11371,Group145.side11371_sound⟩
def t11372 : Card gx false := ⟨Group145.side11372,Group145.side11372_sound⟩
def t11373 : Card gx false := ⟨Group145.side11373,Group145.side11373_sound⟩
def t11374 : Card gx false := ⟨Group145.side11374,Group145.side11374_sound⟩
def t11375 : Card gx false := ⟨Group145.side11375,Group145.side11375_sound⟩
def t11376 : Card gx false := ⟨Group145.side11376,Group145.side11376_sound⟩
def t11377 : Card gx false := ⟨Group145.side11377,Group145.side11377_sound⟩
def t11378 : Card gx false := ⟨Group145.side11378,Group145.side11378_sound⟩
def t11379 : Card gx false := ⟨Group145.side11379,Group145.side11379_sound⟩
def t11380 : Card gx false := ⟨Group145.side11380,Group145.side11380_sound⟩
def t11381 : Card gx false := ⟨Group145.side11381,Group145.side11381_sound⟩
def t11382 : Card gx false := ⟨Group145.side11382,Group145.side11382_sound⟩
def t11383 : Card gx false := ⟨Group145.side11383,Group145.side11383_sound⟩
def t11384 : Card gx false := ⟨Group145.side11384,Group145.side11384_sound⟩
def t11385 : Card gx false := ⟨Group145.side11385,Group145.side11385_sound⟩
def t11386 : Card gx false := ⟨Group145.side11386,Group145.side11386_sound⟩
def t11387 : Card gx false := ⟨Group145.side11387,Group145.side11387_sound⟩
def t11388 : Card gx false := ⟨Group145.side11388,Group145.side11388_sound⟩
def t11389 : Card gx false := ⟨Group145.side11389,Group145.side11389_sound⟩
def t11390 : Card gx false := ⟨Group145.side11390,Group145.side11390_sound⟩
def t11391 : Card gx false := ⟨Group145.side11391,Group145.side11391_sound⟩
def t11392 : Card gx false := ⟨Group145.side11392,Group145.side11392_sound⟩
def t11393 : Card gx false := ⟨Group145.side11393,Group145.side11393_sound⟩
def t11394 : Card gx false := ⟨Group145.side11394,Group145.side11394_sound⟩
def t11395 : Card gx false := ⟨Group145.side11395,Group145.side11395_sound⟩
def t11396 : Card gx false := ⟨Group145.side11396,Group145.side11396_sound⟩
def t11397 : Card gx false := ⟨Group145.side11397,Group145.side11397_sound⟩
def t11398 : Card gx false := ⟨Group145.side11398,Group145.side11398_sound⟩
def t11399 : Card gx false := ⟨Group145.side11399,Group145.side11399_sound⟩
def t11400 : Card gx false := ⟨Group145.side11400,Group145.side11400_sound⟩
def t11401 : Card gx false := ⟨Group145.side11401,Group145.side11401_sound⟩
def t11402 : Card gx false := ⟨Group145.side11402,Group145.side11402_sound⟩
def t11403 : Card gx false := ⟨Group145.side11403,Group145.side11403_sound⟩
def t11404 : Card gx false := ⟨Group145.side11404,Group145.side11404_sound⟩
def t11405 : Card gx false := ⟨Group145.side11405,Group145.side11405_sound⟩
def t11406 : Card gx false := ⟨Group145.side11406,Group145.side11406_sound⟩
def t11407 : Card gx false := ⟨Group145.side11407,Group145.side11407_sound⟩
def t11408 : Card gx false := ⟨Group145.side11408,Group145.side11408_sound⟩
def t11409 : Card gx false := ⟨Group145.side11409,Group145.side11409_sound⟩
def t11410 : Card gx false := ⟨Group145.side11410,Group145.side11410_sound⟩
def t11411 : Card gx false := ⟨Group145.side11411,Group145.side11411_sound⟩
def t11412 : Card gx false := ⟨Group145.side11412,Group145.side11412_sound⟩
def t11413 : Card gx false := ⟨Group145.side11413,Group145.side11413_sound⟩
def t11414 : Card gx false := ⟨Group145.side11414,Group145.side11414_sound⟩
def t11415 : Card gx false := ⟨Group145.side11415,Group145.side11415_sound⟩
def t11416 : Card gx false := ⟨Group145.side11416,Group145.side11416_sound⟩
def t11417 : Card gx false := ⟨Group145.side11417,Group145.side11417_sound⟩
def t11418 : Card gx false := ⟨Group145.side11418,Group145.side11418_sound⟩
def t11419 : Card gx false := ⟨Group145.side11419,Group145.side11419_sound⟩
def t11420 : Card gx false := ⟨Group145.side11420,Group145.side11420_sound⟩
def t11421 : Card gx false := ⟨Group145.side11421,Group145.side11421_sound⟩
def t11422 : Card gx false := ⟨Group145.side11422,Group145.side11422_sound⟩
def t11423 : Card gx false := ⟨Group145.side11423,Group145.side11423_sound⟩
def t11424 : Card gx false := ⟨Group145.side11424,Group145.side11424_sound⟩
def t11425 : Card gx false := ⟨Group145.side11425,Group145.side11425_sound⟩
def t11426 : Card gx false := ⟨Group145.side11426,Group145.side11426_sound⟩
def t11427 : Card gx false := ⟨Group145.side11427,Group145.side11427_sound⟩
def t11428 : Card gx false := ⟨Group145.side11428,Group145.side11428_sound⟩
def t11429 : Card gx false := ⟨Group145.side11429,Group145.side11429_sound⟩
def t11430 : Card gx false := ⟨Group145.side11430,Group145.side11430_sound⟩
def t11431 : Card gx false := ⟨Group145.side11431,Group145.side11431_sound⟩
def t11432 : Card gx false := ⟨Group145.side11432,Group145.side11432_sound⟩
def t11433 : Card gx false := ⟨Group145.side11433,Group145.side11433_sound⟩
def t11434 : Card gx false := ⟨Group145.side11434,Group145.side11434_sound⟩
def t11435 : Card gx false := ⟨Group145.side11435,Group145.side11435_sound⟩
def t11436 : Card gx false := ⟨Group145.side11436,Group145.side11436_sound⟩
def t11437 : Card gx false := ⟨Group145.side11437,Group145.side11437_sound⟩
def t11438 : Card gx false := ⟨Group145.side11438,Group145.side11438_sound⟩
def t11439 : Card gx false := ⟨Group145.side11439,Group145.side11439_sound⟩
def t11440 : Card gx false := ⟨Group145.side11440,Group145.side11440_sound⟩
def t11441 : Card gx false := ⟨Group145.side11441,Group145.side11441_sound⟩
def t11442 : Card gx false := ⟨Group145.side11442,Group145.side11442_sound⟩
def t11443 : Card gx false := ⟨Group145.side11443,Group145.side11443_sound⟩
def t11444 : Card gx false := ⟨Group145.side11444,Group145.side11444_sound⟩
def t11445 : Card gx false := ⟨Group145.side11445,Group145.side11445_sound⟩
def t11446 : Card gx false := ⟨Group145.side11446,Group145.side11446_sound⟩
def t11447 : Card gx false := ⟨Group145.side11447,Group145.side11447_sound⟩
def t11448 : Card gx false := ⟨Group145.side11448,Group145.side11448_sound⟩
def t11449 : Card gx false := ⟨Group145.side11449,Group145.side11449_sound⟩
def t11450 : Card gx false := ⟨Group145.side11450,Group145.side11450_sound⟩
def t11451 : Card gx false := ⟨Group145.side11451,Group145.side11451_sound⟩
def t11452 : Card gx false := ⟨Group145.side11452,Group145.side11452_sound⟩
def t11453 : Card gx false := ⟨Group145.side11453,Group145.side11453_sound⟩
def t11454 : Card gx false := ⟨Group145.side11454,Group145.side11454_sound⟩
def t11455 : Card gx false := ⟨Group145.side11455,Group145.side11455_sound⟩
def t11456 : Card gx false := ⟨Group145.side11456,Group145.side11456_sound⟩
def t11457 : Card gx false := ⟨Group145.side11457,Group145.side11457_sound⟩
def t11458 : Card gx false := ⟨Group145.side11458,Group145.side11458_sound⟩
def t11459 : Card gx false := ⟨Group145.side11459,Group145.side11459_sound⟩
def t11460 : Card gx false := ⟨Group145.side11460,Group145.side11460_sound⟩
def t11461 : Card gx false := ⟨Group145.side11461,Group145.side11461_sound⟩
def t11462 : Card gx false := ⟨Group145.side11462,Group145.side11462_sound⟩
def t11463 : Card gx false := ⟨Group145.side11463,Group145.side11463_sound⟩
def t11464 : Card gx false := ⟨Group145.side11464,Group145.side11464_sound⟩
def t11465 : Card gx false := ⟨Group145.side11465,Group145.side11465_sound⟩
def t11466 : Card gx false := ⟨Group145.side11466,Group145.side11466_sound⟩
def t11467 : Card gx false := ⟨Group145.side11467,Group145.side11467_sound⟩
def t11468 : Card gx false := ⟨Group145.side11468,Group145.side11468_sound⟩
def t11469 : Card gx false := ⟨Group145.side11469,Group145.side11469_sound⟩
def t11470 : Card gx false := ⟨Group145.side11470,Group145.side11470_sound⟩
def t11471 : Card gx false := ⟨Group145.side11471,Group145.side11471_sound⟩
def t11472 : Card gx false := ⟨Group145.side11472,Group145.side11472_sound⟩
def t11473 : Card gx false := ⟨Group145.side11473,Group145.side11473_sound⟩
def t11474 : Card gx false := ⟨Group145.side11474,Group145.side11474_sound⟩
def t11475 : Card gx false := ⟨Group145.side11475,Group145.side11475_sound⟩
def t11476 : Card gx false := ⟨Group145.side11476,Group145.side11476_sound⟩
def t11477 : Card gx false := ⟨Group145.side11477,Group145.side11477_sound⟩
def t11478 : Card gx false := ⟨Group145.side11478,Group145.side11478_sound⟩
def t11479 : Card gx false := ⟨Group145.side11479,Group145.side11479_sound⟩
def t11480 : Card gx false := ⟨Group145.side11480,Group145.side11480_sound⟩
def t11481 : Card gx false := ⟨Group145.side11481,Group145.side11481_sound⟩
def t11482 : Card gx false := ⟨Group145.side11482,Group145.side11482_sound⟩
def t11483 : Card gx false := ⟨Group145.side11483,Group145.side11483_sound⟩
def t11484 : Card gx false := ⟨Group145.side11484,Group145.side11484_sound⟩
def t11485 : Card gx false := ⟨Group145.side11485,Group145.side11485_sound⟩
def t11486 : Card gx false := ⟨Group145.side11486,Group145.side11486_sound⟩
def t11487 : Card gx false := ⟨Group145.side11487,Group145.side11487_sound⟩
def t11488 : Card gx false := ⟨Group145.side11488,Group145.side11488_sound⟩
def t11489 : Card gx false := ⟨Group145.side11489,Group145.side11489_sound⟩
def t11490 : Card gx false := ⟨Group145.side11490,Group145.side11490_sound⟩
def t11491 : Card gx false := ⟨Group145.side11491,Group145.side11491_sound⟩
def t11492 : Card gx false := ⟨Group145.side11492,Group145.side11492_sound⟩
def t11493 : Card gx false := ⟨Group145.side11493,Group145.side11493_sound⟩
def t11494 : Card gx false := ⟨Group145.side11494,Group145.side11494_sound⟩
def t11495 : Card gx false := ⟨Group145.side11495,Group145.side11495_sound⟩
def t11496 : Card gx false := ⟨Group145.side11496,Group145.side11496_sound⟩
def t11497 : Card gx false := ⟨Group145.side11497,Group145.side11497_sound⟩
def t11498 : Card gx false := ⟨Group145.side11498,Group145.side11498_sound⟩
def t11499 : Card gx false := ⟨Group145.side11499,Group145.side11499_sound⟩
def t11500 : Card gx false := ⟨Group145.side11500,Group145.side11500_sound⟩
def t11501 : Card gx false := ⟨Group145.side11501,Group145.side11501_sound⟩
def t11502 : Card gx false := ⟨Group145.side11502,Group145.side11502_sound⟩
def t11503 : Card gx false := ⟨Group145.side11503,Group145.side11503_sound⟩
def t11504 : Card gx false := ⟨Group145.side11504,Group145.side11504_sound⟩
def t11505 : Card gx false := ⟨Group145.side11505,Group145.side11505_sound⟩
def t11506 : Card gx false := ⟨Group145.side11506,Group145.side11506_sound⟩
def t11507 : Card gx false := ⟨Group145.side11507,Group145.side11507_sound⟩
def t11508 : Card gx false := ⟨Group145.side11508,Group145.side11508_sound⟩
def t11509 : Card gx false := ⟨Group145.side11509,Group145.side11509_sound⟩
def t11510 : Card gx false := ⟨Group145.side11510,Group145.side11510_sound⟩
def t11511 : Card gx false := ⟨Group145.side11511,Group145.side11511_sound⟩
def t11512 : Card gx false := ⟨Group145.side11512,Group145.side11512_sound⟩
def t11513 : Card gx false := ⟨Group145.side11513,Group145.side11513_sound⟩
def t11514 : Card gx false := ⟨Group145.side11514,Group145.side11514_sound⟩
def t11515 : Card gx false := ⟨Group145.side11515,Group145.side11515_sound⟩
def t11516 : Card gx false := ⟨Group145.side11516,Group145.side11516_sound⟩
def t11517 : Card gx false := ⟨Group145.side11517,Group145.side11517_sound⟩
def t11518 : Card gx false := ⟨Group145.side11518,Group145.side11518_sound⟩
def t11519 : Card gx false := ⟨Group145.side11519,Group145.side11519_sound⟩
def t11520 : Card gx false := ⟨Group145.side11520,Group145.side11520_sound⟩
def t11521 : Card gx false := ⟨Group145.side11521,Group145.side11521_sound⟩
def t11522 : Card gx false := ⟨Group145.side11522,Group145.side11522_sound⟩
def t11523 : Card gx false := ⟨Group145.side11523,Group145.side11523_sound⟩
def t11524 : Card gx false := ⟨Group145.side11524,Group145.side11524_sound⟩
def t11525 : Card gx false := ⟨Group145.side11525,Group145.side11525_sound⟩
def t11526 : Card gx false := ⟨Group145.side11526,Group145.side11526_sound⟩
def t11527 : Card gx false := ⟨Group145.side11527,Group145.side11527_sound⟩
def t11528 : Card gx false := ⟨Group145.side11528,Group145.side11528_sound⟩
def t11529 : Card gx false := ⟨Group145.side11529,Group145.side11529_sound⟩
def t11530 : Card gx false := ⟨Group145.side11530,Group145.side11530_sound⟩
def t11531 : Card gx false := ⟨Group145.side11531,Group145.side11531_sound⟩
def t11532 : Card gx false := ⟨Group145.side11532,Group145.side11532_sound⟩
def t11533 : Card gx false := ⟨Group145.side11533,Group145.side11533_sound⟩
def t11534 : Card gx false := ⟨Group145.side11534,Group145.side11534_sound⟩
def t11535 : Card gx false := ⟨Group145.side11535,Group145.side11535_sound⟩
def t11536 : Card gx false := ⟨Group145.side11536,Group145.side11536_sound⟩
def t11537 : Card gx false := ⟨Group145.side11537,Group145.side11537_sound⟩
def t11538 : Card gx false := ⟨Group145.side11538,Group145.side11538_sound⟩
def t11539 : Card gx false := ⟨Group145.side11539,Group145.side11539_sound⟩
def t11540 : Card gx false := ⟨Group145.side11540,Group145.side11540_sound⟩
def t11541 : Card gx false := ⟨Group145.side11541,Group145.side11541_sound⟩
def t11542 : Card gy true := ⟨Group145.side11542,Group145.side11542_sound⟩
def t11543 : Card gy true := ⟨Group145.side11543,Group145.side11543_sound⟩
def t11544 : Card gy true := ⟨Group145.side11544,Group145.side11544_sound⟩
def t11545 : Card gx false := ⟨Group145.side11545,Group145.side11545_sound⟩
def t11546 : Card gx false := ⟨Group145.side11546,Group145.side11546_sound⟩
def t11547 : Card gx false := ⟨Group145.side11547,Group145.side11547_sound⟩
def t11548 : Card gx false := ⟨Group145.side11548,Group145.side11548_sound⟩
def t11549 : Card gx false := ⟨Group145.side11549,Group145.side11549_sound⟩
def t11550 : Card gx false := ⟨Group145.side11550,Group145.side11550_sound⟩
def t11551 : Card gx false := ⟨Group145.side11551,Group145.side11551_sound⟩
def t11552 : Card gx false := ⟨Group145.side11552,Group145.side11552_sound⟩
def t11553 : Card gx false := ⟨Group145.side11553,Group145.side11553_sound⟩
def t11554 : Card gx false := ⟨Group145.side11554,Group145.side11554_sound⟩
def t11555 : Card gx false := ⟨Group145.side11555,Group145.side11555_sound⟩
def t11556 : Card gx false := ⟨Group145.side11556,Group145.side11556_sound⟩
def t11557 : Card gx false := ⟨Group145.side11557,Group145.side11557_sound⟩
def t11558 : Card gx false := ⟨Group145.side11558,Group145.side11558_sound⟩
def t11559 : Card gx false := ⟨Group145.side11559,Group145.side11559_sound⟩
def t11560 : Card gx false := ⟨Group145.side11560,Group145.side11560_sound⟩
def t11561 : Card gx false := ⟨Group145.side11561,Group145.side11561_sound⟩
def t11562 : Card gx false := ⟨Group145.side11562,Group145.side11562_sound⟩
def t11563 : Card gx false := ⟨Group145.side11563,Group145.side11563_sound⟩
def t11564 : Card gx false := ⟨Group145.side11564,Group145.side11564_sound⟩
def t11565 : Card gx false := ⟨Group145.side11565,Group145.side11565_sound⟩
def t11566 : Card gx false := ⟨Group145.side11566,Group145.side11566_sound⟩
def t11567 : Card gx false := ⟨Group145.side11567,Group145.side11567_sound⟩
def t11568 : Card gx false := ⟨Group145.side11568,Group145.side11568_sound⟩
def t11569 : Card gx false := ⟨Group145.side11569,Group145.side11569_sound⟩
def t11570 : Card gx false := ⟨Group145.side11570,Group145.side11570_sound⟩
def t11571 : Card gx false := ⟨Group145.side11571,Group145.side11571_sound⟩
def t11572 : Card gx false := ⟨Group145.side11572,Group145.side11572_sound⟩
def t11573 : Card gx false := ⟨Group145.side11573,Group145.side11573_sound⟩
def t11574 : Card gx false := ⟨Group145.side11574,Group145.side11574_sound⟩
def t11575 : Card gx false := ⟨Group145.side11575,Group145.side11575_sound⟩
def t11576 : Card gx false := ⟨Group145.side11576,Group145.side11576_sound⟩
def t11577 : Card gx false := ⟨Group145.side11577,Group145.side11577_sound⟩
def t11578 : Card gx false := ⟨Group145.side11578,Group145.side11578_sound⟩
def t11579 : Card gx false := ⟨Group145.side11579,Group145.side11579_sound⟩
def t11580 : Card gy true := ⟨Group145.side11580,Group145.side11580_sound⟩
def t11581 : Card gy true := ⟨Group145.side11581,Group145.side11581_sound⟩
def t11582 : Card gx false := ⟨Group145.side11582,Group145.side11582_sound⟩
def t11583 : Card gx false := ⟨Group145.side11583,Group145.side11583_sound⟩
def t11584 : Card gx false := ⟨Group145.side11584,Group145.side11584_sound⟩
def t11585 : Card gx false := ⟨Group145.side11585,Group145.side11585_sound⟩
def t11586 : Card gx false := ⟨Group145.side11586,Group145.side11586_sound⟩
def t11587 : Card gx false := ⟨Group145.side11587,Group145.side11587_sound⟩
def t11588 : Card gx false := ⟨Group145.side11588,Group145.side11588_sound⟩
def t11589 : Card gx false := ⟨Group145.side11589,Group145.side11589_sound⟩
def t11590 : Card gx false := ⟨Group145.side11590,Group145.side11590_sound⟩
def t11591 : Card gx false := ⟨Group145.side11591,Group145.side11591_sound⟩
def t11592 : Card gx false := ⟨Group145.side11592,Group145.side11592_sound⟩
def t11593 : Card gx false := ⟨Group145.side11593,Group145.side11593_sound⟩
def t11594 : Card gx false := ⟨Group145.side11594,Group145.side11594_sound⟩
def t11595 : Card gx false := ⟨Group145.side11595,Group145.side11595_sound⟩
def t11596 : Card gx false := ⟨Group145.side11596,Group145.side11596_sound⟩
def t11597 : Card gx false := ⟨Group145.side11597,Group145.side11597_sound⟩
def t11598 : Card gx false := ⟨Group145.side11598,Group145.side11598_sound⟩
def t11599 : Card gx false := ⟨Group145.side11599,Group145.side11599_sound⟩
def t11600 : Card gx false := ⟨Group145.side11600,Group145.side11600_sound⟩
def t11601 : Card gx false := ⟨Group145.side11601,Group145.side11601_sound⟩
def t11602 : Card gx false := ⟨Group145.side11602,Group145.side11602_sound⟩
def t11603 : Card gx false := ⟨Group145.side11603,Group145.side11603_sound⟩
def t11604 : Card gx false := ⟨Group145.side11604,Group145.side11604_sound⟩
def t11605 : Card gx false := ⟨Group145.side11605,Group145.side11605_sound⟩
def t11606 : Card gx false := ⟨Group145.side11606,Group145.side11606_sound⟩
def t11607 : Card gx false := ⟨Group145.side11607,Group145.side11607_sound⟩
def t11608 : Card gx false := ⟨Group145.side11608,Group145.side11608_sound⟩
def t11609 : Card gx false := ⟨Group145.side11609,Group145.side11609_sound⟩
def t11610 : Card gx false := ⟨Group145.side11610,Group145.side11610_sound⟩
def t11611 : Card gx false := ⟨Group145.side11611,Group145.side11611_sound⟩
def t11612 : Card gx false := ⟨Group145.side11612,Group145.side11612_sound⟩
def t11613 : Card gx false := ⟨Group145.side11613,Group145.side11613_sound⟩
def t11614 : Card gx false := ⟨Group145.side11614,Group145.side11614_sound⟩
def t11615 : Card gx false := ⟨Group145.side11615,Group145.side11615_sound⟩
def t11616 : Card gx false := ⟨Group145.side11616,Group145.side11616_sound⟩
def t11617 : Card gx false := ⟨Group145.side11617,Group145.side11617_sound⟩
def t11618 : Card gx false := ⟨Group145.side11618,Group145.side11618_sound⟩
def t11619 : Card gx false := ⟨Group145.side11619,Group145.side11619_sound⟩
def t11620 : Card gx false := ⟨Group145.side11620,Group145.side11620_sound⟩
def t11621 : Card gx false := ⟨Group145.side11621,Group145.side11621_sound⟩
def t11622 : Card gx false := ⟨Group145.side11622,Group145.side11622_sound⟩
def t11623 : Card gx false := ⟨Group145.side11623,Group145.side11623_sound⟩
def t11624 : Card gx false := ⟨Group145.side11624,Group145.side11624_sound⟩
def t11625 : Card gx false := ⟨Group145.side11625,Group145.side11625_sound⟩
def t11626 : Card gx false := ⟨Group145.side11626,Group145.side11626_sound⟩
def t11627 : Card gx false := ⟨Group145.side11627,Group145.side11627_sound⟩
def t11628 : Card gx false := ⟨Group145.side11628,Group145.side11628_sound⟩
def t11629 : Card gx false := ⟨Group145.side11629,Group145.side11629_sound⟩
def t11630 : Card gx false := ⟨Group145.side11630,Group145.side11630_sound⟩
def t11631 : Card gx false := ⟨Group145.side11631,Group145.side11631_sound⟩
def t11632 : Card gx false := ⟨Group145.side11632,Group145.side11632_sound⟩
def t11633 : Card gx false := ⟨Group145.side11633,Group145.side11633_sound⟩
def t11634 : Card gx false := ⟨Group145.side11634,Group145.side11634_sound⟩
def t11635 : Card gx false := ⟨Group145.side11635,Group145.side11635_sound⟩
def t11636 : Card gx false := ⟨Group146.side11636,Group146.side11636_sound⟩
def t11637 : Card gx false := ⟨Group146.side11637,Group146.side11637_sound⟩
def t11638 : Card gx false := ⟨Group146.side11638,Group146.side11638_sound⟩
def t11639 : Card gx false := ⟨Group146.side11639,Group146.side11639_sound⟩
def t11640 : Card gx false := ⟨Group146.side11640,Group146.side11640_sound⟩
def t11641 : Card gx false := ⟨Group146.side11641,Group146.side11641_sound⟩
def t11642 : Card gx false := ⟨Group146.side11642,Group146.side11642_sound⟩
def t11643 : Card gx false := ⟨Group146.side11643,Group146.side11643_sound⟩
def t11644 : Card gx false := ⟨Group146.side11644,Group146.side11644_sound⟩
def t11645 : Card gx false := ⟨Group146.side11645,Group146.side11645_sound⟩
def t11646 : Card gx false := ⟨Group146.side11646,Group146.side11646_sound⟩
def t11647 : Card gx false := ⟨Group146.side11647,Group146.side11647_sound⟩
def t11648 : Card gx false := ⟨Group146.side11648,Group146.side11648_sound⟩
def t11649 : Card gx false := ⟨Group146.side11649,Group146.side11649_sound⟩
def t11650 : Card gx false := ⟨Group146.side11650,Group146.side11650_sound⟩
def t11651 : Card gx false := ⟨Group146.side11651,Group146.side11651_sound⟩
def t11652 : Card gx false := ⟨Group146.side11652,Group146.side11652_sound⟩
def t11653 : Card gx false := ⟨Group146.side11653,Group146.side11653_sound⟩
def t11654 : Card gx false := ⟨Group146.side11654,Group146.side11654_sound⟩
def t11655 : Card gx false := ⟨Group146.side11655,Group146.side11655_sound⟩
def t11656 : Card gx false := ⟨Group146.side11656,Group146.side11656_sound⟩
def t11657 : Card gx false := ⟨Group146.side11657,Group146.side11657_sound⟩
def t11658 : Card gx false := ⟨Group146.side11658,Group146.side11658_sound⟩
def t11659 : Card gx false := ⟨Group146.side11659,Group146.side11659_sound⟩
def t11660 : Card gx false := ⟨Group146.side11660,Group146.side11660_sound⟩
def t11661 : Card gx false := ⟨Group146.side11661,Group146.side11661_sound⟩
def t11662 : Card gx false := ⟨Group146.side11662,Group146.side11662_sound⟩
def t11663 : Card gx false := ⟨Group146.side11663,Group146.side11663_sound⟩
def t11664 : Card gx false := ⟨Group146.side11664,Group146.side11664_sound⟩
def t11665 : Card gx false := ⟨Group146.side11665,Group146.side11665_sound⟩
def t11666 : Card gx false := ⟨Group146.side11666,Group146.side11666_sound⟩
def t11667 : Card gx false := ⟨Group146.side11667,Group146.side11667_sound⟩
def t11668 : Card gx false := ⟨Group146.side11668,Group146.side11668_sound⟩
def t11669 : Card gx false := ⟨Group146.side11669,Group146.side11669_sound⟩
def t11670 : Card gx false := ⟨Group146.side11670,Group146.side11670_sound⟩
def t11671 : Card gx false := ⟨Group146.side11671,Group146.side11671_sound⟩
def t11672 : Card gx false := ⟨Group146.side11672,Group146.side11672_sound⟩
def t11673 : Card gx false := ⟨Group146.side11673,Group146.side11673_sound⟩
def t11674 : Card gx false := ⟨Group146.side11674,Group146.side11674_sound⟩
def t11675 : Card gx false := ⟨Group146.side11675,Group146.side11675_sound⟩
def t11676 : Card gx false := ⟨Group146.side11676,Group146.side11676_sound⟩
def t11677 : Card gx false := ⟨Group146.side11677,Group146.side11677_sound⟩
def t11678 : Card gx false := ⟨Group146.side11678,Group146.side11678_sound⟩
def t11679 : Card gx false := ⟨Group146.side11679,Group146.side11679_sound⟩
def t11680 : Card gx false := ⟨Group146.side11680,Group146.side11680_sound⟩
def t11681 : Card gx false := ⟨Group146.side11681,Group146.side11681_sound⟩
def t11682 : Card gx false := ⟨Group146.side11682,Group146.side11682_sound⟩
def t11683 : Card gx false := ⟨Group146.side11683,Group146.side11683_sound⟩
def t11684 : Card gx false := ⟨Group146.side11684,Group146.side11684_sound⟩
def t11685 : Card gx false := ⟨Group146.side11685,Group146.side11685_sound⟩
def t11686 : Card gx false := ⟨Group146.side11686,Group146.side11686_sound⟩
def t11687 : Card gx false := ⟨Group146.side11687,Group146.side11687_sound⟩
def t11688 : Card gx false := ⟨Group146.side11688,Group146.side11688_sound⟩
def t11689 : Card gx false := ⟨Group146.side11689,Group146.side11689_sound⟩
def t11690 : Card gx false := ⟨Group146.side11690,Group146.side11690_sound⟩
def t11691 : Card gx false := ⟨Group146.side11691,Group146.side11691_sound⟩
def t11692 : Card gx false := ⟨Group146.side11692,Group146.side11692_sound⟩
def t11693 : Card gx false := ⟨Group146.side11693,Group146.side11693_sound⟩
def t11694 : Card gx false := ⟨Group146.side11694,Group146.side11694_sound⟩
def t11695 : Card gx false := ⟨Group146.side11695,Group146.side11695_sound⟩
def t11696 : Card gx false := ⟨Group146.side11696,Group146.side11696_sound⟩
def t11697 : Card gx false := ⟨Group146.side11697,Group146.side11697_sound⟩
def t11698 : Card gx false := ⟨Group146.side11698,Group146.side11698_sound⟩

def tree11 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 265000000000000000000000000
(.left false 250000000000000000000000000
(.stop 31 t11201 t11202)
(.stop 31 t11203 t11202))
(.left false 250000000000000000000000000
(.stop 47 t11201 t11204)
(.right false 397500000000000000000000000
(.stop 31 t11203 t11205)
(.stop 47 t11203 t11206))))
(.right false 265000000000000000000000000
(.stop 47 t11207 t11202)
(.right false 397500000000000000000000000
(.right true 41250000000000000000000000
(.stop 47 t11207 t11209)
(.stop 47 t11207 t11208))
(.right true 41250000000000000000000000
(.stop 47 t11207 t11211)
(.stop 47 t11207 t11210)))))

theorem tree11_ok : Route.test 92 359 47538083451067 tree11 x1 y1 = true := by
  decide +kernel

def tree10 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 265000000000000000000000000
(.right false 132500000000000000000000000
(.stop 31 t11212 t11213)
(.left false 250000000000000000000000000
(.stop 31 t11201 t11214)
(.stop 31 t11203 t11214)))
(.right false 397500000000000000000000000
(.left false 250000000000000000000000000
(.stop 31 t11201 t11215)
(.stop 31 t11203 t11215))
(.left false 250000000000000000000000000
(.stop 47 t11201 t11216)
(.stop 47 t11203 t11216))))
(.right false 265000000000000000000000000
(.right false 132500000000000000000000000
(.stop 47 t11207 t11213)
(.stop 47 t11207 t11214))
(.right false 397500000000000000000000000
(.right false 331250000000000000000000000
(.stop 47 t11207 t11217)
(.stop 47 t11207 t11218))
(.left true 41250000000000000000000000
(.stop 47 t11220 t11216)
(.stop 47 t11219 t11216)))))

theorem tree10_ok : Route.test 92 359 47538083451067 tree10 x1 y0 = true := by
  decide +kernel

def tree01 : Route gx gy :=
(.left false 500000000000000000000000000
(.left true 1291250000000000000000000000
(.left false 250000000000000000000000000
(.left true 364062500000000000000000000
(.right false 265000000000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t11221 t11202)
(.left true 132265625000000000000000000
(.stop 31 t11222 t11202)
(.stop 47 t11223 t11202)))
(.left false 125000000000000000000000000
(.left true 132265625000000000000000000
(.stop 47 t11224 t11204)
(.stop 47 t11225 t11204))
(.left true 132265625000000000000000000
(.stop 47 t11222 t11204)
(.stop 47 t11223 t11204))))
(.left true 750390625000000000000000000
(.stop 63 t11226 t11227)
(.left false 125000000000000000000000000
(.stop 47 t11228 t11227)
(.stop 31 t11229 t11227))))
(.left true 364062500000000000000000000
(.left false 375000000000000000000000000
(.right false 265000000000000000000000000
(.left true 132265625000000000000000000
(.stop 31 t11230 t11202)
(.stop 47 t11231 t11202))
(.left true 132265625000000000000000000
(.stop 47 t11230 t11204)
(.stop 47 t11231 t11204)))
(.right false 265000000000000000000000000
(.left true 132265625000000000000000000
(.stop 31 t11232 t11202)
(.stop 47 t11233 t11202))
(.left true 132265625000000000000000000
(.stop 47 t11232 t11204)
(.stop 47 t11233 t11204))))
(.left true 750390625000000000000000000
(.left false 375000000000000000000000000
(.stop 47 t11234 t11227)
(.stop 47 t11235 t11227))
(.left false 375000000000000000000000000
(.stop 31 t11236 t11227)
(.stop 47 t11237 t11227)))))
(.left true 2836562500000000000000000000
(.left false 250000000000000000000000000
(.left true 1986640625000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t11238 t11227)
(.stop 47 t11239 t11227))
(.left false 125000000000000000000000000
(.left true 2392285156250000000000000000
(.stop 31 t11240 t11227)
(.stop 31 t11241 t11227))
(.left true 2392285156250000000000000000
(.stop 31 t11242 t11227)
(.stop 31 t11243 t11227))))
(.left true 1986640625000000000000000000
(.left false 375000000000000000000000000
(.left true 1619628906250000000000000000
(.stop 31 t11244 t11227)
(.stop 31 t11245 t11227))
(.left true 1619628906250000000000000000
(.stop 31 t11246 t11227)
(.stop 31 t11247 t11227)))
(.left false 375000000000000000000000000
(.left true 2392285156250000000000000000
(.stop 31 t11248 t11227)
(.stop 31 t11249 t11227))
(.left true 2392285156250000000000000000
(.stop 31 t11250 t11227)
(.left false 437500000000000000000000000
(.stop 31 t11251 t11227)
(.stop 31 t11252 t11227))))))
(.left false 250000000000000000000000000
(.left true 3841015625000000000000000000
(.left false 125000000000000000000000000
(.left true 3319472656250000000000000000
(.stop 31 t11253 t11227)
(.stop 31 t11254 t11227))
(.left true 3319472656250000000000000000
(.stop 47 t11255 t11227)
(.left true 3575415039062500000000000000
(.stop 23 t11256 t11227)
(.stop 23 t11257 t11227))))
(.left false 125000000000000000000000000
(.left true 4401191406250000000000000000
(.stop 31 t11258 t11227)
(.stop 23 t11259 t11227))
(.left true 4401191406250000000000000000
(.left true 4116274414062500000000000000
(.stop 23 t11260 t11227)
(.stop 23 t11261 t11227))
(.left true 4695766601562500000000000000
(.stop 23 t11262 t11227)
(.stop 23 t11263 t11227)))))
(.left true 3841015625000000000000000000
(.left false 375000000000000000000000000
(.left true 3319472656250000000000000000
(.left true 3073188476562500000000000000
(.stop 23 t11264 t11227)
(.stop 23 t11265 t11227))
(.left true 3575415039062500000000000000
(.stop 23 t11266 t11227)
(.stop 31 t11267 t11227)))
(.left true 3319472656250000000000000000
(.left false 437500000000000000000000000
(.stop 31 t11268 t11227)
(.left true 3073188476562500000000000000
(.stop 23 t11269 t11227)
(.stop 23 t11270 t11227)))
(.left false 437500000000000000000000000
(.left true 3575415039062500000000000000
(.stop 23 t11271 t11227)
(.stop 23 t11272 t11227))
(.left true 3575415039062500000000000000
(.stop 23 t11273 t11227)
(.stop 23 t11274 t11227)))))
(.left false 375000000000000000000000000
(.left true 4401191406250000000000000000
(.left true 4116274414062500000000000000
(.stop 31 t11275 t11227)
(.stop 23 t11276 t11227))
(.left true 4695766601562500000000000000
(.stop 23 t11277 t11227)
(.stop 23 t11278 t11227)))
(.left true 4401191406250000000000000000
(.left false 437500000000000000000000000
(.left true 4116274414062500000000000000
(.stop 23 t11279 t11227)
(.stop 23 t11280 t11227))
(.left true 4116274414062500000000000000
(.stop 23 t11281 t11227)
(.stop 23 t11282 t11227)))
(.left false 437500000000000000000000000
(.left true 4695766601562500000000000000
(.stop 23 t11283 t11227)
(.stop 23 t11284 t11227))
(.left true 4695766601562500000000000000
(.stop 23 t11285 t11227)
(.stop 23 t11286 t11227)))))))))
(.left true 1291250000000000000000000000
(.left false 750000000000000000000000000
(.left true 364062500000000000000000000
(.right false 265000000000000000000000000
(.left true 132265625000000000000000000
(.stop 47 t11287 t11202)
(.stop 47 t11288 t11202))
(.left true 132265625000000000000000000
(.right false 397500000000000000000000000
(.stop 47 t11287 t11205)
(.stop 47 t11287 t11206))
(.left false 625000000000000000000000000
(.stop 47 t11289 t11204)
(.right false 397500000000000000000000000
(.stop 47 t11290 t11205)
(.stop 47 t11290 t11206)))))
(.left true 750390625000000000000000000
(.left false 625000000000000000000000000
(.right false 265000000000000000000000000
(.stop 47 t11291 t11202)
(.stop 47 t11291 t11204))
(.right false 265000000000000000000000000
(.stop 47 t11292 t11202)
(.stop 47 t11292 t11204)))
(.left false 625000000000000000000000000
(.stop 47 t11293 t11227)
(.left true 1001503906250000000000000000
(.stop 31 t11294 t11227)
(.stop 31 t11295 t11227)))))
(.left true 364062500000000000000000000
(.right false 265000000000000000000000000
(.right false 132500000000000000000000000
(.stop 47 t11296 t11297)
(.stop 47 t11296 t11298))
(.left true 132265625000000000000000000
(.right false 397500000000000000000000000
(.stop 47 t11299 t11205)
(.stop 47 t11299 t11206))
(.right false 397500000000000000000000000
(.stop 47 t11300 t11205)
(.stop 47 t11300 t11206))))
(.left true 750390625000000000000000000
(.right false 265000000000000000000000000
(.stop 47 t11301 t11202)
(.left true 537910156250000000000000000
(.stop 47 t11302 t11204)
(.stop 47 t11303 t11204)))
(.left false 875000000000000000000000000
(.right false 265000000000000000000000000
(.stop 47 t11304 t11202)
(.stop 47 t11304 t11204))
(.right false 265000000000000000000000000
(.stop 47 t11305 t11202)
(.stop 47 t11305 t11204))))))
(.left false 750000000000000000000000000
(.left true 2836562500000000000000000000
(.left true 1986640625000000000000000000
(.left false 625000000000000000000000000
(.left true 1619628906250000000000000000
(.stop 31 t11306 t11227)
(.stop 31 t11307 t11227))
(.left true 1619628906250000000000000000
(.stop 31 t11308 t11227)
(.stop 31 t11309 t11227)))
(.left false 625000000000000000000000000
(.left true 2392285156250000000000000000
(.stop 31 t11310 t11227)
(.left false 562500000000000000000000000
(.stop 31 t11311 t11227)
(.stop 31 t11312 t11227)))
(.left true 2392285156250000000000000000
(.stop 47 t11313 t11227)
(.left false 687500000000000000000000000
(.stop 47 t11314 t11227)
(.left true 2609594726562500000000000000
(.stop 31 t11315 t11227)
(.stop 31 t11316 t11227))))))
(.left true 3841015625000000000000000000
(.left false 625000000000000000000000000
(.left true 3319472656250000000000000000
(.left false 562500000000000000000000000
(.left true 3073188476562500000000000000
(.stop 23 t11317 t11227)
(.stop 23 t11318 t11227))
(.left true 3073188476562500000000000000
(.stop 31 t11319 t11227)
(.stop 31 t11320 t11227)))
(.left false 562500000000000000000000000
(.left true 3575415039062500000000000000
(.stop 23 t11321 t11227)
(.stop 23 t11322 t11227))
(.left true 3575415039062500000000000000
(.stop 31 t11323 t11227)
(.stop 31 t11324 t11227))))
(.left true 3319472656250000000000000000
(.left false 687500000000000000000000000
(.left true 3073188476562500000000000000
(.stop 31 t11325 t11227)
(.stop 31 t11326 t11227))
(.left true 3073188476562500000000000000
(.stop 31 t11327 t11227)
(.left false 718750000000000000000000000
(.stop 31 t11328 t11227)
(.stop 31 t11329 t11227))))
(.left false 687500000000000000000000000
(.left true 3575415039062500000000000000
(.left false 656250000000000000000000000
(.stop 31 t11330 t11227)
(.stop 31 t11331 t11227))
(.left false 656250000000000000000000000
(.stop 23 t11332 t11227)
(.stop 31 t11333 t11227)))
(.left true 3575415039062500000000000000
(.left false 718750000000000000000000000
(.stop 31 t11334 t11227)
(.stop 47 t11335 t11227))
(.left false 718750000000000000000000000
(.stop 31 t11336 t11227)
(.left true 3707008056640625000000000000
(.stop 31 t11337 t11227)
(.stop 31 t11338 t11227)))))))
(.left false 625000000000000000000000000
(.left true 4401191406250000000000000000
(.left false 562500000000000000000000000
(.left true 4116274414062500000000000000
(.stop 23 t11339 t11227)
(.stop 23 t11340 t11227))
(.left true 4116274414062500000000000000
(.left false 593750000000000000000000000
(.stop 23 t11341 t11227)
(.stop 23 t11342 t11227))
(.stop 31 t11343 t11227)))
(.left false 562500000000000000000000000
(.left true 4695766601562500000000000000
(.stop 23 t11344 t11227)
(.stop 23 t11345 t11227))
(.left true 4695766601562500000000000000
(.stop 23 t11346 t11227)
(.stop 23 t11347 t11227))))
(.left true 4401191406250000000000000000
(.left false 687500000000000000000000000
(.left true 4116274414062500000000000000
(.left false 656250000000000000000000000
(.stop 23 t11348 t11227)
(.stop 31 t11349 t11227))
(.left false 656250000000000000000000000
(.stop 23 t11350 t11227)
(.stop 23 t11351 t11227)))
(.left true 4116274414062500000000000000
(.left false 718750000000000000000000000
(.left true 3977437744140625000000000000
(.stop 23 t11352 t11227)
(.stop 23 t11353 t11227))
(.left true 3977437744140625000000000000
(.stop 23 t11354 t11227)
(.stop 23 t11355 t11227)))
(.left false 718750000000000000000000000
(.stop 31 t11356 t11227)
(.left true 4257525634765625000000000000
(.stop 23 t11357 t11227)
(.stop 23 t11358 t11227)))))
(.left false 687500000000000000000000000
(.left true 4695766601562500000000000000
(.left false 656250000000000000000000000
(.stop 23 t11359 t11227)
(.stop 23 t11360 t11227))
(.stop 23 t11361 t11227))
(.left true 4695766601562500000000000000
(.left false 718750000000000000000000000
(.stop 23 t11362 t11227)
(.stop 23 t11363 t11227))
(.left false 718750000000000000000000000
(.stop 23 t11364 t11227)
(.stop 23 t11365 t11227))))))))
(.left true 2836562500000000000000000000
(.left true 1986640625000000000000000000
(.left false 875000000000000000000000000
(.left true 1619628906250000000000000000
(.stop 31 t11366 t11227)
(.stop 31 t11367 t11227))
(.left true 1619628906250000000000000000
(.stop 31 t11368 t11227)
(.stop 47 t11369 t11227)))
(.left false 875000000000000000000000000
(.left true 2392285156250000000000000000
(.left false 812500000000000000000000000
(.stop 31 t11370 t11227)
(.stop 31 t11371 t11227))
(.left false 812500000000000000000000000
(.left true 2609594726562500000000000000
(.stop 31 t11372 t11227)
(.stop 31 t11373 t11227))
(.left true 2609594726562500000000000000
(.stop 31 t11374 t11227)
(.stop 31 t11375 t11227))))
(.left true 2392285156250000000000000000
(.left false 937500000000000000000000000
(.stop 47 t11376 t11227)
(.stop 47 t11377 t11227))
(.left false 937500000000000000000000000
(.left true 2609594726562500000000000000
(.stop 31 t11378 t11227)
(.stop 31 t11379 t11227))
(.left true 2609594726562500000000000000
(.stop 31 t11380 t11227)
(.stop 47 t11381 t11227))))))
(.left true 3841015625000000000000000000
(.left false 875000000000000000000000000
(.left true 3319472656250000000000000000
(.left false 812500000000000000000000000
(.left true 3073188476562500000000000000
(.stop 47 t11382 t11227)
(.left false 781250000000000000000000000
(.stop 31 t11383 t11227)
(.stop 47 t11384 t11227)))
(.left true 3073188476562500000000000000
(.stop 47 t11385 t11227)
(.left false 843750000000000000000000000
(.stop 47 t11386 t11227)
(.left true 3195123291015625000000000000
(.stop 31 t11387 t11227)
(.stop 31 t11388 t11227)))))
(.left false 812500000000000000000000000
(.left true 3575415039062500000000000000
(.left false 781250000000000000000000000
(.left true 3446236572265625000000000000
(.stop 31 t11389 t11227)
(.stop 31 t11390 t11227))
(.left true 3446236572265625000000000000
(.stop 31 t11391 t11227)
(.stop 31 t11392 t11227)))
(.left false 781250000000000000000000000
(.left true 3707008056640625000000000000
(.stop 31 t11393 t11227)
(.stop 31 t11394 t11227))
(.left true 3707008056640625000000000000
(.stop 31 t11395 t11227)
(.stop 31 t11396 t11227))))
(.left true 3575415039062500000000000000
(.left false 843750000000000000000000000
(.left true 3446236572265625000000000000
(.stop 31 t11397 t11227)
(.stop 47 t11398 t11227))
(.left true 3446236572265625000000000000
(.stop 47 t11399 t11227)
(.stop 95 t11400 t11227)))
(.left false 843750000000000000000000000
(.left true 3707008056640625000000000000
(.stop 47 t11401 t11227)
(.right false 265000000000000000000000000
(.stop 31 t11402 t11202)
(.stop 31 t11402 t11204)))
(.left true 3707008056640625000000000000
(.right false 265000000000000000000000000
(.stop 31 t11403 t11202)
(.stop 31 t11403 t11204))
(.right false 265000000000000000000000000
(.stop 31 t11404 t11202)
(.stop 47 t11404 t11204)))))))
(.left true 3319472656250000000000000000
(.left false 937500000000000000000000000
(.left true 3073188476562500000000000000
(.left false 906250000000000000000000000
(.stop 31 t11405 t11227)
(.stop 47 t11406 t11227))
(.left false 906250000000000000000000000
(.left true 3195123291015625000000000000
(.stop 31 t11407 t11227)
(.stop 31 t11408 t11227))
(.left true 3195123291015625000000000000
(.stop 31 t11409 t11227)
(.stop 47 t11410 t11227))))
(.left true 3073188476562500000000000000
(.left false 968750000000000000000000000
(.stop 47 t11411 t11227)
(.stop 47 t11412 t11227))
(.left false 968750000000000000000000000
(.left true 3195123291015625000000000000
(.stop 31 t11413 t11227)
(.stop 47 t11414 t11227))
(.left true 3195123291015625000000000000
(.stop 47 t11415 t11227)
(.stop 47 t11416 t11227)))))
(.left false 937500000000000000000000000
(.left true 3575415039062500000000000000
(.left false 906250000000000000000000000
(.left true 3446236572265625000000000000
(.stop 47 t11417 t11227)
(.right false 265000000000000000000000000
(.stop 31 t11418 t11202)
(.stop 47 t11418 t11204)))
(.left true 3446236572265625000000000000
(.right false 265000000000000000000000000
(.stop 31 t11419 t11202)
(.stop 47 t11419 t11204))
(.right false 265000000000000000000000000
(.stop 47 t11420 t11202)
(.stop 47 t11420 t11204))))
(.left false 906250000000000000000000000
(.left true 3707008056640625000000000000
(.right false 265000000000000000000000000
(.stop 47 t11421 t11202)
(.stop 47 t11421 t11204))
(.right false 265000000000000000000000000
(.stop 47 t11422 t11202)
(.left false 890625000000000000000000000
(.stop 31 t11423 t11204)
(.stop 31 t11424 t11204))))
(.left true 3707008056640625000000000000
(.right false 265000000000000000000000000
(.left false 921875000000000000000000000
(.stop 31 t11425 t11202)
(.stop 47 t11426 t11202))
(.left false 921875000000000000000000000
(.stop 47 t11425 t11204)
(.stop 47 t11426 t11204)))
(.right false 265000000000000000000000000
(.left false 921875000000000000000000000
(.stop 31 t11427 t11202)
(.stop 47 t11428 t11202))
(.left false 921875000000000000000000000
(.stop 47 t11427 t11204)
(.stop 47 t11428 t11204))))))
(.left true 3575415039062500000000000000
(.left false 968750000000000000000000000
(.left true 3446236572265625000000000000
(.right false 265000000000000000000000000
(.stop 47 t11429 t11202)
(.stop 47 t11429 t11204))
(.right false 265000000000000000000000000
(.stop 47 t11430 t11202)
(.stop 159 t11430 t11204)))
(.left true 3446236572265625000000000000
(.right false 265000000000000000000000000
(.stop 47 t11431 t11202)
(.stop 47 t11431 t11204))
(.right false 265000000000000000000000000
(.left false 984375000000000000000000000
(.stop 47 t11432 t11202)
(.stop 47 t11433 t11202))
(.left false 984375000000000000000000000
(.stop 47 t11432 t11204)
(.stop 47 t11433 t11204)))))
(.left false 968750000000000000000000000
(.left true 3707008056640625000000000000
(.right false 265000000000000000000000000
(.left false 953125000000000000000000000
(.stop 47 t11434 t11202)
(.stop 47 t11435 t11202))
(.left false 953125000000000000000000000
(.stop 47 t11434 t11204)
(.stop 47 t11435 t11204)))
(.right false 265000000000000000000000000
(.left false 953125000000000000000000000
(.stop 47 t11436 t11202)
(.stop 63 t11437 t11202))
(.left false 953125000000000000000000000
(.stop 47 t11436 t11204)
(.left true 3773710021972656250000000000
(.stop 47 t11438 t11204)
(.stop 47 t11439 t11204)))))
(.left true 3707008056640625000000000000
(.right false 265000000000000000000000000
(.left false 984375000000000000000000000
(.stop 47 t11440 t11202)
(.stop 63 t11441 t11202))
(.left false 984375000000000000000000000
(.stop 63 t11440 t11204)
(.left true 3640909729003906250000000000
(.stop 47 t11442 t11204)
(.stop 47 t11443 t11204))))
(.right false 265000000000000000000000000
(.left false 984375000000000000000000000
(.left true 3773710021972656250000000000
(.stop 47 t11444 t11202)
(.stop 47 t11445 t11202))
(.left true 3773710021972656250000000000
(.stop 47 t11446 t11202)
(.stop 47 t11447 t11202)))
(.left false 984375000000000000000000000
(.left true 3773710021972656250000000000
(.stop 47 t11444 t11204)
(.stop 47 t11445 t11204))
(.left true 3773710021972656250000000000
(.stop 47 t11446 t11204)
(.stop 47 t11447 t11204))))))))))
(.left false 875000000000000000000000000
(.left true 4401191406250000000000000000
(.left false 812500000000000000000000000
(.left true 4116274414062500000000000000
(.left false 781250000000000000000000000
(.left true 3977437744140625000000000000
(.stop 31 t11448 t11227)
(.stop 31 t11449 t11227))
(.left true 3977437744140625000000000000
(.stop 31 t11450 t11227)
(.stop 31 t11451 t11227)))
(.left false 781250000000000000000000000
(.left true 4257525634765625000000000000
(.stop 23 t11452 t11227)
(.stop 23 t11453 t11227))
(.left true 4257525634765625000000000000
(.stop 31 t11454 t11227)
(.stop 23 t11455 t11227))))
(.left true 4116274414062500000000000000
(.left false 843750000000000000000000000
(.left true 3977437744140625000000000000
(.right false 265000000000000000000000000
(.stop 31 t11456 t11202)
(.stop 31 t11456 t11204))
(.right false 265000000000000000000000000
(.stop 31 t11457 t11202)
(.stop 31 t11457 t11204)))
(.left true 3977437744140625000000000000
(.right false 265000000000000000000000000
(.stop 31 t11458 t11202)
(.stop 47 t11458 t11204))
(.right false 265000000000000000000000000
(.stop 31 t11459 t11202)
(.stop 31 t11459 t11204))))
(.left false 843750000000000000000000000
(.left true 4257525634765625000000000000
(.stop 31 t11460 t11227)
(.stop 31 t11461 t11227))
(.left true 4257525634765625000000000000
(.right false 265000000000000000000000000
(.stop 31 t11462 t11202)
(.stop 31 t11462 t11204))
(.stop 47 t11463 t11227)))))
(.left false 812500000000000000000000000
(.left true 4695766601562500000000000000
(.left false 781250000000000000000000000
(.stop 47 t11464 t11227)
(.left true 4547271728515625000000000000
(.stop 23 t11465 t11227)
(.stop 23 t11466 t11227)))
(.left false 781250000000000000000000000
(.stop 23 t11467 t11227)
(.stop 23 t11468 t11227)))
(.left true 4695766601562500000000000000
(.left false 843750000000000000000000000
(.left true 4547271728515625000000000000
(.stop 23 t11469 t11227)
(.stop 23 t11470 t11227))
(.left true 4547271728515625000000000000
(.stop 31 t11471 t11227)
(.stop 23 t11472 t11227)))
(.left false 843750000000000000000000000
(.stop 47 t11473 t11227)
(.left true 4846676025390625000000000000
(.stop 23 t11474 t11227)
(.stop 23 t11475 t11227))))))
(.left true 4401191406250000000000000000
(.left false 937500000000000000000000000
(.left true 4116274414062500000000000000
(.left false 906250000000000000000000000
(.left true 3977437744140625000000000000
(.right false 265000000000000000000000000
(.left false 890625000000000000000000000
(.stop 31 t11476 t11202)
(.stop 31 t11477 t11202))
(.left false 890625000000000000000000000
(.stop 31 t11476 t11204)
(.stop 31 t11477 t11204)))
(.right false 265000000000000000000000000
(.left false 890625000000000000000000000
(.stop 31 t11478 t11202)
(.stop 31 t11479 t11202))
(.left false 890625000000000000000000000
(.stop 31 t11478 t11204)
(.stop 31 t11479 t11204))))
(.left true 3977437744140625000000000000
(.right false 265000000000000000000000000
(.left false 921875000000000000000000000
(.stop 31 t11480 t11202)
(.stop 47 t11481 t11202))
(.left false 921875000000000000000000000
(.stop 47 t11480 t11204)
(.stop 47 t11481 t11204)))
(.right false 265000000000000000000000000
(.left false 921875000000000000000000000
(.stop 31 t11482 t11202)
(.stop 47 t11483 t11202))
(.left false 921875000000000000000000000
(.stop 31 t11482 t11204)
(.stop 47 t11483 t11204)))))
(.left false 906250000000000000000000000
(.left true 4257525634765625000000000000
(.right false 265000000000000000000000000
(.stop 47 t11484 t11202)
(.stop 63 t11484 t11204))
(.right false 265000000000000000000000000
(.stop 31 t11485 t11202)
(.stop 31 t11485 t11204)))
(.left true 4257525634765625000000000000
(.right false 265000000000000000000000000
(.left false 921875000000000000000000000
(.stop 31 t11486 t11202)
(.stop 31 t11487 t11202))
(.left false 921875000000000000000000000
(.stop 31 t11486 t11204)
(.stop 31 t11487 t11204)))
(.left false 921875000000000000000000000
(.stop 47 t11488 t11227)
(.right false 265000000000000000000000000
(.stop 31 t11489 t11202)
(.stop 31 t11489 t11204))))))
(.left true 4116274414062500000000000000
(.left false 968750000000000000000000000
(.left true 3977437744140625000000000000
(.right false 265000000000000000000000000
(.left false 953125000000000000000000000
(.stop 47 t11490 t11202)
(.left true 3908924865722656250000000000
(.stop 31 t11491 t11202)
(.stop 31 t11492 t11202)))
(.left false 953125000000000000000000000
(.stop 63 t11490 t11204)
(.left true 3908924865722656250000000000
(.stop 47 t11491 t11204)
(.stop 47 t11492 t11204))))
(.right false 265000000000000000000000000
(.left false 953125000000000000000000000
(.stop 47 t11493 t11202)
(.left true 4046554260253906250000000000
(.stop 31 t11494 t11202)
(.stop 31 t11495 t11202)))
(.left false 953125000000000000000000000
(.left true 4046554260253906250000000000
(.stop 31 t11496 t11204)
(.stop 31 t11497 t11204))
(.left true 4046554260253906250000000000
(.stop 47 t11494 t11204)
(.stop 31 t11495 t11204)))))
(.left true 3977437744140625000000000000
(.right false 265000000000000000000000000
(.left false 984375000000000000000000000
(.left true 3908924865722656250000000000
(.stop 47 t11498 t11202)
(.stop 47 t11499 t11202))
(.left true 3908924865722656250000000000
(.stop 47 t11500 t11202)
(.stop 47 t11501 t11202)))
(.left false 984375000000000000000000000
(.left true 3908924865722656250000000000
(.stop 47 t11498 t11204)
(.stop 47 t11499 t11204))
(.left true 3908924865722656250000000000
(.stop 47 t11500 t11204)
(.stop 47 t11501 t11204))))
(.left false 984375000000000000000000000
(.right false 265000000000000000000000000
(.left true 4046554260253906250000000000
(.stop 47 t11502 t11202)
(.stop 31 t11503 t11202))
(.left true 4046554260253906250000000000
(.stop 47 t11502 t11204)
(.stop 47 t11503 t11204)))
(.right false 265000000000000000000000000
(.left true 4046554260253906250000000000
(.stop 47 t11504 t11202)
(.stop 47 t11505 t11202))
(.left true 4046554260253906250000000000
(.stop 47 t11504 t11204)
(.stop 47 t11505 t11204))))))
(.left false 968750000000000000000000000
(.left true 4257525634765625000000000000
(.left false 953125000000000000000000000
(.right false 265000000000000000000000000
(.stop 47 t11506 t11202)
(.stop 47 t11506 t11204))
(.right false 265000000000000000000000000
(.stop 47 t11507 t11202)
(.left true 4186598205566406250000000000
(.stop 31 t11508 t11204)
(.stop 31 t11509 t11204))))
(.left false 953125000000000000000000000
(.right false 265000000000000000000000000
(.stop 31 t11510 t11202)
(.stop 31 t11510 t11204))
(.right false 265000000000000000000000000
(.stop 31 t11511 t11202)
(.stop 31 t11511 t11204))))
(.left true 4257525634765625000000000000
(.left false 984375000000000000000000000
(.right false 265000000000000000000000000
(.left true 4186598205566406250000000000
(.stop 31 t11512 t11202)
(.stop 31 t11513 t11202))
(.left true 4186598205566406250000000000
(.stop 31 t11512 t11204)
(.stop 31 t11513 t11204)))
(.right false 265000000000000000000000000
(.left true 4186598205566406250000000000
(.stop 47 t11514 t11202)
(.stop 31 t11515 t11202))
(.left true 4186598205566406250000000000
(.stop 47 t11514 t11204)
(.stop 31 t11515 t11204))))
(.left false 984375000000000000000000000
(.right false 265000000000000000000000000
(.stop 47 t11516 t11202)
(.stop 47 t11516 t11204))
(.right false 265000000000000000000000000
(.stop 63 t11517 t11202)
(.left true 4329056701660156250000000000
(.stop 31 t11518 t11204)
(.stop 31 t11519 t11204))))))))
(.left false 937500000000000000000000000
(.left true 4695766601562500000000000000
(.left false 906250000000000000000000000
(.left true 4547271728515625000000000000
(.stop 47 t11520 t11227)
(.stop 31 t11521 t11227))
(.left true 4547271728515625000000000000
(.left false 921875000000000000000000000
(.stop 31 t11522 t11227)
(.stop 31 t11523 t11227))
(.stop 31 t11524 t11227)))
(.left false 906250000000000000000000000
(.left true 4846676025390625000000000000
(.stop 23 t11525 t11227)
(.stop 23 t11526 t11227))
(.left true 4846676025390625000000000000
(.stop 23 t11527 t11227)
(.stop 23 t11528 t11227))))
(.left true 4695766601562500000000000000
(.left false 968750000000000000000000000
(.left true 4547271728515625000000000000
(.left false 953125000000000000000000000
(.stop 31 t11529 t11227)
(.stop 95 t11530 t11227))
(.left false 953125000000000000000000000
(.stop 31 t11531 t11227)
(.stop 31 t11532 t11227)))
(.left true 4547271728515625000000000000
(.left false 984375000000000000000000000
(.right false 265000000000000000000000000
(.stop 31 t11533 t11202)
(.stop 31 t11533 t11204))
(.right false 265000000000000000000000000
(.stop 31 t11534 t11202)
(.stop 31 t11534 t11204)))
(.left false 984375000000000000000000000
(.stop 31 t11535 t11227)
(.stop 31 t11536 t11227))))
(.left false 968750000000000000000000000
(.left true 4846676025390625000000000000
(.stop 31 t11537 t11227)
(.stop 23 t11538 t11227))
(.left true 4846676025390625000000000000
(.left false 984375000000000000000000000
(.stop 23 t11539 t11227)
(.stop 23 t11540 t11227))
(.stop 31 t11541 t11227))))))))))))

theorem tree01_ok : Route.test 92 359 47538083451067 tree01 x0 y1 = true := by
  decide +kernel

def tree00 : Route gx gy :=
(.left false 500000000000000000000000000
(.left true 1291250000000000000000000000
(.left false 250000000000000000000000000
(.left true 364062500000000000000000000
(.right false 265000000000000000000000000
(.left false 125000000000000000000000000
(.left true 132265625000000000000000000
(.stop 47 t11224 t11542)
(.stop 47 t11225 t11542))
(.left true 132265625000000000000000000
(.stop 31 t11222 t11542)
(.stop 47 t11223 t11542)))
(.left false 125000000000000000000000000
(.left true 132265625000000000000000000
(.stop 47 t11224 t11543)
(.stop 47 t11225 t11543))
(.left true 132265625000000000000000000
(.right false 397500000000000000000000000
(.stop 47 t11222 t11215)
(.stop 47 t11222 t11216))
(.stop 47 t11223 t11543))))
(.left true 750390625000000000000000000
(.right false 265000000000000000000000000
(.stop 47 t11226 t11542)
(.stop 47 t11226 t11543))
(.left false 125000000000000000000000000
(.stop 47 t11228 t11544)
(.stop 47 t11229 t11544))))
(.left true 364062500000000000000000000
(.right false 265000000000000000000000000
(.left false 375000000000000000000000000
(.left true 132265625000000000000000000
(.stop 31 t11230 t11542)
(.stop 47 t11231 t11542))
(.right false 132500000000000000000000000
(.stop 47 t11545 t11213)
(.left true 132265625000000000000000000
(.stop 31 t11232 t11214)
(.stop 47 t11233 t11214))))
(.left false 375000000000000000000000000
(.right false 397500000000000000000000000
(.left true 132265625000000000000000000
(.stop 47 t11230 t11215)
(.stop 47 t11231 t11215))
(.left true 132265625000000000000000000
(.stop 47 t11230 t11216)
(.stop 47 t11231 t11216)))
(.right false 397500000000000000000000000
(.left true 132265625000000000000000000
(.stop 47 t11232 t11215)
(.stop 47 t11233 t11215))
(.left true 132265625000000000000000000
(.stop 47 t11232 t11216)
(.stop 47 t11233 t11216)))))
(.left true 750390625000000000000000000
(.left false 375000000000000000000000000
(.right false 265000000000000000000000000
(.stop 31 t11234 t11542)
(.stop 47 t11234 t11543))
(.right false 265000000000000000000000000
(.stop 47 t11235 t11542)
(.stop 47 t11235 t11543)))
(.left false 375000000000000000000000000
(.stop 47 t11236 t11544)
(.right false 265000000000000000000000000
(.stop 31 t11237 t11542)
(.stop 47 t11237 t11543))))))
(.left true 2836562500000000000000000000
(.left false 250000000000000000000000000
(.left true 1986640625000000000000000000
(.left false 125000000000000000000000000
(.left true 1619628906250000000000000000
(.stop 31 t11546 t11544)
(.stop 31 t11547 t11544))
(.left true 1619628906250000000000000000
(.stop 31 t11548 t11544)
(.stop 31 t11549 t11544)))
(.left false 125000000000000000000000000
(.left true 2392285156250000000000000000
(.stop 31 t11240 t11544)
(.stop 31 t11241 t11544))
(.left true 2392285156250000000000000000
(.stop 31 t11242 t11544)
(.stop 31 t11243 t11544))))
(.left true 1986640625000000000000000000
(.left false 375000000000000000000000000
(.left true 1619628906250000000000000000
(.stop 31 t11244 t11544)
(.stop 31 t11245 t11544))
(.left true 1619628906250000000000000000
(.stop 31 t11246 t11544)
(.stop 31 t11247 t11544)))
(.left false 375000000000000000000000000
(.left true 2392285156250000000000000000
(.stop 31 t11248 t11544)
(.left true 2609594726562500000000000000
(.stop 23 t11550 t11544)
(.stop 31 t11551 t11544)))
(.left true 2392285156250000000000000000
(.stop 31 t11250 t11544)
(.left false 437500000000000000000000000
(.stop 31 t11251 t11544)
(.stop 31 t11252 t11544))))))
(.left false 250000000000000000000000000
(.left true 3841015625000000000000000000
(.left false 125000000000000000000000000
(.left true 3319472656250000000000000000
(.left true 3073188476562500000000000000
(.stop 23 t11552 t11544)
(.stop 23 t11553 t11544))
(.left true 3575415039062500000000000000
(.stop 23 t11554 t11544)
(.stop 23 t11555 t11544)))
(.left true 3319472656250000000000000000
(.left true 3073188476562500000000000000
(.stop 23 t11556 t11544)
(.stop 31 t11557 t11544))
(.left true 3575415039062500000000000000
(.stop 23 t11256 t11544)
(.stop 23 t11257 t11544))))
(.left false 125000000000000000000000000
(.left true 4401191406250000000000000000
(.left true 4116274414062500000000000000
(.stop 23 t11558 t11544)
(.stop 23 t11559 t11544))
(.left true 4695766601562500000000000000
(.stop 23 t11560 t11544)
(.stop 23 t11561 t11544)))
(.left true 4401191406250000000000000000
(.left true 4116274414062500000000000000
(.stop 23 t11260 t11544)
(.stop 23 t11261 t11544))
(.left true 4695766601562500000000000000
(.stop 23 t11262 t11544)
(.stop 23 t11263 t11544)))))
(.left true 3841015625000000000000000000
(.left false 375000000000000000000000000
(.left true 3319472656250000000000000000
(.left true 3073188476562500000000000000
(.stop 31 t11264 t11544)
(.left false 312500000000000000000000000
(.stop 23 t11562 t11544)
(.stop 23 t11563 t11544)))
(.left true 3575415039062500000000000000
(.left false 312500000000000000000000000
(.stop 23 t11564 t11544)
(.stop 23 t11565 t11544))
(.left false 312500000000000000000000000
(.stop 23 t11566 t11544)
(.stop 23 t11567 t11544))))
(.left true 3319472656250000000000000000
(.left false 437500000000000000000000000
(.left true 3073188476562500000000000000
(.stop 23 t11568 t11544)
(.stop 23 t11569 t11544))
(.left true 3073188476562500000000000000
(.stop 23 t11269 t11544)
(.stop 31 t11270 t11544)))
(.left false 437500000000000000000000000
(.left true 3575415039062500000000000000
(.stop 23 t11271 t11544)
(.stop 23 t11272 t11544))
(.left true 3575415039062500000000000000
(.stop 31 t11273 t11544)
(.stop 31 t11274 t11544)))))
(.left false 375000000000000000000000000
(.left true 4401191406250000000000000000
(.left true 4116274414062500000000000000
(.left false 312500000000000000000000000
(.stop 23 t11570 t11544)
(.stop 23 t11571 t11544))
(.left false 312500000000000000000000000
(.stop 23 t11572 t11544)
(.stop 23 t11573 t11544)))
(.left true 4695766601562500000000000000
(.left false 312500000000000000000000000
(.stop 23 t11574 t11544)
(.stop 23 t11575 t11544))
(.left false 312500000000000000000000000
(.stop 23 t11576 t11544)
(.stop 23 t11577 t11544))))
(.left true 4401191406250000000000000000
(.left false 437500000000000000000000000
(.left true 4116274414062500000000000000
(.stop 23 t11279 t11544)
(.stop 23 t11280 t11544))
(.left true 4116274414062500000000000000
(.stop 23 t11281 t11544)
(.stop 23 t11282 t11544)))
(.left false 437500000000000000000000000
(.left true 4695766601562500000000000000
(.stop 23 t11283 t11544)
(.stop 23 t11284 t11544))
(.left true 4695766601562500000000000000
(.stop 23 t11285 t11544)
(.stop 23 t11286 t11544)))))))))
(.left true 1291250000000000000000000000
(.left false 750000000000000000000000000
(.left true 364062500000000000000000000
(.right false 265000000000000000000000000
(.right false 132500000000000000000000000
(.stop 47 t11578 t11213)
(.left true 132265625000000000000000000
(.stop 47 t11287 t11214)
(.left false 625000000000000000000000000
(.stop 47 t11289 t11214)
(.stop 47 t11290 t11214))))
(.right false 397500000000000000000000000
(.left true 132265625000000000000000000
(.stop 47 t11287 t11215)
(.left false 625000000000000000000000000
(.stop 47 t11289 t11215)
(.stop 47 t11290 t11215)))
(.left true 132265625000000000000000000
(.stop 47 t11287 t11216)
(.left false 625000000000000000000000000
(.stop 47 t11289 t11216)
(.stop 47 t11290 t11216)))))
(.left true 750390625000000000000000000
(.right false 265000000000000000000000000
(.left false 625000000000000000000000000
(.stop 47 t11291 t11542)
(.stop 47 t11292 t11542))
(.left false 625000000000000000000000000
(.stop 47 t11291 t11543)
(.right false 397500000000000000000000000
(.stop 47 t11292 t11215)
(.stop 47 t11292 t11216))))
(.left false 625000000000000000000000000
(.right false 265000000000000000000000000
(.stop 47 t11293 t11542)
(.stop 47 t11293 t11543))
(.right false 265000000000000000000000000
(.stop 47 t11579 t11542)
(.stop 47 t11579 t11543)))))
(.left true 364062500000000000000000000
(.right false 265000000000000000000000000
(.right false 132500000000000000000000000
(.stop 47 t11296 t11213)
(.right false 198750000000000000000000000
(.stop 47 t11296 t11580)
(.stop 47 t11296 t11581)))
(.right false 397500000000000000000000000
(.left true 132265625000000000000000000
(.stop 47 t11299 t11215)
(.stop 47 t11300 t11215))
(.left true 132265625000000000000000000
(.stop 47 t11299 t11216)
(.stop 47 t11300 t11216))))
(.left true 750390625000000000000000000
(.right false 265000000000000000000000000
(.right false 132500000000000000000000000
(.stop 47 t11301 t11213)
(.stop 47 t11301 t11214))
(.right false 397500000000000000000000000
(.left false 875000000000000000000000000
(.stop 47 t11582 t11215)
(.stop 47 t11583 t11215))
(.left true 537910156250000000000000000
(.stop 47 t11302 t11216)
(.stop 47 t11303 t11216))))
(.right false 265000000000000000000000000
(.left false 875000000000000000000000000
(.stop 47 t11304 t11542)
(.stop 47 t11305 t11542))
(.left false 875000000000000000000000000
(.left true 1001503906250000000000000000
(.stop 31 t11584 t11543)
(.stop 31 t11585 t11543))
(.left true 1001503906250000000000000000
(.stop 31 t11586 t11543)
(.stop 31 t11587 t11543)))))))
(.left false 750000000000000000000000000
(.left true 2836562500000000000000000000
(.left true 1986640625000000000000000000
(.left false 625000000000000000000000000
(.left true 1619628906250000000000000000
(.stop 31 t11306 t11544)
(.stop 31 t11307 t11544))
(.left true 1619628906250000000000000000
(.stop 31 t11308 t11544)
(.stop 31 t11309 t11544)))
(.left false 625000000000000000000000000
(.left true 2392285156250000000000000000
(.stop 47 t11310 t11544)
(.left false 562500000000000000000000000
(.left true 2609594726562500000000000000
(.stop 23 t11588 t11544)
(.stop 31 t11589 t11544))
(.left true 2609594726562500000000000000
(.stop 31 t11590 t11544)
(.stop 31 t11591 t11544))))
(.left true 2392285156250000000000000000
(.left false 687500000000000000000000000
(.stop 31 t11592 t11544)
(.stop 31 t11593 t11544))
(.left false 687500000000000000000000000
(.left true 2609594726562500000000000000
(.stop 31 t11594 t11544)
(.stop 31 t11595 t11544))
(.left true 2609594726562500000000000000
(.stop 31 t11315 t11544)
(.stop 31 t11316 t11544))))))
(.left true 3841015625000000000000000000
(.left false 625000000000000000000000000
(.left true 3319472656250000000000000000
(.left false 562500000000000000000000000
(.left true 3073188476562500000000000000
(.stop 31 t11317 t11544)
(.stop 31 t11318 t11544))
(.left true 3073188476562500000000000000
(.stop 31 t11319 t11544)
(.right false 265000000000000000000000000
(.stop 31 t11320 t11542)
(.stop 23 t11320 t11543))))
(.left false 562500000000000000000000000
(.left true 3575415039062500000000000000
(.right false 265000000000000000000000000
(.stop 23 t11321 t11542)
(.stop 23 t11321 t11543))
(.right false 265000000000000000000000000
(.stop 23 t11322 t11542)
(.stop 23 t11322 t11543)))
(.left true 3575415039062500000000000000
(.right false 265000000000000000000000000
(.stop 31 t11323 t11542)
(.stop 23 t11323 t11543))
(.right false 265000000000000000000000000
(.stop 31 t11324 t11542)
(.stop 23 t11324 t11543)))))
(.left true 3319472656250000000000000000
(.left false 687500000000000000000000000
(.left true 3073188476562500000000000000
(.stop 47 t11325 t11544)
(.right false 265000000000000000000000000
(.stop 31 t11326 t11542)
(.stop 31 t11326 t11543)))
(.left true 3073188476562500000000000000
(.right false 265000000000000000000000000
(.stop 31 t11327 t11542)
(.stop 31 t11327 t11543))
(.right false 265000000000000000000000000
(.stop 47 t11596 t11542)
(.stop 31 t11596 t11543))))
(.left false 687500000000000000000000000
(.left true 3575415039062500000000000000
(.right false 265000000000000000000000000
(.stop 47 t11597 t11542)
(.stop 31 t11597 t11543))
(.right false 265000000000000000000000000
(.left false 656250000000000000000000000
(.stop 23 t11332 t11542)
(.stop 31 t11333 t11542))
(.stop 31 t11598 t11543)))
(.left true 3575415039062500000000000000
(.right false 265000000000000000000000000
(.left false 718750000000000000000000000
(.stop 31 t11334 t11542)
(.stop 31 t11335 t11542))
(.stop 31 t11599 t11543))
(.right false 265000000000000000000000000
(.left false 718750000000000000000000000
(.stop 31 t11336 t11542)
(.stop 31 t11600 t11542))
(.left false 718750000000000000000000000
(.stop 23 t11336 t11543)
(.stop 23 t11600 t11543)))))))
(.left false 625000000000000000000000000
(.left true 4401191406250000000000000000
(.left false 562500000000000000000000000
(.left true 4116274414062500000000000000
(.right false 265000000000000000000000000
(.stop 23 t11339 t11542)
(.stop 23 t11339 t11543))
(.right false 265000000000000000000000000
(.stop 23 t11340 t11542)
(.stop 23 t11340 t11543)))
(.left true 4116274414062500000000000000
(.right false 265000000000000000000000000
(.stop 31 t11601 t11542)
(.stop 23 t11601 t11543))
(.right false 265000000000000000000000000
(.stop 23 t11343 t11542)
(.stop 23 t11343 t11543))))
(.left false 562500000000000000000000000
(.left true 4695766601562500000000000000
(.stop 23 t11344 t11544)
(.stop 23 t11345 t11544))
(.left true 4695766601562500000000000000
(.right false 265000000000000000000000000
(.stop 23 t11346 t11542)
(.stop 23 t11346 t11543))
(.stop 23 t11347 t11544))))
(.left true 4401191406250000000000000000
(.left false 687500000000000000000000000
(.left true 4116274414062500000000000000
(.right false 265000000000000000000000000
(.left false 656250000000000000000000000
(.stop 23 t11348 t11542)
(.stop 23 t11349 t11542))
(.stop 31 t11602 t11543))
(.right false 265000000000000000000000000
(.left false 656250000000000000000000000
(.stop 23 t11350 t11542)
(.stop 23 t11351 t11542))
(.stop 23 t11603 t11543)))
(.left true 4116274414062500000000000000
(.right false 265000000000000000000000000
(.left false 718750000000000000000000000
(.stop 31 t11604 t11542)
(.left true 3977437744140625000000000000
(.stop 23 t11354 t11542)
(.stop 23 t11355 t11542)))
(.left false 718750000000000000000000000
(.stop 23 t11604 t11543)
(.stop 23 t11605 t11543)))
(.left false 718750000000000000000000000
(.right false 265000000000000000000000000
(.stop 23 t11356 t11542)
(.stop 23 t11356 t11543))
(.right false 265000000000000000000000000
(.stop 31 t11606 t11542)
(.stop 23 t11606 t11543)))))
(.left false 687500000000000000000000000
(.left true 4695766601562500000000000000
(.left false 656250000000000000000000000
(.stop 23 t11359 t11544)
(.stop 31 t11360 t11544))
(.left false 656250000000000000000000000
(.stop 23 t11607 t11544)
(.stop 23 t11608 t11544)))
(.left true 4695766601562500000000000000
(.left false 718750000000000000000000000
(.right false 265000000000000000000000000
(.stop 23 t11362 t11542)
(.stop 23 t11362 t11543))
(.left true 4547271728515625000000000000
(.stop 23 t11609 t11544)
(.stop 23 t11610 t11544)))
(.left false 718750000000000000000000000
(.stop 23 t11364 t11544)
(.stop 31 t11365 t11544))))))))
(.left true 2836562500000000000000000000
(.left true 1986640625000000000000000000
(.left false 875000000000000000000000000
(.left true 1619628906250000000000000000
(.stop 31 t11366 t11544)
(.stop 47 t11367 t11544))
(.left true 1619628906250000000000000000
(.stop 47 t11368 t11544)
(.right false 265000000000000000000000000
(.stop 47 t11369 t11542)
(.stop 47 t11369 t11543))))
(.left false 875000000000000000000000000
(.left true 2392285156250000000000000000
(.left false 812500000000000000000000000
(.stop 47 t11370 t11544)
(.stop 47 t11371 t11544))
(.left false 812500000000000000000000000
(.left true 2609594726562500000000000000
(.stop 31 t11372 t11544)
(.stop 47 t11373 t11544))
(.left true 2609594726562500000000000000
(.stop 31 t11374 t11544)
(.stop 47 t11375 t11544))))
(.left true 2392285156250000000000000000
(.right false 265000000000000000000000000
(.left false 937500000000000000000000000
(.stop 31 t11376 t11542)
(.stop 47 t11377 t11542))
(.left false 937500000000000000000000000
(.stop 31 t11376 t11543)
(.stop 47 t11377 t11543)))
(.left false 937500000000000000000000000
(.left true 2609594726562500000000000000
(.stop 31 t11378 t11544)
(.right false 265000000000000000000000000
(.stop 31 t11379 t11542)
(.stop 31 t11379 t11543)))
(.left true 2609594726562500000000000000
(.stop 47 t11380 t11544)
(.right false 265000000000000000000000000
(.stop 31 t11381 t11542)
(.stop 31 t11381 t11543)))))))
(.left true 3841015625000000000000000000
(.left false 875000000000000000000000000
(.left true 3319472656250000000000000000
(.left false 812500000000000000000000000
(.left true 3073188476562500000000000000
(.right false 265000000000000000000000000
(.stop 31 t11382 t11542)
(.stop 31 t11382 t11543))
(.right false 265000000000000000000000000
(.left false 781250000000000000000000000
(.stop 31 t11383 t11542)
(.stop 31 t11384 t11542))
(.stop 47 t11611 t11543)))
(.left true 3073188476562500000000000000
(.right false 265000000000000000000000000
(.stop 47 t11385 t11542)
(.stop 31 t11385 t11543))
(.right false 265000000000000000000000000
(.left false 843750000000000000000000000
(.stop 47 t11386 t11542)
(.stop 47 t11612 t11542))
(.left false 843750000000000000000000000
(.stop 31 t11386 t11543)
(.stop 31 t11612 t11543)))))
(.left false 812500000000000000000000000
(.left true 3575415039062500000000000000
(.right false 265000000000000000000000000
(.left false 781250000000000000000000000
(.stop 47 t11613 t11542)
(.left true 3446236572265625000000000000
(.stop 31 t11391 t11542)
(.stop 31 t11392 t11542)))
(.left false 781250000000000000000000000
(.stop 31 t11613 t11543)
(.stop 31 t11614 t11543)))
(.right false 265000000000000000000000000
(.left false 781250000000000000000000000
(.left true 3707008056640625000000000000
(.stop 31 t11393 t11542)
(.stop 31 t11394 t11542))
(.left true 3707008056640625000000000000
(.stop 31 t11395 t11542)
(.stop 31 t11396 t11542)))
(.left false 781250000000000000000000000
(.stop 31 t11615 t11543)
(.stop 31 t11616 t11543))))
(.left true 3575415039062500000000000000
(.right false 265000000000000000000000000
(.left false 843750000000000000000000000
(.left true 3446236572265625000000000000
(.stop 31 t11397 t11542)
(.stop 31 t11398 t11542))
(.left true 3446236572265625000000000000
(.stop 31 t11399 t11542)
(.stop 31 t11400 t11542)))
(.left false 843750000000000000000000000
(.stop 31 t11617 t11543)
(.stop 47 t11618 t11543)))
(.left false 843750000000000000000000000
(.right false 265000000000000000000000000
(.left true 3707008056640625000000000000
(.stop 31 t11401 t11542)
(.stop 31 t11402 t11542))
(.stop 47 t11619 t11543))
(.right false 265000000000000000000000000
(.left true 3707008056640625000000000000
(.stop 47 t11403 t11542)
(.stop 47 t11404 t11542))
(.left true 3707008056640625000000000000
(.stop 31 t11403 t11543)
(.stop 31 t11404 t11543)))))))
(.left true 3319472656250000000000000000
(.left false 937500000000000000000000000
(.left true 3073188476562500000000000000
(.right false 265000000000000000000000000
(.stop 47 t11620 t11542)
(.stop 47 t11620 t11543))
(.right false 265000000000000000000000000
(.left false 906250000000000000000000000
(.stop 47 t11621 t11542)
(.left true 3195123291015625000000000000
(.stop 31 t11409 t11542)
(.stop 31 t11410 t11542)))
(.left false 906250000000000000000000000
(.stop 31 t11621 t11543)
(.stop 47 t11622 t11543))))
(.left true 3073188476562500000000000000
(.right false 265000000000000000000000000
(.left false 968750000000000000000000000
(.stop 31 t11411 t11542)
(.stop 47 t11412 t11542))
(.stop 63 t11623 t11543))
(.right false 265000000000000000000000000
(.left false 968750000000000000000000000
(.left true 3195123291015625000000000000
(.stop 31 t11413 t11542)
(.stop 31 t11414 t11542))
(.left true 3195123291015625000000000000
(.stop 31 t11415 t11542)
(.stop 47 t11416 t11542)))
(.left false 968750000000000000000000000
(.stop 47 t11624 t11543)
(.stop 47 t11625 t11543)))))
(.left false 937500000000000000000000000
(.left true 3575415039062500000000000000
(.right false 265000000000000000000000000
(.left false 906250000000000000000000000
(.left true 3446236572265625000000000000
(.stop 31 t11417 t11542)
(.stop 47 t11418 t11542))
(.left true 3446236572265625000000000000
(.stop 47 t11419 t11542)
(.left false 921875000000000000000000000
(.stop 47 t11626 t11542)
(.stop 47 t11627 t11542))))
(.left false 906250000000000000000000000
(.left true 3446236572265625000000000000
(.stop 31 t11417 t11543)
(.stop 31 t11418 t11543))
(.left true 3446236572265625000000000000
(.stop 31 t11419 t11543)
(.stop 31 t11420 t11543))))
(.left false 906250000000000000000000000
(.right false 265000000000000000000000000
(.left true 3707008056640625000000000000
(.left false 890625000000000000000000000
(.stop 31 t11628 t11542)
(.stop 47 t11629 t11542))
(.left false 890625000000000000000000000
(.stop 31 t11423 t11542)
(.stop 47 t11424 t11542)))
(.left true 3707008056640625000000000000
(.stop 31 t11421 t11543)
(.stop 31 t11422 t11543)))
(.right false 265000000000000000000000000
(.left true 3707008056640625000000000000
(.left false 921875000000000000000000000
(.stop 47 t11425 t11542)
(.stop 47 t11426 t11542))
(.left false 921875000000000000000000000
(.stop 47 t11427 t11542)
(.left true 3773710021972656250000000000
(.stop 47 t11630 t11542)
(.stop 47 t11631 t11542))))
(.left true 3707008056640625000000000000
(.stop 31 t11632 t11543)
(.stop 31 t11633 t11543)))))
(.left true 3575415039062500000000000000
(.left false 968750000000000000000000000
(.right false 265000000000000000000000000
(.left true 3446236572265625000000000000
(.stop 47 t11429 t11542)
(.left false 953125000000000000000000000
(.stop 47 t11634 t11542)
(.stop 47 t11635 t11542)))
(.left true 3446236572265625000000000000
(.stop 31 t11429 t11543)
(.stop 31 t11430 t11543)))
(.right false 265000000000000000000000000
(.left true 3446236572265625000000000000
(.stop 63 t11431 t11542)
(.left false 984375000000000000000000000
(.stop 47 t11432 t11542)
(.stop 63 t11433 t11542)))
(.left true 3446236572265625000000000000
(.stop 31 t11431 t11543)
(.stop 47 t11636 t11543))))
(.left false 968750000000000000000000000
(.right false 265000000000000000000000000
(.left true 3707008056640625000000000000
(.left false 953125000000000000000000000
(.left true 3640909729003906250000000000
(.stop 47 t11637 t11542)
(.stop 47 t11638 t11542))
(.left true 3640909729003906250000000000
(.stop 47 t11639 t11542)
(.stop 47 t11640 t11542)))
(.left false 953125000000000000000000000
(.left true 3773710021972656250000000000
(.stop 47 t11641 t11542)
(.stop 47 t11642 t11542))
(.left true 3773710021972656250000000000
(.stop 47 t11438 t11542)
(.stop 47 t11439 t11542))))
(.left true 3707008056640625000000000000
(.stop 47 t11643 t11543)
(.stop 47 t11644 t11543)))
(.right false 265000000000000000000000000
(.left true 3707008056640625000000000000
(.left false 984375000000000000000000000
(.left true 3640909729003906250000000000
(.stop 47 t11645 t11542)
(.stop 47 t11646 t11542))
(.left true 3640909729003906250000000000
(.stop 47 t11442 t11542)
(.stop 47 t11443 t11542)))
(.left false 984375000000000000000000000
(.left true 3773710021972656250000000000
(.stop 63 t11444 t11542)
(.right false 132500000000000000000000000
(.stop 47 t11445 t11213)
(.stop 31 t11445 t11214)))
(.left true 3773710021972656250000000000
(.right false 132500000000000000000000000
(.stop 47 t11446 t11213)
(.stop 31 t11446 t11214))
(.right false 132500000000000000000000000
(.stop 47 t11447 t11213)
(.stop 31 t11447 t11214)))))
(.left true 3707008056640625000000000000
(.stop 47 t11647 t11543)
(.stop 63 t11648 t11543))))))))
(.left false 875000000000000000000000000
(.left true 4401191406250000000000000000
(.left false 812500000000000000000000000
(.left true 4116274414062500000000000000
(.left false 781250000000000000000000000
(.right false 265000000000000000000000000
(.left true 3977437744140625000000000000
(.stop 31 t11448 t11542)
(.stop 23 t11449 t11542))
(.stop 31 t11649 t11543))
(.right false 265000000000000000000000000
(.left true 3977437744140625000000000000
(.stop 31 t11450 t11542)
(.stop 31 t11451 t11542))
(.stop 31 t11650 t11543)))
(.left false 781250000000000000000000000
(.right false 265000000000000000000000000
(.left true 4257525634765625000000000000
(.stop 23 t11452 t11542)
(.stop 23 t11453 t11542))
(.stop 23 t11651 t11543))
(.right false 265000000000000000000000000
(.left true 4257525634765625000000000000
(.stop 23 t11454 t11542)
(.stop 23 t11455 t11542))
(.stop 31 t11652 t11543))))
(.left true 4116274414062500000000000000
(.left false 843750000000000000000000000
(.right false 265000000000000000000000000
(.left true 3977437744140625000000000000
(.stop 31 t11456 t11542)
(.stop 31 t11457 t11542))
(.left true 3977437744140625000000000000
(.stop 23 t11456 t11543)
(.stop 23 t11457 t11543)))
(.right false 265000000000000000000000000
(.left true 3977437744140625000000000000
(.left false 859375000000000000000000000
(.stop 31 t11653 t11542)
(.stop 31 t11654 t11542))
(.left false 859375000000000000000000000
(.stop 31 t11655 t11542)
(.stop 31 t11656 t11542)))
(.left true 3977437744140625000000000000
(.stop 31 t11458 t11543)
(.stop 23 t11459 t11543))))
(.left false 843750000000000000000000000
(.left true 4257525634765625000000000000
(.right false 265000000000000000000000000
(.stop 31 t11460 t11542)
(.stop 23 t11460 t11543))
(.right false 265000000000000000000000000
(.stop 23 t11461 t11542)
(.stop 23 t11461 t11543)))
(.left true 4257525634765625000000000000
(.right false 265000000000000000000000000
(.stop 31 t11462 t11542)
(.stop 23 t11462 t11543))
(.right false 265000000000000000000000000
(.stop 31 t11463 t11542)
(.stop 23 t11463 t11543))))))
(.left false 812500000000000000000000000
(.left true 4695766601562500000000000000
(.left false 781250000000000000000000000
(.left true 4547271728515625000000000000
(.stop 31 t11657 t11544)
(.stop 23 t11658 t11544))
(.left true 4547271728515625000000000000
(.right false 265000000000000000000000000
(.stop 23 t11465 t11542)
(.stop 23 t11465 t11543))
(.stop 23 t11466 t11544)))
(.left false 781250000000000000000000000
(.left true 4846676025390625000000000000
(.stop 23 t11659 t11544)
(.stop 23 t11660 t11544))
(.left true 4846676025390625000000000000
(.stop 23 t11661 t11544)
(.stop 23 t11662 t11544))))
(.left true 4695766601562500000000000000
(.left false 843750000000000000000000000
(.left true 4547271728515625000000000000
(.right false 265000000000000000000000000
(.stop 23 t11469 t11542)
(.stop 23 t11469 t11543))
(.stop 31 t11470 t11544))
(.left true 4547271728515625000000000000
(.right false 265000000000000000000000000
(.stop 23 t11471 t11542)
(.stop 23 t11471 t11543))
(.right false 265000000000000000000000000
(.stop 23 t11472 t11542)
(.stop 23 t11472 t11543))))
(.left false 843750000000000000000000000
(.left true 4846676025390625000000000000
(.stop 23 t11663 t11544)
(.stop 23 t11664 t11544))
(.left true 4846676025390625000000000000
(.stop 31 t11474 t11544)
(.stop 23 t11475 t11544))))))
(.left true 4401191406250000000000000000
(.left false 937500000000000000000000000
(.left true 4116274414062500000000000000
(.left false 906250000000000000000000000
(.right false 265000000000000000000000000
(.left true 3977437744140625000000000000
(.left false 890625000000000000000000000
(.stop 31 t11476 t11542)
(.stop 47 t11477 t11542))
(.left false 890625000000000000000000000
(.stop 31 t11478 t11542)
(.stop 47 t11479 t11542)))
(.left true 3977437744140625000000000000
(.stop 31 t11665 t11543)
(.stop 31 t11666 t11543)))
(.right false 265000000000000000000000000
(.left true 3977437744140625000000000000
(.left false 921875000000000000000000000
(.stop 47 t11480 t11542)
(.left true 3908924865722656250000000000
(.stop 31 t11667 t11542)
(.stop 31 t11668 t11542)))
(.left false 921875000000000000000000000
(.stop 47 t11482 t11542)
(.left true 4046554260253906250000000000
(.stop 31 t11669 t11542)
(.stop 31 t11670 t11542))))
(.left true 3977437744140625000000000000
(.stop 31 t11671 t11543)
(.stop 31 t11672 t11543))))
(.left false 906250000000000000000000000
(.left true 4257525634765625000000000000
(.right false 265000000000000000000000000
(.left false 890625000000000000000000000
(.stop 31 t11673 t11542)
(.stop 31 t11674 t11542))
(.stop 23 t11484 t11543))
(.right false 265000000000000000000000000
(.stop 47 t11485 t11542)
(.stop 23 t11485 t11543)))
(.left true 4257525634765625000000000000
(.right false 265000000000000000000000000
(.left false 921875000000000000000000000
(.stop 31 t11486 t11542)
(.stop 47 t11487 t11542))
(.stop 31 t11675 t11543))
(.right false 265000000000000000000000000
(.left false 921875000000000000000000000
(.stop 31 t11488 t11542)
(.stop 31 t11489 t11542))
(.stop 23 t11676 t11543)))))
(.left true 4116274414062500000000000000
(.left false 968750000000000000000000000
(.right false 265000000000000000000000000
(.left true 3977437744140625000000000000
(.left false 953125000000000000000000000
(.left true 3908924865722656250000000000
(.stop 47 t11677 t11542)
(.stop 47 t11678 t11542))
(.left true 3908924865722656250000000000
(.stop 47 t11491 t11542)
(.stop 47 t11492 t11542)))
(.left false 953125000000000000000000000
(.left true 4046554260253906250000000000
(.stop 47 t11496 t11542)
(.stop 31 t11497 t11542))
(.left true 4046554260253906250000000000
(.stop 47 t11494 t11542)
(.stop 47 t11495 t11542))))
(.left true 3977437744140625000000000000
(.stop 47 t11679 t11543)
(.stop 47 t11680 t11543)))
(.left true 3977437744140625000000000000
(.right false 265000000000000000000000000
(.left false 984375000000000000000000000
(.left true 3908924865722656250000000000
(.right false 132500000000000000000000000
(.stop 47 t11498 t11213)
(.stop 31 t11498 t11214))
(.right false 132500000000000000000000000
(.stop 47 t11499 t11213)
(.stop 31 t11499 t11214)))
(.left true 3908924865722656250000000000
(.right false 132500000000000000000000000
(.stop 47 t11500 t11213)
(.stop 31 t11500 t11214))
(.right false 132500000000000000000000000
(.stop 47 t11501 t11213)
(.stop 31 t11501 t11214))))
(.left false 984375000000000000000000000
(.stop 31 t11681 t11543)
(.stop 31 t11682 t11543)))
(.right false 265000000000000000000000000
(.left false 984375000000000000000000000
(.left true 4046554260253906250000000000
(.right false 132500000000000000000000000
(.stop 47 t11502 t11213)
(.stop 31 t11502 t11214))
(.stop 63 t11503 t11542))
(.left true 4046554260253906250000000000
(.right false 132500000000000000000000000
(.stop 47 t11504 t11213)
(.stop 31 t11504 t11214))
(.right false 132500000000000000000000000
(.stop 47 t11505 t11213)
(.stop 31 t11505 t11214))))
(.left false 984375000000000000000000000
(.stop 31 t11683 t11543)
(.stop 31 t11684 t11543)))))
(.left false 968750000000000000000000000
(.left true 4257525634765625000000000000
(.right false 265000000000000000000000000
(.left false 953125000000000000000000000
(.left true 4186598205566406250000000000
(.stop 31 t11685 t11542)
(.stop 31 t11686 t11542))
(.left true 4186598205566406250000000000
(.stop 47 t11508 t11542)
(.stop 31 t11509 t11542)))
(.stop 31 t11687 t11543))
(.right false 265000000000000000000000000
(.left false 953125000000000000000000000
(.stop 47 t11510 t11542)
(.stop 63 t11511 t11542))
(.stop 31 t11688 t11543)))
(.left true 4257525634765625000000000000
(.right false 265000000000000000000000000
(.left false 984375000000000000000000000
(.left true 4186598205566406250000000000
(.stop 47 t11512 t11542)
(.stop 47 t11513 t11542))
(.left true 4186598205566406250000000000
(.right false 132500000000000000000000000
(.stop 47 t11514 t11213)
(.stop 31 t11514 t11214))
(.stop 47 t11515 t11542)))
(.stop 63 t11689 t11543))
(.right false 265000000000000000000000000
(.left false 984375000000000000000000000
(.left true 4329056701660156250000000000
(.stop 31 t11690 t11542)
(.stop 31 t11691 t11542))
(.left true 4329056701660156250000000000
(.stop 31 t11518 t11542)
(.stop 31 t11519 t11542)))
(.stop 31 t11692 t11543))))))
(.left false 937500000000000000000000000
(.left true 4695766601562500000000000000
(.left false 906250000000000000000000000
(.left true 4547271728515625000000000000
(.right false 265000000000000000000000000
(.stop 31 t11520 t11542)
(.stop 23 t11520 t11543))
(.right false 265000000000000000000000000
(.stop 23 t11521 t11542)
(.stop 23 t11521 t11543)))
(.left true 4547271728515625000000000000
(.right false 265000000000000000000000000
(.stop 47 t11693 t11542)
(.stop 23 t11693 t11543))
(.right false 265000000000000000000000000
(.stop 31 t11524 t11542)
(.stop 23 t11524 t11543))))
(.left false 906250000000000000000000000
(.left true 4846676025390625000000000000
(.right false 265000000000000000000000000
(.stop 23 t11525 t11542)
(.stop 23 t11525 t11543))
(.stop 23 t11526 t11544))
(.left true 4846676025390625000000000000
(.right false 265000000000000000000000000
(.stop 23 t11527 t11542)
(.stop 23 t11527 t11543))
(.stop 47 t11528 t11544))))
(.left true 4695766601562500000000000000
(.left false 968750000000000000000000000
(.left true 4547271728515625000000000000
(.right false 265000000000000000000000000
(.left false 953125000000000000000000000
(.stop 31 t11529 t11542)
(.stop 31 t11530 t11542))
(.stop 23 t11694 t11543))
(.right false 265000000000000000000000000
(.stop 47 t11695 t11542)
(.stop 23 t11695 t11543)))
(.left true 4547271728515625000000000000
(.right false 265000000000000000000000000
(.left false 984375000000000000000000000
(.stop 31 t11533 t11542)
(.stop 47 t11534 t11542))
(.stop 31 t11696 t11543))
(.right false 265000000000000000000000000
(.left false 984375000000000000000000000
(.stop 31 t11535 t11542)
(.stop 31 t11536 t11542))
(.stop 23 t11697 t11543))))
(.left false 968750000000000000000000000
(.left true 4846676025390625000000000000
(.right false 265000000000000000000000000
(.stop 23 t11537 t11542)
(.stop 23 t11537 t11543))
(.right false 265000000000000000000000000
(.stop 23 t11538 t11542)
(.stop 23 t11538 t11543)))
(.left true 4846676025390625000000000000
(.right false 265000000000000000000000000
(.stop 31 t11698 t11542)
(.stop 23 t11698 t11543))
(.right false 265000000000000000000000000
(.stop 23 t11541 t11542)
(.stop 23 t11541 t11543)))))))))))))

theorem tree00_ok : Route.test 92 359 47538083451067 tree00 x0 y0 = true := by
  decide +kernel

theorem proved (h : row ∈ pairs) : Packed.Proved (valid_wide row.band) (valid_narrow row.band)
    (pairForm row h) 92 359 row.intermediate := by
  intro i j hi hj
  cases i <;> cases j
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y0_ok tree00_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y1_ok tree01_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y0_ok tree10_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y1_ok tree11_ok

end Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R026
