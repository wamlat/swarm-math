import Subthree.CheckedTree
import Subthree.Sides.Part207
import Subthree.Sides.Part208
import Subthree.Sides.Part209
import Subthree.Sides.Part210
import Subthree.Sides.Part211
import Subthree.Sides.Part212
import Subthree.Sides.Part213
import Subthree.Sides.Part214
import Subthree.Sides.Part215
import Subthree.Sides.Part216
import Subthree.Sides.Part217
import Subthree.Sides.Part218
import Subthree.Sides.Part219
import Subthree.Sides.Part220

/-! All 4950 leaves for one intermediate bound. -/
noncomputable section
namespace Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R034
open Curve Tables Kernel

set_option maxHeartbeats 1500000000
set_option maxRecDepth 100000

def row : PairRow := ⟨.b2,15,13,-3,89885297,63251163797886⟩
theorem member : row ∈ pairs := by decide +kernel
def gx : Grid := ⟨300,92,0,30⟩
def gy : Grid := ⟨260,92,0,0⟩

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

def t16206 : Card gx false := ⟨Group207.side16206,Group207.side16206_sound⟩
def t16207 : Card gy true := ⟨Group207.side16207,Group207.side16207_sound⟩
def t16208 : Card gx false := ⟨Group207.side16208,Group207.side16208_sound⟩
def t16209 : Card gy true := ⟨Group207.side16209,Group207.side16209_sound⟩
def t16210 : Card gx false := ⟨Group207.side16210,Group207.side16210_sound⟩
def t16211 : Card gy true := ⟨Group207.side16211,Group207.side16211_sound⟩
def t16212 : Card gy true := ⟨Group207.side16212,Group207.side16212_sound⟩
def t16213 : Card gx false := ⟨Group207.side16213,Group207.side16213_sound⟩
def t16214 : Card gx false := ⟨Group207.side16214,Group207.side16214_sound⟩
def t16215 : Card gx false := ⟨Group207.side16215,Group207.side16215_sound⟩
def t16216 : Card gx false := ⟨Group207.side16216,Group207.side16216_sound⟩
def t16217 : Card gy true := ⟨Group207.side16217,Group207.side16217_sound⟩
def t16218 : Card gy true := ⟨Group207.side16218,Group207.side16218_sound⟩
def t16219 : Card gy true := ⟨Group207.side16219,Group207.side16219_sound⟩
def t16220 : Card gy true := ⟨Group207.side16220,Group207.side16220_sound⟩
def t16221 : Card gy true := ⟨Group207.side16221,Group207.side16221_sound⟩
def t16222 : Card gy true := ⟨Group207.side16222,Group207.side16222_sound⟩
def t16223 : Card gx false := ⟨Group207.side16223,Group207.side16223_sound⟩
def t16224 : Card gx false := ⟨Group207.side16224,Group207.side16224_sound⟩
def t16225 : Card gy true := ⟨Group208.side16225,Group208.side16225_sound⟩
def t16226 : Card gy true := ⟨Group208.side16226,Group208.side16226_sound⟩
def t16227 : Card gx false := ⟨Group208.side16227,Group208.side16227_sound⟩
def t16228 : Card gx false := ⟨Group208.side16228,Group208.side16228_sound⟩
def t16229 : Card gx false := ⟨Group208.side16229,Group208.side16229_sound⟩
def t16230 : Card gx false := ⟨Group208.side16230,Group208.side16230_sound⟩
def t16231 : Card gy true := ⟨Group208.side16231,Group208.side16231_sound⟩
def t16232 : Card gy true := ⟨Group208.side16232,Group208.side16232_sound⟩
def t16233 : Card gx false := ⟨Group208.side16233,Group208.side16233_sound⟩
def t16234 : Card gx false := ⟨Group208.side16234,Group208.side16234_sound⟩
def t16235 : Card gx false := ⟨Group208.side16235,Group208.side16235_sound⟩
def t16236 : Card gy true := ⟨Group208.side16236,Group208.side16236_sound⟩
def t16237 : Card gy true := ⟨Group208.side16237,Group208.side16237_sound⟩
def t16238 : Card gx false := ⟨Group208.side16238,Group208.side16238_sound⟩
def t16239 : Card gx false := ⟨Group208.side16239,Group208.side16239_sound⟩
def t16240 : Card gx false := ⟨Group208.side16240,Group208.side16240_sound⟩
def t16241 : Card gx false := ⟨Group208.side16241,Group208.side16241_sound⟩
def t16242 : Card gx false := ⟨Group208.side16242,Group208.side16242_sound⟩
def t16243 : Card gx false := ⟨Group208.side16243,Group208.side16243_sound⟩
def t16244 : Card gy true := ⟨Group208.side16244,Group208.side16244_sound⟩
def t16245 : Card gy true := ⟨Group208.side16245,Group208.side16245_sound⟩
def t16246 : Card gx false := ⟨Group208.side16246,Group208.side16246_sound⟩
def t16247 : Card gx false := ⟨Group208.side16247,Group208.side16247_sound⟩
def t16248 : Card gx false := ⟨Group208.side16248,Group208.side16248_sound⟩
def t16249 : Card gx false := ⟨Group208.side16249,Group208.side16249_sound⟩
def t16250 : Card gx false := ⟨Group208.side16250,Group208.side16250_sound⟩
def t16251 : Card gx false := ⟨Group208.side16251,Group208.side16251_sound⟩
def t16252 : Card gy true := ⟨Group208.side16252,Group208.side16252_sound⟩
def t16253 : Card gy true := ⟨Group208.side16253,Group208.side16253_sound⟩
def t16254 : Card gy true := ⟨Group208.side16254,Group208.side16254_sound⟩
def t16255 : Card gy true := ⟨Group208.side16255,Group208.side16255_sound⟩
def t16256 : Card gx false := ⟨Group208.side16256,Group208.side16256_sound⟩
def t16257 : Card gy true := ⟨Group208.side16257,Group208.side16257_sound⟩
def t16258 : Card gy true := ⟨Group208.side16258,Group208.side16258_sound⟩
def t16259 : Card gx false := ⟨Group208.side16259,Group208.side16259_sound⟩
def t16260 : Card gy true := ⟨Group208.side16260,Group208.side16260_sound⟩
def t16261 : Card gy true := ⟨Group208.side16261,Group208.side16261_sound⟩
def t16262 : Card gy true := ⟨Group208.side16262,Group208.side16262_sound⟩
def t16263 : Card gx false := ⟨Group208.side16263,Group208.side16263_sound⟩
def t16264 : Card gy true := ⟨Group208.side16264,Group208.side16264_sound⟩
def t16265 : Card gx false := ⟨Group208.side16265,Group208.side16265_sound⟩
def t16266 : Card gy true := ⟨Group208.side16266,Group208.side16266_sound⟩
def t16267 : Card gy true := ⟨Group208.side16267,Group208.side16267_sound⟩
def t16268 : Card gx false := ⟨Group208.side16268,Group208.side16268_sound⟩
def t16269 : Card gx false := ⟨Group208.side16269,Group208.side16269_sound⟩
def t16270 : Card gy true := ⟨Group208.side16270,Group208.side16270_sound⟩
def t16271 : Card gy true := ⟨Group208.side16271,Group208.side16271_sound⟩
def t16272 : Card gy true := ⟨Group208.side16272,Group208.side16272_sound⟩
def t16273 : Card gy true := ⟨Group208.side16273,Group208.side16273_sound⟩
def t16274 : Card gy true := ⟨Group208.side16274,Group208.side16274_sound⟩
def t16275 : Card gy true := ⟨Group208.side16275,Group208.side16275_sound⟩
def t16276 : Card gx false := ⟨Group208.side16276,Group208.side16276_sound⟩
def t16277 : Card gx false := ⟨Group208.side16277,Group208.side16277_sound⟩
def t16278 : Card gy true := ⟨Group208.side16278,Group208.side16278_sound⟩
def t16279 : Card gy true := ⟨Group208.side16279,Group208.side16279_sound⟩
def t16280 : Card gy true := ⟨Group208.side16280,Group208.side16280_sound⟩
def t16281 : Card gx false := ⟨Group208.side16281,Group208.side16281_sound⟩
def t16282 : Card gx false := ⟨Group208.side16282,Group208.side16282_sound⟩
def t16283 : Card gy true := ⟨Group208.side16283,Group208.side16283_sound⟩
def t16284 : Card gy true := ⟨Group208.side16284,Group208.side16284_sound⟩
def t16285 : Card gx false := ⟨Group208.side16285,Group208.side16285_sound⟩
def t16286 : Card gx false := ⟨Group208.side16286,Group208.side16286_sound⟩
def t16287 : Card gx false := ⟨Group208.side16287,Group208.side16287_sound⟩
def t16288 : Card gx false := ⟨Group208.side16288,Group208.side16288_sound⟩
def t16289 : Card gy true := ⟨Group208.side16289,Group208.side16289_sound⟩
def t16290 : Card gy true := ⟨Group208.side16290,Group208.side16290_sound⟩
def t16291 : Card gy true := ⟨Group209.side16291,Group209.side16291_sound⟩
def t16292 : Card gy true := ⟨Group209.side16292,Group209.side16292_sound⟩
def t16293 : Card gy true := ⟨Group209.side16293,Group209.side16293_sound⟩
def t16294 : Card gy true := ⟨Group209.side16294,Group209.side16294_sound⟩
def t16295 : Card gy true := ⟨Group209.side16295,Group209.side16295_sound⟩
def t16296 : Card gy true := ⟨Group209.side16296,Group209.side16296_sound⟩
def t16297 : Card gy true := ⟨Group209.side16297,Group209.side16297_sound⟩
def t16298 : Card gx false := ⟨Group209.side16298,Group209.side16298_sound⟩
def t16299 : Card gx false := ⟨Group209.side16299,Group209.side16299_sound⟩
def t16300 : Card gx false := ⟨Group209.side16300,Group209.side16300_sound⟩
def t16301 : Card gx false := ⟨Group209.side16301,Group209.side16301_sound⟩
def t16302 : Card gx false := ⟨Group209.side16302,Group209.side16302_sound⟩
def t16303 : Card gx false := ⟨Group209.side16303,Group209.side16303_sound⟩
def t16304 : Card gx false := ⟨Group209.side16304,Group209.side16304_sound⟩
def t16305 : Card gx false := ⟨Group209.side16305,Group209.side16305_sound⟩
def t16306 : Card gx false := ⟨Group209.side16306,Group209.side16306_sound⟩
def t16307 : Card gx false := ⟨Group209.side16307,Group209.side16307_sound⟩
def t16308 : Card gx false := ⟨Group209.side16308,Group209.side16308_sound⟩
def t16309 : Card gx false := ⟨Group209.side16309,Group209.side16309_sound⟩
def t16310 : Card gy true := ⟨Group209.side16310,Group209.side16310_sound⟩
def t16311 : Card gy true := ⟨Group209.side16311,Group209.side16311_sound⟩
def t16312 : Card gx false := ⟨Group209.side16312,Group209.side16312_sound⟩
def t16313 : Card gx false := ⟨Group209.side16313,Group209.side16313_sound⟩
def t16314 : Card gx false := ⟨Group209.side16314,Group209.side16314_sound⟩
def t16315 : Card gx false := ⟨Group209.side16315,Group209.side16315_sound⟩
def t16316 : Card gx false := ⟨Group209.side16316,Group209.side16316_sound⟩
def t16317 : Card gx false := ⟨Group209.side16317,Group209.side16317_sound⟩
def t16318 : Card gy true := ⟨Group209.side16318,Group209.side16318_sound⟩
def t16319 : Card gx false := ⟨Group209.side16319,Group209.side16319_sound⟩
def t16320 : Card gx false := ⟨Group209.side16320,Group209.side16320_sound⟩
def t16321 : Card gy true := ⟨Group209.side16321,Group209.side16321_sound⟩
def t16322 : Card gx false := ⟨Group209.side16322,Group209.side16322_sound⟩
def t16323 : Card gx false := ⟨Group209.side16323,Group209.side16323_sound⟩
def t16324 : Card gx false := ⟨Group209.side16324,Group209.side16324_sound⟩
def t16325 : Card gx false := ⟨Group209.side16325,Group209.side16325_sound⟩
def t16326 : Card gx false := ⟨Group209.side16326,Group209.side16326_sound⟩
def t16327 : Card gx false := ⟨Group209.side16327,Group209.side16327_sound⟩
def t16328 : Card gy true := ⟨Group209.side16328,Group209.side16328_sound⟩
def t16329 : Card gy true := ⟨Group209.side16329,Group209.side16329_sound⟩
def t16330 : Card gx false := ⟨Group209.side16330,Group209.side16330_sound⟩
def t16331 : Card gy true := ⟨Group209.side16331,Group209.side16331_sound⟩
def t16332 : Card gx false := ⟨Group209.side16332,Group209.side16332_sound⟩
def t16333 : Card gy true := ⟨Group209.side16333,Group209.side16333_sound⟩
def t16334 : Card gx false := ⟨Group209.side16334,Group209.side16334_sound⟩
def t16335 : Card gx false := ⟨Group209.side16335,Group209.side16335_sound⟩
def t16336 : Card gx false := ⟨Group209.side16336,Group209.side16336_sound⟩
def t16337 : Card gx false := ⟨Group209.side16337,Group209.side16337_sound⟩
def t16338 : Card gy true := ⟨Group209.side16338,Group209.side16338_sound⟩
def t16339 : Card gy true := ⟨Group209.side16339,Group209.side16339_sound⟩
def t16340 : Card gy true := ⟨Group209.side16340,Group209.side16340_sound⟩
def t16341 : Card gy true := ⟨Group209.side16341,Group209.side16341_sound⟩
def t16342 : Card gy true := ⟨Group209.side16342,Group209.side16342_sound⟩
def t16343 : Card gy true := ⟨Group209.side16343,Group209.side16343_sound⟩
def t16344 : Card gy true := ⟨Group209.side16344,Group209.side16344_sound⟩
def t16345 : Card gy true := ⟨Group209.side16345,Group209.side16345_sound⟩
def t16346 : Card gx false := ⟨Group209.side16346,Group209.side16346_sound⟩
def t16347 : Card gx false := ⟨Group210.side16347,Group210.side16347_sound⟩
def t16348 : Card gx false := ⟨Group210.side16348,Group210.side16348_sound⟩
def t16349 : Card gx false := ⟨Group210.side16349,Group210.side16349_sound⟩
def t16350 : Card gy true := ⟨Group210.side16350,Group210.side16350_sound⟩
def t16351 : Card gx false := ⟨Group210.side16351,Group210.side16351_sound⟩
def t16352 : Card gx false := ⟨Group210.side16352,Group210.side16352_sound⟩
def t16353 : Card gx false := ⟨Group210.side16353,Group210.side16353_sound⟩
def t16354 : Card gx false := ⟨Group210.side16354,Group210.side16354_sound⟩
def t16355 : Card gx false := ⟨Group210.side16355,Group210.side16355_sound⟩
def t16356 : Card gx false := ⟨Group210.side16356,Group210.side16356_sound⟩
def t16357 : Card gx false := ⟨Group210.side16357,Group210.side16357_sound⟩
def t16358 : Card gx false := ⟨Group210.side16358,Group210.side16358_sound⟩
def t16359 : Card gy true := ⟨Group210.side16359,Group210.side16359_sound⟩
def t16360 : Card gy true := ⟨Group210.side16360,Group210.side16360_sound⟩
def t16361 : Card gx false := ⟨Group210.side16361,Group210.side16361_sound⟩
def t16362 : Card gy true := ⟨Group210.side16362,Group210.side16362_sound⟩
def t16363 : Card gx false := ⟨Group210.side16363,Group210.side16363_sound⟩
def t16364 : Card gx false := ⟨Group210.side16364,Group210.side16364_sound⟩
def t16365 : Card gx false := ⟨Group210.side16365,Group210.side16365_sound⟩
def t16366 : Card gx false := ⟨Group210.side16366,Group210.side16366_sound⟩
def t16367 : Card gx false := ⟨Group210.side16367,Group210.side16367_sound⟩
def t16368 : Card gy true := ⟨Group210.side16368,Group210.side16368_sound⟩
def t16369 : Card gy true := ⟨Group210.side16369,Group210.side16369_sound⟩
def t16370 : Card gx false := ⟨Group210.side16370,Group210.side16370_sound⟩
def t16371 : Card gx false := ⟨Group210.side16371,Group210.side16371_sound⟩
def t16372 : Card gx false := ⟨Group210.side16372,Group210.side16372_sound⟩
def t16373 : Card gx false := ⟨Group210.side16373,Group210.side16373_sound⟩
def t16374 : Card gx false := ⟨Group210.side16374,Group210.side16374_sound⟩
def t16375 : Card gx false := ⟨Group210.side16375,Group210.side16375_sound⟩
def t16376 : Card gx false := ⟨Group210.side16376,Group210.side16376_sound⟩
def t16377 : Card gx false := ⟨Group210.side16377,Group210.side16377_sound⟩
def t16378 : Card gx false := ⟨Group210.side16378,Group210.side16378_sound⟩
def t16379 : Card gx false := ⟨Group210.side16379,Group210.side16379_sound⟩
def t16380 : Card gx false := ⟨Group210.side16380,Group210.side16380_sound⟩
def t16381 : Card gx false := ⟨Group210.side16381,Group210.side16381_sound⟩
def t16382 : Card gx false := ⟨Group210.side16382,Group210.side16382_sound⟩
def t16383 : Card gx false := ⟨Group210.side16383,Group210.side16383_sound⟩
def t16384 : Card gx false := ⟨Group210.side16384,Group210.side16384_sound⟩
def t16385 : Card gx false := ⟨Group210.side16385,Group210.side16385_sound⟩
def t16386 : Card gx false := ⟨Group210.side16386,Group210.side16386_sound⟩
def t16387 : Card gx false := ⟨Group210.side16387,Group210.side16387_sound⟩
def t16388 : Card gx false := ⟨Group210.side16388,Group210.side16388_sound⟩
def t16389 : Card gx false := ⟨Group210.side16389,Group210.side16389_sound⟩
def t16390 : Card gx false := ⟨Group210.side16390,Group210.side16390_sound⟩
def t16391 : Card gx false := ⟨Group210.side16391,Group210.side16391_sound⟩
def t16392 : Card gx false := ⟨Group210.side16392,Group210.side16392_sound⟩
def t16393 : Card gx false := ⟨Group210.side16393,Group210.side16393_sound⟩
def t16394 : Card gx false := ⟨Group210.side16394,Group210.side16394_sound⟩
def t16395 : Card gx false := ⟨Group210.side16395,Group210.side16395_sound⟩
def t16396 : Card gx false := ⟨Group210.side16396,Group210.side16396_sound⟩
def t16397 : Card gx false := ⟨Group210.side16397,Group210.side16397_sound⟩
def t16398 : Card gx false := ⟨Group210.side16398,Group210.side16398_sound⟩
def t16399 : Card gx false := ⟨Group210.side16399,Group210.side16399_sound⟩
def t16400 : Card gy true := ⟨Group210.side16400,Group210.side16400_sound⟩
def t16401 : Card gy true := ⟨Group210.side16401,Group210.side16401_sound⟩
def t16402 : Card gx false := ⟨Group210.side16402,Group210.side16402_sound⟩
def t16403 : Card gy true := ⟨Group210.side16403,Group210.side16403_sound⟩
def t16404 : Card gx false := ⟨Group210.side16404,Group210.side16404_sound⟩
def t16405 : Card gx false := ⟨Group210.side16405,Group210.side16405_sound⟩
def t16406 : Card gx false := ⟨Group210.side16406,Group210.side16406_sound⟩
def t16407 : Card gx false := ⟨Group210.side16407,Group210.side16407_sound⟩
def t16408 : Card gx false := ⟨Group210.side16408,Group210.side16408_sound⟩
def t16409 : Card gx false := ⟨Group210.side16409,Group210.side16409_sound⟩
def t16410 : Card gx false := ⟨Group210.side16410,Group210.side16410_sound⟩
def t16411 : Card gx false := ⟨Group210.side16411,Group210.side16411_sound⟩
def t16412 : Card gx false := ⟨Group211.side16412,Group211.side16412_sound⟩
def t16413 : Card gx false := ⟨Group211.side16413,Group211.side16413_sound⟩
def t16414 : Card gx false := ⟨Group211.side16414,Group211.side16414_sound⟩
def t16415 : Card gx false := ⟨Group211.side16415,Group211.side16415_sound⟩
def t16416 : Card gx false := ⟨Group211.side16416,Group211.side16416_sound⟩
def t16417 : Card gx false := ⟨Group211.side16417,Group211.side16417_sound⟩
def t16418 : Card gx false := ⟨Group211.side16418,Group211.side16418_sound⟩
def t16419 : Card gx false := ⟨Group211.side16419,Group211.side16419_sound⟩
def t16420 : Card gx false := ⟨Group211.side16420,Group211.side16420_sound⟩
def t16421 : Card gx false := ⟨Group211.side16421,Group211.side16421_sound⟩
def t16422 : Card gx false := ⟨Group211.side16422,Group211.side16422_sound⟩
def t16423 : Card gx false := ⟨Group211.side16423,Group211.side16423_sound⟩
def t16424 : Card gx false := ⟨Group211.side16424,Group211.side16424_sound⟩
def t16425 : Card gy true := ⟨Group211.side16425,Group211.side16425_sound⟩
def t16426 : Card gy true := ⟨Group211.side16426,Group211.side16426_sound⟩
def t16427 : Card gx false := ⟨Group211.side16427,Group211.side16427_sound⟩
def t16428 : Card gx false := ⟨Group211.side16428,Group211.side16428_sound⟩
def t16429 : Card gx false := ⟨Group211.side16429,Group211.side16429_sound⟩
def t16430 : Card gx false := ⟨Group211.side16430,Group211.side16430_sound⟩
def t16431 : Card gx false := ⟨Group211.side16431,Group211.side16431_sound⟩
def t16432 : Card gy true := ⟨Group211.side16432,Group211.side16432_sound⟩
def t16433 : Card gy true := ⟨Group211.side16433,Group211.side16433_sound⟩
def t16434 : Card gx false := ⟨Group211.side16434,Group211.side16434_sound⟩
def t16435 : Card gx false := ⟨Group211.side16435,Group211.side16435_sound⟩
def t16436 : Card gx false := ⟨Group211.side16436,Group211.side16436_sound⟩
def t16437 : Card gy true := ⟨Group211.side16437,Group211.side16437_sound⟩
def t16438 : Card gy true := ⟨Group211.side16438,Group211.side16438_sound⟩
def t16439 : Card gx false := ⟨Group211.side16439,Group211.side16439_sound⟩
def t16440 : Card gy true := ⟨Group211.side16440,Group211.side16440_sound⟩
def t16441 : Card gx false := ⟨Group211.side16441,Group211.side16441_sound⟩
def t16442 : Card gx false := ⟨Group211.side16442,Group211.side16442_sound⟩
def t16443 : Card gx false := ⟨Group211.side16443,Group211.side16443_sound⟩
def t16444 : Card gx false := ⟨Group211.side16444,Group211.side16444_sound⟩
def t16445 : Card gx false := ⟨Group211.side16445,Group211.side16445_sound⟩
def t16446 : Card gx false := ⟨Group211.side16446,Group211.side16446_sound⟩
def t16447 : Card gx false := ⟨Group211.side16447,Group211.side16447_sound⟩
def t16448 : Card gx false := ⟨Group211.side16448,Group211.side16448_sound⟩
def t16449 : Card gx false := ⟨Group211.side16449,Group211.side16449_sound⟩
def t16450 : Card gx false := ⟨Group211.side16450,Group211.side16450_sound⟩
def t16451 : Card gy true := ⟨Group211.side16451,Group211.side16451_sound⟩
def t16452 : Card gy true := ⟨Group211.side16452,Group211.side16452_sound⟩
def t16453 : Card gy true := ⟨Group211.side16453,Group211.side16453_sound⟩
def t16454 : Card gx false := ⟨Group211.side16454,Group211.side16454_sound⟩
def t16455 : Card gx false := ⟨Group211.side16455,Group211.side16455_sound⟩
def t16456 : Card gx false := ⟨Group211.side16456,Group211.side16456_sound⟩
def t16457 : Card gx false := ⟨Group211.side16457,Group211.side16457_sound⟩
def t16458 : Card gx false := ⟨Group211.side16458,Group211.side16458_sound⟩
def t16459 : Card gx false := ⟨Group211.side16459,Group211.side16459_sound⟩
def t16460 : Card gy true := ⟨Group211.side16460,Group211.side16460_sound⟩
def t16461 : Card gx false := ⟨Group211.side16461,Group211.side16461_sound⟩
def t16462 : Card gx false := ⟨Group211.side16462,Group211.side16462_sound⟩
def t16463 : Card gx false := ⟨Group211.side16463,Group211.side16463_sound⟩
def t16464 : Card gx false := ⟨Group211.side16464,Group211.side16464_sound⟩
def t16465 : Card gx false := ⟨Group211.side16465,Group211.side16465_sound⟩
def t16466 : Card gx false := ⟨Group211.side16466,Group211.side16466_sound⟩
def t16467 : Card gx false := ⟨Group211.side16467,Group211.side16467_sound⟩
def t16468 : Card gx false := ⟨Group211.side16468,Group211.side16468_sound⟩
def t16469 : Card gx false := ⟨Group211.side16469,Group211.side16469_sound⟩
def t16470 : Card gx false := ⟨Group211.side16470,Group211.side16470_sound⟩
def t16471 : Card gx false := ⟨Group211.side16471,Group211.side16471_sound⟩
def t16472 : Card gy true := ⟨Group211.side16472,Group211.side16472_sound⟩
def t16473 : Card gx false := ⟨Group211.side16473,Group211.side16473_sound⟩
def t16474 : Card gx false := ⟨Group211.side16474,Group211.side16474_sound⟩
def t16475 : Card gx false := ⟨Group211.side16475,Group211.side16475_sound⟩
def t16476 : Card gx false := ⟨Group211.side16476,Group211.side16476_sound⟩
def t16477 : Card gx false := ⟨Group211.side16477,Group211.side16477_sound⟩
def t16478 : Card gx false := ⟨Group211.side16478,Group211.side16478_sound⟩
def t16479 : Card gx false := ⟨Group211.side16479,Group211.side16479_sound⟩
def t16480 : Card gy true := ⟨Group211.side16480,Group211.side16480_sound⟩
def t16481 : Card gx false := ⟨Group211.side16481,Group211.side16481_sound⟩
def t16482 : Card gx false := ⟨Group211.side16482,Group211.side16482_sound⟩
def t16483 : Card gx false := ⟨Group211.side16483,Group211.side16483_sound⟩
def t16484 : Card gx false := ⟨Group211.side16484,Group211.side16484_sound⟩
def t16485 : Card gx false := ⟨Group211.side16485,Group211.side16485_sound⟩
def t16486 : Card gx false := ⟨Group211.side16486,Group211.side16486_sound⟩
def t16487 : Card gx false := ⟨Group211.side16487,Group211.side16487_sound⟩
def t16488 : Card gx false := ⟨Group211.side16488,Group211.side16488_sound⟩
def t16489 : Card gx false := ⟨Group211.side16489,Group211.side16489_sound⟩
def t16490 : Card gx false := ⟨Group211.side16490,Group211.side16490_sound⟩
def t16491 : Card gx false := ⟨Group211.side16491,Group211.side16491_sound⟩
def t16492 : Card gx false := ⟨Group211.side16492,Group211.side16492_sound⟩
def t16493 : Card gx false := ⟨Group211.side16493,Group211.side16493_sound⟩
def t16494 : Card gx false := ⟨Group211.side16494,Group211.side16494_sound⟩
def t16495 : Card gx false := ⟨Group211.side16495,Group211.side16495_sound⟩
def t16496 : Card gx false := ⟨Group211.side16496,Group211.side16496_sound⟩
def t16497 : Card gx false := ⟨Group211.side16497,Group211.side16497_sound⟩
def t16498 : Card gx false := ⟨Group211.side16498,Group211.side16498_sound⟩
def t16499 : Card gx false := ⟨Group211.side16499,Group211.side16499_sound⟩
def t16500 : Card gx false := ⟨Group211.side16500,Group211.side16500_sound⟩
def t16501 : Card gx false := ⟨Group211.side16501,Group211.side16501_sound⟩
def t16502 : Card gx false := ⟨Group211.side16502,Group211.side16502_sound⟩
def t16503 : Card gx false := ⟨Group211.side16503,Group211.side16503_sound⟩
def t16504 : Card gx false := ⟨Group211.side16504,Group211.side16504_sound⟩
def t16505 : Card gy true := ⟨Group211.side16505,Group211.side16505_sound⟩
def t16506 : Card gy true := ⟨Group211.side16506,Group211.side16506_sound⟩
def t16507 : Card gx false := ⟨Group212.side16507,Group212.side16507_sound⟩
def t16508 : Card gx false := ⟨Group212.side16508,Group212.side16508_sound⟩
def t16509 : Card gy true := ⟨Group212.side16509,Group212.side16509_sound⟩
def t16510 : Card gy true := ⟨Group212.side16510,Group212.side16510_sound⟩
def t16511 : Card gx false := ⟨Group212.side16511,Group212.side16511_sound⟩
def t16512 : Card gx false := ⟨Group212.side16512,Group212.side16512_sound⟩
def t16513 : Card gy true := ⟨Group212.side16513,Group212.side16513_sound⟩
def t16514 : Card gx false := ⟨Group212.side16514,Group212.side16514_sound⟩
def t16515 : Card gx false := ⟨Group212.side16515,Group212.side16515_sound⟩
def t16516 : Card gy true := ⟨Group212.side16516,Group212.side16516_sound⟩
def t16517 : Card gy true := ⟨Group212.side16517,Group212.side16517_sound⟩
def t16518 : Card gx false := ⟨Group212.side16518,Group212.side16518_sound⟩
def t16519 : Card gx false := ⟨Group212.side16519,Group212.side16519_sound⟩
def t16520 : Card gx false := ⟨Group212.side16520,Group212.side16520_sound⟩
def t16521 : Card gx false := ⟨Group212.side16521,Group212.side16521_sound⟩
def t16522 : Card gx false := ⟨Group212.side16522,Group212.side16522_sound⟩
def t16523 : Card gx false := ⟨Group212.side16523,Group212.side16523_sound⟩
def t16524 : Card gx false := ⟨Group212.side16524,Group212.side16524_sound⟩
def t16525 : Card gx false := ⟨Group212.side16525,Group212.side16525_sound⟩
def t16526 : Card gx false := ⟨Group212.side16526,Group212.side16526_sound⟩
def t16527 : Card gx false := ⟨Group212.side16527,Group212.side16527_sound⟩
def t16528 : Card gx false := ⟨Group212.side16528,Group212.side16528_sound⟩
def t16529 : Card gx false := ⟨Group212.side16529,Group212.side16529_sound⟩
def t16530 : Card gx false := ⟨Group212.side16530,Group212.side16530_sound⟩
def t16531 : Card gx false := ⟨Group212.side16531,Group212.side16531_sound⟩
def t16532 : Card gx false := ⟨Group212.side16532,Group212.side16532_sound⟩
def t16533 : Card gx false := ⟨Group212.side16533,Group212.side16533_sound⟩
def t16534 : Card gx false := ⟨Group212.side16534,Group212.side16534_sound⟩
def t16535 : Card gx false := ⟨Group212.side16535,Group212.side16535_sound⟩
def t16536 : Card gx false := ⟨Group212.side16536,Group212.side16536_sound⟩
def t16537 : Card gy true := ⟨Group212.side16537,Group212.side16537_sound⟩
def t16538 : Card gy true := ⟨Group212.side16538,Group212.side16538_sound⟩
def t16539 : Card gx false := ⟨Group212.side16539,Group212.side16539_sound⟩
def t16540 : Card gx false := ⟨Group212.side16540,Group212.side16540_sound⟩
def t16541 : Card gx false := ⟨Group212.side16541,Group212.side16541_sound⟩
def t16542 : Card gx false := ⟨Group212.side16542,Group212.side16542_sound⟩
def t16543 : Card gx false := ⟨Group212.side16543,Group212.side16543_sound⟩
def t16544 : Card gx false := ⟨Group212.side16544,Group212.side16544_sound⟩
def t16545 : Card gy true := ⟨Group212.side16545,Group212.side16545_sound⟩
def t16546 : Card gy true := ⟨Group212.side16546,Group212.side16546_sound⟩
def t16547 : Card gy true := ⟨Group212.side16547,Group212.side16547_sound⟩
def t16548 : Card gy true := ⟨Group212.side16548,Group212.side16548_sound⟩
def t16549 : Card gy true := ⟨Group212.side16549,Group212.side16549_sound⟩
def t16550 : Card gy true := ⟨Group212.side16550,Group212.side16550_sound⟩
def t16551 : Card gy true := ⟨Group212.side16551,Group212.side16551_sound⟩
def t16552 : Card gx false := ⟨Group212.side16552,Group212.side16552_sound⟩
def t16553 : Card gx false := ⟨Group212.side16553,Group212.side16553_sound⟩
def t16554 : Card gy true := ⟨Group212.side16554,Group212.side16554_sound⟩
def t16555 : Card gy true := ⟨Group212.side16555,Group212.side16555_sound⟩
def t16556 : Card gx false := ⟨Group212.side16556,Group212.side16556_sound⟩
def t16557 : Card gx false := ⟨Group212.side16557,Group212.side16557_sound⟩
def t16558 : Card gx false := ⟨Group212.side16558,Group212.side16558_sound⟩
def t16559 : Card gx false := ⟨Group212.side16559,Group212.side16559_sound⟩
def t16560 : Card gx false := ⟨Group212.side16560,Group212.side16560_sound⟩
def t16561 : Card gx false := ⟨Group212.side16561,Group212.side16561_sound⟩
def t16562 : Card gy true := ⟨Group212.side16562,Group212.side16562_sound⟩
def t16563 : Card gy true := ⟨Group212.side16563,Group212.side16563_sound⟩
def t16564 : Card gx false := ⟨Group213.side16564,Group213.side16564_sound⟩
def t16565 : Card gx false := ⟨Group213.side16565,Group213.side16565_sound⟩
def t16566 : Card gx false := ⟨Group213.side16566,Group213.side16566_sound⟩
def t16567 : Card gx false := ⟨Group213.side16567,Group213.side16567_sound⟩
def t16568 : Card gx false := ⟨Group213.side16568,Group213.side16568_sound⟩
def t16569 : Card gx false := ⟨Group213.side16569,Group213.side16569_sound⟩
def t16570 : Card gy true := ⟨Group213.side16570,Group213.side16570_sound⟩
def t16571 : Card gy true := ⟨Group213.side16571,Group213.side16571_sound⟩
def t16572 : Card gy true := ⟨Group213.side16572,Group213.side16572_sound⟩
def t16573 : Card gy true := ⟨Group213.side16573,Group213.side16573_sound⟩
def t16574 : Card gx false := ⟨Group213.side16574,Group213.side16574_sound⟩
def t16575 : Card gx false := ⟨Group213.side16575,Group213.side16575_sound⟩
def t16576 : Card gx false := ⟨Group213.side16576,Group213.side16576_sound⟩
def t16577 : Card gx false := ⟨Group213.side16577,Group213.side16577_sound⟩
def t16578 : Card gx false := ⟨Group213.side16578,Group213.side16578_sound⟩
def t16579 : Card gy true := ⟨Group213.side16579,Group213.side16579_sound⟩
def t16580 : Card gx false := ⟨Group213.side16580,Group213.side16580_sound⟩
def t16581 : Card gy true := ⟨Group213.side16581,Group213.side16581_sound⟩
def t16582 : Card gy true := ⟨Group213.side16582,Group213.side16582_sound⟩
def t16583 : Card gx false := ⟨Group213.side16583,Group213.side16583_sound⟩
def t16584 : Card gx false := ⟨Group213.side16584,Group213.side16584_sound⟩
def t16585 : Card gy true := ⟨Group213.side16585,Group213.side16585_sound⟩
def t16586 : Card gy true := ⟨Group213.side16586,Group213.side16586_sound⟩
def t16587 : Card gy true := ⟨Group213.side16587,Group213.side16587_sound⟩
def t16588 : Card gy true := ⟨Group213.side16588,Group213.side16588_sound⟩
def t16589 : Card gy true := ⟨Group213.side16589,Group213.side16589_sound⟩
def t16590 : Card gy true := ⟨Group213.side16590,Group213.side16590_sound⟩
def t16591 : Card gx false := ⟨Group213.side16591,Group213.side16591_sound⟩
def t16592 : Card gx false := ⟨Group213.side16592,Group213.side16592_sound⟩
def t16593 : Card gx false := ⟨Group213.side16593,Group213.side16593_sound⟩
def t16594 : Card gx false := ⟨Group213.side16594,Group213.side16594_sound⟩
def t16595 : Card gx false := ⟨Group213.side16595,Group213.side16595_sound⟩
def t16596 : Card gx false := ⟨Group213.side16596,Group213.side16596_sound⟩
def t16597 : Card gx false := ⟨Group213.side16597,Group213.side16597_sound⟩
def t16598 : Card gx false := ⟨Group213.side16598,Group213.side16598_sound⟩
def t16599 : Card gx false := ⟨Group213.side16599,Group213.side16599_sound⟩
def t16600 : Card gx false := ⟨Group213.side16600,Group213.side16600_sound⟩
def t16601 : Card gx false := ⟨Group213.side16601,Group213.side16601_sound⟩
def t16602 : Card gx false := ⟨Group213.side16602,Group213.side16602_sound⟩
def t16603 : Card gx false := ⟨Group213.side16603,Group213.side16603_sound⟩
def t16604 : Card gx false := ⟨Group213.side16604,Group213.side16604_sound⟩
def t16605 : Card gx false := ⟨Group213.side16605,Group213.side16605_sound⟩
def t16606 : Card gx false := ⟨Group213.side16606,Group213.side16606_sound⟩
def t16607 : Card gx false := ⟨Group213.side16607,Group213.side16607_sound⟩
def t16608 : Card gx false := ⟨Group213.side16608,Group213.side16608_sound⟩
def t16609 : Card gx false := ⟨Group213.side16609,Group213.side16609_sound⟩
def t16610 : Card gx false := ⟨Group213.side16610,Group213.side16610_sound⟩
def t16611 : Card gx false := ⟨Group213.side16611,Group213.side16611_sound⟩
def t16612 : Card gx false := ⟨Group213.side16612,Group213.side16612_sound⟩
def t16613 : Card gx false := ⟨Group213.side16613,Group213.side16613_sound⟩
def t16614 : Card gx false := ⟨Group213.side16614,Group213.side16614_sound⟩
def t16615 : Card gx false := ⟨Group213.side16615,Group213.side16615_sound⟩
def t16616 : Card gx false := ⟨Group213.side16616,Group213.side16616_sound⟩
def t16617 : Card gx false := ⟨Group213.side16617,Group213.side16617_sound⟩
def t16618 : Card gx false := ⟨Group213.side16618,Group213.side16618_sound⟩
def t16619 : Card gx false := ⟨Group213.side16619,Group213.side16619_sound⟩
def t16620 : Card gx false := ⟨Group213.side16620,Group213.side16620_sound⟩
def t16621 : Card gx false := ⟨Group213.side16621,Group213.side16621_sound⟩
def t16622 : Card gx false := ⟨Group213.side16622,Group213.side16622_sound⟩
def t16623 : Card gx false := ⟨Group213.side16623,Group213.side16623_sound⟩
def t16624 : Card gx false := ⟨Group213.side16624,Group213.side16624_sound⟩
def t16625 : Card gx false := ⟨Group213.side16625,Group213.side16625_sound⟩
def t16626 : Card gx false := ⟨Group213.side16626,Group213.side16626_sound⟩
def t16627 : Card gx false := ⟨Group214.side16627,Group214.side16627_sound⟩
def t16628 : Card gx false := ⟨Group214.side16628,Group214.side16628_sound⟩
def t16629 : Card gx false := ⟨Group214.side16629,Group214.side16629_sound⟩
def t16630 : Card gx false := ⟨Group214.side16630,Group214.side16630_sound⟩
def t16631 : Card gx false := ⟨Group214.side16631,Group214.side16631_sound⟩
def t16632 : Card gx false := ⟨Group214.side16632,Group214.side16632_sound⟩
def t16633 : Card gx false := ⟨Group214.side16633,Group214.side16633_sound⟩
def t16634 : Card gx false := ⟨Group214.side16634,Group214.side16634_sound⟩
def t16635 : Card gx false := ⟨Group214.side16635,Group214.side16635_sound⟩
def t16636 : Card gx false := ⟨Group214.side16636,Group214.side16636_sound⟩
def t16637 : Card gx false := ⟨Group214.side16637,Group214.side16637_sound⟩
def t16638 : Card gx false := ⟨Group214.side16638,Group214.side16638_sound⟩
def t16639 : Card gx false := ⟨Group214.side16639,Group214.side16639_sound⟩
def t16640 : Card gx false := ⟨Group214.side16640,Group214.side16640_sound⟩
def t16641 : Card gx false := ⟨Group214.side16641,Group214.side16641_sound⟩
def t16642 : Card gx false := ⟨Group214.side16642,Group214.side16642_sound⟩
def t16643 : Card gx false := ⟨Group214.side16643,Group214.side16643_sound⟩
def t16644 : Card gx false := ⟨Group214.side16644,Group214.side16644_sound⟩
def t16645 : Card gx false := ⟨Group214.side16645,Group214.side16645_sound⟩
def t16646 : Card gx false := ⟨Group214.side16646,Group214.side16646_sound⟩
def t16647 : Card gx false := ⟨Group214.side16647,Group214.side16647_sound⟩
def t16648 : Card gx false := ⟨Group214.side16648,Group214.side16648_sound⟩
def t16649 : Card gx false := ⟨Group214.side16649,Group214.side16649_sound⟩
def t16650 : Card gx false := ⟨Group214.side16650,Group214.side16650_sound⟩
def t16651 : Card gx false := ⟨Group214.side16651,Group214.side16651_sound⟩
def t16652 : Card gx false := ⟨Group214.side16652,Group214.side16652_sound⟩
def t16653 : Card gx false := ⟨Group214.side16653,Group214.side16653_sound⟩
def t16654 : Card gx false := ⟨Group214.side16654,Group214.side16654_sound⟩
def t16655 : Card gx false := ⟨Group214.side16655,Group214.side16655_sound⟩
def t16656 : Card gy true := ⟨Group214.side16656,Group214.side16656_sound⟩
def t16657 : Card gx false := ⟨Group214.side16657,Group214.side16657_sound⟩
def t16658 : Card gx false := ⟨Group214.side16658,Group214.side16658_sound⟩
def t16659 : Card gx false := ⟨Group214.side16659,Group214.side16659_sound⟩
def t16660 : Card gx false := ⟨Group214.side16660,Group214.side16660_sound⟩
def t16661 : Card gx false := ⟨Group214.side16661,Group214.side16661_sound⟩
def t16662 : Card gx false := ⟨Group214.side16662,Group214.side16662_sound⟩
def t16663 : Card gx false := ⟨Group214.side16663,Group214.side16663_sound⟩
def t16664 : Card gx false := ⟨Group214.side16664,Group214.side16664_sound⟩
def t16665 : Card gx false := ⟨Group214.side16665,Group214.side16665_sound⟩
def t16666 : Card gx false := ⟨Group214.side16666,Group214.side16666_sound⟩
def t16667 : Card gx false := ⟨Group214.side16667,Group214.side16667_sound⟩
def t16668 : Card gx false := ⟨Group214.side16668,Group214.side16668_sound⟩
def t16669 : Card gx false := ⟨Group214.side16669,Group214.side16669_sound⟩
def t16670 : Card gx false := ⟨Group214.side16670,Group214.side16670_sound⟩
def t16671 : Card gx false := ⟨Group214.side16671,Group214.side16671_sound⟩
def t16672 : Card gx false := ⟨Group214.side16672,Group214.side16672_sound⟩
def t16673 : Card gx false := ⟨Group214.side16673,Group214.side16673_sound⟩
def t16674 : Card gx false := ⟨Group214.side16674,Group214.side16674_sound⟩
def t16675 : Card gy true := ⟨Group214.side16675,Group214.side16675_sound⟩
def t16676 : Card gy true := ⟨Group214.side16676,Group214.side16676_sound⟩
def t16677 : Card gx false := ⟨Group214.side16677,Group214.side16677_sound⟩
def t16678 : Card gx false := ⟨Group214.side16678,Group214.side16678_sound⟩
def t16679 : Card gx false := ⟨Group214.side16679,Group214.side16679_sound⟩
def t16680 : Card gx false := ⟨Group214.side16680,Group214.side16680_sound⟩
def t16681 : Card gx false := ⟨Group214.side16681,Group214.side16681_sound⟩
def t16682 : Card gx false := ⟨Group214.side16682,Group214.side16682_sound⟩
def t16683 : Card gx false := ⟨Group214.side16683,Group214.side16683_sound⟩
def t16684 : Card gx false := ⟨Group214.side16684,Group214.side16684_sound⟩
def t16685 : Card gx false := ⟨Group214.side16685,Group214.side16685_sound⟩
def t16686 : Card gx false := ⟨Group214.side16686,Group214.side16686_sound⟩
def t16687 : Card gx false := ⟨Group215.side16687,Group215.side16687_sound⟩
def t16688 : Card gx false := ⟨Group215.side16688,Group215.side16688_sound⟩
def t16689 : Card gx false := ⟨Group215.side16689,Group215.side16689_sound⟩
def t16690 : Card gx false := ⟨Group215.side16690,Group215.side16690_sound⟩
def t16691 : Card gx false := ⟨Group215.side16691,Group215.side16691_sound⟩
def t16692 : Card gx false := ⟨Group215.side16692,Group215.side16692_sound⟩
def t16693 : Card gx false := ⟨Group215.side16693,Group215.side16693_sound⟩
def t16694 : Card gx false := ⟨Group215.side16694,Group215.side16694_sound⟩
def t16695 : Card gx false := ⟨Group215.side16695,Group215.side16695_sound⟩
def t16696 : Card gx false := ⟨Group215.side16696,Group215.side16696_sound⟩
def t16697 : Card gx false := ⟨Group215.side16697,Group215.side16697_sound⟩
def t16698 : Card gx false := ⟨Group215.side16698,Group215.side16698_sound⟩
def t16699 : Card gy true := ⟨Group215.side16699,Group215.side16699_sound⟩
def t16700 : Card gx false := ⟨Group215.side16700,Group215.side16700_sound⟩
def t16701 : Card gx false := ⟨Group215.side16701,Group215.side16701_sound⟩
def t16702 : Card gx false := ⟨Group215.side16702,Group215.side16702_sound⟩
def t16703 : Card gx false := ⟨Group215.side16703,Group215.side16703_sound⟩
def t16704 : Card gx false := ⟨Group215.side16704,Group215.side16704_sound⟩
def t16705 : Card gx false := ⟨Group215.side16705,Group215.side16705_sound⟩
def t16706 : Card gx false := ⟨Group215.side16706,Group215.side16706_sound⟩
def t16707 : Card gx false := ⟨Group215.side16707,Group215.side16707_sound⟩
def t16708 : Card gx false := ⟨Group215.side16708,Group215.side16708_sound⟩
def t16709 : Card gx false := ⟨Group215.side16709,Group215.side16709_sound⟩
def t16710 : Card gx false := ⟨Group215.side16710,Group215.side16710_sound⟩
def t16711 : Card gx false := ⟨Group215.side16711,Group215.side16711_sound⟩
def t16712 : Card gx false := ⟨Group215.side16712,Group215.side16712_sound⟩
def t16713 : Card gx false := ⟨Group215.side16713,Group215.side16713_sound⟩
def t16714 : Card gx false := ⟨Group215.side16714,Group215.side16714_sound⟩
def t16715 : Card gy true := ⟨Group215.side16715,Group215.side16715_sound⟩
def t16716 : Card gy true := ⟨Group215.side16716,Group215.side16716_sound⟩
def t16717 : Card gx false := ⟨Group215.side16717,Group215.side16717_sound⟩
def t16718 : Card gx false := ⟨Group215.side16718,Group215.side16718_sound⟩
def t16719 : Card gx false := ⟨Group215.side16719,Group215.side16719_sound⟩
def t16720 : Card gx false := ⟨Group215.side16720,Group215.side16720_sound⟩
def t16721 : Card gx false := ⟨Group215.side16721,Group215.side16721_sound⟩
def t16722 : Card gx false := ⟨Group215.side16722,Group215.side16722_sound⟩
def t16723 : Card gy true := ⟨Group215.side16723,Group215.side16723_sound⟩
def t16724 : Card gy true := ⟨Group215.side16724,Group215.side16724_sound⟩
def t16725 : Card gy true := ⟨Group215.side16725,Group215.side16725_sound⟩
def t16726 : Card gy true := ⟨Group215.side16726,Group215.side16726_sound⟩
def t16727 : Card gy true := ⟨Group215.side16727,Group215.side16727_sound⟩
def t16728 : Card gy true := ⟨Group215.side16728,Group215.side16728_sound⟩
def t16729 : Card gx false := ⟨Group215.side16729,Group215.side16729_sound⟩
def t16730 : Card gx false := ⟨Group215.side16730,Group215.side16730_sound⟩
def t16731 : Card gx false := ⟨Group215.side16731,Group215.side16731_sound⟩
def t16732 : Card gx false := ⟨Group215.side16732,Group215.side16732_sound⟩
def t16733 : Card gy true := ⟨Group215.side16733,Group215.side16733_sound⟩
def t16734 : Card gy true := ⟨Group215.side16734,Group215.side16734_sound⟩
def t16735 : Card gx false := ⟨Group215.side16735,Group215.side16735_sound⟩
def t16736 : Card gx false := ⟨Group215.side16736,Group215.side16736_sound⟩
def t16737 : Card gx false := ⟨Group215.side16737,Group215.side16737_sound⟩
def t16738 : Card gx false := ⟨Group215.side16738,Group215.side16738_sound⟩
def t16739 : Card gx false := ⟨Group215.side16739,Group215.side16739_sound⟩
def t16740 : Card gx false := ⟨Group215.side16740,Group215.side16740_sound⟩
def t16741 : Card gx false := ⟨Group215.side16741,Group215.side16741_sound⟩
def t16742 : Card gx false := ⟨Group215.side16742,Group215.side16742_sound⟩
def t16743 : Card gx false := ⟨Group215.side16743,Group215.side16743_sound⟩
def t16744 : Card gx false := ⟨Group215.side16744,Group215.side16744_sound⟩
def t16745 : Card gx false := ⟨Group215.side16745,Group215.side16745_sound⟩
def t16746 : Card gx false := ⟨Group215.side16746,Group215.side16746_sound⟩
def t16747 : Card gx false := ⟨Group215.side16747,Group215.side16747_sound⟩
def t16748 : Card gx false := ⟨Group215.side16748,Group215.side16748_sound⟩
def t16749 : Card gx false := ⟨Group215.side16749,Group215.side16749_sound⟩
def t16750 : Card gx false := ⟨Group215.side16750,Group215.side16750_sound⟩
def t16751 : Card gx false := ⟨Group215.side16751,Group215.side16751_sound⟩
def t16752 : Card gx false := ⟨Group216.side16752,Group216.side16752_sound⟩
def t16753 : Card gx false := ⟨Group216.side16753,Group216.side16753_sound⟩
def t16754 : Card gx false := ⟨Group216.side16754,Group216.side16754_sound⟩
def t16755 : Card gx false := ⟨Group216.side16755,Group216.side16755_sound⟩
def t16756 : Card gx false := ⟨Group216.side16756,Group216.side16756_sound⟩
def t16757 : Card gx false := ⟨Group216.side16757,Group216.side16757_sound⟩
def t16758 : Card gx false := ⟨Group216.side16758,Group216.side16758_sound⟩
def t16759 : Card gx false := ⟨Group216.side16759,Group216.side16759_sound⟩
def t16760 : Card gx false := ⟨Group216.side16760,Group216.side16760_sound⟩
def t16761 : Card gx false := ⟨Group216.side16761,Group216.side16761_sound⟩
def t16762 : Card gx false := ⟨Group216.side16762,Group216.side16762_sound⟩
def t16763 : Card gx false := ⟨Group216.side16763,Group216.side16763_sound⟩
def t16764 : Card gx false := ⟨Group216.side16764,Group216.side16764_sound⟩
def t16765 : Card gx false := ⟨Group216.side16765,Group216.side16765_sound⟩
def t16766 : Card gx false := ⟨Group216.side16766,Group216.side16766_sound⟩
def t16767 : Card gx false := ⟨Group216.side16767,Group216.side16767_sound⟩
def t16768 : Card gx false := ⟨Group216.side16768,Group216.side16768_sound⟩
def t16769 : Card gx false := ⟨Group216.side16769,Group216.side16769_sound⟩
def t16770 : Card gx false := ⟨Group216.side16770,Group216.side16770_sound⟩
def t16771 : Card gx false := ⟨Group216.side16771,Group216.side16771_sound⟩
def t16772 : Card gx false := ⟨Group216.side16772,Group216.side16772_sound⟩
def t16773 : Card gx false := ⟨Group216.side16773,Group216.side16773_sound⟩
def t16774 : Card gx false := ⟨Group216.side16774,Group216.side16774_sound⟩
def t16775 : Card gx false := ⟨Group216.side16775,Group216.side16775_sound⟩
def t16776 : Card gx false := ⟨Group216.side16776,Group216.side16776_sound⟩
def t16777 : Card gx false := ⟨Group216.side16777,Group216.side16777_sound⟩
def t16778 : Card gx false := ⟨Group216.side16778,Group216.side16778_sound⟩
def t16779 : Card gx false := ⟨Group216.side16779,Group216.side16779_sound⟩
def t16780 : Card gx false := ⟨Group216.side16780,Group216.side16780_sound⟩
def t16781 : Card gx false := ⟨Group216.side16781,Group216.side16781_sound⟩
def t16782 : Card gx false := ⟨Group216.side16782,Group216.side16782_sound⟩
def t16783 : Card gx false := ⟨Group216.side16783,Group216.side16783_sound⟩
def t16784 : Card gx false := ⟨Group216.side16784,Group216.side16784_sound⟩
def t16785 : Card gx false := ⟨Group216.side16785,Group216.side16785_sound⟩
def t16786 : Card gx false := ⟨Group216.side16786,Group216.side16786_sound⟩
def t16787 : Card gx false := ⟨Group216.side16787,Group216.side16787_sound⟩
def t16788 : Card gx false := ⟨Group216.side16788,Group216.side16788_sound⟩
def t16789 : Card gx false := ⟨Group216.side16789,Group216.side16789_sound⟩
def t16790 : Card gx false := ⟨Group216.side16790,Group216.side16790_sound⟩
def t16791 : Card gx false := ⟨Group216.side16791,Group216.side16791_sound⟩
def t16792 : Card gx false := ⟨Group216.side16792,Group216.side16792_sound⟩
def t16793 : Card gx false := ⟨Group216.side16793,Group216.side16793_sound⟩
def t16794 : Card gx false := ⟨Group216.side16794,Group216.side16794_sound⟩
def t16795 : Card gx false := ⟨Group216.side16795,Group216.side16795_sound⟩
def t16796 : Card gx false := ⟨Group216.side16796,Group216.side16796_sound⟩
def t16797 : Card gx false := ⟨Group216.side16797,Group216.side16797_sound⟩
def t16798 : Card gx false := ⟨Group216.side16798,Group216.side16798_sound⟩
def t16799 : Card gx false := ⟨Group216.side16799,Group216.side16799_sound⟩
def t16800 : Card gx false := ⟨Group216.side16800,Group216.side16800_sound⟩
def t16801 : Card gx false := ⟨Group216.side16801,Group216.side16801_sound⟩
def t16802 : Card gx false := ⟨Group216.side16802,Group216.side16802_sound⟩
def t16803 : Card gx false := ⟨Group216.side16803,Group216.side16803_sound⟩
def t16804 : Card gx false := ⟨Group216.side16804,Group216.side16804_sound⟩
def t16805 : Card gx false := ⟨Group216.side16805,Group216.side16805_sound⟩
def t16806 : Card gx false := ⟨Group216.side16806,Group216.side16806_sound⟩
def t16807 : Card gx false := ⟨Group216.side16807,Group216.side16807_sound⟩
def t16808 : Card gx false := ⟨Group216.side16808,Group216.side16808_sound⟩
def t16809 : Card gx false := ⟨Group216.side16809,Group216.side16809_sound⟩
def t16810 : Card gx false := ⟨Group216.side16810,Group216.side16810_sound⟩
def t16811 : Card gx false := ⟨Group216.side16811,Group216.side16811_sound⟩
def t16812 : Card gx false := ⟨Group216.side16812,Group216.side16812_sound⟩
def t16813 : Card gx false := ⟨Group216.side16813,Group216.side16813_sound⟩
def t16814 : Card gx false := ⟨Group216.side16814,Group216.side16814_sound⟩
def t16815 : Card gx false := ⟨Group216.side16815,Group216.side16815_sound⟩
def t16816 : Card gx false := ⟨Group216.side16816,Group216.side16816_sound⟩
def t16817 : Card gx false := ⟨Group216.side16817,Group216.side16817_sound⟩
def t16818 : Card gx false := ⟨Group216.side16818,Group216.side16818_sound⟩
def t16819 : Card gx false := ⟨Group216.side16819,Group216.side16819_sound⟩
def t16820 : Card gx false := ⟨Group217.side16820,Group217.side16820_sound⟩
def t16821 : Card gx false := ⟨Group217.side16821,Group217.side16821_sound⟩
def t16822 : Card gx false := ⟨Group217.side16822,Group217.side16822_sound⟩
def t16823 : Card gx false := ⟨Group217.side16823,Group217.side16823_sound⟩
def t16824 : Card gx false := ⟨Group217.side16824,Group217.side16824_sound⟩
def t16825 : Card gx false := ⟨Group217.side16825,Group217.side16825_sound⟩
def t16826 : Card gx false := ⟨Group217.side16826,Group217.side16826_sound⟩
def t16827 : Card gx false := ⟨Group217.side16827,Group217.side16827_sound⟩
def t16828 : Card gx false := ⟨Group217.side16828,Group217.side16828_sound⟩
def t16829 : Card gx false := ⟨Group217.side16829,Group217.side16829_sound⟩
def t16830 : Card gx false := ⟨Group217.side16830,Group217.side16830_sound⟩
def t16831 : Card gx false := ⟨Group217.side16831,Group217.side16831_sound⟩
def t16832 : Card gx false := ⟨Group217.side16832,Group217.side16832_sound⟩
def t16833 : Card gx false := ⟨Group217.side16833,Group217.side16833_sound⟩
def t16834 : Card gx false := ⟨Group217.side16834,Group217.side16834_sound⟩
def t16835 : Card gx false := ⟨Group217.side16835,Group217.side16835_sound⟩
def t16836 : Card gx false := ⟨Group217.side16836,Group217.side16836_sound⟩
def t16837 : Card gx false := ⟨Group217.side16837,Group217.side16837_sound⟩
def t16838 : Card gx false := ⟨Group217.side16838,Group217.side16838_sound⟩
def t16839 : Card gx false := ⟨Group217.side16839,Group217.side16839_sound⟩
def t16840 : Card gx false := ⟨Group217.side16840,Group217.side16840_sound⟩
def t16841 : Card gx false := ⟨Group217.side16841,Group217.side16841_sound⟩
def t16842 : Card gx false := ⟨Group217.side16842,Group217.side16842_sound⟩
def t16843 : Card gx false := ⟨Group217.side16843,Group217.side16843_sound⟩
def t16844 : Card gx false := ⟨Group217.side16844,Group217.side16844_sound⟩
def t16845 : Card gx false := ⟨Group217.side16845,Group217.side16845_sound⟩
def t16846 : Card gx false := ⟨Group217.side16846,Group217.side16846_sound⟩
def t16847 : Card gx false := ⟨Group217.side16847,Group217.side16847_sound⟩
def t16848 : Card gx false := ⟨Group217.side16848,Group217.side16848_sound⟩
def t16849 : Card gx false := ⟨Group217.side16849,Group217.side16849_sound⟩
def t16850 : Card gx false := ⟨Group217.side16850,Group217.side16850_sound⟩
def t16851 : Card gx false := ⟨Group217.side16851,Group217.side16851_sound⟩
def t16852 : Card gx false := ⟨Group217.side16852,Group217.side16852_sound⟩
def t16853 : Card gx false := ⟨Group217.side16853,Group217.side16853_sound⟩
def t16854 : Card gx false := ⟨Group217.side16854,Group217.side16854_sound⟩
def t16855 : Card gx false := ⟨Group217.side16855,Group217.side16855_sound⟩
def t16856 : Card gx false := ⟨Group217.side16856,Group217.side16856_sound⟩
def t16857 : Card gx false := ⟨Group217.side16857,Group217.side16857_sound⟩
def t16858 : Card gx false := ⟨Group217.side16858,Group217.side16858_sound⟩
def t16859 : Card gx false := ⟨Group217.side16859,Group217.side16859_sound⟩
def t16860 : Card gx false := ⟨Group217.side16860,Group217.side16860_sound⟩
def t16861 : Card gx false := ⟨Group217.side16861,Group217.side16861_sound⟩
def t16862 : Card gx false := ⟨Group217.side16862,Group217.side16862_sound⟩
def t16863 : Card gx false := ⟨Group217.side16863,Group217.side16863_sound⟩
def t16864 : Card gx false := ⟨Group217.side16864,Group217.side16864_sound⟩
def t16865 : Card gx false := ⟨Group217.side16865,Group217.side16865_sound⟩
def t16866 : Card gx false := ⟨Group217.side16866,Group217.side16866_sound⟩
def t16867 : Card gx false := ⟨Group217.side16867,Group217.side16867_sound⟩
def t16868 : Card gy true := ⟨Group217.side16868,Group217.side16868_sound⟩
def t16869 : Card gx false := ⟨Group217.side16869,Group217.side16869_sound⟩
def t16870 : Card gx false := ⟨Group217.side16870,Group217.side16870_sound⟩
def t16871 : Card gx false := ⟨Group217.side16871,Group217.side16871_sound⟩
def t16872 : Card gx false := ⟨Group217.side16872,Group217.side16872_sound⟩
def t16873 : Card gx false := ⟨Group217.side16873,Group217.side16873_sound⟩
def t16874 : Card gx false := ⟨Group217.side16874,Group217.side16874_sound⟩
def t16875 : Card gx false := ⟨Group217.side16875,Group217.side16875_sound⟩
def t16876 : Card gx false := ⟨Group217.side16876,Group217.side16876_sound⟩
def t16877 : Card gx false := ⟨Group217.side16877,Group217.side16877_sound⟩
def t16878 : Card gx false := ⟨Group217.side16878,Group217.side16878_sound⟩
def t16879 : Card gx false := ⟨Group217.side16879,Group217.side16879_sound⟩
def t16880 : Card gx false := ⟨Group217.side16880,Group217.side16880_sound⟩
def t16881 : Card gx false := ⟨Group217.side16881,Group217.side16881_sound⟩
def t16882 : Card gx false := ⟨Group217.side16882,Group217.side16882_sound⟩
def t16883 : Card gx false := ⟨Group217.side16883,Group217.side16883_sound⟩
def t16884 : Card gx false := ⟨Group217.side16884,Group217.side16884_sound⟩
def t16885 : Card gy true := ⟨Group217.side16885,Group217.side16885_sound⟩
def t16886 : Card gx false := ⟨Group217.side16886,Group217.side16886_sound⟩
def t16887 : Card gx false := ⟨Group217.side16887,Group217.side16887_sound⟩
def t16888 : Card gy true := ⟨Group217.side16888,Group217.side16888_sound⟩
def t16889 : Card gx false := ⟨Group217.side16889,Group217.side16889_sound⟩
def t16890 : Card gy true := ⟨Group217.side16890,Group217.side16890_sound⟩
def t16891 : Card gy true := ⟨Group217.side16891,Group217.side16891_sound⟩
def t16892 : Card gx false := ⟨Group217.side16892,Group217.side16892_sound⟩
def t16893 : Card gy true := ⟨Group217.side16893,Group217.side16893_sound⟩
def t16894 : Card gx false := ⟨Group217.side16894,Group217.side16894_sound⟩
def t16895 : Card gx false := ⟨Group217.side16895,Group217.side16895_sound⟩
def t16896 : Card gy true := ⟨Group217.side16896,Group217.side16896_sound⟩
def t16897 : Card gx false := ⟨Group217.side16897,Group217.side16897_sound⟩
def t16898 : Card gx false := ⟨Group217.side16898,Group217.side16898_sound⟩
def t16899 : Card gx false := ⟨Group217.side16899,Group217.side16899_sound⟩
def t16900 : Card gx false := ⟨Group217.side16900,Group217.side16900_sound⟩
def t16901 : Card gx false := ⟨Group217.side16901,Group217.side16901_sound⟩
def t16902 : Card gx false := ⟨Group217.side16902,Group217.side16902_sound⟩
def t16903 : Card gx false := ⟨Group217.side16903,Group217.side16903_sound⟩
def t16904 : Card gx false := ⟨Group217.side16904,Group217.side16904_sound⟩
def t16905 : Card gx false := ⟨Group217.side16905,Group217.side16905_sound⟩
def t16906 : Card gx false := ⟨Group217.side16906,Group217.side16906_sound⟩
def t16907 : Card gx false := ⟨Group217.side16907,Group217.side16907_sound⟩
def t16908 : Card gx false := ⟨Group217.side16908,Group217.side16908_sound⟩
def t16909 : Card gx false := ⟨Group217.side16909,Group217.side16909_sound⟩
def t16910 : Card gx false := ⟨Group218.side16910,Group218.side16910_sound⟩
def t16911 : Card gx false := ⟨Group218.side16911,Group218.side16911_sound⟩
def t16912 : Card gx false := ⟨Group218.side16912,Group218.side16912_sound⟩
def t16913 : Card gx false := ⟨Group218.side16913,Group218.side16913_sound⟩
def t16914 : Card gx false := ⟨Group218.side16914,Group218.side16914_sound⟩
def t16915 : Card gx false := ⟨Group218.side16915,Group218.side16915_sound⟩
def t16916 : Card gx false := ⟨Group218.side16916,Group218.side16916_sound⟩
def t16917 : Card gx false := ⟨Group218.side16917,Group218.side16917_sound⟩
def t16918 : Card gx false := ⟨Group218.side16918,Group218.side16918_sound⟩
def t16919 : Card gx false := ⟨Group218.side16919,Group218.side16919_sound⟩
def t16920 : Card gx false := ⟨Group218.side16920,Group218.side16920_sound⟩
def t16921 : Card gx false := ⟨Group218.side16921,Group218.side16921_sound⟩
def t16922 : Card gx false := ⟨Group218.side16922,Group218.side16922_sound⟩
def t16923 : Card gx false := ⟨Group218.side16923,Group218.side16923_sound⟩
def t16924 : Card gx false := ⟨Group218.side16924,Group218.side16924_sound⟩
def t16925 : Card gx false := ⟨Group218.side16925,Group218.side16925_sound⟩
def t16926 : Card gx false := ⟨Group218.side16926,Group218.side16926_sound⟩
def t16927 : Card gy true := ⟨Group218.side16927,Group218.side16927_sound⟩
def t16928 : Card gy true := ⟨Group218.side16928,Group218.side16928_sound⟩
def t16929 : Card gy true := ⟨Group218.side16929,Group218.side16929_sound⟩
def t16930 : Card gy true := ⟨Group218.side16930,Group218.side16930_sound⟩
def t16931 : Card gx false := ⟨Group218.side16931,Group218.side16931_sound⟩
def t16932 : Card gx false := ⟨Group218.side16932,Group218.side16932_sound⟩
def t16933 : Card gx false := ⟨Group218.side16933,Group218.side16933_sound⟩
def t16934 : Card gx false := ⟨Group218.side16934,Group218.side16934_sound⟩
def t16935 : Card gx false := ⟨Group218.side16935,Group218.side16935_sound⟩
def t16936 : Card gx false := ⟨Group218.side16936,Group218.side16936_sound⟩
def t16937 : Card gx false := ⟨Group218.side16937,Group218.side16937_sound⟩
def t16938 : Card gx false := ⟨Group218.side16938,Group218.side16938_sound⟩
def t16939 : Card gx false := ⟨Group218.side16939,Group218.side16939_sound⟩
def t16940 : Card gx false := ⟨Group218.side16940,Group218.side16940_sound⟩
def t16941 : Card gx false := ⟨Group218.side16941,Group218.side16941_sound⟩
def t16942 : Card gx false := ⟨Group218.side16942,Group218.side16942_sound⟩
def t16943 : Card gx false := ⟨Group218.side16943,Group218.side16943_sound⟩
def t16944 : Card gx false := ⟨Group218.side16944,Group218.side16944_sound⟩
def t16945 : Card gx false := ⟨Group218.side16945,Group218.side16945_sound⟩
def t16946 : Card gx false := ⟨Group218.side16946,Group218.side16946_sound⟩
def t16947 : Card gx false := ⟨Group218.side16947,Group218.side16947_sound⟩
def t16948 : Card gx false := ⟨Group218.side16948,Group218.side16948_sound⟩
def t16949 : Card gx false := ⟨Group218.side16949,Group218.side16949_sound⟩
def t16950 : Card gx false := ⟨Group218.side16950,Group218.side16950_sound⟩
def t16951 : Card gx false := ⟨Group218.side16951,Group218.side16951_sound⟩
def t16952 : Card gx false := ⟨Group218.side16952,Group218.side16952_sound⟩
def t16953 : Card gx false := ⟨Group218.side16953,Group218.side16953_sound⟩
def t16954 : Card gx false := ⟨Group218.side16954,Group218.side16954_sound⟩
def t16955 : Card gx false := ⟨Group218.side16955,Group218.side16955_sound⟩
def t16956 : Card gx false := ⟨Group218.side16956,Group218.side16956_sound⟩
def t16957 : Card gx false := ⟨Group218.side16957,Group218.side16957_sound⟩
def t16958 : Card gx false := ⟨Group218.side16958,Group218.side16958_sound⟩
def t16959 : Card gx false := ⟨Group218.side16959,Group218.side16959_sound⟩
def t16960 : Card gx false := ⟨Group218.side16960,Group218.side16960_sound⟩
def t16961 : Card gx false := ⟨Group218.side16961,Group218.side16961_sound⟩
def t16962 : Card gx false := ⟨Group218.side16962,Group218.side16962_sound⟩
def t16963 : Card gx false := ⟨Group218.side16963,Group218.side16963_sound⟩
def t16964 : Card gx false := ⟨Group218.side16964,Group218.side16964_sound⟩
def t16965 : Card gx false := ⟨Group218.side16965,Group218.side16965_sound⟩
def t16966 : Card gx false := ⟨Group218.side16966,Group218.side16966_sound⟩
def t16967 : Card gx false := ⟨Group218.side16967,Group218.side16967_sound⟩
def t16968 : Card gx false := ⟨Group218.side16968,Group218.side16968_sound⟩
def t16969 : Card gx false := ⟨Group218.side16969,Group218.side16969_sound⟩
def t16970 : Card gx false := ⟨Group218.side16970,Group218.side16970_sound⟩
def t16971 : Card gx false := ⟨Group218.side16971,Group218.side16971_sound⟩
def t16972 : Card gx false := ⟨Group218.side16972,Group218.side16972_sound⟩
def t16973 : Card gx false := ⟨Group218.side16973,Group218.side16973_sound⟩
def t16974 : Card gx false := ⟨Group218.side16974,Group218.side16974_sound⟩
def t16975 : Card gx false := ⟨Group218.side16975,Group218.side16975_sound⟩
def t16976 : Card gx false := ⟨Group218.side16976,Group218.side16976_sound⟩
def t16977 : Card gy true := ⟨Group218.side16977,Group218.side16977_sound⟩
def t16978 : Card gy true := ⟨Group218.side16978,Group218.side16978_sound⟩
def t16979 : Card gx false := ⟨Group218.side16979,Group218.side16979_sound⟩
def t16980 : Card gx false := ⟨Group218.side16980,Group218.side16980_sound⟩
def t16981 : Card gx false := ⟨Group218.side16981,Group218.side16981_sound⟩
def t16982 : Card gx false := ⟨Group218.side16982,Group218.side16982_sound⟩
def t16983 : Card gx false := ⟨Group218.side16983,Group218.side16983_sound⟩
def t16984 : Card gx false := ⟨Group218.side16984,Group218.side16984_sound⟩
def t16985 : Card gx false := ⟨Group218.side16985,Group218.side16985_sound⟩
def t16986 : Card gx false := ⟨Group218.side16986,Group218.side16986_sound⟩
def t16987 : Card gx false := ⟨Group218.side16987,Group218.side16987_sound⟩
def t16988 : Card gx false := ⟨Group219.side16988,Group219.side16988_sound⟩
def t16989 : Card gx false := ⟨Group219.side16989,Group219.side16989_sound⟩
def t16990 : Card gx false := ⟨Group219.side16990,Group219.side16990_sound⟩
def t16991 : Card gx false := ⟨Group219.side16991,Group219.side16991_sound⟩
def t16992 : Card gx false := ⟨Group219.side16992,Group219.side16992_sound⟩
def t16993 : Card gx false := ⟨Group219.side16993,Group219.side16993_sound⟩
def t16994 : Card gx false := ⟨Group219.side16994,Group219.side16994_sound⟩
def t16995 : Card gx false := ⟨Group219.side16995,Group219.side16995_sound⟩
def t16996 : Card gx false := ⟨Group219.side16996,Group219.side16996_sound⟩
def t16997 : Card gx false := ⟨Group219.side16997,Group219.side16997_sound⟩
def t16998 : Card gx false := ⟨Group219.side16998,Group219.side16998_sound⟩
def t16999 : Card gy true := ⟨Group219.side16999,Group219.side16999_sound⟩
def t17000 : Card gx false := ⟨Group219.side17000,Group219.side17000_sound⟩
def t17001 : Card gy true := ⟨Group219.side17001,Group219.side17001_sound⟩
def t17002 : Card gy true := ⟨Group219.side17002,Group219.side17002_sound⟩
def t17003 : Card gy true := ⟨Group219.side17003,Group219.side17003_sound⟩
def t17004 : Card gy true := ⟨Group219.side17004,Group219.side17004_sound⟩
def t17005 : Card gy true := ⟨Group219.side17005,Group219.side17005_sound⟩
def t17006 : Card gy true := ⟨Group219.side17006,Group219.side17006_sound⟩
def t17007 : Card gx false := ⟨Group219.side17007,Group219.side17007_sound⟩
def t17008 : Card gx false := ⟨Group219.side17008,Group219.side17008_sound⟩
def t17009 : Card gx false := ⟨Group219.side17009,Group219.side17009_sound⟩
def t17010 : Card gx false := ⟨Group219.side17010,Group219.side17010_sound⟩
def t17011 : Card gy true := ⟨Group219.side17011,Group219.side17011_sound⟩
def t17012 : Card gx false := ⟨Group219.side17012,Group219.side17012_sound⟩
def t17013 : Card gx false := ⟨Group219.side17013,Group219.side17013_sound⟩
def t17014 : Card gx false := ⟨Group219.side17014,Group219.side17014_sound⟩
def t17015 : Card gx false := ⟨Group219.side17015,Group219.side17015_sound⟩
def t17016 : Card gx false := ⟨Group219.side17016,Group219.side17016_sound⟩
def t17017 : Card gx false := ⟨Group219.side17017,Group219.side17017_sound⟩
def t17018 : Card gx false := ⟨Group219.side17018,Group219.side17018_sound⟩
def t17019 : Card gx false := ⟨Group219.side17019,Group219.side17019_sound⟩
def t17020 : Card gx false := ⟨Group219.side17020,Group219.side17020_sound⟩
def t17021 : Card gx false := ⟨Group219.side17021,Group219.side17021_sound⟩
def t17022 : Card gx false := ⟨Group219.side17022,Group219.side17022_sound⟩
def t17023 : Card gx false := ⟨Group219.side17023,Group219.side17023_sound⟩
def t17024 : Card gx false := ⟨Group219.side17024,Group219.side17024_sound⟩
def t17025 : Card gy true := ⟨Group219.side17025,Group219.side17025_sound⟩
def t17026 : Card gy true := ⟨Group219.side17026,Group219.side17026_sound⟩
def t17027 : Card gy true := ⟨Group219.side17027,Group219.side17027_sound⟩
def t17028 : Card gy true := ⟨Group219.side17028,Group219.side17028_sound⟩
def t17029 : Card gx false := ⟨Group219.side17029,Group219.side17029_sound⟩
def t17030 : Card gx false := ⟨Group219.side17030,Group219.side17030_sound⟩
def t17031 : Card gx false := ⟨Group219.side17031,Group219.side17031_sound⟩
def t17032 : Card gx false := ⟨Group219.side17032,Group219.side17032_sound⟩
def t17033 : Card gx false := ⟨Group219.side17033,Group219.side17033_sound⟩
def t17034 : Card gx false := ⟨Group219.side17034,Group219.side17034_sound⟩
def t17035 : Card gx false := ⟨Group219.side17035,Group219.side17035_sound⟩
def t17036 : Card gx false := ⟨Group219.side17036,Group219.side17036_sound⟩
def t17037 : Card gx false := ⟨Group219.side17037,Group219.side17037_sound⟩
def t17038 : Card gx false := ⟨Group219.side17038,Group219.side17038_sound⟩
def t17039 : Card gx false := ⟨Group219.side17039,Group219.side17039_sound⟩
def t17040 : Card gx false := ⟨Group219.side17040,Group219.side17040_sound⟩
def t17041 : Card gx false := ⟨Group219.side17041,Group219.side17041_sound⟩
def t17042 : Card gx false := ⟨Group219.side17042,Group219.side17042_sound⟩
def t17043 : Card gx false := ⟨Group219.side17043,Group219.side17043_sound⟩
def t17044 : Card gx false := ⟨Group219.side17044,Group219.side17044_sound⟩
def t17045 : Card gx false := ⟨Group219.side17045,Group219.side17045_sound⟩
def t17046 : Card gx false := ⟨Group219.side17046,Group219.side17046_sound⟩
def t17047 : Card gx false := ⟨Group219.side17047,Group219.side17047_sound⟩
def t17048 : Card gx false := ⟨Group219.side17048,Group219.side17048_sound⟩
def t17049 : Card gx false := ⟨Group219.side17049,Group219.side17049_sound⟩
def t17050 : Card gx false := ⟨Group219.side17050,Group219.side17050_sound⟩
def t17051 : Card gx false := ⟨Group219.side17051,Group219.side17051_sound⟩
def t17052 : Card gx false := ⟨Group220.side17052,Group220.side17052_sound⟩
def t17053 : Card gx false := ⟨Group220.side17053,Group220.side17053_sound⟩
def t17054 : Card gx false := ⟨Group220.side17054,Group220.side17054_sound⟩
def t17055 : Card gx false := ⟨Group220.side17055,Group220.side17055_sound⟩
def t17056 : Card gy true := ⟨Group220.side17056,Group220.side17056_sound⟩
def t17057 : Card gy true := ⟨Group220.side17057,Group220.side17057_sound⟩
def t17058 : Card gy true := ⟨Group220.side17058,Group220.side17058_sound⟩
def t17059 : Card gx false := ⟨Group220.side17059,Group220.side17059_sound⟩
def t17060 : Card gy true := ⟨Group220.side17060,Group220.side17060_sound⟩
def t17061 : Card gy true := ⟨Group220.side17061,Group220.side17061_sound⟩
def t17062 : Card gx false := ⟨Group220.side17062,Group220.side17062_sound⟩
def t17063 : Card gx false := ⟨Group220.side17063,Group220.side17063_sound⟩
def t17064 : Card gx false := ⟨Group220.side17064,Group220.side17064_sound⟩
def t17065 : Card gx false := ⟨Group220.side17065,Group220.side17065_sound⟩
def t17066 : Card gx false := ⟨Group220.side17066,Group220.side17066_sound⟩
def t17067 : Card gx false := ⟨Group220.side17067,Group220.side17067_sound⟩
def t17068 : Card gx false := ⟨Group220.side17068,Group220.side17068_sound⟩
def t17069 : Card gy true := ⟨Group220.side17069,Group220.side17069_sound⟩
def t17070 : Card gy true := ⟨Group220.side17070,Group220.side17070_sound⟩
def t17071 : Card gx false := ⟨Group220.side17071,Group220.side17071_sound⟩
def t17072 : Card gx false := ⟨Group220.side17072,Group220.side17072_sound⟩
def t17073 : Card gx false := ⟨Group220.side17073,Group220.side17073_sound⟩
def t17074 : Card gx false := ⟨Group220.side17074,Group220.side17074_sound⟩
def t17075 : Card gx false := ⟨Group220.side17075,Group220.side17075_sound⟩
def t17076 : Card gx false := ⟨Group220.side17076,Group220.side17076_sound⟩
def t17077 : Card gx false := ⟨Group220.side17077,Group220.side17077_sound⟩
def t17078 : Card gx false := ⟨Group220.side17078,Group220.side17078_sound⟩
def t17079 : Card gx false := ⟨Group220.side17079,Group220.side17079_sound⟩
def t17080 : Card gx false := ⟨Group220.side17080,Group220.side17080_sound⟩
def t17081 : Card gx false := ⟨Group220.side17081,Group220.side17081_sound⟩
def t17082 : Card gy true := ⟨Group220.side17082,Group220.side17082_sound⟩
def t17083 : Card gy true := ⟨Group220.side17083,Group220.side17083_sound⟩
def t17084 : Card gx false := ⟨Group220.side17084,Group220.side17084_sound⟩
def t17085 : Card gx false := ⟨Group220.side17085,Group220.side17085_sound⟩
def t17086 : Card gx false := ⟨Group220.side17086,Group220.side17086_sound⟩
def t17087 : Card gx false := ⟨Group220.side17087,Group220.side17087_sound⟩
def t17088 : Card gx false := ⟨Group220.side17088,Group220.side17088_sound⟩
def t17089 : Card gx false := ⟨Group220.side17089,Group220.side17089_sound⟩
def t17090 : Card gx false := ⟨Group220.side17090,Group220.side17090_sound⟩
def t17091 : Card gx false := ⟨Group220.side17091,Group220.side17091_sound⟩
def t17092 : Card gx false := ⟨Group220.side17092,Group220.side17092_sound⟩
def t17093 : Card gx false := ⟨Group220.side17093,Group220.side17093_sound⟩
def t17094 : Card gx false := ⟨Group220.side17094,Group220.side17094_sound⟩
def t17095 : Card gx false := ⟨Group220.side17095,Group220.side17095_sound⟩
def t17096 : Card gx false := ⟨Group220.side17096,Group220.side17096_sound⟩
def t17097 : Card gx false := ⟨Group220.side17097,Group220.side17097_sound⟩
def t17098 : Card gx false := ⟨Group220.side17098,Group220.side17098_sound⟩

def tree11 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 343000000000000000000000000
(.left false 250000000000000000000000000
(.right false 171500000000000000000000000
(.stop 95 t16206 t16207)
(.left false 125000000000000000000000000
(.stop 95 t16208 t16209)
(.right false 257250000000000000000000000
(.stop 95 t16210 t16211)
(.stop 95 t16210 t16212))))
(.right false 171500000000000000000000000
(.left false 375000000000000000000000000
(.stop 95 t16213 t16207)
(.stop 95 t16214 t16207))
(.left false 375000000000000000000000000
(.right false 257250000000000000000000000
(.stop 95 t16213 t16211)
(.stop 95 t16213 t16212))
(.right false 257250000000000000000000000
(.stop 95 t16214 t16211)
(.left true 105000000000000000000000000
(.stop 95 t16216 t16212)
(.stop 95 t16215 t16212))))))
(.left false 250000000000000000000000000
(.right false 514500000000000000000000000
(.left false 125000000000000000000000000
(.stop 95 t16208 t16217)
(.right true 105000000000000000000000000
(.stop 95 t16210 t16219)
(.stop 127 t16210 t16218)))
(.left false 125000000000000000000000000
(.stop 95 t16208 t16220)
(.right true 105000000000000000000000000
(.stop 95 t16210 t16222)
(.stop 127 t16210 t16221))))
(.right false 514500000000000000000000000
(.left false 375000000000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t16213 t16219)
(.left true 105000000000000000000000000
(.stop 95 t16224 t16218)
(.stop 127 t16223 t16218)))
(.right true 105000000000000000000000000
(.stop 127 t16214 t16219)
(.left true 105000000000000000000000000
(.stop 127 t16216 t16218)
(.right false 428750000000000000000000000
(.stop 95 t16215 t16225)
(.stop 95 t16215 t16226)))))
(.left false 375000000000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t16213 t16222)
(.left true 105000000000000000000000000
(.stop 127 t16224 t16221)
(.stop 127 t16223 t16221)))
(.right true 105000000000000000000000000
(.stop 127 t16214 t16222)
(.left true 105000000000000000000000000
(.stop 127 t16216 t16221)
(.stop 127 t16215 t16221)))))))
(.right false 343000000000000000000000000
(.left false 750000000000000000000000000
(.right false 171500000000000000000000000
(.left false 625000000000000000000000000
(.stop 95 t16227 t16207)
(.stop 95 t16228 t16207))
(.right false 257250000000000000000000000
(.left true 105000000000000000000000000
(.stop 95 t16230 t16211)
(.stop 127 t16229 t16211))
(.left true 105000000000000000000000000
(.left false 625000000000000000000000000
(.stop 95 t16233 t16212)
(.stop 95 t16234 t16212))
(.right true 105000000000000000000000000
(.stop 95 t16229 t16232)
(.stop 127 t16229 t16231)))))
(.right false 171500000000000000000000000
(.right false 85750000000000000000000000
(.stop 95 t16235 t16236)
(.stop 95 t16235 t16237))
(.right false 257250000000000000000000000
(.left true 105000000000000000000000000
(.stop 95 t16239 t16211)
(.stop 127 t16238 t16211))
(.left true 105000000000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t16239 t16232)
(.stop 127 t16239 t16231))
(.right true 105000000000000000000000000
(.stop 95 t16238 t16232)
(.stop 127 t16238 t16231))))))
(.left false 750000000000000000000000000
(.right false 514500000000000000000000000
(.right true 105000000000000000000000000
(.left true 105000000000000000000000000
(.stop 127 t16230 t16219)
(.stop 255 t16229 t16219))
(.left true 105000000000000000000000000
(.left true 61250000000000000000000000
(.stop 95 t16243 t16218)
(.stop 159 t16242 t16218))
(.right false 428750000000000000000000000
(.left false 625000000000000000000000000
(.stop 95 t16240 t16225)
(.stop 95 t16241 t16225))
(.left false 625000000000000000000000000
(.stop 95 t16240 t16226)
(.stop 95 t16241 t16226)))))
(.right true 105000000000000000000000000
(.left true 105000000000000000000000000
(.stop 127 t16230 t16222)
(.stop 191 t16229 t16222))
(.left true 105000000000000000000000000
(.left true 61250000000000000000000000
(.stop 95 t16243 t16221)
(.stop 127 t16242 t16221))
(.left false 625000000000000000000000000
(.right true 131250000000000000000000000
(.stop 127 t16240 t16245)
(.stop 127 t16240 t16244))
(.right true 131250000000000000000000000
(.stop 127 t16241 t16245)
(.stop 127 t16241 t16244))))))
(.right false 514500000000000000000000000
(.right true 105000000000000000000000000
(.left true 105000000000000000000000000
(.stop 127 t16239 t16219)
(.stop 127 t16238 t16219))
(.left true 105000000000000000000000000
(.left true 61250000000000000000000000
(.stop 95 t16249 t16218)
(.stop 127 t16248 t16218))
(.right false 428750000000000000000000000
(.stop 127 t16238 t16225)
(.left false 875000000000000000000000000
(.stop 95 t16246 t16226)
(.stop 95 t16247 t16226)))))
(.right true 105000000000000000000000000
(.left true 105000000000000000000000000
(.stop 127 t16239 t16222)
(.stop 127 t16238 t16222))
(.left true 105000000000000000000000000
(.left true 61250000000000000000000000
(.stop 95 t16249 t16221)
(.stop 127 t16248 t16221))
(.right true 131250000000000000000000000
(.stop 159 t16238 t16245)
(.left true 131250000000000000000000000
(.stop 127 t16251 t16244)
(.stop 127 t16250 t16244)))))))))

theorem tree11_ok : Route.test 92 359 63251163797886 tree11 x1 y1 = true := by
  decide +kernel

def tree10 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 343000000000000000000000000
(.left false 250000000000000000000000000
(.right false 171500000000000000000000000
(.left false 125000000000000000000000000
(.stop 95 t16208 t16252)
(.right false 85750000000000000000000000
(.stop 95 t16210 t16253)
(.stop 127 t16210 t16254)))
(.right false 257250000000000000000000000
(.left false 125000000000000000000000000
(.stop 127 t16208 t16255)
(.left false 187500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16256 t16257)
(.stop 95 t16256 t16258))
(.right true 163750000000000000000000000
(.stop 95 t16259 t16257)
(.right false 214375000000000000000000000
(.stop 95 t16259 t16260)
(.stop 95 t16259 t16261)))))
(.left false 125000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16208 t16262)
(.left false 62500000000000000000000000
(.stop 95 t16263 t16264)
(.stop 127 t16265 t16264)))
(.left false 187500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16256 t16262)
(.right false 300125000000000000000000000
(.stop 95 t16256 t16266)
(.stop 159 t16256 t16267)))
(.right true 163750000000000000000000000
(.stop 95 t16259 t16262)
(.left true 105000000000000000000000000
(.right false 300125000000000000000000000
(.stop 95 t16269 t16266)
(.stop 127 t16269 t16267))
(.right false 300125000000000000000000000
(.stop 127 t16268 t16266)
(.stop 127 t16268 t16267))))))))
(.right false 171500000000000000000000000
(.left false 375000000000000000000000000
(.right false 85750000000000000000000000
(.stop 95 t16213 t16253)
(.right true 163750000000000000000000000
(.stop 95 t16213 t16270)
(.right false 128625000000000000000000000
(.stop 95 t16213 t16271)
(.stop 95 t16213 t16272))))
(.right false 85750000000000000000000000
(.stop 127 t16214 t16253)
(.right true 163750000000000000000000000
(.stop 95 t16214 t16270)
(.left true 105000000000000000000000000
(.stop 95 t16216 t16273)
(.stop 127 t16215 t16273)))))
(.right false 257250000000000000000000000
(.left false 375000000000000000000000000
(.left true 105000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16224 t16257)
(.right false 214375000000000000000000000
(.stop 95 t16224 t16260)
(.stop 127 t16224 t16261)))
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16223 t16274)
(.stop 127 t16223 t16260))
(.right true 163750000000000000000000000
(.stop 95 t16223 t16275)
(.left false 312500000000000000000000000
(.stop 127 t16276 t16261)
(.stop 127 t16277 t16261)))))
(.left true 105000000000000000000000000
(.right false 214375000000000000000000000
(.stop 127 t16216 t16278)
(.right true 163750000000000000000000000
(.stop 95 t16216 t16275)
(.stop 127 t16216 t16261)))
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16215 t16274)
(.stop 127 t16215 t16260))
(.right true 163750000000000000000000000
(.stop 95 t16215 t16275)
(.stop 191 t16215 t16261)))))
(.left false 375000000000000000000000000
(.left true 105000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16224 t16262)
(.left true 61250000000000000000000000
(.stop 127 t16282 t16264)
(.right false 300125000000000000000000000
(.stop 127 t16281 t16266)
(.stop 191 t16281 t16267))))
(.right true 163750000000000000000000000
(.stop 95 t16223 t16262)
(.left false 312500000000000000000000000
(.right false 300125000000000000000000000
(.stop 127 t16276 t16266)
(.stop 159 t16276 t16267))
(.right false 300125000000000000000000000
(.stop 159 t16277 t16266)
(.right true 193437500000000000000000000
(.stop 95 t16277 t16279)
(.stop 127 t16277 t16280))))))
(.left true 105000000000000000000000000
(.left true 61250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16288 t16262)
(.stop 127 t16288 t16264))
(.right true 163750000000000000000000000
(.stop 95 t16287 t16262)
(.right false 300125000000000000000000000
(.stop 127 t16287 t16266)
(.stop 159 t16287 t16267))))
(.right true 163750000000000000000000000
(.stop 95 t16215 t16262)
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t16215 t16283)
(.stop 159 t16215 t16284))
(.right true 193437500000000000000000000
(.stop 127 t16215 t16279)
(.left false 437500000000000000000000000
(.stop 127 t16285 t16280)
(.stop 159 t16286 t16280))))))))))
(.right false 514500000000000000000000000
(.left false 250000000000000000000000000
(.left false 125000000000000000000000000
(.right false 428750000000000000000000000
(.left false 62500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16263 t16289)
(.right false 385875000000000000000000000
(.stop 95 t16263 t16290)
(.stop 127 t16263 t16291)))
(.right true 163750000000000000000000000
(.stop 95 t16265 t16289)
(.right false 385875000000000000000000000
(.stop 127 t16265 t16290)
(.right true 193437500000000000000000000
(.stop 95 t16265 t16292)
(.stop 127 t16265 t16293)))))
(.left false 62500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16263 t16294)
(.right true 193437500000000000000000000
(.stop 95 t16263 t16295)
(.right false 471625000000000000000000000
(.stop 127 t16263 t16296)
(.stop 127 t16263 t16297))))
(.right true 163750000000000000000000000
(.stop 95 t16265 t16294)
(.right true 193437500000000000000000000
(.stop 95 t16265 t16295)
(.right false 471625000000000000000000000
(.stop 191 t16265 t16296)
(.left true 105000000000000000000000000
(.stop 159 t16299 t16297)
(.stop 159 t16298 t16297)))))))
(.right false 428750000000000000000000000
(.left false 187500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16256 t16289)
(.left true 105000000000000000000000000
(.right false 385875000000000000000000000
(.stop 127 t16301 t16290)
(.right true 193437500000000000000000000
(.stop 95 t16301 t16292)
(.stop 127 t16301 t16293)))
(.right false 385875000000000000000000000
(.stop 159 t16300 t16290)
(.right true 193437500000000000000000000
(.stop 95 t16300 t16292)
(.stop 127 t16300 t16293)))))
(.left true 105000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16269 t16289)
(.right false 385875000000000000000000000
(.stop 159 t16269 t16290)
(.left true 61250000000000000000000000
(.stop 127 t16303 t16291)
(.stop 159 t16302 t16291))))
(.right true 163750000000000000000000000
(.stop 95 t16268 t16289)
(.right false 385875000000000000000000000
(.stop 191 t16268 t16290)
(.right true 193437500000000000000000000
(.stop 95 t16268 t16292)
(.stop 159 t16268 t16293))))))
(.left false 187500000000000000000000000
(.left true 105000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16301 t16294)
(.right true 193437500000000000000000000
(.stop 95 t16301 t16295)
(.right false 471625000000000000000000000
(.stop 159 t16301 t16296)
(.left true 61250000000000000000000000
(.stop 127 t16307 t16297)
(.stop 159 t16306 t16297)))))
(.right true 163750000000000000000000000
(.stop 95 t16300 t16294)
(.right true 193437500000000000000000000
(.stop 95 t16300 t16295)
(.right false 471625000000000000000000000
(.stop 159 t16300 t16296)
(.left false 156250000000000000000000000
(.stop 127 t16304 t16297)
(.stop 159 t16305 t16297))))))
(.left true 105000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16269 t16294)
(.left true 61250000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t16303 t16295)
(.right false 471625000000000000000000000
(.stop 127 t16303 t16296)
(.stop 127 t16303 t16297)))
(.right true 193437500000000000000000000
(.stop 95 t16302 t16295)
(.right false 471625000000000000000000000
(.stop 127 t16302 t16296)
(.stop 159 t16302 t16297)))))
(.right true 163750000000000000000000000
(.stop 95 t16268 t16294)
(.right true 193437500000000000000000000
(.stop 95 t16268 t16295)
(.right false 471625000000000000000000000
(.stop 191 t16268 t16296)
(.left false 218750000000000000000000000
(.stop 159 t16308 t16297)
(.stop 159 t16309 t16297)))))))))
(.left false 375000000000000000000000000
(.right false 428750000000000000000000000
(.left true 105000000000000000000000000
(.left true 61250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16282 t16289)
(.right false 385875000000000000000000000
(.stop 127 t16282 t16290)
(.right true 193437500000000000000000000
(.stop 95 t16282 t16292)
(.stop 127 t16282 t16293))))
(.right true 163750000000000000000000000
(.stop 95 t16281 t16289)
(.left false 312500000000000000000000000
(.right false 385875000000000000000000000
(.stop 127 t16312 t16290)
(.stop 159 t16312 t16291))
(.right false 385875000000000000000000000
(.stop 159 t16313 t16290)
(.stop 159 t16313 t16291)))))
(.left false 312500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16276 t16289)
(.right true 193437500000000000000000000
(.stop 95 t16276 t16310)
(.right false 385875000000000000000000000
(.stop 159 t16276 t16311)
(.stop 159 t16276 t16293))))
(.right true 163750000000000000000000000
(.stop 95 t16277 t16289)
(.right true 193437500000000000000000000
(.stop 127 t16277 t16310)
(.right false 385875000000000000000000000
(.stop 159 t16277 t16311)
(.stop 191 t16277 t16293))))))
(.left true 105000000000000000000000000
(.left true 61250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16282 t16294)
(.right true 193437500000000000000000000
(.stop 95 t16282 t16295)
(.right false 471625000000000000000000000
(.stop 159 t16282 t16296)
(.left false 312500000000000000000000000
(.stop 159 t16316 t16297)
(.stop 159 t16317 t16297)))))
(.left false 312500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16312 t16294)
(.right true 193437500000000000000000000
(.stop 95 t16312 t16295)
(.right false 471625000000000000000000000
(.stop 159 t16312 t16296)
(.stop 159 t16312 t16297))))
(.right true 163750000000000000000000000
(.stop 95 t16313 t16294)
(.right true 193437500000000000000000000
(.stop 95 t16313 t16295)
(.right false 471625000000000000000000000
(.stop 159 t16313 t16296)
(.stop 159 t16313 t16297))))))
(.left false 312500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16276 t16294)
(.right true 193437500000000000000000000
(.stop 127 t16276 t16295)
(.right false 471625000000000000000000000
(.stop 191 t16276 t16296)
(.stop 319 t16276 t16297))))
(.right true 163750000000000000000000000
(.stop 95 t16277 t16294)
(.right true 193437500000000000000000000
(.stop 127 t16277 t16295)
(.right false 471625000000000000000000000
(.stop 255 t16277 t16296)
(.left true 131250000000000000000000000
(.stop 191 t16315 t16297)
(.stop 191 t16314 t16297))))))))
(.right false 428750000000000000000000000
(.left true 105000000000000000000000000
(.left true 61250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16288 t16289)
(.right false 385875000000000000000000000
(.stop 127 t16288 t16290)
(.stop 159 t16288 t16291)))
(.right true 163750000000000000000000000
(.stop 95 t16287 t16289)
(.right false 385875000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t16287 t16318)
(.stop 159 t16287 t16311))
(.right true 193437500000000000000000000
(.stop 95 t16287 t16292)
(.stop 159 t16287 t16293)))))
(.right true 163750000000000000000000000
(.stop 127 t16215 t16289)
(.right true 193437500000000000000000000
(.stop 127 t16215 t16310)
(.right false 385875000000000000000000000
(.left false 437500000000000000000000000
(.stop 159 t16285 t16311)
(.stop 159 t16286 t16311))
(.left false 437500000000000000000000000
(.stop 191 t16285 t16293)
(.stop 255 t16286 t16293))))))
(.left true 105000000000000000000000000
(.left true 61250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16288 t16294)
(.right true 193437500000000000000000000
(.stop 95 t16288 t16295)
(.right false 471625000000000000000000000
(.stop 159 t16288 t16296)
(.left true 32812500000000000000000000
(.stop 127 t16327 t16297)
(.stop 159 t16326 t16297)))))
(.right true 163750000000000000000000000
(.stop 95 t16287 t16294)
(.right true 193437500000000000000000000
(.stop 127 t16287 t16295)
(.left false 437500000000000000000000000
(.right false 471625000000000000000000000
(.stop 159 t16324 t16296)
(.stop 159 t16324 t16297))
(.stop 255 t16325 t16321)))))
(.right true 163750000000000000000000000
(.stop 127 t16215 t16294)
(.left true 131250000000000000000000000
(.left false 437500000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t16322 t16295)
(.stop 255 t16322 t16321))
(.right true 193437500000000000000000000
(.stop 127 t16323 t16295)
(.stop 255 t16323 t16321)))
(.left false 437500000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t16319 t16295)
(.right false 471625000000000000000000000
(.stop 191 t16319 t16296)
(.stop 191 t16319 t16297)))
(.right true 193437500000000000000000000
(.stop 127 t16320 t16295)
(.stop 359 t16320 t16321)))))))))
(.left false 250000000000000000000000000
(.left false 125000000000000000000000000
(.right false 600250000000000000000000000
(.left false 62500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16263 t16328)
(.right true 193437500000000000000000000
(.stop 95 t16263 t16329)
(.right false 557375000000000000000000000
(.left false 31250000000000000000000000
(.stop 127 t16330 t16331)
(.stop 127 t16332 t16331))
(.left false 31250000000000000000000000
(.stop 127 t16330 t16333)
(.stop 159 t16332 t16333)))))
(.right true 163750000000000000000000000
(.stop 95 t16265 t16328)
(.right true 193437500000000000000000000
(.stop 95 t16265 t16329)
(.right false 557375000000000000000000000
(.left true 105000000000000000000000000
(.left false 93750000000000000000000000
(.stop 127 t16336 t16331)
(.stop 159 t16337 t16331))
(.left false 93750000000000000000000000
(.stop 127 t16334 t16331)
(.stop 159 t16335 t16331)))
(.left true 105000000000000000000000000
(.left false 93750000000000000000000000
(.stop 159 t16336 t16333)
(.stop 191 t16337 t16333))
(.left false 93750000000000000000000000
(.stop 127 t16334 t16333)
(.stop 159 t16335 t16333)))))))
(.left false 62500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16263 t16338)
(.right true 193437500000000000000000000
(.stop 95 t16263 t16339)
(.right false 643125000000000000000000000
(.left false 31250000000000000000000000
(.stop 127 t16330 t16340)
(.stop 159 t16332 t16340))
(.left false 31250000000000000000000000
(.stop 127 t16330 t16341)
(.stop 159 t16332 t16341)))))
(.right true 163750000000000000000000000
(.stop 95 t16265 t16338)
(.left true 105000000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t16299 t16339)
(.right false 643125000000000000000000000
(.left false 93750000000000000000000000
(.stop 159 t16336 t16340)
(.stop 191 t16337 t16340))
(.left false 93750000000000000000000000
(.stop 159 t16336 t16341)
(.stop 191 t16337 t16341))))
(.right true 193437500000000000000000000
(.stop 95 t16298 t16339)
(.left false 93750000000000000000000000
(.right false 643125000000000000000000000
(.stop 127 t16334 t16340)
(.stop 127 t16334 t16341))
(.right false 643125000000000000000000000
(.stop 159 t16335 t16340)
(.stop 127 t16335 t16341))))))))
(.left false 187500000000000000000000000
(.right false 600250000000000000000000000
(.left true 105000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16301 t16328)
(.left true 61250000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t16307 t16329)
(.right false 557375000000000000000000000
(.stop 159 t16307 t16331)
(.stop 191 t16307 t16333)))
(.right true 193437500000000000000000000
(.stop 95 t16306 t16329)
(.right false 557375000000000000000000000
(.stop 191 t16306 t16331)
(.stop 191 t16306 t16333)))))
(.right true 163750000000000000000000000
(.stop 95 t16300 t16328)
(.left false 156250000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t16304 t16329)
(.stop 255 t16304 t16342))
(.right true 193437500000000000000000000
(.stop 95 t16305 t16329)
(.stop 255 t16305 t16342)))))
(.left true 105000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16301 t16338)
(.left true 61250000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t16307 t16339)
(.right false 643125000000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t16307 t16344)
(.stop 159 t16307 t16345))
(.stop 191 t16307 t16341)))
(.right true 193437500000000000000000000
(.stop 95 t16306 t16339)
(.right false 643125000000000000000000000
(.stop 255 t16306 t16340)
(.stop 159 t16306 t16341)))))
(.right true 163750000000000000000000000
(.stop 95 t16300 t16338)
(.left false 156250000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t16304 t16339)
(.stop 191 t16304 t16343))
(.right true 193437500000000000000000000
(.stop 95 t16305 t16339)
(.stop 191 t16305 t16343))))))
(.right false 600250000000000000000000000
(.left true 105000000000000000000000000
(.left true 61250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16303 t16328)
(.right true 193437500000000000000000000
(.stop 95 t16303 t16329)
(.right false 557375000000000000000000000
(.stop 159 t16303 t16331)
(.left true 32812500000000000000000000
(.stop 159 t16347 t16333)
(.stop 159 t16346 t16333)))))
(.right true 163750000000000000000000000
(.stop 95 t16302 t16328)
(.right true 193437500000000000000000000
(.stop 95 t16302 t16329)
(.right false 557375000000000000000000000
(.stop 159 t16302 t16331)
(.stop 191 t16302 t16333)))))
(.right true 163750000000000000000000000
(.stop 95 t16268 t16328)
(.right true 193437500000000000000000000
(.stop 127 t16268 t16329)
(.left false 218750000000000000000000000
(.stop 255 t16308 t16342)
(.right false 557375000000000000000000000
(.stop 159 t16309 t16331)
(.stop 159 t16309 t16333))))))
(.left true 105000000000000000000000000
(.left true 61250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16303 t16338)
(.right true 193437500000000000000000000
(.stop 95 t16303 t16339)
(.right false 643125000000000000000000000
(.left true 32812500000000000000000000
(.stop 159 t16347 t16340)
(.stop 159 t16346 t16340))
(.left true 32812500000000000000000000
(.stop 159 t16347 t16341)
(.stop 159 t16346 t16341)))))
(.right true 163750000000000000000000000
(.stop 95 t16302 t16338)
(.right true 193437500000000000000000000
(.stop 95 t16302 t16339)
(.right false 643125000000000000000000000
(.stop 191 t16302 t16340)
(.stop 159 t16302 t16341)))))
(.right true 163750000000000000000000000
(.stop 95 t16268 t16338)
(.left false 218750000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t16308 t16339)
(.stop 191 t16308 t16343))
(.right true 193437500000000000000000000
(.stop 95 t16309 t16339)
(.stop 191 t16309 t16343))))))))
(.left false 375000000000000000000000000
(.left true 105000000000000000000000000
(.right false 600250000000000000000000000
(.left true 61250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16282 t16328)
(.left false 312500000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t16316 t16329)
(.right false 557375000000000000000000000
(.left true 32812500000000000000000000
(.stop 127 t16352 t16331)
(.stop 127 t16351 t16331))
(.left true 32812500000000000000000000
(.stop 159 t16352 t16333)
(.stop 159 t16351 t16333))))
(.right true 193437500000000000000000000
(.stop 95 t16317 t16329)
(.right false 557375000000000000000000000
(.left true 32812500000000000000000000
(.stop 127 t16354 t16331)
(.stop 127 t16353 t16331))
(.left true 32812500000000000000000000
(.stop 159 t16354 t16333)
(.stop 127 t16353 t16333))))))
(.left false 312500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16312 t16328)
(.right true 193437500000000000000000000
(.stop 95 t16312 t16329)
(.right false 557375000000000000000000000
(.stop 159 t16312 t16331)
(.stop 191 t16312 t16333))))
(.right true 163750000000000000000000000
(.stop 95 t16313 t16328)
(.right true 193437500000000000000000000
(.stop 127 t16313 t16329)
(.right false 557375000000000000000000000
(.stop 159 t16313 t16331)
(.stop 159 t16313 t16333))))))
(.left true 61250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16282 t16338)
(.left false 312500000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t16316 t16339)
(.right false 643125000000000000000000000
(.left true 32812500000000000000000000
(.stop 159 t16352 t16340)
(.stop 159 t16351 t16340))
(.left true 32812500000000000000000000
(.stop 159 t16352 t16341)
(.stop 127 t16351 t16341))))
(.right true 193437500000000000000000000
(.stop 95 t16317 t16339)
(.right false 643125000000000000000000000
(.left true 32812500000000000000000000
(.stop 159 t16354 t16340)
(.stop 159 t16353 t16340))
(.left true 32812500000000000000000000
(.stop 159 t16354 t16341)
(.stop 127 t16353 t16341))))))
(.left false 312500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16312 t16338)
(.right true 193437500000000000000000000
(.stop 127 t16312 t16339)
(.right false 643125000000000000000000000
(.stop 159 t16312 t16340)
(.stop 159 t16312 t16341))))
(.right true 163750000000000000000000000
(.stop 95 t16313 t16338)
(.right true 193437500000000000000000000
(.stop 127 t16313 t16339)
(.stop 255 t16313 t16343))))))
(.left false 312500000000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16276 t16328)
(.right true 193437500000000000000000000
(.stop 127 t16276 t16329)
(.left true 131250000000000000000000000
(.right false 557375000000000000000000000
(.stop 191 t16349 t16331)
(.stop 191 t16349 t16333))
(.stop 255 t16348 t16342))))
(.right true 163750000000000000000000000
(.stop 95 t16276 t16338)
(.left true 131250000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t16349 t16339)
(.stop 191 t16349 t16343))
(.stop 319 t16348 t16350))))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16277 t16328)
(.left true 131250000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t16315 t16329)
(.stop 255 t16315 t16342))
(.right true 193437500000000000000000000
(.stop 127 t16314 t16329)
(.stop 255 t16314 t16342))))
(.right true 163750000000000000000000000
(.stop 95 t16277 t16338)
(.left true 131250000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t16315 t16339)
(.stop 191 t16315 t16343))
(.stop 255 t16314 t16350))))))
(.left true 105000000000000000000000000
(.left true 61250000000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16288 t16328)
(.right true 193437500000000000000000000
(.stop 127 t16288 t16329)
(.left true 32812500000000000000000000
(.right false 557375000000000000000000000
(.stop 159 t16327 t16331)
(.left false 437500000000000000000000000
(.stop 159 t16357 t16333)
(.stop 159 t16358 t16333)))
(.right false 557375000000000000000000000
(.stop 159 t16326 t16331)
(.stop 159 t16326 t16333)))))
(.right true 163750000000000000000000000
(.stop 95 t16288 t16338)
(.left true 32812500000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t16327 t16339)
(.right false 643125000000000000000000000
(.left false 437500000000000000000000000
(.stop 159 t16357 t16340)
(.stop 159 t16358 t16340))
(.left false 437500000000000000000000000
(.stop 159 t16357 t16341)
(.stop 159 t16358 t16341))))
(.right true 193437500000000000000000000
(.stop 95 t16326 t16339)
(.right false 643125000000000000000000000
(.stop 159 t16326 t16340)
(.stop 159 t16326 t16341))))))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16287 t16328)
(.left false 437500000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t16324 t16329)
(.stop 319 t16324 t16342))
(.right true 193437500000000000000000000
(.stop 127 t16325 t16329)
(.stop 255 t16325 t16342))))
(.right true 163750000000000000000000000
(.stop 95 t16287 t16338)
(.left false 437500000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t16324 t16339)
(.stop 191 t16324 t16343))
(.right true 193437500000000000000000000
(.stop 127 t16325 t16339)
(.stop 191 t16325 t16343))))))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t16215 t16328)
(.left true 131250000000000000000000000
(.left false 437500000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t16322 t16329)
(.stop 255 t16322 t16342))
(.right true 193437500000000000000000000
(.stop 127 t16323 t16329)
(.stop 255 t16323 t16342)))
(.left false 437500000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t16319 t16329)
(.stop 255 t16319 t16342))
(.right true 193437500000000000000000000
(.stop 127 t16320 t16329)
(.stop 255 t16320 t16342)))))
(.left true 131250000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t16356 t16338)
(.left false 437500000000000000000000000
(.stop 255 t16322 t16350)
(.stop 255 t16323 t16350)))
(.right true 163750000000000000000000000
(.stop 127 t16355 t16338)
(.left false 437500000000000000000000000
(.stop 255 t16319 t16350)
(.stop 255 t16320 t16350))))))))))
(.right false 343000000000000000000000000
(.left false 750000000000000000000000000
(.right false 171500000000000000000000000
(.right false 85750000000000000000000000
(.left false 625000000000000000000000000
(.stop 159 t16227 t16253)
(.left true 105000000000000000000000000
(.stop 95 t16234 t16253)
(.stop 95 t16241 t16253)))
(.left false 625000000000000000000000000
(.left true 105000000000000000000000000
(.stop 159 t16233 t16254)
(.right true 163750000000000000000000000
(.stop 95 t16240 t16270)
(.stop 127 t16240 t16273)))
(.left true 105000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16234 t16270)
(.stop 95 t16234 t16273))
(.right true 163750000000000000000000000
(.stop 95 t16241 t16270)
(.stop 159 t16241 t16273)))))
(.right false 257250000000000000000000000
(.left true 105000000000000000000000000
(.left false 625000000000000000000000000
(.right false 214375000000000000000000000
(.stop 127 t16233 t16278)
(.right true 163750000000000000000000000
(.stop 95 t16233 t16275)
(.stop 127 t16233 t16261)))
(.right false 214375000000000000000000000
(.stop 159 t16234 t16278)
(.left true 61250000000000000000000000
(.stop 95 t16363 t16362)
(.stop 127 t16361 t16362))))
(.left false 625000000000000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16240 t16274)
(.stop 127 t16240 t16260))
(.right true 163750000000000000000000000
(.stop 95 t16240 t16275)
(.right true 193437500000000000000000000
(.stop 95 t16240 t16359)
(.stop 127 t16240 t16360))))
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16241 t16274)
(.stop 127 t16241 t16260))
(.right true 163750000000000000000000000
(.stop 95 t16241 t16275)
(.stop 191 t16241 t16261)))))
(.left true 105000000000000000000000000
(.left false 625000000000000000000000000
(.left true 61250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16365 t16262)
(.stop 127 t16365 t16264))
(.right true 163750000000000000000000000
(.stop 95 t16364 t16262)
(.right false 300125000000000000000000000
(.stop 127 t16364 t16266)
(.stop 159 t16364 t16267))))
(.left true 61250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16363 t16262)
(.stop 127 t16363 t16264))
(.right true 163750000000000000000000000
(.stop 95 t16361 t16262)
(.right false 300125000000000000000000000
(.stop 127 t16361 t16266)
(.stop 159 t16361 t16267)))))
(.left false 625000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16240 t16262)
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t16240 t16283)
(.stop 159 t16240 t16284))
(.right true 193437500000000000000000000
(.stop 127 t16240 t16279)
(.stop 191 t16240 t16280))))
(.right true 163750000000000000000000000
(.stop 95 t16241 t16262)
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t16241 t16283)
(.stop 127 t16241 t16284))
(.right true 193437500000000000000000000
(.stop 127 t16241 t16279)
(.stop 159 t16241 t16280))))))))
(.right false 171500000000000000000000000
(.right false 85750000000000000000000000
(.left false 875000000000000000000000000
(.left true 105000000000000000000000000
(.stop 95 t16366 t16253)
(.stop 95 t16246 t16253))
(.left true 105000000000000000000000000
(.stop 95 t16367 t16253)
(.stop 95 t16247 t16253)))
(.left false 875000000000000000000000000
(.left true 105000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16366 t16270)
(.stop 95 t16366 t16273))
(.right false 128625000000000000000000000
(.stop 127 t16246 t16368)
(.stop 127 t16246 t16369)))
(.left true 105000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16367 t16270)
(.stop 95 t16367 t16273))
(.right false 128625000000000000000000000
(.stop 127 t16247 t16368)
(.stop 127 t16247 t16369)))))
(.right false 257250000000000000000000000
(.left true 105000000000000000000000000
(.left false 875000000000000000000000000
(.right false 214375000000000000000000000
(.stop 159 t16366 t16278)
(.left true 61250000000000000000000000
(.stop 95 t16371 t16362)
(.stop 127 t16370 t16362)))
(.right false 214375000000000000000000000
(.stop 127 t16367 t16278)
(.left true 61250000000000000000000000
(.stop 95 t16373 t16362)
(.stop 127 t16372 t16362))))
(.right false 214375000000000000000000000
(.left false 875000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16246 t16274)
(.stop 127 t16246 t16260))
(.right true 163750000000000000000000000
(.stop 95 t16247 t16274)
(.stop 127 t16247 t16260)))
(.left false 875000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16246 t16275)
(.stop 159 t16246 t16261))
(.right true 163750000000000000000000000
(.stop 95 t16247 t16275)
(.stop 159 t16247 t16261)))))
(.left true 105000000000000000000000000
(.left false 875000000000000000000000000
(.left true 61250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16371 t16262)
(.stop 127 t16371 t16264))
(.right true 163750000000000000000000000
(.stop 95 t16370 t16262)
(.right false 300125000000000000000000000
(.stop 127 t16370 t16266)
(.stop 127 t16370 t16267))))
(.left true 61250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16373 t16262)
(.stop 127 t16373 t16264))
(.right true 163750000000000000000000000
(.stop 95 t16372 t16262)
(.right false 300125000000000000000000000
(.stop 127 t16372 t16266)
(.stop 127 t16372 t16267)))))
(.right true 163750000000000000000000000
(.stop 159 t16238 t16262)
(.left false 875000000000000000000000000
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t16246 t16283)
(.stop 127 t16246 t16284))
(.right true 193437500000000000000000000
(.stop 127 t16246 t16279)
(.stop 159 t16246 t16280)))
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t16247 t16283)
(.stop 127 t16247 t16284))
(.right true 193437500000000000000000000
(.stop 127 t16247 t16279)
(.stop 159 t16247 t16280)))))))))
(.right false 514500000000000000000000000
(.left false 750000000000000000000000000
(.left true 105000000000000000000000000
(.right false 428750000000000000000000000
(.left true 61250000000000000000000000
(.left false 625000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16365 t16289)
(.right false 385875000000000000000000000
(.stop 127 t16365 t16290)
(.stop 159 t16365 t16291)))
(.right true 163750000000000000000000000
(.stop 95 t16363 t16289)
(.right false 385875000000000000000000000
(.stop 127 t16363 t16290)
(.stop 159 t16363 t16291))))
(.left false 625000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16364 t16289)
(.right false 385875000000000000000000000
(.stop 191 t16364 t16290)
(.right true 193437500000000000000000000
(.stop 95 t16364 t16292)
(.stop 159 t16364 t16293))))
(.right true 163750000000000000000000000
(.stop 95 t16361 t16289)
(.right false 385875000000000000000000000
(.stop 159 t16361 t16290)
(.stop 319 t16361 t16291)))))
(.left true 61250000000000000000000000
(.left false 625000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16365 t16294)
(.right true 193437500000000000000000000
(.stop 95 t16365 t16295)
(.right false 471625000000000000000000000
(.stop 159 t16365 t16296)
(.left true 32812500000000000000000000
(.stop 127 t16379 t16297)
(.stop 127 t16378 t16297)))))
(.right true 163750000000000000000000000
(.stop 95 t16363 t16294)
(.right true 193437500000000000000000000
(.stop 127 t16363 t16295)
(.right false 471625000000000000000000000
(.stop 159 t16363 t16296)
(.left true 32812500000000000000000000
(.stop 127 t16381 t16297)
(.stop 127 t16380 t16297))))))
(.left false 625000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16364 t16294)
(.right true 193437500000000000000000000
(.stop 127 t16364 t16295)
(.right false 471625000000000000000000000
(.stop 191 t16364 t16296)
(.stop 191 t16364 t16297))))
(.right true 163750000000000000000000000
(.stop 95 t16361 t16294)
(.right true 193437500000000000000000000
(.stop 127 t16361 t16295)
(.right false 471625000000000000000000000
(.stop 159 t16361 t16296)
(.stop 191 t16361 t16297)))))))
(.right false 428750000000000000000000000
(.left false 625000000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t16240 t16289)
(.right true 193437500000000000000000000
(.stop 127 t16240 t16310)
(.right false 385875000000000000000000000
(.left true 131250000000000000000000000
(.stop 191 t16375 t16311)
(.stop 191 t16374 t16311))
(.left true 131250000000000000000000000
(.stop 191 t16375 t16293)
(.stop 255 t16374 t16293)))))
(.right true 163750000000000000000000000
(.stop 127 t16241 t16289)
(.right true 193437500000000000000000000
(.stop 159 t16241 t16310)
(.right false 385875000000000000000000000
(.left true 131250000000000000000000000
(.stop 159 t16377 t16311)
(.stop 191 t16376 t16311))
(.left true 131250000000000000000000000
(.stop 191 t16377 t16293)
(.stop 191 t16376 t16293))))))
(.left false 625000000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t16240 t16294)
(.left true 131250000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t16375 t16295)
(.right false 471625000000000000000000000
(.stop 255 t16375 t16296)
(.stop 255 t16375 t16297)))
(.right true 193437500000000000000000000
(.stop 127 t16374 t16295)
(.right false 471625000000000000000000000
(.stop 255 t16374 t16296)
(.stop 255 t16374 t16297)))))
(.right true 163750000000000000000000000
(.stop 127 t16241 t16294)
(.left true 131250000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t16377 t16295)
(.right false 471625000000000000000000000
(.stop 191 t16377 t16296)
(.stop 191 t16377 t16297)))
(.right true 193437500000000000000000000
(.stop 127 t16376 t16295)
(.right false 471625000000000000000000000
(.stop 255 t16376 t16296)
(.stop 255 t16376 t16297))))))))
(.left true 105000000000000000000000000
(.right false 428750000000000000000000000
(.left true 61250000000000000000000000
(.left false 875000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16371 t16289)
(.right false 385875000000000000000000000
(.stop 127 t16371 t16290)
(.stop 191 t16371 t16291)))
(.right true 163750000000000000000000000
(.stop 95 t16373 t16289)
(.right false 385875000000000000000000000
(.stop 127 t16373 t16290)
(.right true 193437500000000000000000000
(.stop 95 t16373 t16292)
(.stop 127 t16373 t16293)))))
(.left false 875000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16370 t16289)
(.right false 385875000000000000000000000
(.stop 159 t16370 t16290)
(.stop 191 t16370 t16291)))
(.right true 163750000000000000000000000
(.stop 95 t16372 t16289)
(.right false 385875000000000000000000000
(.stop 159 t16372 t16290)
(.stop 191 t16372 t16291)))))
(.left true 61250000000000000000000000
(.left false 875000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16371 t16294)
(.right true 193437500000000000000000000
(.stop 127 t16371 t16295)
(.left true 32812500000000000000000000
(.right false 471625000000000000000000000
(.stop 127 t16387 t16296)
(.stop 127 t16387 t16297))
(.stop 159 t16386 t16321))))
(.right true 163750000000000000000000000
(.stop 95 t16373 t16294)
(.left true 32812500000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t16389 t16295)
(.right false 471625000000000000000000000
(.stop 127 t16389 t16296)
(.stop 127 t16389 t16297)))
(.right true 193437500000000000000000000
(.stop 95 t16388 t16295)
(.stop 159 t16388 t16321)))))
(.left false 875000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16370 t16294)
(.right true 193437500000000000000000000
(.stop 127 t16370 t16295)
(.stop 255 t16370 t16321)))
(.right true 163750000000000000000000000
(.stop 95 t16372 t16294)
(.right true 193437500000000000000000000
(.stop 127 t16372 t16295)
(.stop 191 t16372 t16321))))))
(.right false 428750000000000000000000000
(.right true 163750000000000000000000000
(.left false 875000000000000000000000000
(.stop 127 t16246 t16289)
(.stop 127 t16247 t16289))
(.left false 875000000000000000000000000
(.right true 193437500000000000000000000
(.stop 159 t16246 t16310)
(.right false 385875000000000000000000000
(.stop 255 t16246 t16311)
(.left true 131250000000000000000000000
(.stop 159 t16383 t16293)
(.stop 191 t16382 t16293))))
(.right true 193437500000000000000000000
(.stop 159 t16247 t16310)
(.right false 385875000000000000000000000
(.stop 191 t16247 t16311)
(.left true 131250000000000000000000000
(.stop 159 t16385 t16293)
(.stop 191 t16384 t16293))))))
(.right true 163750000000000000000000000
(.left false 875000000000000000000000000
(.stop 127 t16246 t16294)
(.stop 127 t16247 t16294))
(.left false 875000000000000000000000000
(.left true 131250000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t16383 t16295)
(.stop 319 t16383 t16321))
(.right true 193437500000000000000000000
(.stop 127 t16382 t16295)
(.right false 471625000000000000000000000
(.stop 191 t16382 t16296)
(.stop 191 t16382 t16297))))
(.left true 131250000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t16385 t16295)
(.stop 255 t16385 t16321))
(.right true 193437500000000000000000000
(.stop 127 t16384 t16295)
(.stop 319 t16384 t16321))))))))
(.left false 750000000000000000000000000
(.left true 105000000000000000000000000
(.left true 61250000000000000000000000
(.right false 600250000000000000000000000
(.left false 625000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16365 t16328)
(.left true 32812500000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t16379 t16329)
(.right false 557375000000000000000000000
(.stop 159 t16379 t16331)
(.right true 212734375000000000000000000
(.stop 95 t16379 t16400)
(.stop 159 t16379 t16401))))
(.right true 193437500000000000000000000
(.stop 95 t16378 t16329)
(.stop 159 t16378 t16342))))
(.right true 163750000000000000000000000
(.stop 95 t16363 t16328)
(.left true 32812500000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t16381 t16329)
(.right false 557375000000000000000000000
(.stop 159 t16381 t16331)
(.right true 212734375000000000000000000
(.stop 95 t16381 t16400)
(.stop 159 t16381 t16401))))
(.right true 193437500000000000000000000
(.stop 95 t16380 t16329)
(.stop 159 t16380 t16342)))))
(.left false 625000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16365 t16338)
(.left true 32812500000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t16379 t16339)
(.right false 643125000000000000000000000
(.right true 212734375000000000000000000
(.stop 127 t16379 t16344)
(.stop 159 t16379 t16345))
(.stop 191 t16379 t16341)))
(.right true 193437500000000000000000000
(.stop 95 t16378 t16339)
(.stop 159 t16378 t16343))))
(.right true 163750000000000000000000000
(.stop 95 t16363 t16338)
(.left true 32812500000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t16381 t16339)
(.right false 643125000000000000000000000
(.right true 212734375000000000000000000
(.stop 127 t16381 t16344)
(.stop 159 t16381 t16345))
(.stop 191 t16381 t16341)))
(.right true 193437500000000000000000000
(.stop 95 t16380 t16339)
(.stop 159 t16380 t16343))))))
(.left false 625000000000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16364 t16328)
(.right true 193437500000000000000000000
(.stop 127 t16364 t16329)
(.left true 85312500000000000000000000
(.stop 159 t16397 t16342)
(.stop 191 t16396 t16342))))
(.right true 163750000000000000000000000
(.stop 95 t16364 t16338)
(.left true 85312500000000000000000000
(.stop 191 t16397 t16350)
(.stop 191 t16396 t16350))))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16361 t16328)
(.right true 193437500000000000000000000
(.stop 127 t16361 t16329)
(.left true 85312500000000000000000000
(.stop 159 t16399 t16342)
(.stop 159 t16398 t16342))))
(.right true 163750000000000000000000000
(.stop 127 t16361 t16338)
(.left true 85312500000000000000000000
(.stop 159 t16399 t16350)
(.stop 159 t16398 t16350))))))
(.left false 625000000000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t16240 t16328)
(.left true 131250000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t16375 t16329)
(.left false 562500000000000000000000000
(.stop 255 t16392 t16342)
(.stop 255 t16393 t16342)))
(.right true 193437500000000000000000000
(.stop 127 t16374 t16329)
(.left false 562500000000000000000000000
(.stop 255 t16390 t16342)
(.stop 255 t16391 t16342)))))
(.left true 131250000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t16375 t16338)
(.right true 193437500000000000000000000
(.stop 127 t16375 t16339)
(.stop 255 t16375 t16343)))
(.right true 163750000000000000000000000
(.stop 127 t16374 t16338)
(.right true 193437500000000000000000000
(.stop 127 t16374 t16339)
(.stop 255 t16374 t16343)))))
(.right false 600250000000000000000000000
(.left true 131250000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t16377 t16328)
(.right true 193437500000000000000000000
(.stop 127 t16377 t16329)
(.stop 319 t16377 t16342)))
(.right true 163750000000000000000000000
(.stop 127 t16376 t16328)
(.right true 193437500000000000000000000
(.stop 127 t16376 t16329)
(.stop 319 t16376 t16342))))
(.left true 131250000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t16377 t16338)
(.left true 120312500000000000000000000
(.stop 191 t16395 t16350)
(.stop 191 t16394 t16350)))
(.right true 163750000000000000000000000
(.stop 127 t16376 t16338)
(.right true 193437500000000000000000000
(.stop 127 t16376 t16339)
(.stop 191 t16376 t16343)))))))
(.left true 105000000000000000000000000
(.left true 61250000000000000000000000
(.right false 600250000000000000000000000
(.left false 875000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16371 t16328)
(.left true 32812500000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t16387 t16329)
(.right false 557375000000000000000000000
(.stop 159 t16387 t16331)
(.right true 212734375000000000000000000
(.stop 127 t16387 t16400)
(.stop 159 t16387 t16401))))
(.right true 193437500000000000000000000
(.stop 95 t16386 t16329)
(.stop 159 t16386 t16342))))
(.right true 163750000000000000000000000
(.stop 95 t16373 t16328)
(.left true 32812500000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t16389 t16329)
(.right false 557375000000000000000000000
(.stop 159 t16389 t16331)
(.right true 212734375000000000000000000
(.stop 127 t16389 t16400)
(.stop 159 t16389 t16401))))
(.stop 191 t16388 t16403))))
(.left false 875000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16371 t16338)
(.left true 32812500000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t16387 t16339)
(.right false 643125000000000000000000000
(.right true 212734375000000000000000000
(.stop 127 t16387 t16344)
(.stop 159 t16387 t16345))
(.left true 16953125000000000000000000
(.stop 159 t16408 t16341)
(.stop 127 t16407 t16341))))
(.stop 191 t16386 t16350)))
(.right true 163750000000000000000000000
(.stop 95 t16373 t16338)
(.left true 32812500000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t16389 t16339)
(.right false 643125000000000000000000000
(.left true 16953125000000000000000000
(.stop 159 t16410 t16340)
(.stop 127 t16409 t16340))
(.left true 16953125000000000000000000
(.stop 159 t16410 t16341)
(.stop 127 t16409 t16341))))
(.stop 159 t16388 t16350)))))
(.right false 600250000000000000000000000
(.left false 875000000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t16370 t16328)
(.left true 85312500000000000000000000
(.stop 191 t16404 t16403)
(.stop 191 t16402 t16403)))
(.right true 163750000000000000000000000
(.stop 127 t16372 t16328)
(.left true 85312500000000000000000000
(.stop 159 t16406 t16403)
(.stop 159 t16405 t16403))))
(.left false 875000000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t16370 t16338)
(.left true 85312500000000000000000000
(.stop 159 t16404 t16350)
(.stop 159 t16402 t16350)))
(.right true 163750000000000000000000000
(.stop 127 t16372 t16338)
(.left true 85312500000000000000000000
(.stop 159 t16406 t16350)
(.stop 159 t16405 t16350))))))
(.right false 600250000000000000000000000
(.left true 131250000000000000000000000
(.left false 875000000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t16383 t16328)
(.right true 193437500000000000000000000
(.stop 127 t16383 t16329)
(.stop 255 t16383 t16342)))
(.right true 163750000000000000000000000
(.stop 127 t16385 t16328)
(.right true 193437500000000000000000000
(.stop 127 t16385 t16329)
(.stop 255 t16385 t16342))))
(.left false 875000000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t16382 t16328)
(.right true 193437500000000000000000000
(.stop 127 t16382 t16329)
(.stop 255 t16382 t16342)))
(.right true 163750000000000000000000000
(.stop 127 t16384 t16328)
(.right true 193437500000000000000000000
(.stop 127 t16384 t16329)
(.stop 255 t16384 t16342)))))
(.left true 131250000000000000000000000
(.left false 875000000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t16383 t16338)
(.stop 319 t16383 t16350))
(.right true 163750000000000000000000000
(.stop 127 t16385 t16338)
(.stop 255 t16385 t16350)))
(.left false 875000000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t16382 t16338)
(.right true 193437500000000000000000000
(.stop 127 t16382 t16339)
(.stop 191 t16382 t16343)))
(.right true 163750000000000000000000000
(.stop 127 t16384 t16338)
(.stop 319 t16384 t16350))))))))))

theorem tree10_ok : Route.test 92 359 63251163797886 tree10 x1 y0 = true := by
  decide +kernel

def tree01 : Route gx gy :=
(.left false 500000000000000000000000000
(.left true 1355000000000000000000000000
(.left false 250000000000000000000000000
(.left true 443750000000000000000000000
(.right false 343000000000000000000000000
(.left false 125000000000000000000000000
(.right false 171500000000000000000000000
(.left true 215937500000000000000000000
(.stop 95 t16411 t16207)
(.stop 95 t16412 t16207))
(.left true 215937500000000000000000000
(.right false 257250000000000000000000000
(.stop 95 t16411 t16211)
(.stop 95 t16411 t16212))
(.left true 310859375000000000000000000
(.right false 257250000000000000000000000
(.stop 95 t16413 t16211)
(.stop 95 t16413 t16212))
(.stop 127 t16414 t16209))))
(.left true 215937500000000000000000000
(.right false 171500000000000000000000000
(.stop 95 t16415 t16207)
(.right false 257250000000000000000000000
(.stop 95 t16415 t16211)
(.left false 187500000000000000000000000
(.stop 95 t16416 t16212)
(.stop 95 t16417 t16212))))
(.right false 171500000000000000000000000
(.left true 310859375000000000000000000
(.stop 95 t16418 t16207)
(.stop 95 t16419 t16207))
(.left true 310859375000000000000000000
(.left false 187500000000000000000000000
(.right false 257250000000000000000000000
(.stop 95 t16420 t16211)
(.stop 95 t16420 t16212))
(.right false 257250000000000000000000000
(.stop 95 t16421 t16211)
(.stop 127 t16421 t16212)))
(.left false 187500000000000000000000000
(.stop 95 t16422 t16209)
(.right false 257250000000000000000000000
(.stop 95 t16423 t16211)
(.stop 95 t16423 t16212)))))))
(.left false 125000000000000000000000000
(.right false 514500000000000000000000000
(.left true 215937500000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t16411 t16219)
(.right false 428750000000000000000000000
(.stop 95 t16411 t16225)
(.stop 95 t16411 t16226)))
(.left true 310859375000000000000000000
(.left false 62500000000000000000000000
(.right false 428750000000000000000000000
(.stop 95 t16424 t16425)
(.stop 95 t16424 t16426))
(.right false 428750000000000000000000000
(.stop 95 t16427 t16425)
(.stop 95 t16427 t16426)))
(.left false 62500000000000000000000000
(.stop 95 t16428 t16217)
(.right false 428750000000000000000000000
(.stop 95 t16429 t16425)
(.stop 95 t16429 t16426)))))
(.left true 215937500000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t16411 t16222)
(.left false 62500000000000000000000000
(.stop 95 t16430 t16221)
(.stop 127 t16431 t16221)))
(.left true 310859375000000000000000000
(.left false 62500000000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t16424 t16222)
(.stop 95 t16424 t16221))
(.right true 105000000000000000000000000
(.stop 95 t16427 t16222)
(.right false 600250000000000000000000000
(.stop 95 t16427 t16432)
(.stop 95 t16427 t16433))))
(.left false 62500000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t16434 t16220)
(.stop 95 t16435 t16220))
(.left true 372558593750000000000000000
(.right false 600250000000000000000000000
(.stop 95 t16436 t16437)
(.stop 95 t16436 t16438))
(.right false 600250000000000000000000000
(.stop 95 t16439 t16437)
(.stop 95 t16439 t16438)))))))
(.right false 514500000000000000000000000
(.left true 215937500000000000000000000
(.left false 187500000000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t16416 t16219)
(.stop 159 t16416 t16218))
(.right true 105000000000000000000000000
(.stop 95 t16417 t16219)
(.right false 428750000000000000000000000
(.stop 95 t16417 t16225)
(.stop 127 t16417 t16226))))
(.left true 310859375000000000000000000
(.left false 187500000000000000000000000
(.right false 428750000000000000000000000
(.stop 127 t16420 t16425)
(.right true 105000000000000000000000000
(.stop 95 t16420 t16440)
(.stop 127 t16420 t16226)))
(.right true 105000000000000000000000000
(.stop 159 t16421 t16219)
(.right false 428750000000000000000000000
(.stop 127 t16421 t16225)
(.left true 258652343750000000000000000
(.stop 95 t16441 t16226)
(.stop 95 t16442 t16226)))))
(.left false 187500000000000000000000000
(.right false 428750000000000000000000000
(.stop 95 t16422 t16425)
(.left true 372558593750000000000000000
(.stop 95 t16443 t16426)
(.stop 95 t16444 t16426)))
(.right false 428750000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t16445 t16425)
(.stop 95 t16446 t16425))
(.left true 372558593750000000000000000
(.right true 105000000000000000000000000
(.stop 95 t16445 t16440)
(.stop 95 t16445 t16226))
(.right true 105000000000000000000000000
(.stop 95 t16446 t16440)
(.stop 95 t16446 t16226)))))))
(.left true 215937500000000000000000000
(.left false 187500000000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t16416 t16222)
(.stop 127 t16416 t16221))
(.right true 105000000000000000000000000
(.stop 95 t16417 t16222)
(.left true 158984375000000000000000000
(.stop 95 t16447 t16221)
(.stop 127 t16448 t16221))))
(.left true 310859375000000000000000000
(.left false 187500000000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t16420 t16222)
(.right false 600250000000000000000000000
(.stop 127 t16420 t16432)
(.left true 258652343750000000000000000
(.stop 95 t16449 t16433)
(.stop 95 t16450 t16433))))
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t16421 t16452)
(.stop 95 t16421 t16451))
(.left true 258652343750000000000000000
(.stop 127 t16441 t16221)
(.right false 600250000000000000000000000
(.stop 127 t16442 t16432)
(.stop 127 t16442 t16433)))))
(.left false 187500000000000000000000000
(.left true 372558593750000000000000000
(.right true 105000000000000000000000000
(.stop 95 t16443 t16222)
(.right false 600250000000000000000000000
(.stop 95 t16443 t16432)
(.stop 95 t16443 t16433)))
(.right false 600250000000000000000000000
(.stop 95 t16444 t16437)
(.right true 105000000000000000000000000
(.stop 63 t16444 t16453)
(.stop 95 t16444 t16433))))
(.left true 372558593750000000000000000
(.right true 105000000000000000000000000
(.stop 95 t16445 t16222)
(.right false 600250000000000000000000000
(.stop 159 t16445 t16432)
(.left false 218750000000000000000000000
(.stop 95 t16454 t16433)
(.stop 127 t16455 t16433))))
(.right true 105000000000000000000000000
(.stop 95 t16446 t16222)
(.right false 600250000000000000000000000
(.stop 127 t16446 t16432)
(.left false 218750000000000000000000000
(.stop 95 t16456 t16433)
(.stop 127 t16457 t16433)))))))))))
(.left true 823437500000000000000000000
(.right false 343000000000000000000000000
(.left false 125000000000000000000000000
(.left true 614609375000000000000000000
(.right false 171500000000000000000000000
(.stop 63 t16458 t16207)
(.stop 63 t16458 t16209))
(.stop 47 t16459 t16460))
(.left true 614609375000000000000000000
(.right false 171500000000000000000000000
(.stop 63 t16461 t16207)
(.left false 187500000000000000000000000
(.stop 63 t16462 t16209)
(.left true 524433593750000000000000000
(.stop 63 t16463 t16209)
(.stop 63 t16464 t16209))))
(.right false 171500000000000000000000000
(.stop 47 t16465 t16207)
(.stop 63 t16465 t16209))))
(.left false 125000000000000000000000000
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.left false 62500000000000000000000000
(.stop 63 t16466 t16217)
(.stop 95 t16467 t16217))
(.stop 63 t16459 t16217))
(.left true 614609375000000000000000000
(.left false 62500000000000000000000000
(.stop 95 t16466 t16220)
(.left true 524433593750000000000000000
(.stop 95 t16468 t16220)
(.stop 63 t16469 t16220)))
(.stop 63 t16459 t16220)))
(.left true 614609375000000000000000000
(.right false 514500000000000000000000000
(.left false 187500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t16470 t16217)
(.stop 63 t16471 t16217))
(.left true 524433593750000000000000000
(.right false 428750000000000000000000000
(.stop 95 t16463 t16425)
(.stop 95 t16463 t16426))
(.stop 63 t16464 t16217)))
(.left false 187500000000000000000000000
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.stop 95 t16470 t16437)
(.stop 95 t16470 t16438))
(.stop 95 t16471 t16220))
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.right true 105000000000000000000000000
(.stop 63 t16463 t16472)
(.stop 95 t16463 t16432))
(.right true 105000000000000000000000000
(.stop 63 t16463 t16453)
(.left false 218750000000000000000000000
(.stop 95 t16473 t16433)
(.stop 95 t16474 t16433))))
(.right false 600250000000000000000000000
(.stop 63 t16464 t16437)
(.stop 95 t16464 t16438)))))
(.right false 514500000000000000000000000
(.left false 187500000000000000000000000
(.stop 47 t16475 t16217)
(.stop 63 t16476 t16217))
(.left false 187500000000000000000000000
(.stop 63 t16475 t16220)
(.stop 63 t16476 t16220))))))
(.right false 343000000000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t16477 t16460)
(.stop 63 t16478 t16460))
(.left false 125000000000000000000000000
(.left true 1070234375000000000000000000
(.stop 47 t16479 t16480)
(.stop 31 t16481 t16480))
(.left true 1070234375000000000000000000
(.stop 47 t16482 t16480)
(.stop 31 t16483 t16480))))))
(.left true 443750000000000000000000000
(.right false 343000000000000000000000000
(.left false 375000000000000000000000000
(.right false 171500000000000000000000000
(.left true 215937500000000000000000000
(.stop 127 t16484 t16207)
(.left true 310859375000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t16485 t16207)
(.stop 127 t16486 t16207))
(.left false 312500000000000000000000000
(.stop 95 t16487 t16207)
(.right false 85750000000000000000000000
(.stop 95 t16488 t16236)
(.stop 95 t16488 t16237)))))
(.left true 215937500000000000000000000
(.right false 257250000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t16489 t16211)
(.stop 95 t16490 t16211))
(.left false 312500000000000000000000000
(.stop 127 t16489 t16212)
(.stop 159 t16490 t16212)))
(.left true 310859375000000000000000000
(.right false 257250000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t16485 t16211)
(.stop 159 t16486 t16211))
(.left false 312500000000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t16485 t16232)
(.stop 127 t16485 t16231))
(.right true 105000000000000000000000000
(.stop 95 t16486 t16232)
(.stop 127 t16486 t16231))))
(.left false 312500000000000000000000000
(.right false 257250000000000000000000000
(.stop 95 t16487 t16211)
(.left true 372558593750000000000000000
(.stop 95 t16491 t16212)
(.stop 95 t16492 t16212)))
(.right false 257250000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t16493 t16211)
(.stop 95 t16494 t16211))
(.left true 372558593750000000000000000
(.right true 105000000000000000000000000
(.stop 95 t16493 t16232)
(.stop 127 t16493 t16231))
(.right true 105000000000000000000000000
(.stop 95 t16494 t16232)
(.stop 95 t16494 t16231))))))))
(.right false 171500000000000000000000000
(.left true 215937500000000000000000000
(.stop 127 t16495 t16207)
(.left true 310859375000000000000000000
(.right false 85750000000000000000000000
(.stop 95 t16496 t16236)
(.left false 437500000000000000000000000
(.stop 95 t16497 t16237)
(.stop 95 t16498 t16237)))
(.left false 437500000000000000000000000
(.right false 85750000000000000000000000
(.stop 95 t16499 t16236)
(.left true 372558593750000000000000000
(.stop 95 t16500 t16237)
(.stop 95 t16501 t16237)))
(.right false 85750000000000000000000000
(.stop 95 t16502 t16236)
(.left true 372558593750000000000000000
(.stop 95 t16503 t16237)
(.stop 95 t16504 t16237))))))
(.left true 215937500000000000000000000
(.right false 257250000000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t16495 t16506)
(.stop 127 t16495 t16505))
(.right true 105000000000000000000000000
(.stop 127 t16495 t16232)
(.stop 127 t16495 t16231)))
(.left true 310859375000000000000000000
(.right false 257250000000000000000000000
(.left false 437500000000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t16497 t16506)
(.stop 127 t16497 t16505))
(.right true 105000000000000000000000000
(.stop 95 t16498 t16506)
(.stop 127 t16498 t16505)))
(.right true 105000000000000000000000000
(.left false 437500000000000000000000000
(.stop 127 t16497 t16232)
(.stop 127 t16498 t16232))
(.left false 437500000000000000000000000
(.stop 159 t16497 t16231)
(.stop 159 t16498 t16231))))
(.right false 257250000000000000000000000
(.left false 437500000000000000000000000
(.left true 372558593750000000000000000
(.stop 191 t16500 t16211)
(.right true 105000000000000000000000000
(.stop 95 t16501 t16506)
(.stop 95 t16501 t16505)))
(.left true 372558593750000000000000000
(.right true 105000000000000000000000000
(.stop 95 t16503 t16506)
(.stop 127 t16503 t16505))
(.right true 105000000000000000000000000
(.stop 127 t16504 t16506)
(.stop 159 t16504 t16505))))
(.left false 437500000000000000000000000
(.left true 372558593750000000000000000
(.right true 105000000000000000000000000
(.stop 95 t16500 t16232)
(.stop 127 t16500 t16231))
(.right true 105000000000000000000000000
(.stop 95 t16501 t16232)
(.left false 406250000000000000000000000
(.stop 127 t16507 t16231)
(.stop 127 t16508 t16231))))
(.right true 105000000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t16503 t16232)
(.stop 159 t16504 t16232))
(.left true 372558593750000000000000000
(.stop 159 t16503 t16231)
(.right false 300125000000000000000000000
(.stop 127 t16504 t16509)
(.stop 255 t16504 t16510))))))))))
(.left false 375000000000000000000000000
(.right false 514500000000000000000000000
(.left true 215937500000000000000000000
(.right true 105000000000000000000000000
(.left false 312500000000000000000000000
(.stop 127 t16489 t16219)
(.stop 127 t16490 t16219))
(.left false 312500000000000000000000000
(.right false 428750000000000000000000000
(.stop 127 t16489 t16225)
(.stop 127 t16489 t16226))
(.right false 428750000000000000000000000
(.stop 127 t16490 t16225)
(.stop 127 t16490 t16226))))
(.left true 310859375000000000000000000
(.left false 312500000000000000000000000
(.right true 105000000000000000000000000
(.right false 428750000000000000000000000
(.stop 95 t16485 t16513)
(.stop 127 t16485 t16440))
(.right false 428750000000000000000000000
(.stop 159 t16485 t16225)
(.left true 258652343750000000000000000
(.stop 95 t16511 t16226)
(.stop 127 t16512 t16226))))
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t16486 t16517)
(.stop 159 t16486 t16516))
(.right false 428750000000000000000000000
(.left true 258652343750000000000000000
(.stop 95 t16514 t16225)
(.stop 127 t16515 t16225))
(.left true 258652343750000000000000000
(.stop 127 t16514 t16226)
(.stop 127 t16515 t16226)))))
(.left false 312500000000000000000000000
(.right true 105000000000000000000000000
(.left true 372558593750000000000000000
(.stop 159 t16491 t16219)
(.stop 95 t16492 t16219))
(.right false 428750000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t16491 t16225)
(.stop 95 t16492 t16225))
(.left true 372558593750000000000000000
(.stop 359 t16491 t16226)
(.stop 191 t16492 t16226))))
(.right true 105000000000000000000000000
(.left true 372558593750000000000000000
(.right false 428750000000000000000000000
(.stop 95 t16493 t16513)
(.stop 127 t16493 t16440))
(.right false 428750000000000000000000000
(.stop 95 t16494 t16513)
(.stop 127 t16494 t16440)))
(.right false 428750000000000000000000000
(.left true 372558593750000000000000000
(.stop 159 t16493 t16225)
(.left false 343750000000000000000000000
(.stop 95 t16518 t16225)
(.stop 127 t16519 t16225)))
(.left true 372558593750000000000000000
(.left false 343750000000000000000000000
(.stop 127 t16520 t16226)
(.stop 159 t16521 t16226))
(.left false 343750000000000000000000000
(.stop 159 t16518 t16226)
(.left true 406967773437500000000000000
(.stop 127 t16522 t16226)
(.stop 127 t16523 t16226)))))))))
(.left true 215937500000000000000000000
(.right true 105000000000000000000000000
(.left false 312500000000000000000000000
(.stop 127 t16489 t16222)
(.stop 127 t16490 t16222))
(.left false 312500000000000000000000000
(.left true 158984375000000000000000000
(.stop 95 t16524 t16221)
(.stop 127 t16525 t16221))
(.left true 158984375000000000000000000
(.stop 127 t16526 t16221)
(.stop 159 t16527 t16221))))
(.left true 310859375000000000000000000
(.left false 312500000000000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t16485 t16452)
(.stop 127 t16485 t16451))
(.left true 258652343750000000000000000
(.stop 127 t16511 t16221)
(.right false 600250000000000000000000000
(.stop 127 t16512 t16432)
(.stop 127 t16512 t16433))))
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t16486 t16452)
(.stop 127 t16486 t16451))
(.left true 258652343750000000000000000
(.stop 159 t16514 t16221)
(.right false 600250000000000000000000000
(.stop 159 t16515 t16432)
(.stop 159 t16515 t16433)))))
(.left false 312500000000000000000000000
(.right true 105000000000000000000000000
(.left true 372558593750000000000000000
(.right true 61250000000000000000000000
(.stop 95 t16491 t16452)
(.stop 127 t16491 t16451))
(.right false 600250000000000000000000000
(.stop 95 t16492 t16472)
(.stop 95 t16492 t16453)))
(.left true 372558593750000000000000000
(.right false 600250000000000000000000000
(.left false 281250000000000000000000000
(.stop 127 t16528 t16432)
(.stop 159 t16529 t16432))
(.left false 281250000000000000000000000
(.stop 159 t16528 t16433)
(.left true 340522460937500000000000000
(.stop 127 t16530 t16433)
(.stop 127 t16531 t16433))))
(.right false 600250000000000000000000000
(.left false 281250000000000000000000000
(.stop 127 t16532 t16432)
(.left true 406967773437500000000000000
(.stop 127 t16533 t16432)
(.stop 127 t16534 t16432)))
(.left false 281250000000000000000000000
(.left true 406967773437500000000000000
(.stop 127 t16535 t16433)
(.stop 127 t16536 t16433))
(.left true 406967773437500000000000000
(.right false 643125000000000000000000000
(.stop 127 t16533 t16537)
(.stop 159 t16533 t16538))
(.right false 643125000000000000000000000
(.stop 127 t16534 t16537)
(.stop 127 t16534 t16538)))))))
(.right true 105000000000000000000000000
(.left true 372558593750000000000000000
(.right true 61250000000000000000000000
(.stop 95 t16493 t16452)
(.stop 159 t16493 t16451))
(.right true 61250000000000000000000000
(.stop 95 t16494 t16452)
(.right false 600250000000000000000000000
(.stop 95 t16494 t16554)
(.stop 127 t16494 t16555))))
(.left true 372558593750000000000000000
(.right false 600250000000000000000000000
(.left false 343750000000000000000000000
(.stop 255 t16520 t16432)
(.left true 340522460937500000000000000
(.stop 127 t16539 t16432)
(.stop 159 t16540 t16432)))
(.left false 343750000000000000000000000
(.left true 340522460937500000000000000
(.stop 127 t16541 t16433)
(.stop 159 t16542 t16433))
(.left true 340522460937500000000000000
(.stop 127 t16539 t16433)
(.stop 191 t16540 t16433))))
(.right false 600250000000000000000000000
(.left false 343750000000000000000000000
(.left true 406967773437500000000000000
(.stop 159 t16543 t16432)
(.stop 159 t16544 t16432))
(.left true 406967773437500000000000000
(.right false 557375000000000000000000000
(.stop 127 t16522 t16545)
(.stop 159 t16522 t16546))
(.right false 557375000000000000000000000
(.stop 127 t16523 t16545)
(.stop 191 t16523 t16546))))
(.left false 343750000000000000000000000
(.left true 406967773437500000000000000
(.right false 643125000000000000000000000
(.stop 159 t16543 t16537)
(.stop 255 t16543 t16538))
(.right false 643125000000000000000000000
(.stop 159 t16544 t16537)
(.right true 131250000000000000000000000
(.stop 127 t16544 t16548)
(.stop 191 t16544 t16547))))
(.left true 406967773437500000000000000
(.right true 131250000000000000000000000
(.stop 159 t16522 t16550)
(.right false 643125000000000000000000000
(.stop 159 t16522 t16549)
(.stop 191 t16522 t16547)))
(.right false 643125000000000000000000000
(.right true 131250000000000000000000000
(.stop 127 t16523 t16551)
(.stop 255 t16523 t16549))
(.right true 131250000000000000000000000
(.stop 127 t16523 t16548)
(.left true 425062255859375000000000000
(.stop 191 t16552 t16547)
(.stop 255 t16553 t16547)))))))))))))
(.right false 514500000000000000000000000
(.left true 215937500000000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t16495 t16517)
(.stop 127 t16495 t16516))
(.right false 428750000000000000000000000
(.left false 437500000000000000000000000
(.stop 127 t16556 t16225)
(.stop 127 t16557 t16225))
(.left false 437500000000000000000000000
(.stop 127 t16556 t16226)
(.stop 127 t16557 t16226))))
(.left true 310859375000000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 191 t16496 t16517)
(.left false 437500000000000000000000000
(.right false 428750000000000000000000000
(.stop 127 t16497 t16562)
(.stop 127 t16497 t16563))
(.right false 428750000000000000000000000
(.stop 127 t16498 t16562)
(.stop 127 t16498 t16563))))
(.right false 428750000000000000000000000
(.left false 437500000000000000000000000
(.left true 258652343750000000000000000
(.stop 127 t16558 t16225)
(.stop 127 t16559 t16225))
(.left true 258652343750000000000000000
(.stop 127 t16560 t16225)
(.stop 127 t16561 t16225)))
(.left false 437500000000000000000000000
(.left true 258652343750000000000000000
(.stop 127 t16558 t16226)
(.stop 159 t16559 t16226))
(.left true 258652343750000000000000000
(.stop 127 t16560 t16226)
(.stop 159 t16561 t16226)))))
(.right true 105000000000000000000000000
(.left false 437500000000000000000000000
(.left true 372558593750000000000000000
(.right false 428750000000000000000000000
(.stop 127 t16500 t16513)
(.stop 127 t16500 t16440))
(.right false 428750000000000000000000000
(.stop 127 t16501 t16513)
(.right true 61250000000000000000000000
(.stop 95 t16501 t16582)
(.stop 127 t16501 t16563))))
(.right true 61250000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t16503 t16517)
(.stop 127 t16504 t16517))
(.left true 372558593750000000000000000
(.right false 428750000000000000000000000
(.stop 127 t16503 t16562)
(.stop 127 t16503 t16563))
(.right false 428750000000000000000000000
(.stop 127 t16504 t16562)
(.stop 159 t16504 t16563)))))
(.left false 437500000000000000000000000
(.right false 428750000000000000000000000
(.left true 372558593750000000000000000
(.left false 406250000000000000000000000
(.stop 127 t16564 t16225)
(.stop 159 t16565 t16225))
(.left false 406250000000000000000000000
(.stop 159 t16507 t16225)
(.left true 406967773437500000000000000
(.stop 127 t16566 t16225)
(.stop 127 t16567 t16225))))
(.left true 372558593750000000000000000
(.left false 406250000000000000000000000
(.stop 191 t16564 t16226)
(.stop 255 t16565 t16226))
(.left false 406250000000000000000000000
(.left true 406967773437500000000000000
(.stop 159 t16568 t16226)
(.stop 191 t16569 t16226))
(.left true 406967773437500000000000000
(.stop 191 t16566 t16226)
(.right false 471625000000000000000000000
(.stop 127 t16567 t16570)
(.stop 159 t16567 t16571))))))
(.right false 428750000000000000000000000
(.left true 372558593750000000000000000
(.right true 131250000000000000000000000
(.stop 159 t16503 t16573)
(.stop 255 t16503 t16572))
(.left true 406967773437500000000000000
(.left false 468750000000000000000000000
(.stop 159 t16574 t16225)
(.stop 159 t16575 t16225))
(.left false 468750000000000000000000000
(.stop 159 t16576 t16225)
(.stop 191 t16577 t16225))))
(.left true 372558593750000000000000000
(.right true 131250000000000000000000000
(.stop 191 t16503 t16581)
(.left true 340522460937500000000000000
(.stop 127 t16578 t16579)
(.stop 191 t16580 t16579)))
(.left true 406967773437500000000000000
(.left false 468750000000000000000000000
(.stop 255 t16574 t16226)
(.stop 255 t16575 t16226))
(.left false 468750000000000000000000000
(.right true 131250000000000000000000000
(.stop 159 t16576 t16581)
(.stop 255 t16576 t16579))
(.right true 131250000000000000000000000
(.stop 159 t16577 t16581)
(.stop 255 t16577 t16579))))))))))
(.left true 215937500000000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t16495 t16452)
(.stop 127 t16495 t16451))
(.left false 437500000000000000000000000
(.right true 131250000000000000000000000
(.stop 127 t16556 t16245)
(.stop 159 t16556 t16244))
(.right true 131250000000000000000000000
(.stop 127 t16557 t16245)
(.stop 159 t16557 t16244))))
(.left true 310859375000000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 127 t16496 t16452)
(.left false 437500000000000000000000000
(.stop 159 t16497 t16451)
(.stop 159 t16498 t16451)))
(.left false 437500000000000000000000000
(.left true 258652343750000000000000000
(.stop 159 t16558 t16221)
(.right false 600250000000000000000000000
(.stop 159 t16559 t16432)
(.stop 159 t16559 t16433)))
(.left true 258652343750000000000000000
(.stop 159 t16560 t16221)
(.right false 600250000000000000000000000
(.stop 159 t16561 t16432)
(.stop 159 t16561 t16433)))))
(.right true 105000000000000000000000000
(.left false 437500000000000000000000000
(.left true 372558593750000000000000000
(.right true 61250000000000000000000000
(.stop 95 t16500 t16452)
(.stop 159 t16500 t16451))
(.right true 61250000000000000000000000
(.stop 95 t16501 t16452)
(.right false 600250000000000000000000000
(.stop 127 t16501 t16554)
(.stop 159 t16501 t16555))))
(.right true 61250000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t16503 t16452)
(.stop 127 t16504 t16452))
(.left true 372558593750000000000000000
(.stop 191 t16503 t16451)
(.right false 600250000000000000000000000
(.stop 159 t16504 t16554)
(.stop 191 t16504 t16555)))))
(.left false 437500000000000000000000000
(.left true 372558593750000000000000000
(.right false 600250000000000000000000000
(.left false 406250000000000000000000000
(.left true 340522460937500000000000000
(.stop 127 t16583 t16432)
(.stop 159 t16584 t16432))
(.right true 131250000000000000000000000
(.stop 159 t16565 t16586)
(.stop 255 t16565 t16585)))
(.left false 406250000000000000000000000
(.left true 340522460937500000000000000
(.stop 127 t16583 t16433)
(.stop 191 t16584 t16433))
(.right true 131250000000000000000000000
(.stop 159 t16565 t16550)
(.stop 255 t16565 t16587))))
(.right false 600250000000000000000000000
(.left false 406250000000000000000000000
(.left true 406967773437500000000000000
(.right true 131250000000000000000000000
(.stop 127 t16568 t16586)
(.stop 191 t16568 t16585))
(.right false 557375000000000000000000000
(.stop 191 t16569 t16545)
(.right true 131250000000000000000000000
(.stop 127 t16569 t16589)
(.stop 191 t16569 t16588))))
(.left true 406967773437500000000000000
(.right true 131250000000000000000000000
(.stop 159 t16566 t16586)
(.stop 255 t16566 t16585))
(.right true 131250000000000000000000000
(.stop 159 t16567 t16586)
(.right false 557375000000000000000000000
(.stop 191 t16567 t16590)
(.stop 255 t16567 t16588)))))
(.left false 406250000000000000000000000
(.left true 406967773437500000000000000
(.right true 131250000000000000000000000
(.stop 159 t16568 t16550)
(.right false 643125000000000000000000000
(.stop 191 t16568 t16549)
(.stop 255 t16568 t16547)))
(.right true 131250000000000000000000000
(.stop 191 t16569 t16550)
(.right false 643125000000000000000000000
(.left true 425062255859375000000000000
(.stop 191 t16591 t16549)
(.stop 191 t16592 t16549))
(.left true 425062255859375000000000000
(.stop 255 t16591 t16547)
(.stop 319 t16592 t16547)))))
(.left true 406967773437500000000000000
(.right true 131250000000000000000000000
(.stop 159 t16566 t16550)
(.stop 319 t16566 t16587))
(.right true 131250000000000000000000000
(.stop 255 t16567 t16550)
(.right false 643125000000000000000000000
(.left true 425062255859375000000000000
(.stop 191 t16593 t16549)
(.stop 255 t16594 t16549))
(.left true 425062255859375000000000000
(.stop 255 t16593 t16547)
(.left false 421875000000000000000000000
(.stop 255 t16595 t16547)
(.stop 255 t16596 t16547)))))))))
(.left true 372558593750000000000000000
(.right false 600250000000000000000000000
(.right true 131250000000000000000000000
(.stop 255 t16503 t16586)
(.left true 340522460937500000000000000
(.stop 159 t16578 t16585)
(.stop 191 t16580 t16585)))
(.right true 131250000000000000000000000
(.stop 255 t16503 t16550)
(.left true 340522460937500000000000000
(.stop 159 t16578 t16587)
(.stop 255 t16580 t16587))))
(.right false 600250000000000000000000000
(.left true 406967773437500000000000000
(.right true 131250000000000000000000000
(.stop 319 t16597 t16586)
(.left false 468750000000000000000000000
(.stop 255 t16574 t16585)
(.stop 191 t16575 t16585)))
(.left false 468750000000000000000000000
(.right true 131250000000000000000000000
(.stop 191 t16576 t16586)
(.right false 557375000000000000000000000
(.stop 191 t16576 t16590)
(.stop 255 t16576 t16588)))
(.right true 131250000000000000000000000
(.stop 191 t16577 t16586)
(.right false 557375000000000000000000000
(.stop 191 t16577 t16590)
(.stop 255 t16577 t16588)))))
(.left true 406967773437500000000000000
(.right true 131250000000000000000000000
(.left false 468750000000000000000000000
(.stop 159 t16574 t16550)
(.stop 159 t16575 t16550))
(.left false 468750000000000000000000000
(.stop 255 t16574 t16587)
(.stop 191 t16575 t16587)))
(.left false 468750000000000000000000000
(.right true 131250000000000000000000000
(.stop 359 t16576 t16550)
(.right false 643125000000000000000000000
(.left true 425062255859375000000000000
(.stop 191 t16598 t16549)
(.stop 255 t16599 t16549))
(.left true 425062255859375000000000000
(.stop 255 t16598 t16547)
(.stop 319 t16599 t16547))))
(.right true 131250000000000000000000000
(.stop 255 t16577 t16550)
(.right false 643125000000000000000000000
(.stop 255 t16577 t16549)
(.stop 319 t16577 t16547))))))))))))))
(.left true 823437500000000000000000000
(.right false 343000000000000000000000000
(.left false 375000000000000000000000000
(.left true 614609375000000000000000000
(.right false 171500000000000000000000000
(.left false 312500000000000000000000000
(.stop 63 t16600 t16207)
(.stop 95 t16601 t16207))
(.left false 312500000000000000000000000
(.left true 524433593750000000000000000
(.right false 257250000000000000000000000
(.stop 63 t16602 t16211)
(.stop 95 t16602 t16212))
(.stop 63 t16603 t16209))
(.left true 524433593750000000000000000
(.right false 257250000000000000000000000
(.stop 95 t16604 t16211)
(.stop 127 t16604 t16212))
(.stop 95 t16605 t16209))))
(.right false 171500000000000000000000000
(.stop 63 t16606 t16207)
(.left false 312500000000000000000000000
(.stop 63 t16607 t16209)
(.stop 63 t16608 t16209))))
(.left true 614609375000000000000000000
(.right false 171500000000000000000000000
(.left false 437500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t16609 t16207)
(.stop 63 t16610 t16207))
(.left true 524433593750000000000000000
(.right false 85750000000000000000000000
(.stop 95 t16611 t16236)
(.stop 95 t16611 t16237))
(.stop 95 t16612 t16207)))
(.left false 437500000000000000000000000
(.right false 257250000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t16609 t16211)
(.stop 95 t16610 t16211))
(.left true 524433593750000000000000000
(.right true 105000000000000000000000000
(.stop 95 t16609 t16232)
(.stop 159 t16609 t16231))
(.stop 95 t16610 t16212)))
(.right false 257250000000000000000000000
(.left true 524433593750000000000000000
(.right true 105000000000000000000000000
(.stop 95 t16611 t16506)
(.stop 127 t16611 t16505))
(.stop 95 t16612 t16211))
(.left true 524433593750000000000000000
(.right true 105000000000000000000000000
(.stop 127 t16611 t16232)
(.left false 468750000000000000000000000
(.stop 127 t16613 t16231)
(.stop 127 t16614 t16231)))
(.right true 105000000000000000000000000
(.stop 95 t16612 t16232)
(.stop 127 t16612 t16231))))))
(.right false 171500000000000000000000000
(.left false 437500000000000000000000000
(.stop 63 t16615 t16207)
(.stop 95 t16616 t16207))
(.left false 437500000000000000000000000
(.left true 714277343750000000000000000
(.stop 63 t16617 t16209)
(.stop 47 t16618 t16209))
(.left true 714277343750000000000000000
(.stop 95 t16619 t16209)
(.stop 63 t16620 t16209))))))
(.left false 375000000000000000000000000
(.left true 614609375000000000000000000
(.right false 514500000000000000000000000
(.left false 312500000000000000000000000
(.left true 524433593750000000000000000
(.right false 428750000000000000000000000
(.stop 95 t16602 t16425)
(.right true 105000000000000000000000000
(.stop 95 t16602 t16440)
(.stop 127 t16602 t16226)))
(.right false 428750000000000000000000000
(.stop 63 t16603 t16425)
(.stop 95 t16603 t16426)))
(.left true 524433593750000000000000000
(.right false 428750000000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t16604 t16513)
(.stop 191 t16604 t16225))
(.right true 105000000000000000000000000
(.stop 95 t16604 t16440)
(.left false 343750000000000000000000000
(.stop 127 t16621 t16226)
(.left true 482905273437500000000000000
(.stop 127 t16622 t16226)
(.stop 95 t16623 t16226)))))
(.right false 428750000000000000000000000
(.stop 95 t16605 t16425)
(.right true 105000000000000000000000000
(.stop 95 t16605 t16440)
(.stop 95 t16605 t16226)))))
(.left false 312500000000000000000000000
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t16602 t16472)
(.left false 281250000000000000000000000
(.stop 95 t16624 t16432)
(.stop 159 t16625 t16432)))
(.right true 105000000000000000000000000
(.stop 95 t16602 t16453)
(.left false 281250000000000000000000000
(.left true 482905273437500000000000000
(.stop 95 t16626 t16433)
(.stop 95 t16627 t16433))
(.left true 482905273437500000000000000
(.stop 191 t16628 t16433)
(.stop 95 t16629 t16433)))))
(.right false 600250000000000000000000000
(.stop 95 t16603 t16437)
(.right true 105000000000000000000000000
(.stop 63 t16603 t16453)
(.stop 95 t16603 t16433))))
(.left true 524433593750000000000000000
(.right true 105000000000000000000000000
(.right false 600250000000000000000000000
(.stop 95 t16604 t16472)
(.stop 159 t16604 t16453))
(.right false 600250000000000000000000000
(.left false 343750000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t16630 t16432)
(.stop 95 t16631 t16432))
(.left true 482905273437500000000000000
(.right false 557375000000000000000000000
(.stop 127 t16622 t16545)
(.stop 159 t16622 t16546))
(.stop 127 t16623 t16432)))
(.left false 343750000000000000000000000
(.left true 482905273437500000000000000
(.right false 643125000000000000000000000
(.stop 159 t16630 t16537)
(.left false 328125000000000000000000000
(.stop 127 t16632 t16538)
(.stop 191 t16633 t16538)))
(.stop 159 t16631 t16433))
(.left true 482905273437500000000000000
(.right false 643125000000000000000000000
(.left true 463031005859375000000000000
(.stop 191 t16634 t16537)
(.stop 159 t16635 t16537))
(.right true 131250000000000000000000000
(.stop 127 t16622 t16548)
(.left true 463031005859375000000000000
(.stop 255 t16634 t16547)
(.stop 191 t16635 t16547))))
(.right false 643125000000000000000000000
(.stop 127 t16623 t16537)
(.left true 503372802734375000000000000
(.stop 159 t16636 t16538)
(.stop 127 t16637 t16538)))))))
(.right false 600250000000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t16605 t16472)
(.left false 343750000000000000000000000
(.stop 95 t16638 t16432)
(.stop 95 t16639 t16432)))
(.right true 105000000000000000000000000
(.stop 95 t16605 t16453)
(.left false 343750000000000000000000000
(.stop 95 t16638 t16433)
(.stop 191 t16639 t16433)))))))
(.right false 514500000000000000000000000
(.left false 312500000000000000000000000
(.stop 63 t16607 t16217)
(.left true 714277343750000000000000000
(.stop 63 t16640 t16217)
(.stop 47 t16641 t16217)))
(.left false 312500000000000000000000000
(.left true 714277343750000000000000000
(.stop 63 t16642 t16220)
(.stop 47 t16643 t16220))
(.left true 714277343750000000000000000
(.stop 95 t16640 t16220)
(.stop 63 t16641 t16220)))))
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.left false 437500000000000000000000000
(.left true 524433593750000000000000000
(.right true 105000000000000000000000000
(.right false 428750000000000000000000000
(.stop 127 t16609 t16513)
(.right true 61250000000000000000000000
(.stop 95 t16609 t16582)
(.stop 127 t16609 t16563)))
(.right false 428750000000000000000000000
(.left false 406250000000000000000000000
(.stop 127 t16644 t16225)
(.stop 255 t16645 t16225))
(.left false 406250000000000000000000000
(.left true 482905273437500000000000000
(.stop 159 t16646 t16226)
(.stop 127 t16647 t16226))
(.left true 482905273437500000000000000
(.stop 255 t16648 t16226)
(.stop 159 t16649 t16226)))))
(.right false 428750000000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t16610 t16513)
(.stop 127 t16610 t16225))
(.right true 105000000000000000000000000
(.stop 95 t16610 t16440)
(.left false 406250000000000000000000000
(.stop 95 t16650 t16226)
(.stop 127 t16651 t16226)))))
(.left true 524433593750000000000000000
(.right true 105000000000000000000000000
(.right false 428750000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t16611 t16656)
(.stop 127 t16611 t16562))
(.right true 61250000000000000000000000
(.stop 95 t16611 t16582)
(.stop 127 t16611 t16563)))
(.right false 428750000000000000000000000
(.left true 482905273437500000000000000
(.left false 468750000000000000000000000
(.stop 127 t16652 t16225)
(.stop 159 t16653 t16225))
(.left false 468750000000000000000000000
(.stop 127 t16654 t16225)
(.stop 127 t16655 t16225)))
(.left true 482905273437500000000000000
(.left false 468750000000000000000000000
(.right false 471625000000000000000000000
(.stop 159 t16652 t16570)
(.stop 159 t16652 t16571))
(.right true 131250000000000000000000000
(.stop 159 t16653 t16581)
(.stop 255 t16653 t16579)))
(.left false 468750000000000000000000000
(.stop 191 t16654 t16226)
(.right false 471625000000000000000000000
(.stop 127 t16655 t16570)
(.stop 159 t16655 t16571))))))
(.right true 105000000000000000000000000
(.right false 428750000000000000000000000
(.stop 127 t16612 t16513)
(.stop 159 t16612 t16440))
(.right false 428750000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t16657 t16225)
(.stop 95 t16658 t16225))
(.left true 568334960937500000000000000
(.left false 468750000000000000000000000
(.stop 127 t16659 t16226)
(.stop 127 t16660 t16226))
(.stop 95 t16658 t16226))))))
(.left false 437500000000000000000000000
(.left true 714277343750000000000000000
(.stop 95 t16617 t16217)
(.stop 63 t16618 t16217))
(.left true 714277343750000000000000000
(.right false 428750000000000000000000000
(.stop 95 t16619 t16425)
(.stop 95 t16619 t16426))
(.stop 63 t16620 t16217))))
(.left true 614609375000000000000000000
(.left false 437500000000000000000000000
(.left true 524433593750000000000000000
(.right true 105000000000000000000000000
(.right false 600250000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t16609 t16675)
(.stop 127 t16609 t16554))
(.right true 61250000000000000000000000
(.stop 95 t16609 t16676)
(.stop 159 t16609 t16555)))
(.right false 600250000000000000000000000
(.left false 406250000000000000000000000
(.left true 482905273437500000000000000
(.right false 557375000000000000000000000
(.stop 159 t16646 t16545)
(.right true 131250000000000000000000000
(.stop 127 t16646 t16589)
(.stop 191 t16646 t16588)))
(.right false 557375000000000000000000000
(.stop 127 t16647 t16545)
(.stop 159 t16647 t16546)))
(.left true 482905273437500000000000000
(.right false 557375000000000000000000000
(.stop 191 t16648 t16545)
(.right true 131250000000000000000000000
(.stop 127 t16648 t16589)
(.stop 191 t16648 t16588)))
(.right false 557375000000000000000000000
(.stop 159 t16649 t16545)
(.stop 255 t16649 t16546))))
(.left false 406250000000000000000000000
(.left true 482905273437500000000000000
(.right false 643125000000000000000000000
(.right true 131250000000000000000000000
(.stop 127 t16646 t16551)
(.stop 319 t16646 t16549))
(.right true 131250000000000000000000000
(.stop 159 t16646 t16548)
(.left true 463031005859375000000000000
(.left false 390625000000000000000000000
(.stop 191 t16661 t16547)
(.stop 255 t16662 t16547))
(.left false 390625000000000000000000000
(.stop 191 t16663 t16547)
(.stop 191 t16664 t16547)))))
(.right false 643125000000000000000000000
(.left true 503372802734375000000000000
(.stop 159 t16665 t16537)
(.stop 127 t16666 t16537))
(.left true 503372802734375000000000000
(.right true 131250000000000000000000000
(.stop 127 t16665 t16548)
(.stop 191 t16665 t16547))
(.stop 159 t16666 t16538))))
(.left true 482905273437500000000000000
(.right true 131250000000000000000000000
(.stop 255 t16648 t16550)
(.right false 643125000000000000000000000
(.left true 463031005859375000000000000
(.stop 255 t16667 t16549)
(.stop 191 t16668 t16549))
(.left true 463031005859375000000000000
(.left false 421875000000000000000000000
(.stop 255 t16669 t16547)
(.stop 255 t16670 t16547))
(.left false 421875000000000000000000000
(.stop 255 t16671 t16547)
(.stop 255 t16672 t16547)))))
(.right false 643125000000000000000000000
(.right true 131250000000000000000000000
(.stop 127 t16649 t16551)
(.stop 255 t16649 t16549))
(.right true 131250000000000000000000000
(.stop 159 t16649 t16548)
(.left true 503372802734375000000000000
(.stop 255 t16673 t16547)
(.stop 159 t16674 t16547))))))))
(.right true 105000000000000000000000000
(.right false 600250000000000000000000000
(.stop 95 t16610 t16472)
(.stop 127 t16610 t16453))
(.right false 600250000000000000000000000
(.left false 406250000000000000000000000
(.stop 159 t16650 t16432)
(.left true 568334960937500000000000000
(.stop 127 t16677 t16432)
(.stop 95 t16678 t16432)))
(.left false 406250000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t16679 t16433)
(.stop 95 t16680 t16433))
(.left true 568334960937500000000000000
(.stop 255 t16677 t16433)
(.stop 95 t16678 t16433))))))
(.right true 105000000000000000000000000
(.left true 524433593750000000000000000
(.right true 61250000000000000000000000
(.stop 95 t16611 t16452)
(.right false 600250000000000000000000000
(.stop 159 t16611 t16554)
(.stop 159 t16611 t16555)))
(.right false 600250000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t16612 t16675)
(.stop 127 t16612 t16554))
(.right true 61250000000000000000000000
(.stop 95 t16612 t16676)
(.stop 127 t16612 t16555))))
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.left true 482905273437500000000000000
(.left false 468750000000000000000000000
(.right true 131250000000000000000000000
(.stop 191 t16652 t16586)
(.right false 557375000000000000000000000
(.stop 191 t16652 t16590)
(.stop 255 t16652 t16588)))
(.right true 131250000000000000000000000
(.stop 191 t16653 t16586)
(.right false 557375000000000000000000000
(.stop 191 t16653 t16590)
(.stop 255 t16653 t16588))))
(.left false 468750000000000000000000000
(.right false 557375000000000000000000000
(.stop 191 t16654 t16545)
(.right true 131250000000000000000000000
(.stop 127 t16654 t16589)
(.stop 191 t16654 t16588)))
(.right true 131250000000000000000000000
(.stop 191 t16655 t16586)
(.right false 557375000000000000000000000
(.stop 191 t16655 t16590)
(.stop 255 t16655 t16588)))))
(.left true 482905273437500000000000000
(.left false 468750000000000000000000000
(.right true 131250000000000000000000000
(.right false 643125000000000000000000000
(.stop 159 t16652 t16551)
(.stop 191 t16652 t16548))
(.right false 643125000000000000000000000
(.left true 463031005859375000000000000
(.stop 255 t16681 t16549)
(.stop 255 t16682 t16549))
(.left true 463031005859375000000000000
(.left false 453125000000000000000000000
(.stop 255 t16683 t16547)
(.stop 255 t16684 t16547))
(.left false 453125000000000000000000000
(.stop 255 t16685 t16547)
(.stop 255 t16686 t16547)))))
(.right true 131250000000000000000000000
(.right false 643125000000000000000000000
(.stop 191 t16653 t16551)
(.stop 191 t16653 t16548))
(.right false 643125000000000000000000000
(.left true 463031005859375000000000000
(.stop 255 t16687 t16549)
(.stop 255 t16688 t16549))
(.left true 463031005859375000000000000
(.stop 255 t16687 t16547)
(.stop 319 t16688 t16547)))))
(.left false 468750000000000000000000000
(.right true 131250000000000000000000000
(.stop 255 t16654 t16550)
(.right false 643125000000000000000000000
(.left true 503372802734375000000000000
(.stop 191 t16689 t16549)
(.stop 159 t16690 t16549))
(.left true 503372802734375000000000000
(.stop 319 t16689 t16547)
(.stop 191 t16690 t16547))))
(.right true 131250000000000000000000000
(.stop 319 t16655 t16550)
(.right false 643125000000000000000000000
(.stop 319 t16655 t16549)
(.left true 503372802734375000000000000
(.stop 255 t16691 t16547)
(.stop 191 t16692 t16547)))))))
(.right false 600250000000000000000000000
(.left true 568334960937500000000000000
(.left false 468750000000000000000000000
(.stop 159 t16659 t16432)
(.stop 191 t16660 t16432))
(.stop 127 t16658 t16432))
(.left true 568334960937500000000000000
(.left false 468750000000000000000000000
(.right false 643125000000000000000000000
(.stop 159 t16659 t16537)
(.stop 191 t16659 t16538))
(.right true 131250000000000000000000000
(.stop 159 t16660 t16550)
(.stop 255 t16660 t16587)))
(.stop 159 t16658 t16433))))))
(.left false 437500000000000000000000000
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.stop 95 t16617 t16437)
(.stop 95 t16617 t16438))
(.stop 63 t16618 t16220))
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.stop 95 t16619 t16222)
(.right false 600250000000000000000000000
(.stop 95 t16619 t16432)
(.stop 95 t16619 t16433)))
(.stop 63 t16620 t16220)))))))
(.left false 375000000000000000000000000
(.right false 343000000000000000000000000
(.left true 1070234375000000000000000000
(.stop 47 t16693 t16460)
(.stop 31 t16694 t16460))
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.stop 47 t16693 t16217)
(.stop 47 t16693 t16220))
(.stop 31 t16694 t16480)))
(.right false 343000000000000000000000000
(.left true 1070234375000000000000000000
(.stop 63 t16695 t16460)
(.stop 31 t16696 t16460))
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.stop 63 t16695 t16217)
(.stop 63 t16695 t16220))
(.stop 47 t16696 t16480)))))))
(.left true 2873750000000000000000000000
(.left false 250000000000000000000000000
(.left true 2038437500000000000000000000
(.right false 343000000000000000000000000
(.stop 31 t16697 t16460)
(.stop 47 t16697 t16480))
(.stop 23 t16698 t16699))
(.left true 2038437500000000000000000000
(.left false 375000000000000000000000000
(.stop 31 t16700 t16699)
(.stop 47 t16701 t16699))
(.stop 23 t16702 t16699)))
(.left false 250000000000000000000000000
(.left true 3860937500000000000000000000
(.stop 23 t16703 t16699)
(.stop 15 t16704 t16699))
(.left true 3860937500000000000000000000
(.stop 23 t16705 t16699)
(.stop 15 t16706 t16699)))))
(.left false 750000000000000000000000000
(.left true 1355000000000000000000000000
(.left true 443750000000000000000000000
(.right false 343000000000000000000000000
(.right false 171500000000000000000000000
(.left false 625000000000000000000000000
(.left true 215937500000000000000000000
(.stop 127 t16707 t16207)
(.left true 310859375000000000000000000
(.right false 85750000000000000000000000
(.stop 95 t16708 t16236)
(.left false 562500000000000000000000000
(.stop 127 t16709 t16237)
(.stop 127 t16710 t16237)))
(.right false 85750000000000000000000000
(.left false 562500000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t16711 t16236)
(.stop 95 t16712 t16236))
(.left true 372558593750000000000000000
(.stop 95 t16713 t16236)
(.stop 95 t16714 t16236)))
(.left false 562500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t16711 t16237)
(.stop 159 t16712 t16237))
(.left true 372558593750000000000000000
(.stop 127 t16713 t16237)
(.right false 128625000000000000000000000
(.stop 95 t16714 t16715)
(.stop 127 t16714 t16716)))))))
(.left true 215937500000000000000000000
(.stop 127 t16717 t16207)
(.left true 310859375000000000000000000
(.right false 85750000000000000000000000
(.stop 95 t16718 t16236)
(.stop 159 t16718 t16237))
(.right false 85750000000000000000000000
(.left false 687500000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t16719 t16236)
(.stop 95 t16720 t16236))
(.left true 372558593750000000000000000
(.stop 95 t16721 t16236)
(.stop 95 t16722 t16236)))
(.left false 687500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t16719 t16237)
(.right true 105000000000000000000000000
(.stop 127 t16720 t16724)
(.stop 127 t16720 t16723)))
(.left true 372558593750000000000000000
(.stop 127 t16721 t16237)
(.right true 105000000000000000000000000
(.stop 127 t16722 t16724)
(.stop 127 t16722 t16723))))))))
(.left false 625000000000000000000000000
(.left true 215937500000000000000000000
(.right false 257250000000000000000000000
(.stop 159 t16707 t16211)
(.right true 105000000000000000000000000
(.stop 95 t16707 t16232)
(.stop 127 t16707 t16231)))
(.right false 257250000000000000000000000
(.left true 310859375000000000000000000
(.right true 105000000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t16709 t16506)
(.stop 127 t16710 t16506))
(.left false 562500000000000000000000000
(.stop 127 t16709 t16505)
(.stop 127 t16710 t16505)))
(.left false 562500000000000000000000000
(.right true 105000000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t16711 t16506)
(.stop 127 t16712 t16506))
(.left true 372558593750000000000000000
(.stop 127 t16711 t16505)
(.right false 214375000000000000000000000
(.stop 127 t16712 t16725)
(.stop 127 t16712 t16726))))
(.right true 105000000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t16713 t16506)
(.stop 191 t16714 t16506))
(.left true 372558593750000000000000000
(.stop 127 t16713 t16505)
(.right false 214375000000000000000000000
(.stop 127 t16714 t16725)
(.stop 127 t16714 t16726))))))
(.left true 310859375000000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 127 t16708 t16728)
(.stop 159 t16708 t16727))
(.left false 562500000000000000000000000
(.stop 159 t16709 t16231)
(.stop 159 t16710 t16231)))
(.right true 105000000000000000000000000
(.left false 562500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t16711 t16232)
(.right true 61250000000000000000000000
(.stop 95 t16712 t16728)
(.stop 127 t16712 t16727)))
(.left true 372558593750000000000000000
(.stop 127 t16713 t16232)
(.right true 61250000000000000000000000
(.stop 95 t16714 t16728)
(.stop 127 t16714 t16727))))
(.left false 562500000000000000000000000
(.left true 372558593750000000000000000
(.stop 159 t16711 t16231)
(.right false 300125000000000000000000000
(.stop 159 t16712 t16509)
(.left true 406967773437500000000000000
(.stop 127 t16729 t16510)
(.stop 159 t16730 t16510))))
(.left true 372558593750000000000000000
(.stop 159 t16713 t16231)
(.right false 300125000000000000000000000
(.stop 159 t16714 t16509)
(.left true 406967773437500000000000000
(.stop 127 t16731 t16510)
(.stop 159 t16732 t16510)))))))))
(.left true 215937500000000000000000000
(.right false 257250000000000000000000000
(.stop 127 t16717 t16211)
(.right true 105000000000000000000000000
(.stop 95 t16717 t16232)
(.stop 127 t16717 t16231)))
(.right false 257250000000000000000000000
(.left true 310859375000000000000000000
(.right true 105000000000000000000000000
(.stop 127 t16718 t16506)
(.right false 214375000000000000000000000
(.stop 127 t16718 t16725)
(.stop 127 t16718 t16726)))
(.right true 105000000000000000000000000
(.left false 687500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t16719 t16506)
(.right true 61250000000000000000000000
(.stop 95 t16720 t16734)
(.stop 127 t16720 t16733)))
(.left true 372558593750000000000000000
(.stop 127 t16721 t16506)
(.stop 159 t16722 t16506)))
(.left false 687500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t16719 t16505)
(.right false 214375000000000000000000000
(.stop 127 t16720 t16725)
(.stop 127 t16720 t16726)))
(.left true 372558593750000000000000000
(.stop 127 t16721 t16505)
(.stop 359 t16722 t16505)))))
(.left true 310859375000000000000000000
(.right true 105000000000000000000000000
(.stop 191 t16718 t16232)
(.left false 687500000000000000000000000
(.stop 127 t16735 t16231)
(.stop 127 t16736 t16231)))
(.right true 105000000000000000000000000
(.left false 687500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t16719 t16232)
(.right true 61250000000000000000000000
(.stop 127 t16720 t16728)
(.stop 127 t16720 t16727)))
(.right true 61250000000000000000000000
(.stop 159 t16737 t16728)
(.left true 372558593750000000000000000
(.stop 127 t16721 t16727)
(.stop 127 t16722 t16727))))
(.left false 687500000000000000000000000
(.left true 372558593750000000000000000
(.stop 159 t16719 t16231)
(.right false 300125000000000000000000000
(.stop 159 t16720 t16509)
(.stop 159 t16720 t16510)))
(.left true 372558593750000000000000000
(.stop 127 t16721 t16231)
(.right false 300125000000000000000000000
(.stop 127 t16722 t16509)
(.stop 159 t16722 t16510))))))))))
(.right false 514500000000000000000000000
(.left false 625000000000000000000000000
(.left true 215937500000000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t16707 t16517)
(.stop 127 t16707 t16516))
(.right false 428750000000000000000000000
(.stop 127 t16707 t16225)
(.stop 159 t16707 t16226)))
(.right true 105000000000000000000000000
(.left true 310859375000000000000000000
(.right true 61250000000000000000000000
(.stop 127 t16708 t16517)
(.right false 428750000000000000000000000
(.stop 159 t16708 t16562)
(.stop 159 t16708 t16563)))
(.left false 562500000000000000000000000
(.right true 61250000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t16711 t16517)
(.stop 127 t16712 t16517))
(.right false 428750000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t16711 t16562)
(.stop 159 t16712 t16562))
(.left true 372558593750000000000000000
(.stop 127 t16711 t16563)
(.stop 159 t16712 t16563))))
(.right true 61250000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t16713 t16517)
(.stop 159 t16714 t16517))
(.right false 428750000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t16713 t16562)
(.stop 159 t16714 t16562))
(.left true 372558593750000000000000000
(.stop 127 t16713 t16563)
(.stop 159 t16714 t16563))))))
(.left true 310859375000000000000000000
(.right false 428750000000000000000000000
(.left false 562500000000000000000000000
(.left true 258652343750000000000000000
(.stop 127 t16738 t16225)
(.stop 127 t16739 t16225))
(.stop 159 t16710 t16225))
(.left false 562500000000000000000000000
(.left true 258652343750000000000000000
(.stop 127 t16738 t16226)
(.stop 127 t16739 t16226))
(.right true 131250000000000000000000000
(.stop 159 t16710 t16581)
(.stop 159 t16710 t16579))))
(.right false 428750000000000000000000000
(.left false 562500000000000000000000000
(.left true 372558593750000000000000000
(.right true 131250000000000000000000000
(.stop 159 t16711 t16573)
(.stop 191 t16711 t16572))
(.left true 406967773437500000000000000
(.right true 131250000000000000000000000
(.stop 159 t16729 t16573)
(.stop 191 t16729 t16572))
(.left false 531250000000000000000000000
(.stop 255 t16740 t16225)
(.stop 191 t16741 t16225))))
(.left true 372558593750000000000000000
(.stop 159 t16713 t16225)
(.right true 131250000000000000000000000
(.left true 406967773437500000000000000
(.stop 159 t16731 t16573)
(.stop 159 t16732 t16573))
(.left true 406967773437500000000000000
(.stop 159 t16731 t16572)
(.stop 255 t16732 t16572)))))
(.left false 562500000000000000000000000
(.left true 372558593750000000000000000
(.right true 131250000000000000000000000
(.stop 159 t16711 t16581)
(.stop 191 t16711 t16579))
(.right true 131250000000000000000000000
(.left true 406967773437500000000000000
(.stop 159 t16729 t16581)
(.left false 531250000000000000000000000
(.stop 159 t16740 t16581)
(.stop 159 t16741 t16581)))
(.left true 406967773437500000000000000
(.stop 255 t16729 t16579)
(.left false 531250000000000000000000000
(.stop 255 t16740 t16579)
(.stop 191 t16741 t16579)))))
(.left true 372558593750000000000000000
(.right true 131250000000000000000000000
(.stop 159 t16713 t16581)
(.stop 159 t16713 t16579))
(.right true 131250000000000000000000000
(.left true 406967773437500000000000000
(.stop 159 t16731 t16581)
(.stop 191 t16732 t16581))
(.left true 406967773437500000000000000
(.stop 159 t16731 t16579)
(.stop 255 t16732 t16579)))))))))
(.left true 215937500000000000000000000
(.right true 105000000000000000000000000
(.stop 255 t16717 t16219)
(.right false 428750000000000000000000000
(.stop 127 t16717 t16225)
(.stop 127 t16717 t16226)))
(.right true 105000000000000000000000000
(.left true 310859375000000000000000000
(.right true 61250000000000000000000000
(.stop 127 t16718 t16517)
(.right false 428750000000000000000000000
(.stop 127 t16718 t16562)
(.stop 127 t16718 t16563)))
(.right true 61250000000000000000000000
(.left false 687500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t16719 t16517)
(.stop 159 t16720 t16517))
(.left true 372558593750000000000000000
(.stop 127 t16721 t16517)
(.stop 159 t16722 t16517)))
(.left false 687500000000000000000000000
(.right false 428750000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t16719 t16562)
(.stop 159 t16720 t16562))
(.left true 372558593750000000000000000
(.stop 127 t16719 t16563)
(.stop 159 t16720 t16563)))
(.right false 428750000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t16721 t16562)
(.stop 127 t16722 t16562))
(.left true 372558593750000000000000000
(.stop 127 t16721 t16563)
(.stop 127 t16722 t16563))))))
(.left true 310859375000000000000000000
(.right false 428750000000000000000000000
(.right true 131250000000000000000000000
(.stop 159 t16718 t16573)
(.stop 191 t16718 t16572))
(.right true 131250000000000000000000000
(.stop 191 t16718 t16581)
(.stop 191 t16718 t16579)))
(.right false 428750000000000000000000000
(.left true 372558593750000000000000000
(.left false 687500000000000000000000000
(.stop 159 t16719 t16225)
(.stop 159 t16721 t16225))
(.left false 687500000000000000000000000
(.right true 131250000000000000000000000
(.stop 191 t16720 t16573)
(.stop 255 t16720 t16572))
(.right true 131250000000000000000000000
(.stop 159 t16722 t16573)
(.stop 191 t16722 t16572))))
(.left true 372558593750000000000000000
(.left false 687500000000000000000000000
(.stop 191 t16719 t16226)
(.stop 159 t16721 t16226))
(.left false 687500000000000000000000000
(.right true 131250000000000000000000000
(.stop 191 t16720 t16581)
(.stop 255 t16720 t16579))
(.right true 131250000000000000000000000
(.stop 159 t16722 t16581)
(.stop 191 t16722 t16579)))))))))
(.left false 625000000000000000000000000
(.left true 215937500000000000000000000
(.right true 105000000000000000000000000
(.stop 191 t16707 t16222)
(.right true 131250000000000000000000000
(.stop 159 t16707 t16245)
(.stop 191 t16707 t16244)))
(.right true 105000000000000000000000000
(.left true 310859375000000000000000000
(.right true 61250000000000000000000000
(.stop 127 t16708 t16452)
(.left false 562500000000000000000000000
(.stop 159 t16709 t16451)
(.stop 127 t16710 t16451)))
(.right true 61250000000000000000000000
(.left false 562500000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t16711 t16452)
(.stop 127 t16712 t16452))
(.left true 372558593750000000000000000
(.stop 127 t16713 t16452)
(.stop 127 t16714 t16452)))
(.left false 562500000000000000000000000
(.left true 372558593750000000000000000
(.stop 159 t16711 t16451)
(.right false 600250000000000000000000000
(.stop 191 t16712 t16554)
(.stop 255 t16712 t16555)))
(.left true 372558593750000000000000000
(.stop 159 t16713 t16451)
(.right false 600250000000000000000000000
(.stop 159 t16714 t16554)
(.stop 159 t16714 t16555))))))
(.left true 310859375000000000000000000
(.left false 562500000000000000000000000
(.right true 131250000000000000000000000
(.right false 600250000000000000000000000
(.stop 159 t16709 t16586)
(.stop 159 t16709 t16550))
(.left true 258652343750000000000000000
(.stop 127 t16738 t16244)
(.stop 191 t16739 t16244)))
(.right true 131250000000000000000000000
(.stop 255 t16710 t16245)
(.right false 600250000000000000000000000
(.stop 159 t16710 t16585)
(.stop 159 t16710 t16587))))
(.left false 562500000000000000000000000
(.left true 372558593750000000000000000
(.right false 600250000000000000000000000
(.right true 131250000000000000000000000
(.stop 191 t16711 t16586)
(.stop 255 t16711 t16585))
(.right true 131250000000000000000000000
(.stop 191 t16711 t16550)
(.stop 255 t16711 t16587)))
(.right false 600250000000000000000000000
(.right true 131250000000000000000000000
(.left true 406967773437500000000000000
(.stop 191 t16729 t16586)
(.left false 531250000000000000000000000
(.stop 191 t16740 t16586)
(.stop 159 t16741 t16586)))
(.left true 406967773437500000000000000
(.stop 255 t16729 t16585)
(.left false 531250000000000000000000000
(.stop 255 t16740 t16585)
(.stop 255 t16741 t16585))))
(.right true 131250000000000000000000000
(.left true 406967773437500000000000000
(.stop 191 t16729 t16550)
(.left false 531250000000000000000000000
(.stop 191 t16740 t16550)
(.stop 191 t16741 t16550)))
(.left true 406967773437500000000000000
(.stop 319 t16729 t16587)
(.left false 531250000000000000000000000
(.stop 319 t16740 t16587)
(.stop 255 t16741 t16587))))))
(.left true 372558593750000000000000000
(.right false 600250000000000000000000000
(.right true 131250000000000000000000000
(.stop 159 t16713 t16586)
(.stop 191 t16713 t16585))
(.right true 131250000000000000000000000
(.stop 159 t16713 t16550)
(.stop 191 t16713 t16587)))
(.right false 600250000000000000000000000
(.right true 131250000000000000000000000
(.left true 406967773437500000000000000
(.stop 159 t16731 t16586)
(.stop 191 t16732 t16586))
(.left true 406967773437500000000000000
(.stop 191 t16731 t16585)
(.stop 319 t16732 t16585)))
(.right true 131250000000000000000000000
(.left true 406967773437500000000000000
(.stop 159 t16731 t16550)
(.stop 255 t16732 t16550))
(.left true 406967773437500000000000000
(.stop 191 t16731 t16587)
(.stop 319 t16732 t16587)))))))))
(.left true 215937500000000000000000000
(.right true 105000000000000000000000000
(.stop 191 t16717 t16222)
(.right true 131250000000000000000000000
(.stop 159 t16717 t16245)
(.stop 159 t16717 t16244)))
(.right true 105000000000000000000000000
(.left true 310859375000000000000000000
(.right true 61250000000000000000000000
(.stop 127 t16718 t16452)
(.stop 159 t16718 t16451))
(.right true 61250000000000000000000000
(.left false 687500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t16719 t16452)
(.stop 127 t16720 t16452))
(.left true 372558593750000000000000000
(.stop 127 t16721 t16452)
(.stop 127 t16722 t16452)))
(.left false 687500000000000000000000000
(.left true 372558593750000000000000000
(.stop 159 t16719 t16451)
(.right false 600250000000000000000000000
(.stop 159 t16720 t16554)
(.stop 159 t16720 t16555)))
(.left true 372558593750000000000000000
(.stop 127 t16721 t16451)
(.right false 600250000000000000000000000
(.stop 159 t16722 t16554)
(.stop 159 t16722 t16555))))))
(.left true 310859375000000000000000000
(.right true 131250000000000000000000000
(.right false 600250000000000000000000000
(.stop 191 t16718 t16586)
(.stop 191 t16718 t16550))
(.right false 600250000000000000000000000
(.stop 191 t16718 t16585)
(.stop 255 t16718 t16587)))
(.left true 372558593750000000000000000
(.right true 131250000000000000000000000
(.left false 687500000000000000000000000
(.stop 255 t16719 t16245)
(.stop 191 t16721 t16245))
(.left false 687500000000000000000000000
(.right false 600250000000000000000000000
(.stop 159 t16719 t16585)
(.stop 159 t16719 t16587))
(.stop 191 t16721 t16244)))
(.left false 687500000000000000000000000
(.right false 600250000000000000000000000
(.right true 131250000000000000000000000
(.stop 255 t16720 t16586)
(.stop 319 t16720 t16585))
(.right true 131250000000000000000000000
(.stop 255 t16720 t16550)
(.stop 319 t16720 t16587)))
(.right true 131250000000000000000000000
(.right false 600250000000000000000000000
(.stop 191 t16722 t16586)
(.stop 191 t16722 t16550))
(.right false 600250000000000000000000000
(.stop 191 t16722 t16585)
(.stop 191 t16722 t16587)))))))))))
(.left true 823437500000000000000000000
(.right false 343000000000000000000000000
(.left false 625000000000000000000000000
(.left true 614609375000000000000000000
(.right false 171500000000000000000000000
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.right false 85750000000000000000000000
(.stop 95 t16742 t16236)
(.stop 127 t16742 t16237))
(.right false 85750000000000000000000000
(.stop 95 t16743 t16236)
(.stop 95 t16743 t16237)))
(.left true 524433593750000000000000000
(.right false 85750000000000000000000000
(.stop 95 t16744 t16236)
(.right false 128625000000000000000000000
(.stop 95 t16744 t16715)
(.stop 127 t16744 t16716)))
(.right false 85750000000000000000000000
(.stop 95 t16745 t16236)
(.stop 127 t16745 t16237))))
(.right false 257250000000000000000000000
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.right true 105000000000000000000000000
(.stop 127 t16742 t16506)
(.stop 159 t16742 t16505))
(.right true 105000000000000000000000000
(.stop 95 t16743 t16506)
(.stop 127 t16743 t16505)))
(.left true 524433593750000000000000000
(.right true 105000000000000000000000000
(.stop 159 t16744 t16506)
(.right false 214375000000000000000000000
(.stop 127 t16744 t16725)
(.stop 127 t16744 t16726)))
(.right true 105000000000000000000000000
(.stop 127 t16745 t16506)
(.right false 214375000000000000000000000
(.stop 127 t16745 t16725)
(.stop 127 t16745 t16726)))))
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.right true 105000000000000000000000000
(.stop 191 t16742 t16232)
(.left true 482905273437500000000000000
(.stop 255 t16746 t16231)
(.stop 159 t16747 t16231)))
(.right true 105000000000000000000000000
(.stop 127 t16743 t16232)
(.left true 568334960937500000000000000
(.stop 127 t16748 t16231)
(.stop 95 t16749 t16231))))
(.left true 524433593750000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t16744 t16728)
(.stop 127 t16744 t16727))
(.left true 482905273437500000000000000
(.right false 300125000000000000000000000
(.stop 127 t16750 t16509)
(.stop 159 t16750 t16510))
(.right false 300125000000000000000000000
(.stop 127 t16751 t16509)
(.stop 159 t16751 t16510))))
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t16745 t16728)
(.stop 127 t16745 t16727))
(.left true 568334960937500000000000000
(.stop 159 t16752 t16231)
(.stop 127 t16753 t16231)))))))
(.right false 171500000000000000000000000
(.left false 562500000000000000000000000
(.left true 714277343750000000000000000
(.stop 95 t16754 t16207)
(.stop 63 t16755 t16207))
(.left true 714277343750000000000000000
(.stop 95 t16756 t16207)
(.stop 63 t16757 t16207)))
(.left false 562500000000000000000000000
(.left true 714277343750000000000000000
(.right false 257250000000000000000000000
(.stop 95 t16754 t16211)
(.stop 95 t16754 t16212))
(.stop 63 t16755 t16209))
(.left true 714277343750000000000000000
(.right false 257250000000000000000000000
(.stop 95 t16756 t16211)
(.stop 127 t16756 t16212))
(.stop 63 t16757 t16209)))))
(.right false 171500000000000000000000000
(.left true 614609375000000000000000000
(.left false 687500000000000000000000000
(.right false 85750000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t16758 t16236)
(.stop 95 t16759 t16236))
(.left true 524433593750000000000000000
(.right false 128625000000000000000000000
(.stop 127 t16758 t16715)
(.stop 127 t16758 t16716))
(.left true 568334960937500000000000000
(.stop 127 t16760 t16237)
(.stop 95 t16761 t16237))))
(.right false 85750000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t16762 t16236)
(.stop 95 t16763 t16236))
(.left true 524433593750000000000000000
(.right false 128625000000000000000000000
(.stop 127 t16762 t16715)
(.stop 127 t16762 t16716))
(.right false 128625000000000000000000000
(.stop 127 t16763 t16715)
(.stop 127 t16763 t16716)))))
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.stop 127 t16764 t16207)
(.stop 63 t16765 t16207))
(.left true 714277343750000000000000000
(.right false 85750000000000000000000000
(.stop 95 t16766 t16236)
(.stop 95 t16766 t16237))
(.stop 63 t16767 t16207))))
(.left true 614609375000000000000000000
(.right false 257250000000000000000000000
(.left false 687500000000000000000000000
(.left true 524433593750000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t16758 t16734)
(.stop 127 t16758 t16733))
(.right false 214375000000000000000000000
(.stop 127 t16758 t16725)
(.stop 127 t16758 t16726)))
(.right true 105000000000000000000000000
(.stop 191 t16759 t16506)
(.right false 214375000000000000000000000
(.stop 127 t16759 t16725)
(.stop 127 t16759 t16726))))
(.left true 524433593750000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 127 t16762 t16734)
(.stop 127 t16762 t16733))
(.right false 214375000000000000000000000
(.stop 127 t16762 t16725)
(.stop 127 t16762 t16726)))
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t16763 t16734)
(.stop 127 t16763 t16733))
(.right false 214375000000000000000000000
(.stop 127 t16763 t16725)
(.stop 127 t16763 t16726)))))
(.left false 687500000000000000000000000
(.right true 105000000000000000000000000
(.left true 524433593750000000000000000
(.right true 61250000000000000000000000
(.stop 127 t16758 t16728)
(.stop 159 t16758 t16727))
(.right true 61250000000000000000000000
(.stop 95 t16759 t16728)
(.stop 127 t16759 t16727)))
(.left true 524433593750000000000000000
(.right false 300125000000000000000000000
(.stop 159 t16758 t16509)
(.left true 482905273437500000000000000
(.stop 159 t16768 t16510)
(.stop 159 t16769 t16510)))
(.left true 568334960937500000000000000
(.stop 159 t16760 t16231)
(.stop 127 t16761 t16231))))
(.right true 105000000000000000000000000
(.left true 524433593750000000000000000
(.right true 61250000000000000000000000
(.stop 127 t16762 t16728)
(.stop 159 t16762 t16727))
(.right true 61250000000000000000000000
(.stop 127 t16763 t16728)
(.stop 127 t16763 t16727)))
(.left true 524433593750000000000000000
(.right false 300125000000000000000000000
(.stop 159 t16762 t16509)
(.stop 191 t16762 t16510))
(.left true 568334960937500000000000000
(.stop 159 t16770 t16231)
(.stop 127 t16771 t16231))))))
(.left false 687500000000000000000000000
(.right false 257250000000000000000000000
(.left true 714277343750000000000000000
(.stop 95 t16764 t16211)
(.stop 63 t16765 t16211))
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.stop 95 t16764 t16232)
(.stop 95 t16764 t16231))
(.stop 63 t16765 t16212)))
(.right false 257250000000000000000000000
(.left true 714277343750000000000000000
(.stop 159 t16766 t16211)
(.stop 95 t16767 t16211))
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.stop 127 t16766 t16232)
(.stop 127 t16766 t16231))
(.stop 95 t16767 t16212)))))))
(.left false 625000000000000000000000000
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.right true 105000000000000000000000000
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.right false 428750000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t16742 t16656)
(.stop 127 t16742 t16562))
(.right true 61250000000000000000000000
(.stop 95 t16742 t16582)
(.stop 159 t16742 t16563)))
(.right false 428750000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t16743 t16656)
(.stop 127 t16743 t16562))
(.right true 61250000000000000000000000
(.stop 95 t16743 t16582)
(.stop 127 t16743 t16563))))
(.left true 524433593750000000000000000
(.right true 61250000000000000000000000
(.stop 159 t16744 t16517)
(.right false 428750000000000000000000000
(.stop 159 t16744 t16562)
(.stop 159 t16744 t16563)))
(.right false 428750000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t16745 t16656)
(.stop 127 t16745 t16562))
(.right true 61250000000000000000000000
(.stop 95 t16745 t16582)
(.stop 159 t16745 t16563)))))
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.right false 428750000000000000000000000
(.left true 482905273437500000000000000
(.left false 531250000000000000000000000
(.stop 191 t16772 t16225)
(.stop 255 t16773 t16225))
(.left false 531250000000000000000000000
(.stop 159 t16774 t16225)
(.stop 191 t16775 t16225)))
(.left true 482905273437500000000000000
(.left false 531250000000000000000000000
(.right true 131250000000000000000000000
(.stop 159 t16772 t16581)
(.stop 255 t16772 t16579))
(.right true 131250000000000000000000000
(.stop 159 t16773 t16581)
(.stop 255 t16773 t16579)))
(.left false 531250000000000000000000000
(.right true 131250000000000000000000000
(.stop 159 t16774 t16581)
(.stop 191 t16774 t16579))
(.right true 131250000000000000000000000
(.stop 159 t16775 t16581)
(.stop 191 t16775 t16579)))))
(.right false 428750000000000000000000000
(.left true 568334960937500000000000000
(.stop 191 t16748 t16225)
(.stop 127 t16749 t16225))
(.left true 568334960937500000000000000
(.left false 531250000000000000000000000
(.stop 159 t16776 t16226)
(.stop 191 t16777 t16226))
(.stop 127 t16749 t16226))))
(.left true 524433593750000000000000000
(.right false 428750000000000000000000000
(.left true 482905273437500000000000000
(.left false 593750000000000000000000000
(.stop 255 t16778 t16225)
(.stop 191 t16779 t16225))
(.left false 593750000000000000000000000
(.stop 159 t16780 t16225)
(.stop 159 t16781 t16225)))
(.left true 482905273437500000000000000
(.right true 131250000000000000000000000
(.stop 319 t16750 t16581)
(.left false 593750000000000000000000000
(.stop 191 t16778 t16579)
(.stop 191 t16779 t16579)))
(.left false 593750000000000000000000000
(.stop 255 t16780 t16226)
(.stop 255 t16781 t16226))))
(.right false 428750000000000000000000000
(.left true 568334960937500000000000000
(.left false 593750000000000000000000000
(.stop 159 t16782 t16225)
(.stop 159 t16783 t16225))
(.stop 127 t16753 t16225))
(.left true 568334960937500000000000000
(.left false 593750000000000000000000000
(.stop 191 t16782 t16226)
(.stop 191 t16783 t16226))
(.stop 159 t16753 t16226))))))
(.left false 562500000000000000000000000
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.stop 127 t16754 t16219)
(.right false 428750000000000000000000000
(.stop 95 t16754 t16225)
(.stop 95 t16754 t16226)))
(.stop 63 t16755 t16217))
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.right false 428750000000000000000000000
(.stop 95 t16756 t16513)
(.stop 95 t16756 t16440))
(.right false 428750000000000000000000000
(.stop 95 t16756 t16225)
(.stop 127 t16756 t16226)))
(.stop 95 t16757 t16217))))
(.left true 614609375000000000000000000
(.right true 105000000000000000000000000
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.right true 61250000000000000000000000
(.stop 127 t16742 t16452)
(.right false 600250000000000000000000000
(.stop 159 t16742 t16554)
(.stop 191 t16742 t16555)))
(.right true 61250000000000000000000000
(.stop 127 t16743 t16452)
(.right false 600250000000000000000000000
(.stop 159 t16743 t16554)
(.stop 159 t16743 t16555))))
(.left true 524433593750000000000000000
(.right true 61250000000000000000000000
(.stop 127 t16744 t16452)
(.right false 600250000000000000000000000
(.stop 191 t16744 t16554)
(.left true 482905273437500000000000000
(.stop 159 t16750 t16555)
(.stop 159 t16751 t16555))))
(.right true 61250000000000000000000000
(.stop 127 t16745 t16452)
(.right false 600250000000000000000000000
(.stop 191 t16745 t16554)
(.stop 255 t16745 t16555)))))
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.left true 482905273437500000000000000
(.left false 531250000000000000000000000
(.right true 131250000000000000000000000
(.stop 191 t16772 t16586)
(.right false 557375000000000000000000000
(.stop 191 t16772 t16590)
(.stop 255 t16772 t16588)))
(.right true 131250000000000000000000000
(.stop 191 t16773 t16586)
(.stop 255 t16773 t16585)))
(.left false 531250000000000000000000000
(.right true 131250000000000000000000000
(.stop 191 t16774 t16586)
(.right false 557375000000000000000000000
(.stop 191 t16774 t16590)
(.stop 255 t16774 t16588)))
(.right true 131250000000000000000000000
(.stop 191 t16775 t16586)
(.stop 255 t16775 t16585))))
(.left true 482905273437500000000000000
(.right true 131250000000000000000000000
(.left false 531250000000000000000000000
(.stop 255 t16772 t16550)
(.stop 255 t16773 t16550))
(.left false 531250000000000000000000000
(.right false 643125000000000000000000000
(.stop 255 t16772 t16549)
(.stop 319 t16772 t16547))
(.stop 319 t16773 t16587)))
(.left false 531250000000000000000000000
(.right true 131250000000000000000000000
(.stop 255 t16774 t16550)
(.right false 643125000000000000000000000
(.stop 255 t16774 t16549)
(.stop 255 t16774 t16547)))
(.right true 131250000000000000000000000
(.stop 191 t16775 t16550)
(.stop 255 t16775 t16587)))))
(.right false 600250000000000000000000000
(.left true 568334960937500000000000000
(.left false 531250000000000000000000000
(.stop 359 t16776 t16432)
(.right true 131250000000000000000000000
(.stop 159 t16777 t16586)
(.stop 191 t16777 t16585)))
(.stop 159 t16749 t16432))
(.left true 568334960937500000000000000
(.left false 531250000000000000000000000
(.right true 131250000000000000000000000
(.stop 159 t16776 t16550)
(.stop 255 t16776 t16587))
(.right true 131250000000000000000000000
(.stop 159 t16777 t16550)
(.stop 255 t16777 t16587)))
(.left false 531250000000000000000000000
(.stop 127 t16784 t16433)
(.stop 159 t16785 t16433)))))
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.right true 131250000000000000000000000
(.left true 482905273437500000000000000
(.left false 593750000000000000000000000
(.stop 191 t16778 t16586)
(.stop 159 t16779 t16586))
(.stop 319 t16751 t16586))
(.left true 482905273437500000000000000
(.left false 593750000000000000000000000
(.stop 255 t16778 t16585)
(.stop 191 t16779 t16585))
(.left false 593750000000000000000000000
(.stop 191 t16780 t16585)
(.stop 191 t16781 t16585))))
(.right true 131250000000000000000000000
(.left true 482905273437500000000000000
(.left false 593750000000000000000000000
(.stop 191 t16778 t16550)
(.stop 159 t16779 t16550))
(.left false 593750000000000000000000000
(.stop 191 t16780 t16550)
(.stop 159 t16781 t16550)))
(.left true 482905273437500000000000000
(.left false 593750000000000000000000000
(.stop 255 t16778 t16587)
(.stop 191 t16779 t16587))
(.left false 593750000000000000000000000
(.stop 255 t16780 t16587)
(.stop 191 t16781 t16587)))))
(.right false 600250000000000000000000000
(.left true 568334960937500000000000000
(.left false 593750000000000000000000000
(.stop 255 t16782 t16432)
(.stop 191 t16783 t16432))
(.stop 319 t16753 t16432))
(.left true 568334960937500000000000000
(.right true 131250000000000000000000000
(.left false 593750000000000000000000000
(.stop 159 t16782 t16550)
(.stop 159 t16783 t16550))
(.left false 593750000000000000000000000
(.stop 191 t16782 t16587)
(.stop 191 t16783 t16587)))
(.left false 593750000000000000000000000
(.stop 159 t16786 t16433)
(.stop 159 t16787 t16433)))))))
(.left false 562500000000000000000000000
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.stop 159 t16754 t16222)
(.right false 600250000000000000000000000
(.stop 127 t16754 t16432)
(.stop 127 t16754 t16433)))
(.stop 95 t16755 t16220))
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t16756 t16452)
(.stop 127 t16756 t16451))
(.right false 600250000000000000000000000
(.stop 159 t16756 t16432)
(.stop 159 t16756 t16433)))
(.stop 95 t16757 t16220)))))
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.right true 105000000000000000000000000
(.left false 687500000000000000000000000
(.left true 524433593750000000000000000
(.right true 61250000000000000000000000
(.right false 428750000000000000000000000
(.stop 127 t16758 t16656)
(.stop 127 t16758 t16582))
(.right false 428750000000000000000000000
(.stop 159 t16758 t16562)
(.stop 159 t16758 t16563)))
(.right true 61250000000000000000000000
(.stop 159 t16759 t16517)
(.right false 428750000000000000000000000
(.stop 159 t16759 t16562)
(.stop 159 t16759 t16563))))
(.left true 524433593750000000000000000
(.right true 61250000000000000000000000
(.right false 428750000000000000000000000
(.stop 127 t16762 t16656)
(.stop 127 t16762 t16582))
(.right false 428750000000000000000000000
(.stop 159 t16762 t16562)
(.stop 159 t16762 t16563)))
(.right true 61250000000000000000000000
(.right false 428750000000000000000000000
(.stop 127 t16763 t16656)
(.stop 127 t16763 t16582))
(.right false 428750000000000000000000000
(.stop 127 t16763 t16562)
(.stop 159 t16763 t16563)))))
(.right false 428750000000000000000000000
(.left false 687500000000000000000000000
(.left true 524433593750000000000000000
(.left true 482905273437500000000000000
(.right true 131250000000000000000000000
(.stop 159 t16768 t16573)
(.stop 191 t16768 t16572))
(.right true 131250000000000000000000000
(.stop 159 t16769 t16573)
(.stop 191 t16769 t16572)))
(.left true 568334960937500000000000000
(.stop 319 t16760 t16225)
(.stop 159 t16761 t16225)))
(.left true 524433593750000000000000000
(.right true 131250000000000000000000000
(.stop 255 t16762 t16573)
(.stop 319 t16762 t16572))
(.left true 568334960937500000000000000
(.stop 191 t16770 t16225)
(.stop 159 t16771 t16225))))
(.left true 524433593750000000000000000
(.left false 687500000000000000000000000
(.right true 131250000000000000000000000
(.left true 482905273437500000000000000
(.stop 191 t16768 t16581)
(.stop 191 t16769 t16581))
(.left true 482905273437500000000000000
(.stop 255 t16768 t16579)
(.stop 255 t16769 t16579)))
(.right true 131250000000000000000000000
(.stop 255 t16762 t16581)
(.stop 319 t16762 t16579)))
(.left false 687500000000000000000000000
(.left true 568334960937500000000000000
(.right true 131250000000000000000000000
(.stop 159 t16760 t16581)
(.stop 191 t16760 t16579))
(.stop 191 t16761 t16226))
(.right true 131250000000000000000000000
(.stop 191 t16763 t16581)
(.stop 255 t16763 t16579))))))
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.right false 428750000000000000000000000
(.stop 95 t16764 t16513)
(.stop 127 t16764 t16440))
(.right false 428750000000000000000000000
(.stop 127 t16764 t16225)
(.stop 159 t16764 t16226)))
(.stop 95 t16765 t16217))
(.right true 105000000000000000000000000
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.stop 95 t16766 t16517)
(.stop 159 t16766 t16516))
(.stop 95 t16767 t16219))
(.left true 714277343750000000000000000
(.right false 428750000000000000000000000
(.stop 127 t16766 t16225)
(.stop 159 t16766 t16226))
(.stop 95 t16767 t16218)))))
(.left true 614609375000000000000000000
(.right true 105000000000000000000000000
(.left false 687500000000000000000000000
(.left true 524433593750000000000000000
(.right true 61250000000000000000000000
(.stop 159 t16758 t16452)
(.right false 600250000000000000000000000
(.stop 191 t16758 t16554)
(.stop 191 t16758 t16555)))
(.right true 61250000000000000000000000
(.stop 127 t16759 t16452)
(.right false 600250000000000000000000000
(.stop 159 t16759 t16554)
(.stop 159 t16759 t16555))))
(.right true 61250000000000000000000000
(.left true 524433593750000000000000000
(.stop 159 t16762 t16452)
(.stop 159 t16763 t16452))
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.stop 159 t16762 t16554)
(.stop 159 t16762 t16555))
(.right false 600250000000000000000000000
(.stop 159 t16763 t16554)
(.stop 159 t16763 t16555)))))
(.left true 524433593750000000000000000
(.left false 687500000000000000000000000
(.right false 600250000000000000000000000
(.right true 131250000000000000000000000
(.left true 482905273437500000000000000
(.stop 191 t16768 t16586)
(.stop 191 t16769 t16586))
(.left true 482905273437500000000000000
(.stop 255 t16768 t16585)
(.stop 255 t16769 t16585)))
(.right true 131250000000000000000000000
(.left true 482905273437500000000000000
(.stop 191 t16768 t16550)
(.stop 191 t16769 t16550))
(.left true 482905273437500000000000000
(.stop 255 t16768 t16587)
(.stop 255 t16769 t16587))))
(.right false 600250000000000000000000000
(.right true 131250000000000000000000000
(.stop 255 t16762 t16586)
(.stop 319 t16762 t16585))
(.right true 131250000000000000000000000
(.stop 255 t16762 t16550)
(.stop 319 t16762 t16587))))
(.left false 687500000000000000000000000
(.right false 600250000000000000000000000
(.left true 568334960937500000000000000
(.right true 131250000000000000000000000
(.stop 191 t16760 t16586)
(.stop 255 t16760 t16585))
(.stop 255 t16761 t16432))
(.right true 131250000000000000000000000
(.left true 568334960937500000000000000
(.stop 191 t16760 t16550)
(.stop 159 t16761 t16550))
(.left true 568334960937500000000000000
(.stop 255 t16760 t16587)
(.stop 191 t16761 t16587))))
(.right false 600250000000000000000000000
(.right true 131250000000000000000000000
(.stop 191 t16763 t16586)
(.stop 255 t16763 t16585))
(.right true 131250000000000000000000000
(.stop 191 t16763 t16550)
(.stop 255 t16763 t16587))))))
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t16764 t16452)
(.stop 127 t16764 t16451))
(.right false 600250000000000000000000000
(.stop 159 t16764 t16432)
(.stop 191 t16764 t16433)))
(.stop 159 t16765 t16220))
(.right true 105000000000000000000000000
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.stop 95 t16766 t16452)
(.stop 159 t16766 t16451))
(.stop 95 t16767 t16222))
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.stop 159 t16766 t16432)
(.stop 191 t16766 t16433))
(.stop 95 t16767 t16221))))))))
(.left false 625000000000000000000000000
(.right false 343000000000000000000000000
(.left true 1070234375000000000000000000
(.right false 171500000000000000000000000
(.stop 63 t16788 t16207)
(.stop 63 t16788 t16209))
(.stop 47 t16789 t16460))
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.stop 95 t16788 t16217)
(.left false 562500000000000000000000000
(.stop 63 t16790 t16220)
(.stop 63 t16791 t16220)))
(.stop 47 t16789 t16480)))
(.right false 343000000000000000000000000
(.left true 1070234375000000000000000000
(.right false 171500000000000000000000000
(.stop 95 t16792 t16207)
(.left false 687500000000000000000000000
(.stop 63 t16793 t16209)
(.stop 63 t16794 t16209)))
(.stop 47 t16795 t16460))
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.left false 687500000000000000000000000
(.stop 63 t16793 t16217)
(.stop 95 t16794 t16217))
(.left false 687500000000000000000000000
(.stop 63 t16793 t16220)
(.stop 95 t16794 t16220)))
(.stop 47 t16795 t16480))))))
(.left true 2873750000000000000000000000
(.left true 2038437500000000000000000000
(.left false 625000000000000000000000000
(.right false 343000000000000000000000000
(.stop 31 t16796 t16460)
(.stop 31 t16796 t16480))
(.right false 343000000000000000000000000
(.stop 47 t16797 t16460)
(.stop 47 t16797 t16480)))
(.left false 625000000000000000000000000
(.stop 23 t16798 t16699)
(.stop 23 t16799 t16699)))
(.left true 3860937500000000000000000000
(.left false 625000000000000000000000000
(.stop 15 t16800 t16699)
(.stop 15 t16801 t16699))
(.left false 625000000000000000000000000
(.stop 15 t16802 t16699)
(.stop 15 t16803 t16699)))))
(.left true 1355000000000000000000000000
(.left true 443750000000000000000000000
(.right false 343000000000000000000000000
(.right false 171500000000000000000000000
(.left false 875000000000000000000000000
(.left true 215937500000000000000000000
(.stop 95 t16804 t16207)
(.left true 310859375000000000000000000
(.right false 85750000000000000000000000
(.stop 95 t16805 t16236)
(.stop 127 t16805 t16237))
(.right false 85750000000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t16806 t16236)
(.stop 127 t16807 t16236))
(.left false 812500000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t16808 t16237)
(.stop 191 t16809 t16237))
(.left true 372558593750000000000000000
(.stop 95 t16810 t16237)
(.stop 127 t16811 t16237))))))
(.left true 215937500000000000000000000
(.stop 95 t16812 t16207)
(.right false 85750000000000000000000000
(.left true 310859375000000000000000000
(.stop 95 t16813 t16236)
(.left false 937500000000000000000000000
(.stop 95 t16814 t16236)
(.stop 95 t16815 t16236)))
(.left true 310859375000000000000000000
(.stop 95 t16813 t16237)
(.left false 937500000000000000000000000
(.right true 105000000000000000000000000
(.stop 127 t16814 t16724)
(.stop 127 t16814 t16723))
(.stop 159 t16815 t16237))))))
(.left false 875000000000000000000000000
(.right false 257250000000000000000000000
(.left true 215937500000000000000000000
(.stop 127 t16804 t16211)
(.left true 310859375000000000000000000
(.right true 105000000000000000000000000
(.stop 127 t16805 t16506)
(.stop 127 t16805 t16505))
(.right true 105000000000000000000000000
(.left false 812500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t16808 t16506)
(.stop 159 t16809 t16506))
(.left true 372558593750000000000000000
(.stop 95 t16810 t16506)
(.stop 127 t16811 t16506)))
(.left false 812500000000000000000000000
(.right false 214375000000000000000000000
(.stop 159 t16806 t16725)
(.stop 191 t16806 t16726))
(.right false 214375000000000000000000000
(.stop 127 t16807 t16725)
(.stop 159 t16807 t16726))))))
(.left true 215937500000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t16804 t16232)
(.stop 127 t16804 t16231))
(.right true 105000000000000000000000000
(.left true 310859375000000000000000000
(.stop 127 t16805 t16232)
(.left false 812500000000000000000000000
(.right true 61250000000000000000000000
(.stop 127 t16806 t16728)
(.stop 191 t16806 t16727))
(.right true 61250000000000000000000000
(.stop 127 t16807 t16728)
(.stop 159 t16807 t16727))))
(.left true 310859375000000000000000000
(.stop 159 t16805 t16231)
(.left false 812500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t16808 t16231)
(.stop 159 t16809 t16231))
(.left true 372558593750000000000000000
(.stop 127 t16810 t16231)
(.stop 159 t16811 t16231)))))))
(.right false 257250000000000000000000000
(.left true 215937500000000000000000000
(.stop 95 t16812 t16211)
(.left true 310859375000000000000000000
(.right true 105000000000000000000000000
(.stop 127 t16813 t16506)
(.stop 127 t16813 t16505))
(.right true 105000000000000000000000000
(.left false 937500000000000000000000000
(.right true 61250000000000000000000000
(.stop 127 t16814 t16734)
(.stop 127 t16814 t16733))
(.stop 159 t16815 t16506))
(.left false 937500000000000000000000000
(.stop 255 t16814 t16505)
(.stop 127 t16815 t16505)))))
(.left true 215937500000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t16812 t16232)
(.stop 95 t16812 t16231))
(.right true 105000000000000000000000000
(.left true 310859375000000000000000000
(.stop 127 t16813 t16232)
(.left false 937500000000000000000000000
(.right true 61250000000000000000000000
(.stop 127 t16814 t16728)
(.stop 127 t16814 t16727))
(.right true 61250000000000000000000000
(.stop 127 t16815 t16728)
(.stop 127 t16815 t16727))))
(.left true 310859375000000000000000000
(.stop 127 t16813 t16231)
(.left false 937500000000000000000000000
(.stop 191 t16814 t16231)
(.stop 159 t16815 t16231))))))))
(.right false 514500000000000000000000000
(.left false 875000000000000000000000000
(.right true 105000000000000000000000000
(.left true 215937500000000000000000000
(.stop 159 t16804 t16219)
(.left true 310859375000000000000000000
(.right true 61250000000000000000000000
(.stop 127 t16805 t16517)
(.stop 159 t16805 t16516))
(.right true 61250000000000000000000000
(.left false 812500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t16808 t16517)
(.stop 127 t16809 t16517))
(.left true 372558593750000000000000000
(.stop 127 t16810 t16517)
(.stop 127 t16811 t16517)))
(.right false 428750000000000000000000000
(.left false 812500000000000000000000000
(.stop 191 t16806 t16562)
(.stop 159 t16807 t16562))
(.left false 812500000000000000000000000
(.stop 191 t16806 t16563)
(.stop 159 t16807 t16563))))))
(.left true 215937500000000000000000000
(.right false 428750000000000000000000000
(.stop 127 t16804 t16225)
(.stop 127 t16804 t16226))
(.left true 310859375000000000000000000
(.right false 428750000000000000000000000
(.stop 159 t16805 t16225)
(.right true 131250000000000000000000000
(.stop 159 t16805 t16581)
(.stop 159 t16805 t16579)))
(.right false 428750000000000000000000000
(.left true 372558593750000000000000000
(.left false 812500000000000000000000000
(.stop 127 t16808 t16225)
(.stop 127 t16810 t16225))
(.left false 812500000000000000000000000
(.stop 191 t16809 t16225)
(.stop 159 t16811 t16225)))
(.left true 372558593750000000000000000
(.right true 131250000000000000000000000
(.stop 159 t16816 t16581)
(.stop 159 t16816 t16579))
(.left false 812500000000000000000000000
(.right true 131250000000000000000000000
(.stop 159 t16809 t16581)
(.stop 159 t16809 t16579))
(.stop 159 t16811 t16226)))))))
(.right true 105000000000000000000000000
(.left true 215937500000000000000000000
(.stop 159 t16812 t16219)
(.left true 310859375000000000000000000
(.right true 61250000000000000000000000
(.stop 127 t16813 t16517)
(.stop 127 t16813 t16516))
(.right true 61250000000000000000000000
(.left false 937500000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t16817 t16517)
(.stop 127 t16818 t16517))
(.stop 127 t16815 t16517))
(.right false 428750000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t16814 t16562)
(.stop 127 t16815 t16562))
(.left false 937500000000000000000000000
(.stop 127 t16814 t16563)
(.stop 127 t16815 t16563))))))
(.left true 215937500000000000000000000
(.right false 428750000000000000000000000
(.stop 127 t16812 t16225)
(.stop 127 t16812 t16226))
(.left true 310859375000000000000000000
(.right false 428750000000000000000000000
(.stop 127 t16813 t16225)
(.stop 159 t16813 t16226))
(.right false 428750000000000000000000000
(.left false 937500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t16817 t16225)
(.stop 127 t16818 t16225))
(.stop 159 t16815 t16225))
(.right true 131250000000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t16814 t16581)
(.stop 127 t16815 t16581))
(.left true 372558593750000000000000000
(.stop 127 t16819 t16579)
(.stop 159 t16820 t16579))))))))
(.left true 215937500000000000000000000
(.right true 105000000000000000000000000
(.left false 875000000000000000000000000
(.stop 159 t16804 t16222)
(.stop 159 t16812 t16222))
(.left false 875000000000000000000000000
(.right true 131250000000000000000000000
(.stop 127 t16804 t16245)
(.stop 127 t16804 t16244))
(.stop 159 t16812 t16221)))
(.left false 875000000000000000000000000
(.right true 105000000000000000000000000
(.left true 310859375000000000000000000
(.right true 61250000000000000000000000
(.stop 127 t16805 t16452)
(.stop 159 t16805 t16451))
(.right true 61250000000000000000000000
(.left false 812500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t16808 t16452)
(.stop 127 t16809 t16452))
(.left true 372558593750000000000000000
(.stop 127 t16810 t16452)
(.stop 127 t16811 t16452)))
(.left false 812500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t16808 t16451)
(.stop 159 t16809 t16451))
(.left true 372558593750000000000000000
(.stop 127 t16810 t16451)
(.stop 159 t16811 t16451)))))
(.left true 310859375000000000000000000
(.right true 131250000000000000000000000
(.stop 191 t16805 t16245)
(.stop 191 t16805 t16244))
(.right true 131250000000000000000000000
(.left true 372558593750000000000000000
(.stop 255 t16816 t16245)
(.left false 812500000000000000000000000
(.stop 255 t16809 t16245)
(.stop 191 t16811 t16245)))
(.left true 372558593750000000000000000
(.right false 600250000000000000000000000
(.stop 159 t16816 t16585)
(.stop 159 t16816 t16587))
(.left false 812500000000000000000000000
(.right false 600250000000000000000000000
(.stop 159 t16809 t16585)
(.stop 159 t16809 t16587))
(.stop 191 t16811 t16244))))))
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left true 310859375000000000000000000
(.stop 127 t16813 t16452)
(.left false 937500000000000000000000000
(.stop 159 t16814 t16452)
(.stop 127 t16815 t16452)))
(.left true 310859375000000000000000000
(.stop 127 t16813 t16451)
(.left false 937500000000000000000000000
(.stop 159 t16814 t16451)
(.stop 159 t16815 t16451))))
(.left true 310859375000000000000000000
(.right true 131250000000000000000000000
(.stop 159 t16813 t16245)
(.stop 159 t16813 t16244))
(.right true 131250000000000000000000000
(.left false 937500000000000000000000000
(.stop 255 t16814 t16245)
(.stop 191 t16815 t16245))
(.left true 372558593750000000000000000
(.stop 159 t16819 t16244)
(.left false 937500000000000000000000000
(.stop 159 t16818 t16244)
(.stop 127 t16821 t16244))))))))))
(.left true 823437500000000000000000000
(.right false 343000000000000000000000000
(.left false 875000000000000000000000000
(.right false 171500000000000000000000000
(.left true 614609375000000000000000000
(.left false 812500000000000000000000000
(.right false 85750000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t16822 t16236)
(.stop 95 t16823 t16236))
(.left true 524433593750000000000000000
(.right true 105000000000000000000000000
(.stop 127 t16822 t16724)
(.stop 127 t16822 t16723))
(.right false 128625000000000000000000000
(.stop 127 t16823 t16715)
(.stop 127 t16823 t16716))))
(.right false 85750000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t16824 t16236)
(.stop 95 t16825 t16236))
(.left true 524433593750000000000000000
(.right true 105000000000000000000000000
(.stop 127 t16824 t16724)
(.stop 127 t16824 t16723))
(.right true 105000000000000000000000000
(.stop 127 t16825 t16724)
(.stop 127 t16825 t16723)))))
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.right false 85750000000000000000000000
(.stop 95 t16826 t16236)
(.stop 95 t16826 t16237))
(.stop 95 t16827 t16207))
(.left true 714277343750000000000000000
(.right false 85750000000000000000000000
(.stop 95 t16828 t16236)
(.stop 127 t16828 t16237))
(.stop 95 t16829 t16207))))
(.left true 614609375000000000000000000
(.right false 257250000000000000000000000
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 127 t16822 t16734)
(.stop 127 t16822 t16733))
(.right false 214375000000000000000000000
(.stop 127 t16822 t16725)
(.stop 127 t16822 t16726)))
(.right true 105000000000000000000000000
(.stop 191 t16823 t16506)
(.right false 214375000000000000000000000
(.stop 127 t16823 t16725)
(.stop 127 t16823 t16726))))
(.right true 105000000000000000000000000
(.left true 524433593750000000000000000
(.right true 61250000000000000000000000
(.stop 127 t16824 t16734)
(.stop 127 t16824 t16733))
(.stop 191 t16825 t16506))
(.left true 524433593750000000000000000
(.stop 191 t16824 t16505)
(.stop 159 t16825 t16505))))
(.right true 105000000000000000000000000
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.right true 61250000000000000000000000
(.stop 127 t16822 t16728)
(.stop 127 t16822 t16727))
(.right true 61250000000000000000000000
(.stop 127 t16823 t16728)
(.stop 127 t16823 t16727)))
(.left true 524433593750000000000000000
(.right true 61250000000000000000000000
(.stop 127 t16824 t16728)
(.stop 127 t16824 t16727))
(.right true 61250000000000000000000000
(.stop 127 t16825 t16728)
(.stop 127 t16825 t16727))))
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.right false 300125000000000000000000000
(.stop 159 t16822 t16509)
(.stop 159 t16822 t16510))
(.stop 255 t16823 t16231))
(.left true 524433593750000000000000000
(.stop 191 t16824 t16231)
(.stop 159 t16825 t16231)))))
(.right false 257250000000000000000000000
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.stop 95 t16826 t16506)
(.stop 127 t16826 t16505))
(.stop 95 t16827 t16211))
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.stop 127 t16828 t16506)
(.stop 127 t16828 t16505))
(.stop 95 t16829 t16211)))
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.stop 127 t16826 t16232)
(.stop 127 t16826 t16231))
(.stop 95 t16827 t16212))
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.stop 127 t16828 t16232)
(.stop 127 t16828 t16231))
(.stop 95 t16829 t16212))))))
(.right false 171500000000000000000000000
(.left true 614609375000000000000000000
(.left false 937500000000000000000000000
(.right false 85750000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t16830 t16236)
(.stop 95 t16831 t16236))
(.left true 524433593750000000000000000
(.stop 159 t16830 t16237)
(.stop 127 t16831 t16237)))
(.right false 85750000000000000000000000
(.stop 127 t16832 t16236)
(.left true 524433593750000000000000000
(.stop 127 t16833 t16237)
(.stop 127 t16834 t16237))))
(.left false 937500000000000000000000000
(.left true 714277343750000000000000000
(.right false 85750000000000000000000000
(.stop 95 t16835 t16236)
(.stop 127 t16835 t16237))
(.stop 95 t16836 t16207))
(.left true 714277343750000000000000000
(.right false 85750000000000000000000000
(.stop 95 t16837 t16236)
(.stop 95 t16837 t16237))
(.stop 95 t16838 t16207))))
(.left true 614609375000000000000000000
(.right false 257250000000000000000000000
(.left false 937500000000000000000000000
(.right true 105000000000000000000000000
(.left true 524433593750000000000000000
(.stop 159 t16830 t16506)
(.stop 127 t16831 t16506))
(.left true 524433593750000000000000000
(.stop 127 t16830 t16505)
(.stop 127 t16831 t16505)))
(.right true 105000000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t16833 t16506)
(.stop 127 t16834 t16506))
(.left true 524433593750000000000000000
(.stop 127 t16833 t16505)
(.stop 127 t16834 t16505))))
(.right true 105000000000000000000000000
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.right true 61250000000000000000000000
(.stop 127 t16830 t16728)
(.stop 127 t16830 t16727))
(.stop 255 t16831 t16232))
(.left true 524433593750000000000000000
(.stop 159 t16833 t16232)
(.stop 159 t16834 t16232)))
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.stop 159 t16830 t16231)
(.stop 127 t16831 t16231))
(.left true 524433593750000000000000000
(.stop 127 t16833 t16231)
(.stop 127 t16834 t16231)))))
(.right false 257250000000000000000000000
(.left false 937500000000000000000000000
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.stop 127 t16835 t16506)
(.stop 127 t16835 t16505))
(.stop 95 t16836 t16211))
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.stop 127 t16837 t16506)
(.stop 95 t16837 t16505))
(.stop 95 t16838 t16211)))
(.left false 937500000000000000000000000
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.stop 127 t16835 t16232)
(.stop 127 t16835 t16231))
(.stop 127 t16836 t16212))
(.right true 105000000000000000000000000
(.left true 714277343750000000000000000
(.stop 127 t16837 t16232)
(.stop 95 t16838 t16232))
(.left true 714277343750000000000000000
(.stop 127 t16837 t16231)
(.stop 95 t16838 t16231))))))))
(.left false 875000000000000000000000000
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.right true 105000000000000000000000000
(.left false 812500000000000000000000000
(.right true 61250000000000000000000000
(.left true 524433593750000000000000000
(.right false 428750000000000000000000000
(.stop 127 t16822 t16656)
(.stop 127 t16822 t16582))
(.right false 428750000000000000000000000
(.stop 127 t16823 t16656)
(.stop 127 t16823 t16582)))
(.left true 524433593750000000000000000
(.right false 428750000000000000000000000
(.stop 159 t16822 t16562)
(.stop 159 t16822 t16563))
(.right false 428750000000000000000000000
(.stop 127 t16823 t16562)
(.stop 127 t16823 t16563))))
(.right true 61250000000000000000000000
(.left true 524433593750000000000000000
(.right false 428750000000000000000000000
(.stop 127 t16824 t16656)
(.stop 127 t16824 t16582))
(.right false 428750000000000000000000000
(.stop 127 t16825 t16656)
(.stop 127 t16825 t16582)))
(.left true 524433593750000000000000000
(.right false 428750000000000000000000000
(.stop 127 t16824 t16562)
(.stop 127 t16824 t16563))
(.right false 428750000000000000000000000
(.stop 127 t16825 t16562)
(.stop 127 t16825 t16563)))))
(.right false 428750000000000000000000000
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.right true 131250000000000000000000000
(.stop 159 t16822 t16573)
(.stop 191 t16822 t16572))
(.right true 131250000000000000000000000
(.stop 159 t16823 t16573)
(.stop 159 t16823 t16572)))
(.left true 524433593750000000000000000
(.stop 191 t16824 t16225)
(.stop 159 t16825 t16225)))
(.left true 524433593750000000000000000
(.left false 812500000000000000000000000
(.right true 131250000000000000000000000
(.stop 191 t16822 t16581)
(.stop 191 t16822 t16579))
(.right true 131250000000000000000000000
(.stop 159 t16824 t16581)
(.stop 159 t16824 t16579)))
(.left false 812500000000000000000000000
(.right true 131250000000000000000000000
(.stop 159 t16823 t16581)
(.stop 159 t16823 t16579))
(.stop 159 t16825 t16226)))))
(.right true 105000000000000000000000000
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.stop 127 t16826 t16517)
(.right false 428750000000000000000000000
(.stop 127 t16826 t16562)
(.stop 127 t16826 t16563)))
(.stop 95 t16827 t16219))
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.stop 127 t16828 t16517)
(.stop 255 t16828 t16516))
(.stop 127 t16829 t16219)))
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.right false 428750000000000000000000000
(.stop 127 t16826 t16225)
(.stop 159 t16826 t16226))
(.stop 127 t16827 t16218))
(.left true 714277343750000000000000000
(.right false 428750000000000000000000000
(.stop 127 t16828 t16225)
(.stop 159 t16828 t16226))
(.stop 127 t16829 t16218)))))
(.left true 614609375000000000000000000
(.right true 105000000000000000000000000
(.left false 812500000000000000000000000
(.right true 61250000000000000000000000
(.left true 524433593750000000000000000
(.stop 159 t16822 t16452)
(.stop 159 t16823 t16452))
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.stop 159 t16822 t16554)
(.stop 159 t16822 t16555))
(.right false 600250000000000000000000000
(.stop 127 t16823 t16554)
(.stop 127 t16823 t16555))))
(.right true 61250000000000000000000000
(.left true 524433593750000000000000000
(.stop 159 t16824 t16452)
(.stop 159 t16825 t16452))
(.left true 524433593750000000000000000
(.stop 191 t16824 t16451)
(.stop 159 t16825 t16451))))
(.left true 524433593750000000000000000
(.left false 812500000000000000000000000
(.right true 131250000000000000000000000
(.right false 600250000000000000000000000
(.stop 191 t16822 t16586)
(.stop 191 t16822 t16550))
(.right false 600250000000000000000000000
(.stop 191 t16822 t16585)
(.stop 191 t16822 t16587)))
(.right true 131250000000000000000000000
(.stop 319 t16824 t16245)
(.right false 600250000000000000000000000
(.stop 159 t16824 t16585)
(.stop 159 t16824 t16587))))
(.left false 812500000000000000000000000
(.right false 600250000000000000000000000
(.right true 131250000000000000000000000
(.stop 159 t16823 t16586)
(.stop 159 t16823 t16585))
(.right true 131250000000000000000000000
(.stop 159 t16823 t16550)
(.stop 159 t16823 t16587)))
(.right true 131250000000000000000000000
(.stop 255 t16825 t16245)
(.stop 319 t16825 t16244)))))
(.right true 105000000000000000000000000
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.stop 127 t16826 t16452)
(.stop 159 t16826 t16451))
(.stop 95 t16827 t16222))
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.stop 127 t16828 t16452)
(.stop 159 t16828 t16451))
(.stop 127 t16829 t16222)))
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.stop 159 t16826 t16432)
(.stop 159 t16826 t16433))
(.stop 127 t16827 t16221))
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.stop 159 t16828 t16432)
(.stop 159 t16828 t16433))
(.stop 127 t16829 t16221))))))
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.right true 105000000000000000000000000
(.left false 937500000000000000000000000
(.right true 61250000000000000000000000
(.left true 524433593750000000000000000
(.stop 159 t16830 t16517)
(.stop 127 t16831 t16517))
(.left true 524433593750000000000000000
(.right false 428750000000000000000000000
(.stop 127 t16830 t16562)
(.stop 127 t16830 t16563))
(.stop 255 t16831 t16516)))
(.right true 61250000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t16833 t16517)
(.stop 127 t16834 t16517))
(.left true 524433593750000000000000000
(.stop 159 t16833 t16516)
(.stop 159 t16834 t16516))))
(.right false 428750000000000000000000000
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.stop 159 t16830 t16225)
(.stop 159 t16831 t16225))
(.left true 524433593750000000000000000
(.stop 127 t16833 t16225)
(.stop 127 t16834 t16225)))
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.stop 159 t16830 t16226)
(.stop 159 t16831 t16226))
(.left true 524433593750000000000000000
(.stop 159 t16833 t16226)
(.stop 127 t16834 t16226)))))
(.right true 105000000000000000000000000
(.left false 937500000000000000000000000
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.stop 127 t16835 t16517)
(.stop 159 t16835 t16516))
(.stop 159 t16836 t16219))
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.stop 127 t16837 t16517)
(.stop 127 t16837 t16516))
(.stop 159 t16838 t16219)))
(.left false 937500000000000000000000000
(.left true 714277343750000000000000000
(.right false 428750000000000000000000000
(.stop 127 t16835 t16225)
(.stop 127 t16835 t16226))
(.stop 127 t16836 t16218))
(.left true 714277343750000000000000000
(.right false 428750000000000000000000000
(.stop 127 t16837 t16225)
(.stop 127 t16837 t16226))
(.stop 127 t16838 t16218)))))
(.left true 614609375000000000000000000
(.right true 105000000000000000000000000
(.left false 937500000000000000000000000
(.right true 61250000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t16830 t16452)
(.stop 127 t16831 t16452))
(.left true 524433593750000000000000000
(.stop 159 t16830 t16451)
(.stop 159 t16831 t16451)))
(.right true 61250000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t16833 t16452)
(.stop 127 t16834 t16452))
(.left true 524433593750000000000000000
(.stop 127 t16833 t16451)
(.stop 127 t16834 t16451))))
(.left true 524433593750000000000000000
(.left false 937500000000000000000000000
(.right true 131250000000000000000000000
(.stop 191 t16830 t16245)
(.stop 191 t16830 t16244))
(.right true 131250000000000000000000000
(.stop 159 t16833 t16245)
(.stop 159 t16833 t16244)))
(.left false 937500000000000000000000000
(.right true 131250000000000000000000000
(.stop 191 t16831 t16245)
(.stop 191 t16831 t16244))
(.right true 131250000000000000000000000
(.stop 159 t16834 t16245)
(.stop 159 t16834 t16244)))))
(.right true 105000000000000000000000000
(.left false 937500000000000000000000000
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.stop 127 t16835 t16452)
(.stop 127 t16835 t16451))
(.stop 159 t16836 t16222))
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.stop 127 t16837 t16452)
(.stop 127 t16837 t16451))
(.stop 159 t16838 t16222)))
(.left false 937500000000000000000000000
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.stop 127 t16835 t16432)
(.stop 127 t16835 t16433))
(.stop 127 t16836 t16221))
(.left true 714277343750000000000000000
(.right true 131250000000000000000000000
(.stop 127 t16837 t16245)
(.stop 127 t16837 t16244))
(.stop 127 t16838 t16221))))))))
(.left false 875000000000000000000000000
(.right false 343000000000000000000000000
(.left true 1070234375000000000000000000
(.right false 171500000000000000000000000
(.left false 812500000000000000000000000
(.stop 63 t16839 t16207)
(.stop 63 t16840 t16207))
(.left false 812500000000000000000000000
(.stop 95 t16839 t16209)
(.left true 942089843750000000000000000
(.stop 63 t16841 t16209)
(.stop 47 t16842 t16209))))
(.stop 47 t16843 t16460))
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.left false 812500000000000000000000000
(.left true 942089843750000000000000000
(.stop 63 t16844 t16217)
(.stop 47 t16845 t16217))
(.left true 942089843750000000000000000
(.stop 95 t16841 t16217)
(.stop 47 t16842 t16217)))
(.left false 812500000000000000000000000
(.left true 942089843750000000000000000
(.stop 95 t16844 t16220)
(.stop 47 t16845 t16220))
(.left true 942089843750000000000000000
(.stop 95 t16841 t16220)
(.stop 63 t16842 t16220))))
(.right false 514500000000000000000000000
(.stop 47 t16843 t16217)
(.stop 47 t16843 t16220))))
(.right false 343000000000000000000000000
(.left true 1070234375000000000000000000
(.right false 171500000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t16846 t16207)
(.stop 95 t16847 t16207))
(.left false 937500000000000000000000000
(.left true 942089843750000000000000000
(.stop 95 t16848 t16209)
(.stop 47 t16849 t16209))
(.right false 257250000000000000000000000
(.stop 95 t16847 t16211)
(.stop 95 t16847 t16212))))
(.left false 937500000000000000000000000
(.stop 47 t16850 t16460)
(.stop 47 t16851 t16460)))
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.left false 937500000000000000000000000
(.left true 942089843750000000000000000
(.stop 95 t16848 t16217)
(.stop 63 t16849 t16217))
(.left true 942089843750000000000000000
(.right true 105000000000000000000000000
(.stop 95 t16852 t16219)
(.stop 95 t16852 t16218))
(.stop 63 t16853 t16217)))
(.left false 937500000000000000000000000
(.left true 942089843750000000000000000
(.stop 127 t16848 t16220)
(.stop 63 t16849 t16220))
(.right true 105000000000000000000000000
(.stop 127 t16847 t16222)
(.stop 95 t16847 t16221))))
(.right false 514500000000000000000000000
(.stop 95 t16854 t16217)
(.stop 95 t16854 t16220)))))))
(.left true 2873750000000000000000000000
(.left false 875000000000000000000000000
(.left true 2038437500000000000000000000
(.right false 343000000000000000000000000
(.left true 1677734375000000000000000000
(.stop 31 t16855 t16460)
(.stop 23 t16856 t16460))
(.left true 1677734375000000000000000000
(.stop 31 t16855 t16480)
(.stop 23 t16856 t16480)))
(.stop 23 t16857 t16699))
(.left true 2038437500000000000000000000
(.right false 343000000000000000000000000
(.left true 1677734375000000000000000000
(.stop 47 t16858 t16460)
(.stop 23 t16859 t16460))
(.left true 1677734375000000000000000000
(.stop 47 t16858 t16480)
(.stop 23 t16859 t16480)))
(.left true 2437109375000000000000000000
(.stop 23 t16860 t16699)
(.stop 23 t16861 t16699))))
(.left false 875000000000000000000000000
(.left true 3860937500000000000000000000
(.stop 15 t16862 t16699)
(.stop 15 t16863 t16699))
(.left true 3860937500000000000000000000
(.left true 3348359375000000000000000000
(.stop 15 t16864 t16699)
(.stop 15 t16865 t16699))
(.left true 4411484375000000000000000000
(.stop 11 t16866 t16699)
(.stop 11 t16867 t16699))))))))

theorem tree01_ok : Route.test 92 359 63251163797886 tree01 x0 y1 = true := by
  decide +kernel

def tree00 : Route gx gy :=
(.left false 500000000000000000000000000
(.left true 1355000000000000000000000000
(.left false 250000000000000000000000000
(.left true 443750000000000000000000000
(.right false 343000000000000000000000000
(.right false 171500000000000000000000000
(.left false 125000000000000000000000000
(.left true 215937500000000000000000000
(.right false 85750000000000000000000000
(.stop 95 t16411 t16253)
(.stop 95 t16411 t16254))
(.left true 310859375000000000000000000
(.stop 95 t16413 t16252)
(.stop 63 t16414 t16252)))
(.left true 215937500000000000000000000
(.right false 85750000000000000000000000
(.stop 95 t16415 t16253)
(.left false 187500000000000000000000000
(.stop 95 t16416 t16254)
(.stop 95 t16417 t16254)))
(.left true 310859375000000000000000000
(.right false 85750000000000000000000000
(.stop 95 t16418 t16253)
(.stop 95 t16418 t16254))
(.left false 187500000000000000000000000
(.stop 63 t16422 t16252)
(.stop 95 t16423 t16252)))))
(.left false 125000000000000000000000000
(.left true 215937500000000000000000000
(.right false 257250000000000000000000000
(.left false 62500000000000000000000000
(.stop 95 t16430 t16255)
(.stop 127 t16431 t16255))
(.left false 62500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16430 t16262)
(.stop 127 t16430 t16264))
(.right true 163750000000000000000000000
(.stop 95 t16431 t16262)
(.right false 300125000000000000000000000
(.stop 95 t16431 t16266)
(.stop 127 t16431 t16267)))))
(.left true 310859375000000000000000000
(.right false 257250000000000000000000000
(.stop 95 t16413 t16255)
(.left false 62500000000000000000000000
(.stop 95 t16424 t16868)
(.stop 95 t16427 t16868)))
(.right false 257250000000000000000000000
(.stop 63 t16414 t16255)
(.stop 95 t16414 t16868))))
(.left true 215937500000000000000000000
(.right false 257250000000000000000000000
(.left false 187500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16416 t16257)
(.stop 127 t16416 t16258))
(.right true 163750000000000000000000000
(.stop 95 t16417 t16257)
(.right false 214375000000000000000000000
(.stop 95 t16417 t16260)
(.stop 127 t16417 t16261))))
(.left false 187500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16416 t16262)
(.right false 300125000000000000000000000
(.stop 127 t16416 t16266)
(.left true 158984375000000000000000000
(.stop 127 t16869 t16267)
(.stop 127 t16870 t16267))))
(.right true 163750000000000000000000000
(.stop 95 t16417 t16262)
(.right false 300125000000000000000000000
(.stop 159 t16417 t16266)
(.left true 158984375000000000000000000
(.stop 127 t16447 t16267)
(.stop 159 t16448 t16267))))))
(.left true 310859375000000000000000000
(.right false 257250000000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t16420 t16255)
(.stop 127 t16421 t16255))
(.left false 187500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16420 t16262)
(.stop 127 t16420 t16264))
(.right true 163750000000000000000000000
(.stop 95 t16421 t16262)
(.left true 258652343750000000000000000
(.stop 127 t16441 t16264)
(.stop 95 t16442 t16264)))))
(.right false 257250000000000000000000000
(.left false 187500000000000000000000000
(.stop 63 t16422 t16255)
(.stop 95 t16423 t16255))
(.left false 187500000000000000000000000
(.stop 95 t16422 t16868)
(.stop 95 t16423 t16868)))))))
(.right false 514500000000000000000000000
(.left false 125000000000000000000000000
(.left true 215937500000000000000000000
(.right false 428750000000000000000000000
(.left false 62500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16430 t16289)
(.left true 158984375000000000000000000
(.right false 385875000000000000000000000
(.stop 95 t16871 t16290)
(.stop 127 t16871 t16291))
(.right false 385875000000000000000000000
(.stop 95 t16872 t16290)
(.stop 127 t16872 t16291))))
(.right true 163750000000000000000000000
(.stop 95 t16431 t16289)
(.left true 158984375000000000000000000
(.right false 385875000000000000000000000
(.stop 127 t16873 t16290)
(.stop 159 t16873 t16291))
(.right false 385875000000000000000000000
(.stop 127 t16874 t16290)
(.right true 193437500000000000000000000
(.stop 95 t16874 t16292)
(.stop 127 t16874 t16293))))))
(.left false 62500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16430 t16294)
(.left true 158984375000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t16871 t16295)
(.right false 471625000000000000000000000
(.stop 127 t16871 t16296)
(.stop 159 t16871 t16297)))
(.right true 193437500000000000000000000
(.stop 95 t16872 t16295)
(.right false 471625000000000000000000000
(.stop 127 t16872 t16296)
(.left true 182714843750000000000000000
(.stop 127 t16875 t16297)
(.stop 127 t16876 t16297))))))
(.left true 158984375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16873 t16294)
(.right true 193437500000000000000000000
(.stop 95 t16873 t16295)
(.right false 471625000000000000000000000
(.stop 159 t16873 t16296)
(.left false 93750000000000000000000000
(.stop 127 t16877 t16297)
(.stop 159 t16878 t16297)))))
(.right true 163750000000000000000000000
(.stop 95 t16874 t16294)
(.left false 93750000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t16879 t16295)
(.right false 471625000000000000000000000
(.stop 127 t16879 t16296)
(.left true 182714843750000000000000000
(.stop 127 t16880 t16297)
(.stop 127 t16881 t16297))))
(.right true 193437500000000000000000000
(.stop 95 t16882 t16295)
(.right false 471625000000000000000000000
(.stop 127 t16882 t16296)
(.left true 182714843750000000000000000
(.stop 127 t16883 t16297)
(.stop 127 t16884 t16297)))))))))
(.left true 310859375000000000000000000
(.right false 428750000000000000000000000
(.left false 62500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16424 t16289)
(.stop 95 t16424 t16885))
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16886 t16289)
(.stop 127 t16886 t16885))
(.stop 95 t16887 t16888)))
(.left false 62500000000000000000000000
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16889 t16294)
(.right false 471625000000000000000000000
(.stop 95 t16889 t16890)
(.stop 127 t16889 t16891)))
(.stop 95 t16892 t16893))
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16886 t16294)
(.right false 471625000000000000000000000
(.stop 127 t16886 t16890)
(.left false 93750000000000000000000000
(.stop 127 t16894 t16891)
(.stop 127 t16895 t16891))))
(.right true 163750000000000000000000000
(.stop 95 t16887 t16294)
(.stop 127 t16887 t16896)))))
(.right false 428750000000000000000000000
(.left false 62500000000000000000000000
(.stop 95 t16428 t16888)
(.stop 95 t16429 t16888))
(.left false 62500000000000000000000000
(.stop 95 t16428 t16893)
(.stop 95 t16429 t16893)))))
(.left true 215937500000000000000000000
(.right false 428750000000000000000000000
(.left false 187500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16416 t16289)
(.left true 158984375000000000000000000
(.right false 385875000000000000000000000
(.stop 159 t16869 t16290)
(.right true 193437500000000000000000000
(.stop 95 t16869 t16292)
(.stop 127 t16869 t16293)))
(.right false 385875000000000000000000000
(.left false 156250000000000000000000000
(.stop 127 t16897 t16290)
(.stop 127 t16898 t16290))
(.left false 156250000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t16897 t16292)
(.stop 127 t16897 t16293))
(.right true 193437500000000000000000000
(.stop 95 t16898 t16292)
(.stop 127 t16898 t16293))))))
(.right true 163750000000000000000000000
(.stop 127 t16417 t16289)
(.left true 158984375000000000000000000
(.right false 385875000000000000000000000
(.stop 191 t16447 t16290)
(.right true 193437500000000000000000000
(.stop 95 t16447 t16292)
(.stop 159 t16447 t16293)))
(.right false 385875000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t16448 t16318)
(.stop 159 t16448 t16311))
(.right true 193437500000000000000000000
(.stop 127 t16448 t16292)
(.left false 218750000000000000000000000
(.stop 159 t16899 t16293)
(.stop 159 t16900 t16293)))))))
(.left false 187500000000000000000000000
(.left true 158984375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16869 t16294)
(.left false 156250000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t16901 t16295)
(.right false 471625000000000000000000000
(.stop 127 t16901 t16296)
(.stop 159 t16901 t16297)))
(.right true 193437500000000000000000000
(.stop 95 t16902 t16295)
(.right false 471625000000000000000000000
(.stop 159 t16902 t16296)
(.stop 159 t16902 t16297)))))
(.right true 163750000000000000000000000
(.stop 95 t16870 t16294)
(.left false 156250000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t16897 t16295)
(.right false 471625000000000000000000000
(.stop 159 t16897 t16296)
(.left true 182714843750000000000000000
(.stop 159 t16903 t16297)
(.stop 127 t16904 t16297))))
(.right true 193437500000000000000000000
(.stop 127 t16898 t16295)
(.right false 471625000000000000000000000
(.stop 159 t16898 t16296)
(.left true 182714843750000000000000000
(.stop 159 t16905 t16297)
(.stop 159 t16906 t16297)))))))
(.left true 158984375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16447 t16294)
(.right true 193437500000000000000000000
(.stop 127 t16447 t16295)
(.right false 471625000000000000000000000
(.stop 255 t16447 t16296)
(.left false 218750000000000000000000000
(.stop 159 t16907 t16297)
(.stop 159 t16908 t16297)))))
(.right true 163750000000000000000000000
(.stop 127 t16448 t16294)
(.left false 218750000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t16899 t16295)
(.right false 471625000000000000000000000
(.stop 159 t16899 t16296)
(.left true 182714843750000000000000000
(.stop 159 t16909 t16297)
(.stop 159 t16910 t16297))))
(.right true 193437500000000000000000000
(.stop 127 t16900 t16295)
(.right false 471625000000000000000000000
(.stop 191 t16900 t16296)
(.left true 182714843750000000000000000
(.stop 159 t16911 t16297)
(.stop 159 t16912 t16297)))))))))
(.left true 310859375000000000000000000
(.right false 428750000000000000000000000
(.left false 187500000000000000000000000
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16449 t16289)
(.right false 385875000000000000000000000
(.stop 95 t16449 t16290)
(.stop 127 t16449 t16291)))
(.stop 127 t16450 t16888))
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16441 t16289)
(.right false 385875000000000000000000000
(.stop 127 t16441 t16290)
(.stop 159 t16441 t16291)))
(.right true 163750000000000000000000000
(.stop 95 t16442 t16289)
(.stop 127 t16442 t16885))))
(.left false 187500000000000000000000000
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16449 t16294)
(.left false 156250000000000000000000000
(.right false 471625000000000000000000000
(.stop 127 t16913 t16890)
(.stop 159 t16913 t16891))
(.right true 193437500000000000000000000
(.stop 95 t16914 t16295)
(.right false 471625000000000000000000000
(.stop 127 t16914 t16296)
(.stop 127 t16914 t16297)))))
(.right true 163750000000000000000000000
(.stop 95 t16450 t16294)
(.left false 156250000000000000000000000
(.stop 127 t16915 t16896)
(.stop 127 t16916 t16896))))
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16441 t16294)
(.left false 218750000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t16917 t16295)
(.right false 471625000000000000000000000
(.stop 127 t16917 t16296)
(.stop 127 t16917 t16297)))
(.right true 193437500000000000000000000
(.stop 127 t16918 t16295)
(.right false 471625000000000000000000000
(.stop 127 t16918 t16296)
(.stop 127 t16918 t16297)))))
(.right true 163750000000000000000000000
(.stop 95 t16442 t16294)
(.left false 218750000000000000000000000
(.stop 159 t16919 t16896)
(.right true 193437500000000000000000000
(.stop 95 t16920 t16295)
(.stop 127 t16920 t16321)))))))
(.left false 187500000000000000000000000
(.right false 428750000000000000000000000
(.stop 95 t16422 t16888)
(.left true 372558593750000000000000000
(.stop 95 t16443 t16893)
(.stop 95 t16444 t16893)))
(.right false 428750000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t16445 t16888)
(.stop 95 t16446 t16888))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16445 t16294)
(.stop 95 t16445 t16896))
(.right true 163750000000000000000000000
(.stop 95 t16446 t16294)
(.stop 95 t16446 t16896))))))))
(.left false 125000000000000000000000000
(.left true 215937500000000000000000000
(.left false 62500000000000000000000000
(.right false 600250000000000000000000000
(.left true 158984375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16871 t16328)
(.right true 193437500000000000000000000
(.stop 95 t16871 t16329)
(.right false 557375000000000000000000000
(.left false 31250000000000000000000000
(.stop 127 t16921 t16331)
(.stop 159 t16922 t16331))
(.left false 31250000000000000000000000
(.stop 159 t16921 t16333)
(.stop 159 t16922 t16333)))))
(.right true 163750000000000000000000000
(.stop 95 t16872 t16328)
(.right true 193437500000000000000000000
(.stop 95 t16872 t16329)
(.right false 557375000000000000000000000
(.left true 182714843750000000000000000
(.left false 31250000000000000000000000
(.stop 127 t16923 t16331)
(.stop 127 t16924 t16331))
(.left false 31250000000000000000000000
(.stop 127 t16925 t16331)
(.stop 127 t16926 t16331)))
(.left true 182714843750000000000000000
(.left false 31250000000000000000000000
(.stop 159 t16923 t16333)
(.right true 212734375000000000000000000
(.stop 95 t16924 t16400)
(.stop 127 t16924 t16401)))
(.left false 31250000000000000000000000
(.stop 159 t16925 t16333)
(.right true 212734375000000000000000000
(.stop 95 t16926 t16400)
(.stop 159 t16926 t16401))))))))
(.left true 158984375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16871 t16338)
(.right true 193437500000000000000000000
(.stop 95 t16871 t16339)
(.right false 643125000000000000000000000
(.left false 31250000000000000000000000
(.stop 191 t16921 t16340)
(.right true 212734375000000000000000000
(.stop 95 t16922 t16344)
(.stop 159 t16922 t16345)))
(.left false 31250000000000000000000000
(.stop 191 t16921 t16341)
(.right true 212734375000000000000000000
(.stop 95 t16922 t16927)
(.stop 159 t16922 t16928))))))
(.right true 163750000000000000000000000
(.stop 95 t16872 t16338)
(.left true 182714843750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t16875 t16339)
(.right false 643125000000000000000000000
(.left false 31250000000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t16923 t16344)
(.stop 159 t16923 t16345))
(.right true 212734375000000000000000000
(.stop 95 t16924 t16344)
(.right false 621687500000000000000000000
(.stop 127 t16924 t16929)
(.stop 159 t16924 t16930))))
(.left false 31250000000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t16923 t16927)
(.stop 191 t16923 t16928))
(.right true 212734375000000000000000000
(.stop 95 t16924 t16927)
(.left false 46875000000000000000000000
(.stop 159 t16931 t16928)
(.stop 159 t16932 t16928))))))
(.right true 193437500000000000000000000
(.stop 95 t16876 t16339)
(.right false 643125000000000000000000000
(.left false 31250000000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t16925 t16344)
(.left true 198139648437500000000000000
(.stop 127 t16933 t16345)
(.stop 127 t16934 t16345)))
(.right true 212734375000000000000000000
(.stop 95 t16926 t16344)
(.left true 198139648437500000000000000
(.stop 127 t16935 t16345)
(.stop 127 t16936 t16345))))
(.left false 31250000000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t16925 t16927)
(.left true 198139648437500000000000000
(.stop 127 t16933 t16928)
(.stop 127 t16934 t16928)))
(.left true 198139648437500000000000000
(.right true 212734375000000000000000000
(.stop 95 t16935 t16927)
(.left false 46875000000000000000000000
(.stop 127 t16937 t16928)
(.stop 127 t16938 t16928)))
(.right true 212734375000000000000000000
(.stop 95 t16936 t16927)
(.left false 46875000000000000000000000
(.stop 127 t16939 t16928)
(.stop 127 t16940 t16928)))))))))))
(.right false 600250000000000000000000000
(.left true 158984375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16873 t16328)
(.right true 193437500000000000000000000
(.stop 95 t16873 t16329)
(.left false 93750000000000000000000000
(.right false 557375000000000000000000000
(.stop 159 t16877 t16331)
(.right true 212734375000000000000000000
(.stop 95 t16877 t16400)
(.stop 159 t16877 t16401)))
(.right false 557375000000000000000000000
(.stop 159 t16878 t16331)
(.stop 191 t16878 t16333)))))
(.right true 163750000000000000000000000
(.stop 95 t16874 t16328)
(.left false 93750000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t16879 t16329)
(.left true 182714843750000000000000000
(.right false 557375000000000000000000000
(.stop 159 t16880 t16331)
(.right true 212734375000000000000000000
(.stop 95 t16880 t16400)
(.stop 159 t16880 t16401)))
(.right false 557375000000000000000000000
(.stop 159 t16881 t16331)
(.right true 212734375000000000000000000
(.stop 95 t16881 t16400)
(.stop 159 t16881 t16401)))))
(.right true 193437500000000000000000000
(.stop 127 t16882 t16329)
(.left true 182714843750000000000000000
(.right false 557375000000000000000000000
(.stop 159 t16883 t16331)
(.right true 212734375000000000000000000
(.stop 95 t16883 t16400)
(.stop 159 t16883 t16401)))
(.right false 557375000000000000000000000
(.stop 159 t16884 t16331)
(.right true 212734375000000000000000000
(.stop 95 t16884 t16400)
(.left true 198139648437500000000000000
(.stop 127 t16941 t16401)
(.stop 127 t16942 t16401)))))))))
(.left true 158984375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16873 t16338)
(.left false 93750000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t16877 t16339)
(.right false 643125000000000000000000000
(.stop 319 t16877 t16340)
(.stop 191 t16877 t16341)))
(.right true 193437500000000000000000000
(.stop 95 t16878 t16339)
(.right false 643125000000000000000000000
(.stop 191 t16878 t16340)
(.stop 159 t16878 t16341)))))
(.right true 163750000000000000000000000
(.stop 95 t16874 t16338)
(.left false 93750000000000000000000000
(.left true 182714843750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t16880 t16339)
(.right false 643125000000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t16880 t16344)
(.left false 78125000000000000000000000
(.stop 159 t16943 t16345)
(.stop 159 t16944 t16345)))
(.right true 212734375000000000000000000
(.stop 95 t16880 t16927)
(.left false 78125000000000000000000000
(.stop 159 t16943 t16928)
(.stop 159 t16944 t16928)))))
(.right true 193437500000000000000000000
(.stop 95 t16881 t16339)
(.right false 643125000000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t16881 t16344)
(.left true 198139648437500000000000000
(.stop 159 t16945 t16345)
(.stop 159 t16946 t16345)))
(.left true 198139648437500000000000000
(.right true 212734375000000000000000000
(.stop 95 t16945 t16927)
(.left false 78125000000000000000000000
(.stop 159 t16947 t16928)
(.stop 159 t16948 t16928)))
(.right true 212734375000000000000000000
(.stop 95 t16946 t16927)
(.left false 78125000000000000000000000
(.stop 127 t16949 t16928)
(.stop 159 t16950 t16928)))))))
(.left true 182714843750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t16883 t16339)
(.right false 643125000000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t16883 t16344)
(.left false 109375000000000000000000000
(.stop 159 t16951 t16345)
(.stop 159 t16952 t16345)))
(.right true 212734375000000000000000000
(.stop 127 t16883 t16927)
(.left false 109375000000000000000000000
(.stop 159 t16951 t16928)
(.stop 159 t16952 t16928)))))
(.right true 193437500000000000000000000
(.stop 95 t16884 t16339)
(.right false 643125000000000000000000000
(.left true 198139648437500000000000000
(.right true 212734375000000000000000000
(.stop 95 t16941 t16344)
(.stop 191 t16941 t16345))
(.right true 212734375000000000000000000
(.stop 95 t16942 t16344)
(.stop 159 t16942 t16345)))
(.left true 198139648437500000000000000
(.right true 212734375000000000000000000
(.stop 95 t16941 t16927)
(.left false 109375000000000000000000000
(.stop 159 t16953 t16928)
(.stop 159 t16954 t16928)))
(.right true 212734375000000000000000000
(.stop 95 t16942 t16927)
(.left false 109375000000000000000000000
(.stop 159 t16955 t16928)
(.stop 159 t16956 t16928))))))))))))
(.left true 310859375000000000000000000
(.right false 600250000000000000000000000
(.left false 62500000000000000000000000
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16889 t16328)
(.right true 193437500000000000000000000
(.stop 95 t16889 t16329)
(.right false 557375000000000000000000000
(.stop 127 t16889 t16331)
(.left false 31250000000000000000000000
(.stop 127 t16957 t16333)
(.stop 127 t16958 t16333)))))
(.right true 163750000000000000000000000
(.stop 95 t16892 t16328)
(.right true 193437500000000000000000000
(.stop 95 t16892 t16329)
(.stop 95 t16892 t16342))))
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16886 t16328)
(.left false 93750000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t16894 t16329)
(.right false 557375000000000000000000000
(.stop 127 t16894 t16331)
(.left true 236108398437500000000000000
(.stop 127 t16959 t16333)
(.stop 95 t16960 t16333))))
(.right true 193437500000000000000000000
(.stop 95 t16895 t16329)
(.right false 557375000000000000000000000
(.stop 127 t16895 t16331)
(.left true 236108398437500000000000000
(.stop 127 t16961 t16333)
(.stop 127 t16962 t16333))))))
(.right true 163750000000000000000000000
(.stop 95 t16887 t16328)
(.left false 93750000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t16963 t16329)
(.stop 95 t16963 t16342))
(.right true 193437500000000000000000000
(.stop 95 t16964 t16329)
(.stop 127 t16964 t16342))))))
(.left false 62500000000000000000000000
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16889 t16338)
(.right true 193437500000000000000000000
(.stop 95 t16889 t16339)
(.right false 643125000000000000000000000
(.left false 31250000000000000000000000
(.stop 127 t16957 t16340)
(.left true 236108398437500000000000000
(.stop 127 t16965 t16340)
(.stop 127 t16966 t16340)))
(.left false 31250000000000000000000000
(.left true 236108398437500000000000000
(.stop 127 t16967 t16341)
(.stop 127 t16968 t16341))
(.left true 236108398437500000000000000
(.right true 212734375000000000000000000
(.stop 95 t16965 t16927)
(.stop 159 t16965 t16928))
(.stop 127 t16966 t16341))))))
(.right true 163750000000000000000000000
(.stop 95 t16892 t16338)
(.left false 31250000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t16969 t16339)
(.stop 127 t16969 t16343))
(.right true 193437500000000000000000000
(.stop 95 t16970 t16339)
(.right false 643125000000000000000000000
(.stop 95 t16970 t16340)
(.stop 95 t16970 t16341))))))
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16886 t16338)
(.left false 93750000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t16894 t16339)
(.right false 643125000000000000000000000
(.left true 236108398437500000000000000
(.right true 212734375000000000000000000
(.stop 95 t16959 t16344)
(.stop 127 t16959 t16345))
(.stop 127 t16960 t16340))
(.left true 236108398437500000000000000
(.right true 212734375000000000000000000
(.stop 95 t16959 t16927)
(.left false 78125000000000000000000000
(.stop 127 t16971 t16928)
(.stop 127 t16972 t16928)))
(.right true 212734375000000000000000000
(.stop 95 t16960 t16927)
(.stop 127 t16960 t16928)))))
(.right true 193437500000000000000000000
(.stop 95 t16895 t16339)
(.right false 643125000000000000000000000
(.left true 236108398437500000000000000
(.right true 212734375000000000000000000
(.stop 95 t16961 t16344)
(.stop 159 t16961 t16345))
(.stop 127 t16962 t16340))
(.left true 236108398437500000000000000
(.right true 212734375000000000000000000
(.stop 95 t16961 t16927)
(.left false 109375000000000000000000000
(.stop 159 t16973 t16928)
(.stop 159 t16974 t16928)))
(.right true 212734375000000000000000000
(.stop 95 t16962 t16927)
(.stop 159 t16962 t16928)))))))
(.right true 163750000000000000000000000
(.stop 95 t16887 t16338)
(.left false 93750000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t16963 t16339)
(.right false 643125000000000000000000000
(.stop 95 t16963 t16340)
(.stop 127 t16963 t16341)))
(.right true 193437500000000000000000000
(.stop 95 t16964 t16339)
(.right false 643125000000000000000000000
(.stop 127 t16964 t16340)
(.left true 283569335937500000000000000
(.stop 127 t16975 t16341)
(.stop 95 t16976 t16341)))))))))
(.left false 62500000000000000000000000
(.right false 600250000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t16434 t16977)
(.stop 63 t16435 t16977))
(.left true 372558593750000000000000000
(.stop 95 t16434 t16978)
(.stop 95 t16435 t16978)))
(.right false 600250000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t16436 t16977)
(.stop 95 t16439 t16977))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16436 t16338)
(.left false 93750000000000000000000000
(.stop 95 t16979 t16350)
(.stop 95 t16980 t16350)))
(.stop 95 t16439 t16978))))))
(.left true 215937500000000000000000000
(.left false 187500000000000000000000000
(.right false 600250000000000000000000000
(.left true 158984375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16869 t16328)
(.left false 156250000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t16901 t16329)
(.right false 557375000000000000000000000
(.stop 159 t16901 t16331)
(.stop 159 t16901 t16333)))
(.right true 193437500000000000000000000
(.stop 95 t16902 t16329)
(.right false 557375000000000000000000000
(.stop 159 t16902 t16331)
(.stop 159 t16902 t16333)))))
(.right true 163750000000000000000000000
(.stop 95 t16870 t16328)
(.left false 156250000000000000000000000
(.left true 182714843750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t16903 t16329)
(.right false 557375000000000000000000000
(.stop 191 t16903 t16331)
(.right true 212734375000000000000000000
(.stop 127 t16903 t16400)
(.stop 159 t16903 t16401))))
(.right true 193437500000000000000000000
(.stop 95 t16904 t16329)
(.right false 557375000000000000000000000
(.stop 191 t16904 t16331)
(.right true 212734375000000000000000000
(.stop 127 t16904 t16400)
(.stop 159 t16904 t16401)))))
(.left true 182714843750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t16905 t16329)
(.right false 557375000000000000000000000
(.stop 191 t16905 t16331)
(.stop 191 t16905 t16333)))
(.right true 193437500000000000000000000
(.stop 95 t16906 t16329)
(.right false 557375000000000000000000000
(.stop 159 t16906 t16331)
(.left true 198139648437500000000000000
(.stop 159 t16981 t16333)
(.stop 159 t16982 t16333))))))))
(.left true 158984375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16869 t16338)
(.left false 156250000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t16901 t16339)
(.right false 643125000000000000000000000
(.stop 159 t16901 t16340)
(.stop 159 t16901 t16341)))
(.right true 193437500000000000000000000
(.stop 95 t16902 t16339)
(.stop 255 t16902 t16343))))
(.left false 156250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16897 t16338)
(.left true 182714843750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t16903 t16339)
(.right false 643125000000000000000000000
(.right true 212734375000000000000000000
(.stop 127 t16903 t16344)
(.stop 159 t16903 t16345))
(.right true 212734375000000000000000000
(.stop 127 t16903 t16927)
(.stop 159 t16903 t16928))))
(.right true 193437500000000000000000000
(.stop 95 t16904 t16339)
(.right false 643125000000000000000000000
(.left true 198139648437500000000000000
(.right true 212734375000000000000000000
(.stop 95 t16983 t16344)
(.stop 159 t16983 t16345))
(.right true 212734375000000000000000000
(.stop 95 t16984 t16344)
(.stop 159 t16984 t16345)))
(.left true 198139648437500000000000000
(.right true 212734375000000000000000000
(.stop 95 t16983 t16927)
(.stop 159 t16983 t16928))
(.right true 212734375000000000000000000
(.stop 95 t16984 t16927)
(.stop 255 t16984 t16928)))))))
(.right true 163750000000000000000000000
(.stop 95 t16898 t16338)
(.left true 182714843750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t16905 t16339)
(.right false 643125000000000000000000000
(.stop 191 t16905 t16340)
(.stop 191 t16905 t16341)))
(.right true 193437500000000000000000000
(.stop 127 t16906 t16339)
(.right false 643125000000000000000000000
(.left true 198139648437500000000000000
(.stop 191 t16981 t16340)
(.stop 255 t16982 t16340))
(.left true 198139648437500000000000000
(.stop 191 t16981 t16341)
(.stop 255 t16982 t16341)))))))))
(.right false 600250000000000000000000000
(.left true 158984375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16447 t16328)
(.left false 218750000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t16907 t16329)
(.stop 255 t16907 t16342))
(.right true 193437500000000000000000000
(.stop 127 t16908 t16329)
(.stop 255 t16908 t16342))))
(.right true 163750000000000000000000000
(.stop 127 t16448 t16328)
(.left false 218750000000000000000000000
(.left true 182714843750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t16909 t16329)
(.right false 557375000000000000000000000
(.stop 159 t16909 t16331)
(.stop 191 t16909 t16333)))
(.right true 193437500000000000000000000
(.stop 127 t16910 t16329)
(.right false 557375000000000000000000000
(.stop 191 t16910 t16331)
(.stop 255 t16910 t16333))))
(.left true 182714843750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t16911 t16329)
(.stop 255 t16911 t16342))
(.right true 193437500000000000000000000
(.stop 127 t16912 t16329)
(.right false 557375000000000000000000000
(.stop 159 t16912 t16331)
(.stop 191 t16912 t16333)))))))
(.left true 158984375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16447 t16338)
(.left false 218750000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t16907 t16339)
(.stop 191 t16907 t16343))
(.stop 255 t16908 t16350)))
(.left false 218750000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t16899 t16338)
(.left true 182714843750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t16909 t16339)
(.right false 643125000000000000000000000
(.stop 191 t16909 t16340)
(.stop 159 t16909 t16341)))
(.right true 193437500000000000000000000
(.stop 127 t16910 t16339)
(.right false 643125000000000000000000000
(.stop 319 t16910 t16340)
(.stop 359 t16910 t16341)))))
(.right true 163750000000000000000000000
(.stop 127 t16900 t16338)
(.left true 182714843750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t16911 t16339)
(.stop 255 t16911 t16343))
(.right true 193437500000000000000000000
(.stop 127 t16912 t16339)
(.right false 643125000000000000000000000
(.stop 191 t16912 t16340)
(.stop 191 t16912 t16341)))))))))
(.left true 310859375000000000000000000
(.left false 187500000000000000000000000
(.right false 600250000000000000000000000
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16449 t16328)
(.left false 156250000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t16913 t16329)
(.right false 557375000000000000000000000
(.stop 127 t16913 t16331)
(.left true 236108398437500000000000000
(.stop 159 t16985 t16333)
(.stop 127 t16986 t16333))))
(.right true 193437500000000000000000000
(.stop 95 t16914 t16329)
(.right false 557375000000000000000000000
(.stop 159 t16914 t16331)
(.left true 236108398437500000000000000
(.stop 159 t16987 t16333)
(.stop 127 t16988 t16333))))))
(.right true 163750000000000000000000000
(.stop 95 t16450 t16328)
(.left false 156250000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t16915 t16329)
(.right false 557375000000000000000000000
(.stop 95 t16915 t16331)
(.stop 127 t16915 t16333)))
(.right true 193437500000000000000000000
(.stop 95 t16916 t16329)
(.right false 557375000000000000000000000
(.stop 127 t16916 t16331)
(.stop 127 t16916 t16333))))))
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16449 t16338)
(.left false 156250000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t16913 t16339)
(.right false 643125000000000000000000000
(.left true 236108398437500000000000000
(.right true 212734375000000000000000000
(.stop 95 t16985 t16344)
(.stop 159 t16985 t16345))
(.stop 159 t16986 t16340))
(.left true 236108398437500000000000000
(.right true 212734375000000000000000000
(.stop 95 t16985 t16927)
(.stop 255 t16985 t16928))
(.right true 212734375000000000000000000
(.stop 95 t16986 t16927)
(.stop 159 t16986 t16928)))))
(.right true 193437500000000000000000000
(.stop 127 t16914 t16339)
(.right false 643125000000000000000000000
(.left true 236108398437500000000000000
(.stop 191 t16987 t16340)
(.stop 159 t16988 t16340))
(.left true 236108398437500000000000000
(.right true 212734375000000000000000000
(.stop 127 t16987 t16927)
(.stop 159 t16987 t16928))
(.right true 212734375000000000000000000
(.stop 95 t16988 t16927)
(.stop 159 t16988 t16928)))))))
(.right true 163750000000000000000000000
(.stop 95 t16450 t16338)
(.left false 156250000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t16915 t16339)
(.right false 643125000000000000000000000
(.stop 127 t16915 t16340)
(.left true 283569335937500000000000000
(.stop 127 t16989 t16341)
(.stop 95 t16990 t16341))))
(.right true 193437500000000000000000000
(.stop 95 t16916 t16339)
(.right false 643125000000000000000000000
(.stop 159 t16916 t16340)
(.left true 283569335937500000000000000
(.stop 127 t16991 t16341)
(.stop 127 t16992 t16341))))))))
(.right false 600250000000000000000000000
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t16441 t16328)
(.left false 218750000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t16917 t16329)
(.right false 557375000000000000000000000
(.stop 159 t16917 t16331)
(.stop 255 t16917 t16333)))
(.right true 193437500000000000000000000
(.stop 127 t16918 t16329)
(.right false 557375000000000000000000000
(.stop 159 t16918 t16331)
(.stop 159 t16918 t16333)))))
(.right true 163750000000000000000000000
(.stop 127 t16442 t16328)
(.left false 218750000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t16919 t16329)
(.right false 557375000000000000000000000
(.stop 127 t16919 t16331)
(.stop 127 t16919 t16333)))
(.right true 193437500000000000000000000
(.stop 127 t16920 t16329)
(.right false 557375000000000000000000000
(.stop 127 t16920 t16331)
(.stop 127 t16920 t16333))))))
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t16441 t16338)
(.left false 218750000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t16917 t16339)
(.right false 643125000000000000000000000
(.left true 236108398437500000000000000
(.stop 159 t16993 t16340)
(.stop 159 t16994 t16340))
(.left true 236108398437500000000000000
(.stop 159 t16993 t16341)
(.stop 159 t16994 t16341))))
(.right true 193437500000000000000000000
(.stop 127 t16918 t16339)
(.right false 643125000000000000000000000
(.stop 191 t16918 t16340)
(.stop 255 t16918 t16341)))))
(.right true 163750000000000000000000000
(.stop 127 t16442 t16338)
(.left false 218750000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t16919 t16339)
(.right false 643125000000000000000000000
(.stop 191 t16919 t16340)
(.left true 283569335937500000000000000
(.stop 159 t16995 t16341)
(.stop 127 t16996 t16341))))
(.right true 193437500000000000000000000
(.stop 127 t16920 t16339)
(.right false 643125000000000000000000000
(.stop 159 t16920 t16340)
(.stop 191 t16920 t16341))))))))
(.left false 187500000000000000000000000
(.right false 600250000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16443 t16328)
(.stop 127 t16443 t16403))
(.stop 95 t16444 t16977))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16443 t16338)
(.left false 156250000000000000000000000
(.stop 127 t16997 t16350)
(.stop 127 t16998 t16350)))
(.right true 163750000000000000000000000
(.stop 95 t16444 t16338)
(.stop 95 t16444 t16350))))
(.right false 600250000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 159 t16445 t16328)
(.left false 218750000000000000000000000
(.stop 95 t16454 t16403)
(.stop 127 t16455 t16403)))
(.right true 163750000000000000000000000
(.stop 127 t16446 t16328)
(.stop 127 t16446 t16403)))
(.left true 372558593750000000000000000
(.left false 218750000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16454 t16338)
(.stop 159 t16454 t16350))
(.right true 163750000000000000000000000
(.stop 127 t16455 t16338)
(.right true 193437500000000000000000000
(.stop 127 t16455 t16339)
(.stop 127 t16455 t16343))))
(.left false 218750000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16456 t16338)
(.stop 95 t16456 t16350))
(.right true 163750000000000000000000000
(.stop 127 t16457 t16338)
(.stop 127 t16457 t16350)))))))))))
(.right false 343000000000000000000000000
(.left true 823437500000000000000000000
(.left false 125000000000000000000000000
(.right false 171500000000000000000000000
(.left true 614609375000000000000000000
(.stop 63 t16458 t16252)
(.stop 47 t16459 t16252))
(.left true 614609375000000000000000000
(.stop 95 t16458 t16999)
(.stop 47 t16459 t16999)))
(.left true 614609375000000000000000000
(.right false 171500000000000000000000000
(.stop 127 t16461 t16252)
(.left false 187500000000000000000000000
(.stop 95 t16462 t16999)
(.right false 257250000000000000000000000
(.stop 63 t17000 t16255)
(.stop 95 t17000 t16868))))
(.right false 171500000000000000000000000
(.stop 47 t16465 t16252)
(.stop 63 t16465 t16999))))
(.left false 125000000000000000000000000
(.stop 47 t16477 t17001)
(.left true 1070234375000000000000000000
(.stop 47 t16482 t17001)
(.stop 31 t16483 t17001))))
(.left true 823437500000000000000000000
(.right false 514500000000000000000000000
(.left false 125000000000000000000000000
(.left true 614609375000000000000000000
(.right false 428750000000000000000000000
(.stop 95 t16458 t16888)
(.left false 62500000000000000000000000
(.stop 63 t16466 t16893)
(.stop 63 t16467 t16893)))
(.stop 63 t16459 t17002))
(.left true 614609375000000000000000000
(.left false 187500000000000000000000000
(.right false 428750000000000000000000000
(.stop 95 t16462 t16888)
(.stop 95 t16462 t16893))
(.right false 428750000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t16463 t16888)
(.stop 63 t16464 t16888))
(.left true 524433593750000000000000000
(.stop 95 t16463 t16893)
(.stop 63 t16464 t16893))))
(.left false 187500000000000000000000000
(.stop 63 t16475 t17002)
(.stop 63 t16476 t17002))))
(.left false 125000000000000000000000000
(.left true 614609375000000000000000000
(.left false 62500000000000000000000000
(.right false 600250000000000000000000000
(.stop 63 t16466 t16977)
(.stop 95 t16466 t16978))
(.right false 600250000000000000000000000
(.stop 95 t16467 t16977)
(.left true 524433593750000000000000000
(.stop 95 t16468 t16978)
(.stop 63 t16469 t16978))))
(.stop 63 t16459 t17003))
(.left true 614609375000000000000000000
(.left false 187500000000000000000000000
(.right false 600250000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t16470 t16977)
(.stop 63 t16471 t16977))
(.left true 524433593750000000000000000
(.stop 95 t16470 t16978)
(.stop 63 t16471 t16978)))
(.right false 600250000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16463 t16328)
(.stop 95 t16463 t16403))
(.stop 95 t16464 t16977))
(.left true 524433593750000000000000000
(.left false 218750000000000000000000000
(.stop 95 t16473 t16978)
(.right true 163750000000000000000000000
(.stop 95 t16474 t16338)
(.stop 95 t16474 t16350)))
(.stop 95 t16464 t16978))))
(.left false 187500000000000000000000000
(.stop 63 t16475 t17003)
(.stop 95 t16476 t17003)))))
(.left false 125000000000000000000000000
(.right false 514500000000000000000000000
(.stop 47 t16477 t17002)
(.stop 63 t16477 t17003))
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.stop 47 t16482 t17002)
(.stop 47 t16482 t17003))
(.stop 31 t16483 t17004))))))
(.left true 443750000000000000000000000
(.right false 343000000000000000000000000
(.left false 375000000000000000000000000
(.right false 171500000000000000000000000
(.left true 215937500000000000000000000
(.right false 85750000000000000000000000
(.stop 95 t16484 t16253)
(.left false 312500000000000000000000000
(.stop 127 t16489 t16254)
(.right true 163750000000000000000000000
(.stop 95 t16490 t16270)
(.stop 95 t16490 t16273))))
(.left true 310859375000000000000000000
(.right false 85750000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t16485 t16253)
(.stop 95 t16486 t16253))
(.left false 312500000000000000000000000
(.stop 95 t16485 t16254)
(.stop 127 t16486 t16254)))
(.left false 312500000000000000000000000
(.right false 85750000000000000000000000
(.stop 63 t16487 t16253)
(.stop 95 t16487 t16254))
(.right false 85750000000000000000000000
(.stop 95 t16488 t16253)
(.left true 372558593750000000000000000
(.stop 95 t16493 t16254)
(.stop 95 t16494 t16254))))))
(.left true 215937500000000000000000000
(.right false 257250000000000000000000000
(.left false 312500000000000000000000000
(.right false 214375000000000000000000000
(.stop 127 t16489 t16278)
(.right true 163750000000000000000000000
(.stop 95 t16489 t16275)
(.stop 127 t16489 t16261)))
(.right false 214375000000000000000000000
(.stop 159 t16490 t16278)
(.right true 163750000000000000000000000
(.stop 95 t16490 t16275)
(.stop 127 t16490 t16261))))
(.left false 312500000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t16489 t16262)
(.right false 300125000000000000000000000
(.left true 158984375000000000000000000
(.stop 127 t16524 t16266)
(.stop 127 t16525 t16266))
(.left true 158984375000000000000000000
(.stop 159 t16524 t16267)
(.right true 193437500000000000000000000
(.stop 95 t16525 t16279)
(.stop 127 t16525 t16280)))))
(.right true 163750000000000000000000000
(.stop 127 t16490 t16262)
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t16490 t16283)
(.stop 127 t16490 t16284))
(.right true 193437500000000000000000000
(.stop 127 t16490 t16279)
(.stop 191 t16490 t16280))))))
(.right false 257250000000000000000000000
(.left true 310859375000000000000000000
(.left false 312500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16485 t16257)
(.stop 127 t16485 t16258))
(.right true 163750000000000000000000000
(.stop 127 t16486 t16257)
(.right false 214375000000000000000000000
(.stop 95 t16486 t16260)
(.stop 127 t16486 t16261))))
(.left false 312500000000000000000000000
(.stop 191 t16487 t16255)
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16493 t16257)
(.stop 95 t16493 t16258))
(.stop 127 t16494 t16255))))
(.left true 310859375000000000000000000
(.left false 312500000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t16485 t16262)
(.left true 258652343750000000000000000
(.right false 300125000000000000000000000
(.stop 95 t16511 t16266)
(.stop 127 t16511 t16267))
(.stop 127 t16512 t16264)))
(.right true 163750000000000000000000000
(.stop 159 t16486 t16262)
(.left true 258652343750000000000000000
(.right false 300125000000000000000000000
(.stop 127 t16514 t16266)
(.stop 127 t16514 t16267))
(.stop 127 t16515 t16264))))
(.left false 312500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t16491 t16868)
(.stop 95 t16492 t16868))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t16493 t16262)
(.stop 127 t16493 t16264))
(.right true 163750000000000000000000000
(.stop 127 t16494 t16262)
(.stop 95 t16494 t16264))))))))
(.right false 171500000000000000000000000
(.left true 215937500000000000000000000
(.right false 85750000000000000000000000
(.stop 127 t16495 t16253)
(.right true 163750000000000000000000000
(.stop 95 t16495 t16270)
(.right false 128625000000000000000000000
(.stop 95 t16495 t16271)
(.stop 127 t16495 t16272))))
(.left true 310859375000000000000000000
(.right false 85750000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t16497 t16253)
(.stop 95 t16498 t16253))
(.left false 437500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16497 t16270)
(.stop 95 t16497 t16273))
(.right true 163750000000000000000000000
(.stop 95 t16498 t16270)
(.stop 95 t16498 t16273))))
(.right false 85750000000000000000000000
(.left false 437500000000000000000000000
(.stop 127 t16499 t16253)
(.left true 372558593750000000000000000
(.stop 95 t16503 t16253)
(.stop 95 t16504 t16253)))
(.left false 437500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t16500 t16254)
(.stop 127 t16501 t16254))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16503 t16270)
(.stop 95 t16503 t16273))
(.right true 163750000000000000000000000
(.stop 95 t16504 t16270)
(.stop 95 t16504 t16273)))))))
(.left true 215937500000000000000000000
(.right false 257250000000000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16495 t16274)
(.left false 437500000000000000000000000
(.stop 127 t16556 t16260)
(.stop 127 t16557 t16260)))
(.right true 163750000000000000000000000
(.stop 127 t16495 t16275)
(.left false 437500000000000000000000000
(.stop 159 t16556 t16261)
(.stop 159 t16557 t16261))))
(.right true 163750000000000000000000000
(.left false 437500000000000000000000000
(.stop 127 t16556 t16262)
(.stop 127 t16557 t16262))
(.right false 300125000000000000000000000
(.left false 437500000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t16556 t16283)
(.stop 127 t16556 t16284))
(.right true 193437500000000000000000000
(.stop 127 t16557 t16283)
(.stop 127 t16557 t16284)))
(.left false 437500000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t16556 t16279)
(.stop 191 t16556 t16280))
(.right true 193437500000000000000000000
(.stop 127 t16557 t16279)
(.stop 191 t16557 t16280))))))
(.right false 257250000000000000000000000
(.left true 310859375000000000000000000
(.left false 437500000000000000000000000
(.right false 214375000000000000000000000
(.stop 127 t16497 t16278)
(.right true 163750000000000000000000000
(.stop 127 t16497 t16275)
(.stop 127 t16497 t16261)))
(.right false 214375000000000000000000000
(.stop 191 t16498 t16278)
(.right true 163750000000000000000000000
(.stop 127 t16498 t16275)
(.stop 127 t16498 t16261))))
(.left false 437500000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t16500 t16257)
(.stop 95 t16500 t16258))
(.right true 163750000000000000000000000
(.stop 127 t16501 t16257)
(.stop 95 t16501 t16258)))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t16503 t16257)
(.stop 127 t16503 t16258))
(.right true 163750000000000000000000000
(.right false 214375000000000000000000000
(.stop 95 t16504 t16274)
(.stop 127 t16504 t16275))
(.stop 95 t16504 t16258)))))
(.left true 310859375000000000000000000
(.left false 437500000000000000000000000
(.right true 163750000000000000000000000
(.stop 159 t16497 t16262)
(.right false 300125000000000000000000000
(.stop 191 t16497 t16266)
(.left true 258652343750000000000000000
(.stop 159 t16558 t16267)
(.stop 127 t16559 t16267))))
(.right true 163750000000000000000000000
(.stop 191 t16498 t16262)
(.right false 300125000000000000000000000
(.left true 258652343750000000000000000
(.stop 127 t16560 t16266)
(.stop 127 t16561 t16266))
(.left true 258652343750000000000000000
(.stop 159 t16560 t16267)
(.stop 127 t16561 t16267)))))
(.left false 437500000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t16500 t16262)
(.stop 127 t16500 t16264))
(.right true 163750000000000000000000000
(.left false 406250000000000000000000000
(.stop 127 t16507 t16262)
(.stop 127 t16508 t16262))
(.stop 127 t16501 t16264)))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 159 t16503 t16262)
(.stop 191 t16503 t16264))
(.right true 163750000000000000000000000
(.right false 300125000000000000000000000
(.stop 127 t16504 t17005)
(.stop 191 t16504 t17006))
(.stop 127 t16504 t16264)))))))))
(.left false 375000000000000000000000000
(.right false 514500000000000000000000000
(.left true 215937500000000000000000000
(.right false 428750000000000000000000000
(.left false 312500000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t16489 t16289)
(.left true 158984375000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t16524 t16310)
(.right false 385875000000000000000000000
(.stop 159 t16524 t16311)
(.stop 159 t16524 t16293)))
(.right true 193437500000000000000000000
(.stop 127 t16525 t16310)
(.right false 385875000000000000000000000
(.stop 159 t16525 t16311)
(.left true 182714843750000000000000000
(.stop 159 t17007 t16293)
(.stop 159 t17008 t16293))))))
(.right true 163750000000000000000000000
(.stop 127 t16490 t16289)
(.left true 158984375000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t16526 t16310)
(.right false 385875000000000000000000000
(.stop 159 t16526 t16311)
(.stop 159 t16526 t16293)))
(.right true 193437500000000000000000000
(.stop 127 t16527 t16310)
(.right false 385875000000000000000000000
(.stop 159 t16527 t16311)
(.stop 255 t16527 t16293))))))
(.left false 312500000000000000000000000
(.right true 163750000000000000000000000
(.stop 159 t16489 t16294)
(.left true 158984375000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t16524 t16295)
(.right false 471625000000000000000000000
(.stop 191 t16524 t16296)
(.stop 191 t16524 t16297)))
(.right true 193437500000000000000000000
(.stop 159 t16525 t16295)
(.left true 182714843750000000000000000
(.right false 471625000000000000000000000
(.stop 191 t17007 t16296)
(.stop 255 t17007 t16297))
(.right false 471625000000000000000000000
(.stop 191 t17008 t16296)
(.stop 319 t17008 t16297))))))
(.right true 163750000000000000000000000
(.stop 159 t16490 t16294)
(.left true 158984375000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t16526 t16295)
(.right false 471625000000000000000000000
(.stop 191 t16526 t16296)
(.stop 191 t16526 t16297)))
(.right true 193437500000000000000000000
(.stop 159 t16527 t16295)
(.right false 471625000000000000000000000
(.left true 182714843750000000000000000
(.stop 191 t17009 t16296)
(.stop 159 t17010 t16296))
(.left true 182714843750000000000000000
(.stop 191 t17009 t16297)
(.stop 191 t17010 t16297))))))))
(.left true 310859375000000000000000000
(.right false 428750000000000000000000000
(.left false 312500000000000000000000000
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16511 t16289)
(.right false 385875000000000000000000000
(.stop 159 t16511 t16290)
(.stop 319 t16511 t16291)))
(.right true 163750000000000000000000000
(.stop 127 t16512 t16289)
(.stop 255 t16512 t16885)))
(.right true 163750000000000000000000000
(.left true 258652343750000000000000000
(.stop 127 t16514 t16289)
(.stop 127 t16515 t16289))
(.left true 258652343750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t16514 t16310)
(.stop 255 t16514 t17011))
(.right false 385875000000000000000000000
(.stop 127 t16515 t16290)
(.stop 159 t16515 t16291)))))
(.left false 312500000000000000000000000
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t16511 t16294)
(.right true 193437500000000000000000000
(.stop 127 t16511 t16295)
(.right false 471625000000000000000000000
(.stop 159 t16511 t16296)
(.stop 255 t16511 t16297))))
(.right true 163750000000000000000000000
(.stop 127 t16512 t16294)
(.left false 281250000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t17012 t16295)
(.stop 127 t17012 t16321))
(.right true 193437500000000000000000000
(.stop 127 t17013 t16295)
(.stop 127 t17013 t16321)))))
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t16514 t16294)
(.right true 193437500000000000000000000
(.stop 127 t16514 t16295)
(.right false 471625000000000000000000000
(.stop 159 t16514 t16296)
(.stop 159 t16514 t16297))))
(.right true 163750000000000000000000000
(.stop 127 t16515 t16294)
(.right true 193437500000000000000000000
(.stop 159 t16515 t16295)
(.stop 255 t16515 t16321))))))
(.left false 312500000000000000000000000
(.right false 428750000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t16491 t16289)
(.stop 127 t16491 t16885))
(.right true 163750000000000000000000000
(.stop 95 t16492 t16289)
(.stop 95 t16492 t16885)))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 191 t16491 t16294)
(.stop 159 t16491 t16896))
(.right true 163750000000000000000000000
(.stop 191 t16492 t16294)
(.stop 127 t16492 t16896))))
(.right false 428750000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 159 t16493 t16289)
(.stop 159 t16493 t16885))
(.right true 163750000000000000000000000
(.left false 343750000000000000000000000
(.stop 95 t16518 t16289)
(.stop 127 t16519 t16289))
(.stop 127 t16494 t16885)))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.left false 343750000000000000000000000
(.stop 127 t16520 t16294)
(.stop 159 t16521 t16294))
(.left false 343750000000000000000000000
(.stop 127 t16520 t16896)
(.stop 159 t16521 t16896)))
(.right true 163750000000000000000000000
(.left false 343750000000000000000000000
(.stop 159 t16518 t16294)
(.left true 406967773437500000000000000
(.stop 127 t16522 t16294)
(.stop 127 t16523 t16294)))
(.left false 343750000000000000000000000
(.stop 127 t16518 t16896)
(.stop 127 t16519 t16896))))))))
(.left true 215937500000000000000000000
(.left false 312500000000000000000000000
(.right false 600250000000000000000000000
(.left true 158984375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16524 t16328)
(.right true 193437500000000000000000000
(.stop 127 t16524 t16329)
(.right false 557375000000000000000000000
(.stop 191 t16524 t16331)
(.stop 191 t16524 t16333))))
(.right true 163750000000000000000000000
(.stop 127 t16525 t16328)
(.left true 182714843750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t17007 t16329)
(.left false 281250000000000000000000000
(.stop 255 t17014 t16342)
(.stop 191 t17015 t16342)))
(.right true 193437500000000000000000000
(.stop 127 t17008 t16329)
(.left false 281250000000000000000000000
(.stop 255 t17016 t16342)
(.stop 255 t17017 t16342))))))
(.left true 158984375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16524 t16338)
(.right true 193437500000000000000000000
(.stop 127 t16524 t16339)
(.stop 255 t16524 t16343)))
(.right true 163750000000000000000000000
(.stop 127 t16525 t16338)
(.left true 182714843750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t17007 t16339)
(.left false 281250000000000000000000000
(.stop 191 t17014 t16343)
(.stop 191 t17015 t16343)))
(.left false 281250000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t17016 t16339)
(.stop 255 t17016 t16343))
(.right true 193437500000000000000000000
(.stop 127 t17017 t16339)
(.stop 191 t17017 t16343)))))))
(.right false 600250000000000000000000000
(.left true 158984375000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t16526 t16328)
(.right true 193437500000000000000000000
(.stop 127 t16526 t16329)
(.stop 255 t16526 t16342)))
(.right true 163750000000000000000000000
(.stop 127 t16527 t16328)
(.right true 193437500000000000000000000
(.stop 159 t16527 t16329)
(.left true 182714843750000000000000000
(.stop 255 t17009 t16342)
(.right false 557375000000000000000000000
(.stop 191 t17010 t16331)
(.stop 191 t17010 t16333))))))
(.left true 158984375000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t16526 t16338)
(.stop 255 t16526 t16350))
(.right true 163750000000000000000000000
(.stop 127 t16527 t16338)
(.left true 182714843750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t17009 t16339)
(.stop 191 t17009 t16343))
(.right true 193437500000000000000000000
(.stop 127 t17010 t16339)
(.stop 255 t17010 t16343)))))))
(.left true 310859375000000000000000000
(.left false 312500000000000000000000000
(.right false 600250000000000000000000000
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t16511 t16328)
(.left false 281250000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t17018 t16329)
(.right false 557375000000000000000000000
(.stop 159 t17018 t16331)
(.stop 159 t17018 t16333)))
(.right true 193437500000000000000000000
(.stop 127 t17019 t16329)
(.stop 191 t17019 t16342))))
(.right true 163750000000000000000000000
(.stop 127 t16512 t16328)
(.left false 281250000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t17012 t16329)
(.stop 255 t17012 t16342))
(.right true 193437500000000000000000000
(.stop 127 t17013 t16329)
(.stop 159 t17013 t16342)))))
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t16511 t16338)
(.left false 281250000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t17018 t16339)
(.right false 643125000000000000000000000
(.stop 159 t17018 t16340)
(.stop 191 t17018 t16341)))
(.right true 193437500000000000000000000
(.stop 127 t17019 t16339)
(.stop 255 t17019 t16343))))
(.right true 163750000000000000000000000
(.stop 159 t16512 t16338)
(.left false 281250000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t17012 t16339)
(.right false 643125000000000000000000000
(.stop 159 t17012 t16340)
(.stop 159 t17012 t16341)))
(.right true 193437500000000000000000000
(.stop 127 t17013 t16339)
(.stop 191 t17013 t16343))))))
(.right false 600250000000000000000000000
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t16514 t16328)
(.right true 193437500000000000000000000
(.stop 159 t16514 t16329)
(.left false 343750000000000000000000000
(.stop 191 t17020 t16342)
(.stop 159 t17021 t16342))))
(.right true 163750000000000000000000000
(.stop 159 t16515 t16328)
(.left false 343750000000000000000000000
(.stop 255 t17022 t16403)
(.stop 191 t17023 t16403))))
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t16514 t16338)
(.right true 193437500000000000000000000
(.stop 159 t16514 t16339)
(.left false 343750000000000000000000000
(.stop 191 t17020 t16343)
(.stop 191 t17021 t16343))))
(.right true 163750000000000000000000000
(.stop 159 t16515 t16338)
(.left false 343750000000000000000000000
(.stop 255 t17022 t16350)
(.stop 191 t17023 t16350))))))
(.left false 312500000000000000000000000
(.right false 600250000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.left false 281250000000000000000000000
(.stop 127 t16528 t16328)
(.stop 159 t16529 t16328))
(.left false 281250000000000000000000000
(.stop 127 t16528 t16403)
(.stop 159 t16529 t16403)))
(.right true 163750000000000000000000000
(.left false 281250000000000000000000000
(.stop 127 t16532 t16328)
(.stop 255 t17024 t16328))
(.left false 281250000000000000000000000
(.stop 127 t16532 t16403)
(.stop 127 t17024 t16403))))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.left false 281250000000000000000000000
(.stop 159 t16528 t16338)
(.stop 255 t16529 t16338))
(.left false 281250000000000000000000000
(.stop 255 t16528 t16350)
(.right true 193437500000000000000000000
(.stop 159 t16529 t16339)
(.stop 127 t16529 t16343))))
(.left false 281250000000000000000000000
(.right true 163750000000000000000000000
(.left true 406967773437500000000000000
(.stop 127 t16535 t16338)
(.stop 127 t16536 t16338))
(.stop 127 t16532 t16350))
(.right true 163750000000000000000000000
(.left true 406967773437500000000000000
(.stop 191 t16533 t16338)
(.stop 319 t16534 t16338))
(.stop 191 t17024 t16350)))))
(.right false 600250000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.left false 343750000000000000000000000
(.stop 191 t16520 t16328)
(.stop 255 t16521 t16328))
(.left false 343750000000000000000000000
(.stop 191 t16520 t16403)
(.stop 319 t16521 t16403)))
(.right true 163750000000000000000000000
(.left false 343750000000000000000000000
(.left true 406967773437500000000000000
(.stop 159 t16543 t16328)
(.stop 159 t16544 t16328))
(.left true 406967773437500000000000000
(.stop 191 t16522 t16328)
(.right false 557375000000000000000000000
(.stop 127 t16523 t17025)
(.stop 159 t16523 t17026))))
(.left false 343750000000000000000000000
(.stop 127 t16518 t16403)
(.stop 159 t16519 t16403))))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.left false 343750000000000000000000000
(.left true 340522460937500000000000000
(.stop 127 t16541 t16338)
(.stop 159 t16542 t16338))
(.left true 340522460937500000000000000
(.stop 127 t16539 t16338)
(.stop 159 t16540 t16338)))
(.left false 343750000000000000000000000
(.right true 193437500000000000000000000
(.stop 159 t16520 t16339)
(.stop 127 t16520 t16343))
(.right true 193437500000000000000000000
(.stop 191 t16521 t16339)
(.stop 127 t16521 t16343))))
(.right true 163750000000000000000000000
(.left false 343750000000000000000000000
(.left true 406967773437500000000000000
(.right false 643125000000000000000000000
(.stop 159 t16543 t17027)
(.stop 191 t16543 t17028))
(.right false 643125000000000000000000000
(.stop 159 t16544 t17027)
(.left false 328125000000000000000000000
(.stop 159 t17029 t17028)
(.stop 191 t17030 t17028))))
(.left true 406967773437500000000000000
(.right false 643125000000000000000000000
(.stop 191 t16522 t17027)
(.stop 191 t16522 t17028))
(.right false 643125000000000000000000000
(.stop 319 t16523 t17027)
(.left true 425062255859375000000000000
(.stop 255 t16552 t17028)
(.left false 359375000000000000000000000
(.stop 159 t17031 t17028)
(.stop 191 t17032 t17028))))))
(.left false 343750000000000000000000000
(.left true 406967773437500000000000000
(.stop 159 t16543 t16350)
(.stop 127 t16544 t16350))
(.left true 406967773437500000000000000
(.stop 159 t16522 t16350)
(.stop 159 t16523 t16350))))))))))
(.right false 514500000000000000000000000
(.left true 215937500000000000000000000
(.right false 428750000000000000000000000
(.right true 163750000000000000000000000
(.left false 437500000000000000000000000
(.stop 127 t16556 t16289)
(.stop 127 t16557 t16289))
(.left false 437500000000000000000000000
(.right true 193437500000000000000000000
(.stop 159 t16556 t16310)
(.right false 385875000000000000000000000
(.left true 158984375000000000000000000
(.stop 159 t17033 t16311)
(.stop 159 t17034 t16311))
(.left true 158984375000000000000000000
(.stop 159 t17033 t16293)
(.stop 191 t17034 t16293))))
(.right true 193437500000000000000000000
(.stop 159 t16557 t16310)
(.right false 385875000000000000000000000
(.stop 255 t16557 t16311)
(.left true 158984375000000000000000000
(.stop 159 t17035 t16293)
(.stop 191 t17036 t16293))))))
(.left false 437500000000000000000000000
(.right true 163750000000000000000000000
(.stop 159 t16556 t16294)
(.left true 158984375000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t17033 t16295)
(.right false 471625000000000000000000000
(.stop 191 t17033 t16296)
(.stop 191 t17033 t16297)))
(.right true 193437500000000000000000000
(.stop 159 t17034 t16295)
(.right false 471625000000000000000000000
(.stop 255 t17034 t16296)
(.stop 255 t17034 t16297)))))
(.right true 163750000000000000000000000
(.stop 159 t16557 t16294)
(.right true 193437500000000000000000000
(.stop 191 t16557 t16295)
(.left true 158984375000000000000000000
(.stop 319 t17035 t16321)
(.right false 471625000000000000000000000
(.stop 191 t17036 t16296)
(.stop 191 t17036 t16297)))))))
(.left true 310859375000000000000000000
(.right false 428750000000000000000000000
(.left false 437500000000000000000000000
(.right true 163750000000000000000000000
(.left true 258652343750000000000000000
(.stop 127 t16558 t16289)
(.stop 127 t16559 t16289))
(.left true 258652343750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t16558 t16310)
(.stop 191 t16558 t17011))
(.right true 193437500000000000000000000
(.stop 127 t16559 t16310)
(.stop 159 t16559 t17011))))
(.right true 163750000000000000000000000
(.stop 255 t16498 t16289)
(.left true 258652343750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t16560 t16310)
(.stop 191 t16560 t17011))
(.right true 193437500000000000000000000
(.stop 127 t16561 t16310)
(.stop 159 t16561 t17011)))))
(.left false 437500000000000000000000000
(.right true 163750000000000000000000000
(.left true 258652343750000000000000000
(.stop 127 t16558 t16294)
(.stop 159 t16559 t16294))
(.left true 258652343750000000000000000
(.right true 193437500000000000000000000
(.stop 159 t16558 t16295)
(.stop 255 t16558 t16321))
(.right true 193437500000000000000000000
(.stop 159 t16559 t16295)
(.stop 159 t16559 t16321))))
(.right true 163750000000000000000000000
(.left true 258652343750000000000000000
(.stop 127 t16560 t16294)
(.stop 159 t16561 t16294))
(.left true 258652343750000000000000000
(.right true 193437500000000000000000000
(.stop 159 t16560 t16295)
(.stop 191 t16560 t16321))
(.right true 193437500000000000000000000
(.stop 159 t16561 t16295)
(.stop 159 t16561 t16321))))))
(.right false 428750000000000000000000000
(.left false 437500000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 255 t16500 t16289)
(.right false 385875000000000000000000000
(.stop 127 t16500 t16290)
(.stop 127 t16500 t16291)))
(.right true 163750000000000000000000000
(.left false 406250000000000000000000000
(.stop 191 t16507 t16289)
(.left true 406967773437500000000000000
(.stop 127 t16566 t16289)
(.stop 127 t16567 t16289)))
(.stop 159 t16501 t16885)))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 319 t16503 t16289)
(.right true 193437500000000000000000000
(.stop 159 t16503 t16310)
(.stop 127 t16503 t17011)))
(.right true 163750000000000000000000000
(.left true 406967773437500000000000000
(.stop 255 t16597 t16289)
(.left false 468750000000000000000000000
(.stop 159 t16576 t16289)
(.stop 191 t16577 t16289)))
(.stop 191 t16504 t16885))))
(.left false 437500000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.left false 406250000000000000000000000
(.stop 191 t16564 t16294)
(.stop 191 t16565 t16294))
(.right true 193437500000000000000000000
(.stop 191 t16500 t16295)
(.stop 127 t16500 t16321)))
(.right true 163750000000000000000000000
(.left false 406250000000000000000000000
(.left true 406967773437500000000000000
(.stop 159 t16568 t16294)
(.stop 191 t16569 t16294))
(.left true 406967773437500000000000000
(.stop 191 t16566 t16294)
(.stop 255 t16567 t16294)))
(.left false 406250000000000000000000000
(.stop 127 t16507 t16896)
(.stop 159 t16508 t16896))))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.left true 340522460937500000000000000
(.stop 127 t16578 t16294)
(.stop 191 t16580 t16294))
(.right true 193437500000000000000000000
(.stop 191 t16503 t16295)
(.stop 127 t16503 t16321)))
(.right true 163750000000000000000000000
(.left true 406967773437500000000000000
(.left false 468750000000000000000000000
(.stop 191 t16574 t16294)
(.stop 191 t16575 t16294))
(.left false 468750000000000000000000000
(.stop 319 t16576 t16294)
(.stop 319 t16577 t16294)))
(.right true 193437500000000000000000000
(.stop 159 t16504 t16295)
(.stop 127 t16504 t16321))))))))
(.left true 215937500000000000000000000
(.right false 600250000000000000000000000
(.left false 437500000000000000000000000
(.right true 163750000000000000000000000
(.stop 159 t16556 t16328)
(.left true 158984375000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t17033 t16329)
(.stop 255 t17033 t16342))
(.right true 193437500000000000000000000
(.stop 159 t17034 t16329)
(.left true 182714843750000000000000000
(.stop 255 t17037 t16342)
(.stop 255 t17038 t16342)))))
(.right true 163750000000000000000000000
(.stop 159 t16557 t16328)
(.left true 158984375000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t17035 t16329)
(.stop 191 t17035 t16342))
(.right true 193437500000000000000000000
(.stop 159 t17036 t16329)
(.stop 255 t17036 t16342)))))
(.left false 437500000000000000000000000
(.left true 158984375000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t17033 t16338)
(.stop 255 t17033 t16350))
(.right true 163750000000000000000000000
(.stop 127 t17034 t16338)
(.left true 182714843750000000000000000
(.stop 255 t17037 t16350)
(.stop 255 t17038 t16350))))
(.right true 163750000000000000000000000
(.stop 159 t16557 t16338)
(.left true 158984375000000000000000000
(.stop 191 t17035 t16350)
(.right true 193437500000000000000000000
(.stop 159 t17036 t16339)
(.stop 191 t17036 t16343))))))
(.left true 310859375000000000000000000
(.left false 437500000000000000000000000
(.right false 600250000000000000000000000
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t16558 t16328)
(.right true 193437500000000000000000000
(.stop 159 t16558 t16329)
(.stop 255 t16558 t16342)))
(.right true 163750000000000000000000000
(.stop 159 t16559 t16328)
(.right true 193437500000000000000000000
(.stop 159 t16559 t16329)
(.stop 191 t16559 t16342))))
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t16558 t16338)
(.right true 193437500000000000000000000
(.stop 159 t16558 t16339)
(.stop 191 t16558 t16343)))
(.right true 163750000000000000000000000
(.stop 159 t16559 t16338)
(.right true 193437500000000000000000000
(.stop 191 t16559 t16339)
(.stop 191 t16559 t16343)))))
(.right false 600250000000000000000000000
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t16560 t16328)
(.stop 319 t16560 t16403))
(.right true 163750000000000000000000000
(.stop 159 t16561 t16328)
(.stop 255 t16561 t16403)))
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t16560 t16338)
(.stop 255 t16560 t16350))
(.right true 163750000000000000000000000
(.stop 159 t16561 t16338)
(.stop 191 t16561 t16350)))))
(.left false 437500000000000000000000000
(.right false 600250000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.left false 406250000000000000000000000
(.stop 255 t16564 t16328)
(.stop 255 t16565 t16328))
(.right true 193437500000000000000000000
(.left false 406250000000000000000000000
(.stop 159 t16564 t16329)
(.stop 159 t16565 t16329))
(.stop 159 t16500 t16342)))
(.right true 163750000000000000000000000
(.left false 406250000000000000000000000
(.left true 406967773437500000000000000
(.stop 255 t16568 t16328)
(.right false 557375000000000000000000000
(.stop 159 t16569 t17025)
(.stop 255 t16569 t17026)))
(.left true 406967773437500000000000000
(.stop 255 t16566 t16328)
(.right false 557375000000000000000000000
(.stop 191 t16567 t17025)
(.stop 255 t16567 t17026))))
(.left false 406250000000000000000000000
(.stop 191 t16507 t16403)
(.stop 255 t16508 t16403))))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.left false 406250000000000000000000000
(.left true 340522460937500000000000000
(.stop 127 t16583 t16338)
(.stop 159 t16584 t16338))
(.stop 255 t16565 t16338))
(.left false 406250000000000000000000000
(.right true 193437500000000000000000000
(.stop 191 t16564 t16339)
(.stop 127 t16564 t16343))
(.stop 319 t16565 t16350)))
(.right true 163750000000000000000000000
(.left false 406250000000000000000000000
(.left true 406967773437500000000000000
(.right false 643125000000000000000000000
(.stop 191 t16568 t17027)
(.stop 255 t16568 t17028))
(.right false 643125000000000000000000000
(.left true 425062255859375000000000000
(.stop 191 t16591 t17027)
(.stop 255 t16592 t17027))
(.left true 425062255859375000000000000
(.stop 255 t16591 t17028)
(.left false 390625000000000000000000000
(.stop 255 t17039 t17028)
(.stop 255 t17040 t17028)))))
(.left true 406967773437500000000000000
(.right false 643125000000000000000000000
(.stop 191 t16566 t17027)
(.stop 255 t16566 t17028))
(.right false 643125000000000000000000000
(.left true 425062255859375000000000000
(.stop 255 t16593 t17027)
(.stop 255 t16594 t17027))
(.left true 425062255859375000000000000
(.stop 255 t16593 t17028)
(.left false 421875000000000000000000000
(.stop 255 t16595 t17028)
(.stop 255 t16596 t17028))))))
(.left false 406250000000000000000000000
(.left true 406967773437500000000000000
(.stop 191 t16568 t16350)
(.stop 159 t16569 t16350))
(.left true 406967773437500000000000000
(.stop 191 t16566 t16350)
(.stop 159 t16567 t16350))))))
(.right false 600250000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.left true 340522460937500000000000000
(.stop 159 t16578 t16328)
(.stop 255 t16580 t16328))
(.right true 193437500000000000000000000
(.stop 255 t16503 t16329)
(.stop 159 t16503 t16342)))
(.right true 163750000000000000000000000
(.left true 406967773437500000000000000
(.left false 468750000000000000000000000
(.stop 255 t16574 t16328)
(.stop 255 t16575 t16328))
(.left false 468750000000000000000000000
(.right false 557375000000000000000000000
(.stop 255 t16576 t17025)
(.stop 319 t16576 t17026))
(.right false 557375000000000000000000000
(.stop 255 t16577 t17025)
(.stop 255 t16577 t17026))))
(.left true 406967773437500000000000000
(.right true 193437500000000000000000000
(.stop 159 t16597 t16329)
(.stop 127 t16597 t16342))
(.stop 255 t17041 t16403))))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.left true 340522460937500000000000000
(.stop 159 t16578 t16338)
(.stop 255 t16580 t16338))
(.right true 193437500000000000000000000
(.stop 255 t16503 t16339)
(.stop 159 t16503 t16343)))
(.right true 163750000000000000000000000
(.left true 406967773437500000000000000
(.left false 468750000000000000000000000
(.stop 255 t16574 t16338)
(.stop 255 t16575 t16338))
(.left false 468750000000000000000000000
(.right false 643125000000000000000000000
(.left true 425062255859375000000000000
(.stop 191 t16598 t17027)
(.stop 255 t16599 t17027))
(.left true 425062255859375000000000000
(.stop 255 t16598 t17028)
(.stop 319 t16599 t17028)))
(.right false 643125000000000000000000000
(.stop 319 t16577 t17027)
(.stop 319 t16577 t17028))))
(.left true 406967773437500000000000000
(.right true 193437500000000000000000000
(.stop 191 t16597 t16339)
(.stop 127 t16597 t16343))
(.left false 468750000000000000000000000
(.stop 159 t16576 t16350)
(.stop 159 t16577 t16350))))))))))))
(.right false 343000000000000000000000000
(.left true 823437500000000000000000000
(.left false 375000000000000000000000000
(.left true 614609375000000000000000000
(.right false 171500000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t16600 t16252)
(.right false 85750000000000000000000000
(.stop 95 t16601 t16253)
(.stop 95 t16601 t16254)))
(.left false 312500000000000000000000000
(.right false 257250000000000000000000000
(.stop 95 t16600 t16255)
(.left true 524433593750000000000000000
(.stop 95 t16602 t16868)
(.stop 63 t16603 t16868)))
(.right false 257250000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t16604 t16255)
(.stop 63 t16605 t16255))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16604 t16262)
(.stop 95 t16604 t16264))
(.stop 95 t16605 t16868)))))
(.right false 171500000000000000000000000
(.left false 312500000000000000000000000
(.stop 47 t16607 t16252)
(.stop 63 t16608 t16252))
(.left false 312500000000000000000000000
(.stop 63 t16607 t16999)
(.stop 95 t16608 t16999))))
(.right false 171500000000000000000000000
(.left true 614609375000000000000000000
(.left false 437500000000000000000000000
(.right false 85750000000000000000000000
(.stop 95 t17042 t16253)
(.left true 524433593750000000000000000
(.stop 95 t16609 t16254)
(.stop 95 t16610 t16254)))
(.right false 85750000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t16611 t16253)
(.stop 95 t16612 t16253))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16611 t16270)
(.stop 95 t16611 t16273))
(.stop 95 t16612 t16254))))
(.left false 437500000000000000000000000
(.stop 63 t16615 t16252)
(.left true 714277343750000000000000000
(.stop 63 t16619 t16252)
(.stop 47 t16620 t16252))))
(.left true 614609375000000000000000000
(.right false 257250000000000000000000000
(.left false 437500000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16609 t16257)
(.stop 95 t16609 t16258))
(.stop 95 t16610 t16255))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t16611 t16257)
(.stop 95 t16611 t16258))
(.right true 163750000000000000000000000
(.stop 95 t16612 t16257)
(.stop 63 t16612 t16258))))
(.left false 437500000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 191 t16609 t16262)
(.stop 95 t16609 t16264))
(.stop 159 t16610 t16868))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.left false 468750000000000000000000000
(.stop 127 t16613 t16262)
(.stop 159 t16614 t16262))
(.stop 95 t16611 t16264))
(.right true 163750000000000000000000000
(.stop 127 t16612 t16262)
(.stop 95 t16612 t16264)))))
(.left false 437500000000000000000000000
(.left true 714277343750000000000000000
(.stop 95 t16617 t16999)
(.stop 47 t16618 t16999))
(.right false 257250000000000000000000000
(.left true 714277343750000000000000000
(.stop 63 t16619 t16255)
(.stop 47 t16620 t16255))
(.left true 714277343750000000000000000
(.stop 95 t16619 t16868)
(.stop 63 t16620 t16868)))))))
(.left false 375000000000000000000000000
(.left true 1070234375000000000000000000
(.stop 47 t16693 t17001)
(.stop 31 t16694 t17001))
(.left true 1070234375000000000000000000
(.right false 171500000000000000000000000
(.stop 47 t16695 t16252)
(.stop 47 t16695 t16999))
(.stop 31 t16696 t17001))))
(.left true 823437500000000000000000000
(.left false 375000000000000000000000000
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.left false 312500000000000000000000000
(.right false 428750000000000000000000000
(.left true 524433593750000000000000000
(.stop 159 t16602 t16888)
(.stop 63 t16603 t16888))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t16602 t16294)
(.stop 95 t16602 t16896))
(.stop 95 t16603 t16893)))
(.right false 428750000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.left false 343750000000000000000000000
(.stop 95 t16621 t16289)
(.stop 127 t17043 t16289))
(.stop 95 t16604 t16885))
(.stop 95 t16605 t16888))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.left false 343750000000000000000000000
(.stop 127 t16621 t16294)
(.left true 482905273437500000000000000
(.stop 127 t16622 t16294)
(.stop 95 t16623 t16294)))
(.stop 127 t16604 t16896))
(.right true 163750000000000000000000000
(.stop 95 t16605 t16294)
(.stop 95 t16605 t16896)))))
(.left false 312500000000000000000000000
(.stop 95 t16607 t17002)
(.left true 714277343750000000000000000
(.stop 95 t16640 t17002)
(.stop 47 t16641 t17002))))
(.left true 614609375000000000000000000
(.left false 312500000000000000000000000
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left false 281250000000000000000000000
(.stop 95 t16624 t16328)
(.stop 159 t16625 t16328))
(.stop 95 t16602 t16403))
(.left false 281250000000000000000000000
(.right true 163750000000000000000000000
(.left true 482905273437500000000000000
(.stop 95 t16626 t16338)
(.stop 95 t16627 t16338))
(.stop 95 t16624 t16350))
(.right true 163750000000000000000000000
(.left true 482905273437500000000000000
(.stop 191 t16628 t16338)
(.stop 95 t16629 t16338))
(.stop 95 t16625 t16350))))
(.right false 600250000000000000000000000
(.stop 95 t16603 t16977)
(.left false 281250000000000000000000000
(.stop 95 t17044 t16978)
(.stop 127 t17045 t16978))))
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left false 343750000000000000000000000
(.left true 482905273437500000000000000
(.stop 159 t16630 t16328)
(.stop 95 t16631 t16328))
(.left true 482905273437500000000000000
(.right false 557375000000000000000000000
(.stop 127 t16622 t17025)
(.stop 159 t16622 t17026))
(.stop 127 t16623 t16328)))
(.left false 343750000000000000000000000
(.stop 95 t16621 t16403)
(.stop 127 t17043 t16403)))
(.left false 343750000000000000000000000
(.right true 163750000000000000000000000
(.left true 482905273437500000000000000
(.right false 643125000000000000000000000
(.stop 159 t16630 t17027)
(.stop 319 t16630 t17028))
(.stop 159 t16631 t16338))
(.stop 127 t16621 t16350))
(.right true 163750000000000000000000000
(.left true 482905273437500000000000000
(.right false 643125000000000000000000000
(.stop 255 t16622 t17027)
(.left true 463031005859375000000000000
(.left false 359375000000000000000000000
(.stop 159 t17046 t17028)
(.stop 191 t17047 t17028))
(.stop 255 t16635 t17028)))
(.right false 643125000000000000000000000
(.stop 127 t16623 t17027)
(.stop 191 t16623 t17028)))
(.stop 159 t17043 t16350))))
(.right false 600250000000000000000000000
(.left false 343750000000000000000000000
(.stop 127 t16638 t16977)
(.right true 163750000000000000000000000
(.stop 95 t16639 t16328)
(.stop 95 t16639 t16403)))
(.left false 343750000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16638 t16338)
(.stop 95 t16638 t16350))
(.right true 163750000000000000000000000
(.stop 191 t16639 t16338)
(.stop 95 t16639 t16350))))))
(.left false 312500000000000000000000000
(.left true 714277343750000000000000000
(.stop 95 t16642 t17003)
(.stop 47 t16643 t17003))
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.stop 63 t16640 t16977)
(.stop 95 t16640 t16978))
(.stop 63 t16641 t17003)))))
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.left false 437500000000000000000000000
(.right false 428750000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.left false 406250000000000000000000000
(.stop 127 t16644 t16289)
(.stop 255 t16645 t16289))
(.stop 127 t16609 t16885))
(.right true 163750000000000000000000000
(.stop 127 t16610 t16289)
(.stop 95 t16610 t16885)))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.left false 406250000000000000000000000
(.left true 482905273437500000000000000
(.stop 159 t16646 t16294)
(.stop 127 t16647 t16294))
(.left true 482905273437500000000000000
(.stop 191 t16648 t16294)
(.stop 159 t16649 t16294)))
(.stop 159 t16609 t16896))
(.right true 163750000000000000000000000
(.left false 406250000000000000000000000
(.stop 95 t16650 t16294)
(.stop 127 t16651 t16294))
(.stop 95 t16610 t16896))))
(.right false 428750000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.left true 482905273437500000000000000
(.left false 468750000000000000000000000
(.stop 159 t16652 t16289)
(.stop 159 t16653 t16289))
(.left false 468750000000000000000000000
(.stop 127 t16654 t16289)
(.stop 159 t16655 t16289)))
(.stop 127 t16611 t16885))
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t16657 t16289)
(.stop 95 t16658 t16289))
(.stop 95 t16612 t16885)))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.left true 482905273437500000000000000
(.left false 468750000000000000000000000
(.stop 255 t16652 t16294)
(.stop 255 t16653 t16294))
(.left false 468750000000000000000000000
(.stop 191 t16654 t16294)
(.stop 255 t16655 t16294)))
(.left true 482905273437500000000000000
(.stop 159 t17048 t16896)
(.stop 127 t17049 t16896)))
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.left false 468750000000000000000000000
(.stop 127 t16659 t16294)
(.stop 127 t16660 t16294))
(.stop 127 t16658 t16294))
(.stop 95 t16612 t16896)))))
(.left false 437500000000000000000000000
(.left true 714277343750000000000000000
(.right false 428750000000000000000000000
(.stop 63 t16617 t16888)
(.stop 95 t16617 t16893))
(.stop 63 t16618 t17002))
(.left true 714277343750000000000000000
(.right false 428750000000000000000000000
(.stop 95 t16619 t16888)
(.stop 95 t16619 t16893))
(.stop 63 t16620 t17002))))
(.left true 614609375000000000000000000
(.left false 437500000000000000000000000
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left false 406250000000000000000000000
(.left true 482905273437500000000000000
(.right false 557375000000000000000000000
(.stop 159 t16646 t17025)
(.stop 191 t16646 t17026))
(.stop 255 t16647 t16328))
(.left true 482905273437500000000000000
(.right false 557375000000000000000000000
(.stop 159 t16648 t17025)
(.stop 255 t16648 t17026))
(.right false 557375000000000000000000000
(.stop 159 t16649 t17025)
(.stop 191 t16649 t17026))))
(.left false 406250000000000000000000000
(.stop 127 t16644 t16403)
(.stop 159 t16645 t16403)))
(.right true 163750000000000000000000000
(.left false 406250000000000000000000000
(.left true 482905273437500000000000000
(.right false 643125000000000000000000000
(.left true 463031005859375000000000000
(.stop 255 t17050 t17027)
(.stop 191 t17051 t17027))
(.left true 463031005859375000000000000
(.left false 390625000000000000000000000
(.stop 255 t16661 t17028)
(.stop 255 t16662 t17028))
(.left false 390625000000000000000000000
(.stop 191 t16663 t17028)
(.stop 255 t16664 t17028))))
(.right false 643125000000000000000000000
(.stop 191 t16647 t17027)
(.left true 503372802734375000000000000
(.stop 255 t16665 t17028)
(.stop 159 t16666 t17028))))
(.left true 482905273437500000000000000
(.right false 643125000000000000000000000
(.left true 463031005859375000000000000
(.stop 255 t16667 t17027)
(.stop 255 t16668 t17027))
(.left true 463031005859375000000000000
(.left false 421875000000000000000000000
(.stop 319 t16669 t17028)
(.stop 319 t16670 t17028))
(.left false 421875000000000000000000000
(.stop 255 t16671 t17028)
(.stop 255 t16672 t17028))))
(.right false 643125000000000000000000000
(.left true 503372802734375000000000000
(.stop 191 t16673 t17027)
(.stop 159 t16674 t17027))
(.left true 503372802734375000000000000
(.left false 421875000000000000000000000
(.stop 191 t17052 t17028)
(.stop 191 t17053 t17028))
(.stop 191 t16674 t17028)))))
(.left false 406250000000000000000000000
(.stop 191 t16644 t16350)
(.stop 255 t16645 t16350))))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left false 406250000000000000000000000
(.stop 159 t16650 t16328)
(.left true 568334960937500000000000000
(.stop 127 t16677 t16328)
(.stop 95 t16678 t16328)))
(.stop 95 t16610 t16403))
(.left false 406250000000000000000000000
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t16679 t16338)
(.stop 95 t16680 t16338))
(.stop 95 t16650 t16350))
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 191 t16677 t16338)
(.stop 95 t16678 t16338))
(.stop 95 t16651 t16350)))))
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 482905273437500000000000000
(.left false 468750000000000000000000000
(.right false 557375000000000000000000000
(.stop 191 t16652 t17025)
(.stop 255 t16652 t17026))
(.right false 557375000000000000000000000
(.stop 255 t16653 t17025)
(.stop 319 t16653 t17026)))
(.left false 468750000000000000000000000
(.right false 557375000000000000000000000
(.stop 159 t16654 t17025)
(.stop 255 t16654 t17026))
(.right false 557375000000000000000000000
(.stop 191 t16655 t17025)
(.stop 255 t16655 t17026))))
(.left true 482905273437500000000000000
(.stop 191 t17048 t16403)
(.stop 127 t17049 t16403)))
(.right true 163750000000000000000000000
(.left true 482905273437500000000000000
(.left false 468750000000000000000000000
(.right false 643125000000000000000000000
(.left true 463031005859375000000000000
(.stop 319 t16681 t17027)
(.stop 319 t16682 t17027))
(.left true 463031005859375000000000000
(.left false 453125000000000000000000000
(.stop 319 t16683 t17028)
(.stop 255 t16684 t17028))
(.left false 453125000000000000000000000
(.stop 255 t16685 t17028)
(.stop 255 t16686 t17028))))
(.right false 643125000000000000000000000
(.left true 463031005859375000000000000
(.stop 255 t16687 t17027)
(.stop 255 t16688 t17027))
(.left true 463031005859375000000000000
(.stop 319 t16687 t17028)
(.stop 319 t16688 t17028))))
(.left false 468750000000000000000000000
(.right false 643125000000000000000000000
(.left true 503372802734375000000000000
(.stop 255 t16689 t17027)
(.stop 159 t16690 t17027))
(.left true 503372802734375000000000000
(.left false 453125000000000000000000000
(.stop 255 t17054 t17028)
(.stop 255 t17055 t17028))
(.stop 191 t16690 t17028)))
(.right false 643125000000000000000000000
(.left true 503372802734375000000000000
(.stop 255 t16691 t17027)
(.stop 191 t16692 t17027))
(.left true 503372802734375000000000000
(.stop 319 t16691 t17028)
(.stop 255 t16692 t17028)))))
(.left true 482905273437500000000000000
(.left false 468750000000000000000000000
(.stop 159 t16652 t16350)
(.stop 159 t16653 t16350))
(.stop 159 t17049 t16350))))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.left false 468750000000000000000000000
(.stop 159 t16659 t16328)
(.stop 191 t16660 t16328))
(.stop 127 t16658 t16328))
(.stop 95 t16612 t16403))
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.left false 468750000000000000000000000
(.stop 255 t16659 t16338)
(.right false 643125000000000000000000000
(.stop 159 t16660 t17027)
(.stop 191 t16660 t17028)))
(.stop 159 t16658 t16338))
(.stop 127 t16612 t16350)))))
(.left false 437500000000000000000000000
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.stop 95 t16617 t16977)
(.stop 95 t16617 t16978))
(.stop 63 t16618 t17003))
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.stop 127 t16619 t16977)
(.stop 159 t16619 t16978))
(.stop 63 t16620 t17003))))))
(.left false 375000000000000000000000000
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.stop 47 t16693 t17002)
(.stop 47 t16693 t17003))
(.stop 47 t16694 t17004))
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.stop 63 t16695 t17002)
(.stop 63 t16695 t17003))
(.stop 47 t16696 t17004)))))))
(.left true 2873750000000000000000000000
(.left false 250000000000000000000000000
(.left true 2038437500000000000000000000
(.right false 343000000000000000000000000
(.stop 31 t16697 t17001)
(.stop 47 t16697 t17004))
(.stop 31 t16698 t17056))
(.left true 2038437500000000000000000000
(.right false 343000000000000000000000000
(.left false 375000000000000000000000000
(.stop 31 t16700 t17001)
(.stop 31 t16701 t17001))
(.left false 375000000000000000000000000
(.stop 31 t16700 t17004)
(.stop 31 t16701 t17004)))
(.stop 47 t16702 t17056)))
(.left false 250000000000000000000000000
(.left true 3860937500000000000000000000
(.stop 23 t16703 t17056)
(.stop 15 t16704 t17056))
(.left true 3860937500000000000000000000
(.stop 23 t16705 t17056)
(.stop 15 t16706 t17056)))))
(.left false 750000000000000000000000000
(.left true 1355000000000000000000000000
(.left true 443750000000000000000000000
(.right false 343000000000000000000000000
(.right false 171500000000000000000000000
(.left false 625000000000000000000000000
(.left true 215937500000000000000000000
(.right false 85750000000000000000000000
(.stop 159 t16707 t16253)
(.right true 163750000000000000000000000
(.stop 95 t16707 t16270)
(.right false 128625000000000000000000000
(.stop 95 t16707 t16271)
(.stop 127 t16707 t16272))))
(.right false 85750000000000000000000000
(.left true 310859375000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t16709 t16253)
(.stop 95 t16710 t16253))
(.left false 562500000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t16711 t16253)
(.right true 163750000000000000000000000
(.stop 95 t16712 t17057)
(.stop 95 t16712 t17058)))
(.left true 372558593750000000000000000
(.stop 127 t16713 t16253)
(.right true 163750000000000000000000000
(.stop 95 t16714 t17057)
(.stop 95 t16714 t17058)))))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 255 t16708 t16270)
(.right false 128625000000000000000000000
(.stop 95 t16708 t16271)
(.stop 127 t16708 t16272)))
(.left false 562500000000000000000000000
(.right true 163750000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t16711 t16270)
(.stop 127 t16712 t16270))
(.left true 372558593750000000000000000
(.stop 95 t16711 t16273)
(.stop 95 t16712 t16273)))
(.right true 163750000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t16713 t16270)
(.stop 127 t16714 t16270))
(.left true 372558593750000000000000000
(.stop 95 t16713 t16273)
(.stop 95 t16714 t16273)))))))
(.left true 215937500000000000000000000
(.right false 85750000000000000000000000
(.stop 159 t16717 t16253)
(.right true 163750000000000000000000000
(.stop 95 t16717 t16270)
(.right false 128625000000000000000000000
(.stop 95 t16717 t16271)
(.stop 127 t16717 t16272))))
(.right false 85750000000000000000000000
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16718 t17057)
(.stop 95 t16718 t17058))
(.left false 687500000000000000000000000
(.right true 163750000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t16719 t17057)
(.stop 95 t16720 t17057))
(.stop 127 t17059 t17058))
(.right true 163750000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t16721 t17057)
(.stop 95 t16722 t17057))
(.stop 127 t16737 t17058))))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t16718 t16270)
(.right false 128625000000000000000000000
(.stop 95 t16718 t16271)
(.stop 127 t16718 t16272)))
(.right true 163750000000000000000000000
(.left false 687500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t16719 t16270)
(.stop 159 t16720 t16270))
(.left true 372558593750000000000000000
(.stop 95 t16721 t16270)
(.stop 127 t16722 t16270)))
(.left false 687500000000000000000000000
(.right false 128625000000000000000000000
(.stop 95 t17059 t16271)
(.stop 127 t17059 t16272))
(.right false 128625000000000000000000000
(.stop 127 t16737 t16271)
(.stop 127 t16737 t16272))))))))
(.left false 625000000000000000000000000
(.right false 257250000000000000000000000
(.left true 215937500000000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16707 t16274)
(.right true 193437500000000000000000000
(.stop 127 t16707 t17060)
(.stop 127 t16707 t17061)))
(.right true 163750000000000000000000000
(.stop 127 t16707 t16275)
(.right true 193437500000000000000000000
(.stop 127 t16707 t16359)
(.stop 159 t16707 t16360))))
(.left true 310859375000000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t16708 t16274)
(.left false 562500000000000000000000000
(.stop 127 t16709 t16260)
(.stop 127 t16710 t16260)))
(.right true 163750000000000000000000000
(.stop 159 t16708 t16275)
(.left false 562500000000000000000000000
(.stop 159 t16709 t16261)
(.stop 159 t16710 t16261))))
(.left false 562500000000000000000000000
(.right false 214375000000000000000000000
(.left true 372558593750000000000000000
(.stop 159 t16711 t16278)
(.right true 163750000000000000000000000
(.stop 127 t16712 t16274)
(.stop 95 t16712 t16260)))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t16711 t16275)
(.stop 95 t16711 t16261))
(.right true 163750000000000000000000000
(.stop 127 t16712 t16275)
(.stop 95 t16712 t16261))))
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t16713 t16274)
(.stop 127 t16714 t16274))
(.stop 127 t17062 t16260))
(.right true 163750000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t16713 t16275)
(.stop 159 t16714 t16275))
(.stop 191 t17062 t16261))))))
(.left true 215937500000000000000000000
(.right true 163750000000000000000000000
(.stop 159 t16707 t16262)
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t16707 t16283)
(.left false 562500000000000000000000000
(.stop 127 t17063 t16284)
(.stop 127 t17064 t16284)))
(.right true 193437500000000000000000000
(.stop 159 t16707 t16279)
(.left false 562500000000000000000000000
(.stop 159 t17063 t16280)
(.stop 159 t17064 t16280)))))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.left false 562500000000000000000000000
(.stop 159 t16709 t16262)
(.stop 159 t16710 t16262))
(.right false 300125000000000000000000000
(.left false 562500000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t16709 t16283)
(.stop 127 t16709 t16284))
(.right true 193437500000000000000000000
(.stop 127 t16710 t16283)
(.stop 127 t16710 t16284)))
(.left false 562500000000000000000000000
(.left true 258652343750000000000000000
(.stop 159 t16738 t16267)
(.stop 127 t16739 t16267))
(.right true 193437500000000000000000000
(.stop 127 t16710 t16279)
(.stop 159 t16710 t16280)))))
(.left false 562500000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 159 t16711 t16262)
(.right false 300125000000000000000000000
(.stop 127 t16711 t16266)
(.stop 127 t16711 t16267)))
(.right true 163750000000000000000000000
(.right false 300125000000000000000000000
(.stop 159 t16712 t17005)
(.stop 255 t16712 t17006))
(.stop 159 t16712 t16264)))
(.right true 163750000000000000000000000
(.left true 372558593750000000000000000
(.stop 159 t16713 t16262)
(.right false 300125000000000000000000000
(.stop 159 t16714 t17005)
(.stop 191 t16714 t17006)))
(.left true 372558593750000000000000000
(.stop 191 t16713 t16264)
(.right false 300125000000000000000000000
(.stop 127 t16714 t16266)
(.stop 127 t16714 t16267))))))))
(.right false 257250000000000000000000000
(.left true 215937500000000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16717 t16274)
(.stop 255 t16717 t16260))
(.right true 163750000000000000000000000
(.stop 127 t16717 t16275)
(.right true 193437500000000000000000000
(.stop 127 t16717 t16359)
(.stop 127 t16717 t16360))))
(.left true 310859375000000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t16718 t16274)
(.left false 687500000000000000000000000
(.stop 127 t16735 t16260)
(.stop 127 t16736 t16260)))
(.right true 163750000000000000000000000
(.stop 127 t16718 t16275)
(.left false 687500000000000000000000000
(.stop 159 t16735 t16261)
(.stop 159 t16736 t16261))))
(.right false 214375000000000000000000000
(.left false 687500000000000000000000000
(.right true 163750000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t16719 t16274)
(.stop 127 t16720 t16274))
(.stop 127 t17059 t16260))
(.right true 163750000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t16721 t16274)
(.stop 127 t16722 t16274))
(.stop 127 t16737 t16260)))
(.left false 687500000000000000000000000
(.right true 163750000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t16719 t16275)
(.stop 127 t16720 t16275))
(.stop 159 t17059 t16261))
(.right true 163750000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t16721 t16275)
(.stop 127 t16722 t16275))
(.stop 159 t16737 t16261))))))
(.left true 215937500000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t16717 t16262)
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t16717 t16283)
(.stop 191 t16717 t16284))
(.right true 193437500000000000000000000
(.stop 127 t16717 t16279)
(.stop 255 t16717 t16280))))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.right false 300125000000000000000000000
(.stop 159 t16718 t17005)
(.stop 159 t16718 t17006))
(.right false 300125000000000000000000000
(.left false 687500000000000000000000000
(.stop 191 t16735 t16266)
(.stop 159 t16736 t16266))
(.left false 687500000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t16735 t16279)
(.stop 127 t16735 t16280))
(.stop 255 t16736 t16267))))
(.right true 163750000000000000000000000
(.left false 687500000000000000000000000
(.left true 372558593750000000000000000
(.stop 159 t16719 t16262)
(.right false 300125000000000000000000000
(.stop 159 t16720 t17005)
(.stop 159 t16720 t17006)))
(.left true 372558593750000000000000000
(.stop 127 t16721 t16262)
(.stop 191 t16722 t16262)))
(.left false 687500000000000000000000000
(.left true 372558593750000000000000000
(.stop 159 t16719 t16264)
(.stop 255 t16720 t16264))
(.right false 300125000000000000000000000
(.stop 159 t16737 t16266)
(.stop 191 t16737 t16267)))))))))
(.right false 514500000000000000000000000
(.left false 625000000000000000000000000
(.left true 215937500000000000000000000
(.right false 428750000000000000000000000
(.right true 163750000000000000000000000
(.stop 159 t16707 t16289)
(.right true 193437500000000000000000000
(.left false 562500000000000000000000000
(.stop 159 t17063 t16310)
(.stop 159 t17064 t16310))
(.right false 385875000000000000000000000
(.left false 562500000000000000000000000
(.stop 255 t17063 t16311)
(.stop 191 t17064 t16311))
(.left false 562500000000000000000000000
(.stop 255 t17063 t16293)
(.stop 255 t17064 t16293)))))
(.right true 163750000000000000000000000
(.stop 159 t16707 t16294)
(.right true 193437500000000000000000000
(.left false 562500000000000000000000000
(.stop 159 t17063 t16295)
(.stop 159 t17064 t16295))
(.left false 562500000000000000000000000
(.left true 158984375000000000000000000
(.stop 319 t17065 t16321)
(.right false 471625000000000000000000000
(.stop 191 t17066 t16296)
(.stop 191 t17066 t16297)))
(.left true 158984375000000000000000000
(.stop 255 t17067 t16321)
(.right false 471625000000000000000000000
(.stop 191 t17068 t16296)
(.stop 159 t17068 t16297)))))))
(.right false 428750000000000000000000000
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.left false 562500000000000000000000000
(.stop 191 t16709 t16289)
(.stop 159 t16710 t16289))
(.left false 562500000000000000000000000
(.left true 258652343750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t16738 t16310)
(.stop 191 t16738 t17011))
(.right true 193437500000000000000000000
(.stop 127 t16739 t16310)
(.stop 159 t16739 t17011)))
(.right true 193437500000000000000000000
(.stop 191 t16710 t16310)
(.right false 385875000000000000000000000
(.stop 159 t16710 t16311)
(.stop 159 t16710 t16293)))))
(.left false 562500000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 191 t16711 t16289)
(.right true 193437500000000000000000000
(.stop 159 t16711 t16310)
(.stop 127 t16711 t17011)))
(.right true 163750000000000000000000000
(.left true 406967773437500000000000000
(.stop 255 t16729 t16289)
(.right false 385875000000000000000000000
(.stop 159 t16730 t17069)
(.stop 255 t16730 t17070)))
(.right true 193437500000000000000000000
(.stop 159 t16712 t16310)
(.stop 127 t16712 t17011))))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 159 t16713 t16289)
(.stop 191 t16713 t16885))
(.right true 163750000000000000000000000
(.right false 385875000000000000000000000
(.stop 255 t16714 t17069)
(.stop 319 t16714 t17070))
(.right true 193437500000000000000000000
(.stop 159 t16714 t16310)
(.stop 127 t16714 t17011))))))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.left false 562500000000000000000000000
(.stop 255 t16709 t16294)
(.stop 191 t16710 t16294))
(.left false 562500000000000000000000000
(.left true 258652343750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t16738 t16295)
(.stop 191 t16738 t16321))
(.stop 255 t16739 t16896))
(.left true 258652343750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t17071 t16295)
(.stop 159 t17071 t16321))
(.stop 255 t17072 t16896))))
(.left false 562500000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 255 t16711 t16294)
(.right true 193437500000000000000000000
(.stop 159 t16711 t16295)
(.stop 127 t16711 t16321)))
(.right true 163750000000000000000000000
(.left true 406967773437500000000000000
(.stop 255 t16729 t16294)
(.left false 531250000000000000000000000
(.stop 255 t16740 t16294)
(.stop 255 t16741 t16294)))
(.right true 193437500000000000000000000
(.stop 191 t16712 t16295)
(.stop 127 t16712 t16321))))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 159 t16713 t16294)
(.stop 191 t16713 t16896))
(.right true 163750000000000000000000000
(.left true 406967773437500000000000000
(.stop 191 t16731 t16294)
(.stop 319 t16732 t16294))
(.right true 193437500000000000000000000
(.stop 159 t16714 t16295)
(.stop 127 t16714 t16321))))))))
(.left true 215937500000000000000000000
(.right false 428750000000000000000000000
(.right true 163750000000000000000000000
(.stop 159 t16717 t16289)
(.right true 193437500000000000000000000
(.stop 191 t16717 t16310)
(.right false 385875000000000000000000000
(.left false 687500000000000000000000000
(.stop 191 t17073 t16311)
(.stop 159 t17074 t16311))
(.left false 687500000000000000000000000
(.stop 255 t17073 t16293)
(.stop 191 t17074 t16293)))))
(.right true 163750000000000000000000000
(.stop 159 t16717 t16294)
(.right true 193437500000000000000000000
(.stop 191 t16717 t16295)
(.right false 471625000000000000000000000
(.left false 687500000000000000000000000
(.stop 255 t17073 t16296)
(.stop 191 t17074 t16296))
(.left true 158984375000000000000000000
(.stop 191 t17075 t16297)
(.stop 255 t17076 t16297))))))
(.right false 428750000000000000000000000
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.left false 687500000000000000000000000
(.stop 159 t16735 t16289)
(.stop 159 t16736 t16289))
(.right true 193437500000000000000000000
(.left false 687500000000000000000000000
(.stop 159 t16735 t16310)
(.stop 159 t16736 t16310))
(.left false 687500000000000000000000000
(.right false 385875000000000000000000000
(.stop 159 t16735 t16311)
(.stop 159 t16735 t16293))
(.right false 385875000000000000000000000
(.stop 159 t16736 t16311)
(.stop 159 t16736 t16293)))))
(.right true 163750000000000000000000000
(.left true 372558593750000000000000000
(.left false 687500000000000000000000000
(.stop 159 t16719 t16289)
(.stop 127 t16721 t16289))
(.left false 687500000000000000000000000
(.right false 385875000000000000000000000
(.stop 159 t16720 t17069)
(.stop 191 t16720 t17070))
(.stop 191 t16722 t16289)))
(.left false 687500000000000000000000000
(.left true 372558593750000000000000000
(.stop 159 t16719 t16885)
(.stop 191 t16720 t16885))
(.left true 372558593750000000000000000
(.stop 159 t16721 t16885)
(.stop 159 t16722 t16885)))))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 255 t16718 t16294)
(.left false 687500000000000000000000000
(.right true 193437500000000000000000000
(.stop 159 t16735 t16295)
(.stop 255 t16735 t16321))
(.right true 193437500000000000000000000
(.stop 159 t16736 t16295)
(.stop 191 t16736 t16321))))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.left false 687500000000000000000000000
(.stop 159 t16719 t16294)
(.stop 127 t16721 t16294))
(.left false 687500000000000000000000000
(.stop 159 t16719 t16896)
(.stop 159 t16721 t16896)))
(.left false 687500000000000000000000000
(.right true 163750000000000000000000000
(.stop 319 t16720 t16294)
(.stop 191 t16720 t16896))
(.right true 163750000000000000000000000
(.stop 191 t16722 t16294)
(.stop 159 t16722 t16896))))))))
(.left false 625000000000000000000000000
(.left true 215937500000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 159 t16707 t16328)
(.left false 562500000000000000000000000
(.left true 158984375000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t17065 t16329)
(.stop 191 t17065 t16342))
(.right true 193437500000000000000000000
(.stop 159 t17066 t16329)
(.stop 255 t17066 t16342)))
(.right true 193437500000000000000000000
(.stop 159 t17064 t16329)
(.left true 158984375000000000000000000
(.stop 191 t17067 t16342)
(.stop 191 t17068 t16342)))))
(.right true 163750000000000000000000000
(.stop 159 t16707 t16338)
(.left true 158984375000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t17077 t16339)
(.stop 191 t17077 t16343))
(.left false 562500000000000000000000000
(.stop 255 t17066 t16350)
(.stop 191 t17068 t16350)))))
(.left true 310859375000000000000000000
(.right false 600250000000000000000000000
(.left false 562500000000000000000000000
(.right true 163750000000000000000000000
(.stop 255 t16709 t16328)
(.left true 258652343750000000000000000
(.stop 255 t16738 t16403)
(.stop 191 t16739 t16403)))
(.right true 163750000000000000000000000
(.stop 191 t16710 t16328)
(.left true 258652343750000000000000000
(.stop 191 t17071 t16403)
(.stop 159 t17072 t16403))))
(.left false 562500000000000000000000000
(.left true 258652343750000000000000000
(.stop 255 t16738 t16978)
(.stop 255 t16739 t16978))
(.right true 163750000000000000000000000
(.stop 159 t16710 t16338)
(.stop 255 t16710 t16350))))
(.left false 562500000000000000000000000
(.right false 600250000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 255 t16711 t16328)
(.right true 193437500000000000000000000
(.stop 191 t16711 t16329)
(.stop 127 t16711 t16342)))
(.right true 163750000000000000000000000
(.left true 406967773437500000000000000
(.stop 319 t16729 t16328)
(.left false 531250000000000000000000000
(.stop 319 t16740 t16328)
(.stop 255 t16741 t16328)))
(.right true 193437500000000000000000000
(.stop 255 t16712 t16329)
(.stop 127 t16712 t16342))))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 255 t16711 t16338)
(.stop 319 t16711 t16350))
(.right true 163750000000000000000000000
(.left true 406967773437500000000000000
(.stop 319 t16729 t16338)
(.left false 531250000000000000000000000
(.stop 319 t16740 t16338)
(.stop 255 t16741 t16338)))
(.left true 406967773437500000000000000
(.stop 255 t16729 t16350)
(.stop 255 t16730 t16350)))))
(.right false 600250000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 191 t16713 t16328)
(.stop 191 t16713 t16403))
(.right true 163750000000000000000000000
(.left true 406967773437500000000000000
(.stop 191 t16731 t16328)
(.stop 319 t16732 t16328))
(.right true 193437500000000000000000000
(.stop 191 t16714 t16329)
(.stop 127 t16714 t16342))))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 191 t16713 t16338)
(.stop 191 t16713 t16350))
(.right true 163750000000000000000000000
(.left true 406967773437500000000000000
(.stop 191 t16731 t16338)
(.stop 319 t16732 t16338))
(.right true 193437500000000000000000000
(.stop 191 t16714 t16339)
(.stop 127 t16714 t16343))))))))
(.left true 215937500000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 159 t16717 t16328)
(.right true 193437500000000000000000000
(.stop 159 t16717 t16329)
(.left true 158984375000000000000000000
(.stop 255 t17075 t16342)
(.left false 687500000000000000000000000
(.stop 191 t17078 t16342)
(.stop 191 t17079 t16342)))))
(.right true 163750000000000000000000000
(.stop 127 t16717 t16338)
(.right true 193437500000000000000000000
(.stop 159 t16717 t16339)
(.stop 319 t16717 t16343))))
(.left true 310859375000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 255 t16718 t16328)
(.left true 258652343750000000000000000
(.right true 193437500000000000000000000
(.stop 159 t17080 t16329)
(.stop 191 t17080 t16342))
(.stop 319 t17081 t16403)))
(.right true 163750000000000000000000000
(.stop 191 t16718 t16338)
(.left true 258652343750000000000000000
(.stop 191 t17080 t16350)
(.stop 191 t17081 t16350))))
(.right false 600250000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.left false 687500000000000000000000000
(.stop 159 t16719 t16328)
(.stop 127 t16721 t16328))
(.left false 687500000000000000000000000
(.stop 159 t16719 t16403)
(.stop 127 t16721 t16403)))
(.left false 687500000000000000000000000
(.right true 163750000000000000000000000
(.stop 319 t16720 t16328)
(.stop 191 t16720 t16403))
(.right true 163750000000000000000000000
(.stop 191 t16722 t16328)
(.stop 159 t16722 t16403))))
(.left true 372558593750000000000000000
(.left false 687500000000000000000000000
(.stop 255 t16719 t16978)
(.stop 159 t16721 t16978))
(.left false 687500000000000000000000000
(.right true 163750000000000000000000000
(.stop 319 t16720 t16338)
(.stop 191 t16720 t16350))
(.right true 163750000000000000000000000
(.stop 191 t16722 t16338)
(.stop 159 t16722 t16350))))))))))
(.right false 343000000000000000000000000
(.left true 823437500000000000000000000
(.left false 625000000000000000000000000
(.right false 171500000000000000000000000
(.left true 614609375000000000000000000
(.right false 85750000000000000000000000
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t16742 t16253)
(.stop 95 t16743 t16253))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16744 t17057)
(.stop 95 t16744 t17058))
(.right true 163750000000000000000000000
(.stop 95 t16745 t17057)
(.stop 95 t16745 t17058))))
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t16742 t16270)
(.stop 95 t16742 t16273))
(.right true 163750000000000000000000000
(.stop 95 t16743 t16270)
(.stop 63 t16743 t16273)))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t16744 t16270)
(.stop 95 t16744 t16273))
(.right true 163750000000000000000000000
(.stop 127 t16745 t16270)
(.stop 95 t16745 t16273)))))
(.left false 562500000000000000000000000
(.left true 714277343750000000000000000
(.stop 95 t16754 t16252)
(.stop 63 t16755 t16252))
(.left true 714277343750000000000000000
(.right false 85750000000000000000000000
(.stop 95 t16756 t16253)
(.stop 95 t16756 t16254))
(.stop 63 t16757 t16252))))
(.left true 614609375000000000000000000
(.right false 257250000000000000000000000
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.right false 214375000000000000000000000
(.stop 127 t16742 t16274)
(.stop 127 t16742 t16275))
(.stop 95 t16742 t16258))
(.right true 163750000000000000000000000
(.stop 127 t16743 t16257)
(.stop 95 t16743 t16258)))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.right false 214375000000000000000000000
(.stop 127 t16744 t16274)
(.stop 127 t16744 t16275))
(.stop 127 t16744 t16258))
(.right true 163750000000000000000000000
(.right false 214375000000000000000000000
(.stop 127 t16745 t16274)
(.stop 127 t16745 t16275))
(.stop 95 t16745 t16258))))
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.right false 300125000000000000000000000
(.stop 159 t16742 t17005)
(.stop 255 t16742 t17006))
(.stop 127 t16742 t16264))
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t16748 t16262)
(.stop 95 t16749 t16262))
(.stop 95 t16743 t16264)))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.right false 300125000000000000000000000
(.stop 159 t16744 t17005)
(.stop 191 t16744 t17006))
(.stop 127 t16744 t16264))
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 159 t16752 t16262)
(.stop 127 t16753 t16262))
(.stop 95 t16745 t16264)))))
(.right false 257250000000000000000000000
(.left false 562500000000000000000000000
(.left true 714277343750000000000000000
(.stop 95 t16754 t16255)
(.stop 63 t16755 t16255))
(.left true 714277343750000000000000000
(.stop 127 t16756 t16255)
(.stop 63 t16757 t16255)))
(.left false 562500000000000000000000000
(.left true 714277343750000000000000000
(.stop 95 t16754 t16868)
(.stop 63 t16755 t16868))
(.left true 714277343750000000000000000
(.stop 191 t16756 t16868)
(.stop 63 t16757 t16868))))))
(.right false 171500000000000000000000000
(.left true 614609375000000000000000000
(.right false 85750000000000000000000000
(.left false 687500000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16758 t17057)
(.stop 95 t16758 t17058))
(.right true 163750000000000000000000000
(.stop 95 t16759 t17057)
(.stop 95 t16759 t17058)))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t16762 t17057)
(.stop 95 t16762 t17058))
(.right true 163750000000000000000000000
(.stop 95 t16763 t17057)
(.stop 95 t16763 t17058))))
(.left false 687500000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 159 t16758 t16270)
(.stop 95 t16758 t16273))
(.right true 163750000000000000000000000
(.stop 127 t16759 t16270)
(.stop 95 t16759 t16273)))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.right false 128625000000000000000000000
(.stop 127 t16762 t17082)
(.stop 127 t16762 t17083))
(.stop 95 t16762 t16273))
(.right true 163750000000000000000000000
(.stop 159 t16763 t16270)
(.stop 95 t16763 t16273)))))
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.right false 85750000000000000000000000
(.stop 95 t16764 t16253)
(.stop 127 t16764 t16254))
(.stop 95 t16765 t16252))
(.right false 85750000000000000000000000
(.left true 714277343750000000000000000
(.stop 95 t16766 t16253)
(.stop 63 t16767 t16253))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16766 t16270)
(.stop 63 t16766 t16273))
(.stop 63 t16767 t16254)))))
(.left true 614609375000000000000000000
(.right false 257250000000000000000000000
(.left false 687500000000000000000000000
(.left true 524433593750000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t16758 t16274)
(.stop 95 t16758 t16260))
(.right true 163750000000000000000000000
(.stop 159 t16758 t16275)
(.stop 95 t16758 t16261)))
(.right true 163750000000000000000000000
(.right false 214375000000000000000000000
(.stop 127 t16759 t16274)
(.stop 127 t16759 t16275))
(.stop 95 t16759 t16258)))
(.left true 524433593750000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t16762 t16274)
(.stop 95 t16762 t16260))
(.right true 163750000000000000000000000
(.stop 127 t16762 t16275)
(.stop 95 t16762 t16261)))
(.right true 163750000000000000000000000
(.right false 214375000000000000000000000
(.stop 127 t16763 t16274)
(.stop 127 t16763 t16275))
(.stop 95 t16763 t16258))))
(.left false 687500000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.right false 300125000000000000000000000
(.stop 159 t16758 t17005)
(.stop 191 t16758 t17006))
(.stop 127 t16758 t16264))
(.right true 163750000000000000000000000
(.right false 300125000000000000000000000
(.stop 159 t16759 t17005)
(.stop 191 t16759 t17006))
(.stop 95 t16759 t16264)))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.right false 300125000000000000000000000
(.stop 159 t16762 t17005)
(.stop 159 t16762 t17006))
(.stop 127 t16762 t16264))
(.right true 163750000000000000000000000
(.right false 300125000000000000000000000
(.stop 127 t16763 t17005)
(.stop 159 t16763 t17006))
(.stop 127 t16763 t16264)))))
(.right false 257250000000000000000000000
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16764 t16257)
(.stop 63 t16764 t16258))
(.stop 63 t16765 t16255))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16766 t16257)
(.stop 95 t16766 t16258))
(.stop 95 t16767 t16255)))
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t16764 t16262)
(.stop 95 t16764 t16264))
(.stop 95 t16765 t16868))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t16766 t16262)
(.stop 95 t16766 t16264))
(.stop 95 t16767 t16868)))))))
(.left false 625000000000000000000000000
(.left true 1070234375000000000000000000
(.right false 171500000000000000000000000
(.stop 63 t16788 t16252)
(.left false 562500000000000000000000000
(.stop 47 t16790 t16999)
(.stop 63 t16791 t16999)))
(.stop 47 t16789 t17001))
(.left true 1070234375000000000000000000
(.right false 171500000000000000000000000
(.left false 687500000000000000000000000
(.stop 63 t16793 t16252)
(.stop 63 t16794 t16252))
(.left false 687500000000000000000000000
(.stop 63 t16793 t16999)
(.stop 95 t16794 t16999)))
(.stop 47 t16795 t17001))))
(.left true 823437500000000000000000000
(.left false 625000000000000000000000000
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.right false 428750000000000000000000000
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.left true 482905273437500000000000000
(.left false 531250000000000000000000000
(.stop 191 t16772 t16289)
(.stop 191 t16773 t16289))
(.left false 531250000000000000000000000
(.stop 159 t16774 t16289)
(.stop 159 t16775 t16289)))
(.stop 159 t16742 t16885))
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 191 t16748 t16289)
(.stop 127 t16749 t16289))
(.stop 95 t16743 t16885)))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.left true 482905273437500000000000000
(.right false 385875000000000000000000000
(.stop 191 t16750 t17069)
(.stop 255 t16750 t17070))
(.left false 593750000000000000000000000
(.stop 159 t16780 t16289)
(.stop 159 t16781 t16289)))
(.stop 159 t16744 t16885))
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 255 t16752 t16289)
(.stop 127 t16753 t16289))
(.stop 95 t16745 t16885))))
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.left true 482905273437500000000000000
(.left false 531250000000000000000000000
(.stop 319 t16772 t16294)
(.stop 255 t16773 t16294))
(.left false 531250000000000000000000000
(.stop 255 t16774 t16294)
(.stop 255 t16775 t16294)))
(.left true 482905273437500000000000000
(.stop 159 t16746 t16896)
(.stop 127 t16747 t16896)))
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.left false 531250000000000000000000000
(.stop 159 t16776 t16294)
(.stop 159 t16777 t16294))
(.stop 127 t16749 t16294))
(.stop 95 t16743 t16896)))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.left true 482905273437500000000000000
(.left false 593750000000000000000000000
(.stop 255 t16778 t16294)
(.stop 191 t16779 t16294))
(.left false 593750000000000000000000000
(.stop 191 t16780 t16294)
(.stop 191 t16781 t16294)))
(.stop 191 t16744 t16896))
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.left false 593750000000000000000000000
(.stop 159 t16782 t16294)
(.stop 159 t16783 t16294))
(.stop 159 t16753 t16294))
(.stop 127 t16745 t16896)))))
(.left false 562500000000000000000000000
(.right false 428750000000000000000000000
(.left true 714277343750000000000000000
(.stop 127 t16754 t16888)
(.stop 63 t16755 t16888))
(.left true 714277343750000000000000000
(.stop 159 t16754 t16893)
(.stop 63 t16755 t16893)))
(.right false 428750000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16756 t16289)
(.stop 95 t16756 t16885))
(.stop 63 t16757 t16888))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t16756 t16294)
(.stop 95 t16756 t16896))
(.stop 63 t16757 t16893)))))
(.left true 614609375000000000000000000
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 482905273437500000000000000
(.left false 531250000000000000000000000
(.right false 557375000000000000000000000
(.stop 255 t16772 t17025)
(.stop 255 t16772 t17026))
(.stop 359 t16773 t16328))
(.left false 531250000000000000000000000
(.right false 557375000000000000000000000
(.stop 191 t16774 t17025)
(.stop 255 t16774 t17026))
(.stop 255 t16775 t16328)))
(.left true 482905273437500000000000000
(.stop 191 t16746 t16403)
(.stop 159 t16747 t16403)))
(.right true 163750000000000000000000000
(.left true 482905273437500000000000000
(.left false 531250000000000000000000000
(.right false 643125000000000000000000000
(.stop 319 t16772 t17027)
(.stop 359 t16772 t17028))
(.right false 643125000000000000000000000
(.stop 255 t16773 t17027)
(.stop 255 t16773 t17028)))
(.left false 531250000000000000000000000
(.right false 643125000000000000000000000
(.stop 255 t16774 t17027)
(.stop 319 t16774 t17028))
(.stop 319 t16775 t16338)))
(.left true 482905273437500000000000000
(.stop 191 t16746 t16350)
(.stop 159 t16747 t16350))))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.left false 531250000000000000000000000
(.stop 191 t16776 t16328)
(.stop 191 t16777 t16328))
(.stop 159 t16749 t16328))
(.stop 127 t16743 t16403))
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.left false 531250000000000000000000000
(.stop 319 t16776 t16338)
(.stop 255 t16777 t16338))
(.stop 191 t16749 t16338))
(.stop 159 t16743 t16350))))
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 482905273437500000000000000
(.left false 593750000000000000000000000
(.stop 255 t16778 t16328)
(.stop 255 t16779 t16328))
(.left false 593750000000000000000000000
(.stop 255 t16780 t16328)
(.stop 191 t16781 t16328)))
(.stop 191 t16744 t16403))
(.right true 163750000000000000000000000
(.left true 482905273437500000000000000
(.left false 593750000000000000000000000
(.stop 255 t16778 t16338)
(.stop 255 t16779 t16338))
(.left false 593750000000000000000000000
(.stop 255 t16780 t16338)
(.stop 255 t16781 t16338)))
(.stop 255 t16744 t16350)))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.left false 593750000000000000000000000
(.stop 191 t16782 t16328)
(.stop 191 t16783 t16328))
(.stop 191 t16753 t16328))
(.stop 127 t16745 t16403))
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.left false 593750000000000000000000000
(.stop 191 t16782 t16338)
(.stop 191 t16783 t16338))
(.stop 255 t16753 t16338))
(.stop 159 t16745 t16350)))))
(.left false 562500000000000000000000000
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t17084 t16977)
(.stop 95 t17085 t16977))
(.left true 663256835937500000000000000
(.stop 127 t17084 t16978)
(.stop 95 t17085 t16978)))
(.stop 95 t16755 t17003))
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 159 t16756 t16328)
(.stop 95 t16756 t16403))
(.left true 663256835937500000000000000
(.stop 191 t17086 t16978)
(.stop 95 t17087 t16978)))
(.stop 95 t16757 t17003)))))
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.right false 428750000000000000000000000
(.left false 687500000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.left true 482905273437500000000000000
(.stop 255 t16768 t16289)
(.stop 255 t16769 t16289))
(.stop 159 t16758 t16885))
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 191 t16760 t16289)
(.stop 159 t16761 t16289))
(.stop 127 t16759 t16885)))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.left true 482905273437500000000000000
(.stop 159 t17088 t16289)
(.stop 191 t17089 t16289))
(.stop 127 t16762 t16885))
(.right true 163750000000000000000000000
(.stop 319 t16763 t16289)
(.stop 127 t16763 t16885))))
(.left true 524433593750000000000000000
(.left false 687500000000000000000000000
(.right true 163750000000000000000000000
(.left true 482905273437500000000000000
(.stop 255 t16768 t16294)
(.stop 255 t16769 t16294))
(.stop 159 t16758 t16896))
(.right true 163750000000000000000000000
(.left true 482905273437500000000000000
(.stop 159 t17088 t16294)
(.stop 191 t17089 t16294))
(.stop 127 t16762 t16896)))
(.left false 687500000000000000000000000
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 255 t16760 t16294)
(.stop 159 t16761 t16294))
(.stop 127 t16759 t16896))
(.right true 163750000000000000000000000
(.stop 255 t16763 t16294)
(.stop 127 t16763 t16896)))))
(.right false 428750000000000000000000000
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t16764 t16289)
(.stop 95 t16764 t16885))
(.stop 95 t16765 t16888))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t16766 t16289)
(.stop 95 t16766 t16885))
(.stop 95 t16767 t16888)))
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 159 t16764 t16294)
(.stop 95 t16764 t16896))
(.stop 95 t16765 t16893))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 159 t16766 t16294)
(.stop 95 t16766 t16896))
(.stop 95 t16767 t16893)))))
(.left true 614609375000000000000000000
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.left false 687500000000000000000000000
(.right true 163750000000000000000000000
(.left true 482905273437500000000000000
(.stop 255 t16768 t16328)
(.stop 255 t16769 t16328))
(.stop 159 t16758 t16403))
(.right true 163750000000000000000000000
(.stop 319 t16762 t16328)
(.stop 159 t16762 t16403)))
(.left false 687500000000000000000000000
(.right true 163750000000000000000000000
(.left true 482905273437500000000000000
(.stop 255 t16768 t16338)
(.stop 255 t16769 t16338))
(.stop 159 t16758 t16350))
(.right true 163750000000000000000000000
(.stop 319 t16762 t16338)
(.stop 159 t16762 t16350))))
(.left false 687500000000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 255 t16760 t16328)
(.stop 191 t16761 t16328))
(.stop 127 t16759 t16403))
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 255 t16760 t16338)
(.stop 191 t16761 t16338))
(.stop 127 t16759 t16350)))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 255 t16763 t16328)
(.stop 127 t16763 t16403))
(.right true 163750000000000000000000000
(.stop 255 t16763 t16338)
(.stop 127 t16763 t16350)))))
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 159 t16764 t16328)
(.stop 95 t16764 t16403))
(.right true 163750000000000000000000000
(.stop 159 t16764 t16338)
(.stop 95 t16764 t16350)))
(.stop 127 t16765 t17003))
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 159 t16766 t16328)
(.stop 95 t16766 t16403))
(.right true 163750000000000000000000000
(.stop 159 t16766 t16338)
(.stop 95 t16766 t16350)))
(.stop 159 t16767 t17003))))))
(.left false 625000000000000000000000000
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.left false 562500000000000000000000000
(.stop 63 t16790 t17002)
(.stop 63 t16791 t17002))
(.left false 562500000000000000000000000
(.stop 63 t16790 t17003)
(.stop 63 t16791 t17003)))
(.stop 47 t16789 t17004))
(.right false 514500000000000000000000000
(.left true 1070234375000000000000000000
(.left false 687500000000000000000000000
(.stop 63 t16793 t17002)
(.stop 95 t16794 t17002))
(.stop 47 t16795 t17002))
(.left true 1070234375000000000000000000
(.left false 687500000000000000000000000
(.stop 63 t16793 t17003)
(.stop 95 t16794 t17003))
(.stop 47 t16795 t17003)))))))
(.left true 2873750000000000000000000000
(.left true 2038437500000000000000000000
(.left false 625000000000000000000000000
(.right false 343000000000000000000000000
(.stop 31 t16796 t17001)
(.stop 31 t16796 t17004))
(.right false 343000000000000000000000000
(.stop 47 t16797 t17001)
(.stop 47 t16797 t17004)))
(.left false 625000000000000000000000000
(.stop 23 t16798 t17056)
(.stop 23 t16799 t17056)))
(.left true 3860937500000000000000000000
(.left false 625000000000000000000000000
(.stop 15 t16800 t17056)
(.stop 15 t16801 t17056))
(.left false 625000000000000000000000000
(.stop 15 t16802 t17056)
(.stop 15 t16803 t17056)))))
(.left true 1355000000000000000000000000
(.left true 443750000000000000000000000
(.right false 343000000000000000000000000
(.right false 171500000000000000000000000
(.left false 875000000000000000000000000
(.right false 85750000000000000000000000
(.left true 215937500000000000000000000
(.stop 159 t16804 t16253)
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16805 t17057)
(.stop 95 t16805 t17058))
(.left false 812500000000000000000000000
(.right true 163750000000000000000000000
(.stop 159 t16806 t17057)
(.stop 127 t16806 t17058))
(.right true 163750000000000000000000000
(.stop 127 t16807 t17057)
(.stop 95 t16807 t17058)))))
(.left true 215937500000000000000000000
(.right false 128625000000000000000000000
(.stop 159 t16804 t16368)
(.right true 163750000000000000000000000
(.stop 95 t16804 t17083)
(.stop 127 t16804 t16272)))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t16805 t16270)
(.right false 128625000000000000000000000
(.stop 95 t16805 t16271)
(.stop 127 t16805 t16272)))
(.right true 163750000000000000000000000
(.left false 812500000000000000000000000
(.right false 128625000000000000000000000
(.stop 127 t16806 t17082)
(.stop 127 t16806 t17083))
(.right false 128625000000000000000000000
(.stop 127 t16807 t17082)
(.stop 127 t16807 t17083)))
(.left false 812500000000000000000000000
(.right false 128625000000000000000000000
(.stop 95 t16806 t16271)
(.stop 127 t16806 t16272))
(.right false 128625000000000000000000000
(.stop 95 t16807 t16271)
(.stop 127 t16807 t16272)))))))
(.right false 85750000000000000000000000
(.left true 215937500000000000000000000
(.stop 127 t16812 t16253)
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16813 t17057)
(.stop 95 t16813 t17058))
(.left false 937500000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t16814 t17057)
(.stop 95 t16814 t17058))
(.right true 163750000000000000000000000
(.stop 95 t16815 t17057)
(.stop 95 t16815 t17058)))))
(.left true 215937500000000000000000000
(.right false 128625000000000000000000000
(.stop 127 t16812 t16368)
(.right true 163750000000000000000000000
(.stop 95 t16812 t17083)
(.stop 127 t16812 t16272)))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t16813 t16270)
(.right false 128625000000000000000000000
(.stop 95 t16813 t16271)
(.stop 127 t16813 t16272)))
(.right true 163750000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t16814 t16270)
(.stop 127 t16815 t16270))
(.left false 937500000000000000000000000
(.stop 159 t16814 t16273)
(.stop 127 t16815 t16273)))))))
(.right false 257250000000000000000000000
(.left false 875000000000000000000000000
(.left true 215937500000000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16804 t16274)
(.stop 159 t16804 t16260))
(.right true 163750000000000000000000000
(.stop 95 t16804 t16275)
(.right true 193437500000000000000000000
(.stop 127 t16804 t16359)
(.stop 127 t16804 t16360))))
(.left true 310859375000000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t16805 t16274)
(.stop 191 t16805 t16260))
(.right true 163750000000000000000000000
(.stop 127 t16805 t16275)
(.left false 812500000000000000000000000
(.stop 127 t17090 t16261)
(.stop 127 t17091 t16261))))
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t16806 t16274)
(.stop 127 t16807 t16274))
(.left false 812500000000000000000000000
(.stop 127 t16806 t16260)
(.stop 127 t16807 t16260)))
(.right true 163750000000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t16806 t16275)
(.stop 127 t16807 t16275))
(.left false 812500000000000000000000000
(.stop 127 t16806 t16261)
(.stop 127 t16807 t16261))))))
(.left true 215937500000000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16812 t16274)
(.stop 127 t16812 t16260))
(.right true 163750000000000000000000000
(.stop 95 t16812 t16275)
(.stop 191 t16812 t16261)))
(.left true 310859375000000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t16813 t16274)
(.stop 159 t16813 t16260))
(.right true 163750000000000000000000000
(.stop 127 t16813 t16275)
(.stop 255 t16813 t16261)))
(.right false 214375000000000000000000000
(.left false 937500000000000000000000000
(.stop 191 t16814 t16278)
(.stop 127 t16815 t16278))
(.right true 163750000000000000000000000
(.stop 191 t17092 t16275)
(.left false 937500000000000000000000000
(.stop 127 t16814 t16261)
(.stop 127 t16815 t16261)))))))
(.left false 875000000000000000000000000
(.left true 215937500000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t16804 t16262)
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t16804 t16283)
(.stop 159 t16804 t16284))
(.right true 193437500000000000000000000
(.stop 127 t16804 t16279)
(.stop 191 t16804 t16280))))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 159 t16805 t16262)
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t16805 t16283)
(.stop 159 t16805 t16284))
(.right true 193437500000000000000000000
(.stop 127 t16805 t16279)
(.stop 191 t16805 t16280))))
(.right true 163750000000000000000000000
(.left false 812500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t16808 t16262)
(.stop 159 t16809 t16262))
(.stop 255 t16807 t16262))
(.left false 812500000000000000000000000
(.right false 300125000000000000000000000
(.stop 159 t16806 t16266)
(.stop 159 t16806 t16267))
(.right false 300125000000000000000000000
(.stop 127 t16807 t16266)
(.stop 127 t16807 t16267))))))
(.left true 215937500000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t16812 t16262)
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t16812 t16283)
(.stop 127 t16812 t16284))
(.right true 193437500000000000000000000
(.stop 127 t16812 t16279)
(.stop 159 t16812 t16280))))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 159 t16813 t16262)
(.right false 300125000000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t17093 t16266)
(.stop 127 t17094 t16266))
(.right true 193437500000000000000000000
(.stop 127 t16813 t16279)
(.stop 159 t16813 t16280))))
(.right true 163750000000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t16814 t16262)
(.stop 127 t16815 t16262))
(.left false 937500000000000000000000000
(.right false 300125000000000000000000000
(.stop 127 t16814 t16266)
(.stop 127 t16814 t16267))
(.right false 300125000000000000000000000
(.stop 127 t16815 t16266)
(.stop 127 t16815 t16267)))))))))
(.right false 514500000000000000000000000
(.left false 875000000000000000000000000
(.left true 215937500000000000000000000
(.right false 428750000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t16804 t16289)
(.right true 193437500000000000000000000
(.stop 159 t16804 t16310)
(.right false 385875000000000000000000000
(.stop 255 t16804 t16311)
(.stop 255 t16804 t16293))))
(.right true 163750000000000000000000000
(.stop 127 t16804 t16294)
(.right true 193437500000000000000000000
(.stop 159 t16804 t16295)
(.right false 471625000000000000000000000
(.stop 255 t16804 t16296)
(.stop 255 t16804 t16297)))))
(.right false 428750000000000000000000000
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 159 t16805 t16289)
(.right true 193437500000000000000000000
(.stop 191 t16805 t16310)
(.right false 385875000000000000000000000
(.stop 255 t16805 t16311)
(.stop 255 t16805 t16293))))
(.right true 163750000000000000000000000
(.left true 372558593750000000000000000
(.stop 159 t16816 t16289)
(.left false 812500000000000000000000000
(.stop 159 t16809 t16289)
(.stop 127 t16811 t16289)))
(.left false 812500000000000000000000000
(.left true 372558593750000000000000000
(.stop 159 t16808 t16885)
(.stop 127 t16809 t16885))
(.left true 372558593750000000000000000
(.stop 159 t16810 t16885)
(.stop 127 t16811 t16885)))))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 159 t16805 t16294)
(.right true 193437500000000000000000000
(.stop 159 t16805 t16295)
(.left false 812500000000000000000000000
(.stop 191 t17090 t16321)
(.stop 159 t17091 t16321))))
(.right true 163750000000000000000000000
(.left true 372558593750000000000000000
(.stop 159 t16816 t16294)
(.left false 812500000000000000000000000
(.stop 159 t16809 t16294)
(.stop 127 t16811 t16294)))
(.left true 372558593750000000000000000
(.stop 255 t16816 t16896)
(.left false 812500000000000000000000000
(.stop 127 t16809 t16896)
(.stop 127 t16811 t16896)))))))
(.right false 428750000000000000000000000
(.left true 215937500000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t16812 t16289)
(.right true 193437500000000000000000000
(.stop 159 t16812 t16310)
(.right false 385875000000000000000000000
(.stop 191 t16812 t16311)
(.stop 255 t16812 t16293))))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 159 t16813 t16289)
(.right true 193437500000000000000000000
(.stop 159 t16813 t16310)
(.right false 385875000000000000000000000
(.stop 159 t16813 t16311)
(.stop 159 t16813 t16293))))
(.right true 163750000000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t16814 t16289)
(.stop 127 t16815 t16289))
(.left false 937500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t16817 t16885)
(.stop 127 t16818 t16885))
(.stop 159 t16815 t16885)))))
(.left true 215937500000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t16812 t16294)
(.right true 193437500000000000000000000
(.stop 159 t16812 t16295)
(.right false 471625000000000000000000000
(.stop 255 t16812 t16296)
(.stop 255 t16812 t16297))))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t16813 t16294)
(.right true 193437500000000000000000000
(.stop 159 t16813 t16295)
(.stop 319 t16813 t16321)))
(.right true 163750000000000000000000000
(.stop 255 t17092 t16294)
(.left false 937500000000000000000000000
(.stop 159 t16814 t16896)
(.stop 159 t16815 t16896)))))))
(.left true 215937500000000000000000000
(.left false 875000000000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t16804 t16328)
(.right true 193437500000000000000000000
(.stop 159 t16804 t16329)
(.left true 158984375000000000000000000
(.stop 255 t17095 t16342)
(.stop 255 t17096 t16342))))
(.right true 163750000000000000000000000
(.stop 127 t16804 t16338)
(.right true 193437500000000000000000000
(.stop 127 t16804 t16339)
(.stop 255 t16804 t16343))))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t16812 t16328)
(.right true 193437500000000000000000000
(.stop 127 t16812 t16329)
(.stop 319 t16812 t16342)))
(.right true 163750000000000000000000000
(.stop 127 t16812 t16338)
(.right true 193437500000000000000000000
(.stop 127 t16812 t16339)
(.stop 191 t16812 t16343)))))
(.left false 875000000000000000000000000
(.left true 310859375000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 159 t16805 t16328)
(.right true 193437500000000000000000000
(.stop 159 t16805 t16329)
(.stop 191 t16805 t16342)))
(.right true 163750000000000000000000000
(.stop 159 t16805 t16338)
(.stop 191 t16805 t16350)))
(.right false 600250000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 159 t16816 t16328)
(.stop 159 t16816 t16403))
(.right true 163750000000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t16809 t16328)
(.stop 127 t16811 t16328))
(.stop 255 t17097 t16403)))
(.left true 372558593750000000000000000
(.stop 191 t16816 t16978)
(.left false 812500000000000000000000000
(.stop 255 t16809 t16978)
(.stop 159 t16811 t16978)))))
(.left true 310859375000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t16813 t16328)
(.right true 193437500000000000000000000
(.stop 127 t16813 t16329)
(.stop 191 t16813 t16342)))
(.right true 163750000000000000000000000
(.stop 127 t16813 t16338)
(.stop 191 t16813 t16350)))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 255 t17092 t16328)
(.left true 372558593750000000000000000
(.stop 159 t16819 t16403)
(.stop 159 t16820 t16403)))
(.left true 372558593750000000000000000
(.stop 159 t16819 t16978)
(.stop 191 t16820 t16978))))))))
(.right false 343000000000000000000000000
(.left true 823437500000000000000000000
(.left false 875000000000000000000000000
(.right false 171500000000000000000000000
(.left true 614609375000000000000000000
(.right false 85750000000000000000000000
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t16822 t17057)
(.stop 95 t16822 t17058))
(.right true 163750000000000000000000000
(.stop 127 t16823 t17057)
(.stop 95 t16823 t17058)))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16824 t17057)
(.stop 95 t16824 t17058))
(.right true 163750000000000000000000000
(.stop 95 t16825 t17057)
(.stop 95 t16825 t17058))))
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 191 t16822 t16270)
(.stop 95 t16822 t16273))
(.right true 163750000000000000000000000
(.stop 159 t16823 t16270)
(.stop 95 t16823 t16273)))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t16824 t16270)
(.stop 95 t16824 t16273))
(.right true 163750000000000000000000000
(.stop 127 t16825 t16270)
(.stop 95 t16825 t16273)))))
(.left false 812500000000000000000000000
(.right false 85750000000000000000000000
(.left true 714277343750000000000000000
(.stop 127 t16826 t16253)
(.stop 95 t16827 t16253))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16826 t16270)
(.stop 95 t16826 t16273))
(.stop 95 t16827 t16254)))
(.right false 85750000000000000000000000
(.left true 714277343750000000000000000
(.stop 159 t16828 t16253)
(.stop 95 t16829 t16253))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16828 t16270)
(.stop 95 t16828 t16273))
(.stop 95 t16829 t16254)))))
(.left true 614609375000000000000000000
(.right false 257250000000000000000000000
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t16822 t16274)
(.stop 95 t16822 t16260))
(.right true 163750000000000000000000000
(.stop 127 t16822 t16275)
(.stop 95 t16822 t16261)))
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t16823 t16274)
(.stop 95 t16823 t16260))
(.right true 163750000000000000000000000
(.stop 127 t16823 t16275)
(.stop 95 t16823 t16261))))
(.right false 214375000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t16824 t16274)
(.stop 95 t16824 t16260))
(.stop 159 t16825 t16278))
(.left true 524433593750000000000000000
(.stop 255 t16824 t16362)
(.stop 159 t16825 t16362))))
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 191 t16822 t16262)
(.stop 127 t16822 t16264))
(.right true 163750000000000000000000000
(.stop 159 t16823 t16262)
(.stop 127 t16823 t16264)))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 159 t16824 t16262)
(.stop 127 t16824 t16264))
(.right true 163750000000000000000000000
(.stop 127 t16825 t16262)
(.stop 95 t16825 t16264)))))
(.right false 257250000000000000000000000
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t16826 t16257)
(.stop 95 t16826 t16258))
(.stop 95 t16827 t16255))
(.left true 714277343750000000000000000
(.right false 214375000000000000000000000
(.stop 127 t16828 t16278)
(.stop 127 t16828 t16362))
(.stop 95 t16829 t16255)))
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t16826 t16262)
(.stop 95 t16826 t16264))
(.stop 95 t16827 t16868))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t16828 t16262)
(.stop 95 t16828 t16264))
(.stop 95 t16829 t16868))))))
(.right false 171500000000000000000000000
(.left true 614609375000000000000000000
(.right false 85750000000000000000000000
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16830 t17057)
(.stop 95 t16830 t17058))
(.right true 163750000000000000000000000
(.stop 95 t16831 t17057)
(.stop 95 t16831 t17058)))
(.left true 524433593750000000000000000
(.stop 159 t16833 t16253)
(.stop 127 t16834 t16253)))
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t16830 t16270)
(.stop 95 t16830 t16273))
(.right true 163750000000000000000000000
(.stop 127 t16831 t16270)
(.stop 95 t16831 t16273)))
(.right true 163750000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t16833 t16270)
(.stop 95 t16834 t16270))
(.stop 127 t16832 t16273))))
(.left false 937500000000000000000000000
(.right false 85750000000000000000000000
(.left true 714277343750000000000000000
(.stop 127 t16835 t16253)
(.stop 95 t16836 t16253))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16835 t16270)
(.stop 95 t16835 t16273))
(.stop 95 t16836 t16254)))
(.right false 85750000000000000000000000
(.left true 714277343750000000000000000
(.stop 127 t16837 t16253)
(.stop 95 t16838 t16253))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t16837 t16270)
(.stop 95 t16837 t16273))
(.stop 95 t16838 t16254)))))
(.left true 614609375000000000000000000
(.right false 257250000000000000000000000
(.left false 937500000000000000000000000
(.right false 214375000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t16830 t16278)
(.stop 127 t16831 t16278))
(.left true 524433593750000000000000000
(.stop 127 t16830 t16362)
(.stop 127 t16831 t16362)))
(.right false 214375000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t16833 t16278)
(.stop 127 t16834 t16278))
(.left true 524433593750000000000000000
(.stop 127 t16833 t16362)
(.stop 127 t16834 t16362))))
(.left false 937500000000000000000000000
(.right true 163750000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t16830 t16262)
(.stop 127 t16831 t16262))
(.stop 159 t17098 t16264))
(.right true 163750000000000000000000000
(.stop 191 t16832 t16262)
(.stop 127 t16832 t16264))))
(.right false 257250000000000000000000000
(.left false 937500000000000000000000000
(.left true 714277343750000000000000000
(.right false 214375000000000000000000000
(.stop 127 t16835 t16278)
(.stop 127 t16835 t16362))
(.stop 95 t16836 t16255))
(.left true 714277343750000000000000000
(.right false 214375000000000000000000000
(.stop 95 t16837 t16278)
(.stop 95 t16837 t16362))
(.stop 95 t16838 t16255)))
(.left false 937500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t16835 t16262)
(.stop 95 t16835 t16264))
(.stop 95 t16836 t16868))
(.left true 714277343750000000000000000
(.stop 127 t16837 t16868)
(.stop 95 t16838 t16868)))))))
(.left false 875000000000000000000000000
(.left true 1070234375000000000000000000
(.right false 171500000000000000000000000
(.left false 812500000000000000000000000
(.stop 63 t16839 t16252)
(.stop 95 t16840 t16252))
(.left false 812500000000000000000000000
(.right false 257250000000000000000000000
(.stop 63 t16839 t16255)
(.stop 63 t16839 t16868))
(.right false 257250000000000000000000000
(.stop 63 t16840 t16255)
(.stop 95 t16840 t16868))))
(.stop 63 t16843 t17001))
(.left true 1070234375000000000000000000
(.right false 171500000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t16846 t16252)
(.left true 942089843750000000000000000
(.stop 63 t16852 t16252)
(.stop 47 t16853 t16252)))
(.left false 937500000000000000000000000
(.right false 257250000000000000000000000
(.stop 95 t16846 t16255)
(.stop 95 t16846 t16868))
(.right false 257250000000000000000000000
(.stop 95 t16847 t16255)
(.stop 95 t16847 t16868))))
(.right false 171500000000000000000000000
(.stop 63 t16854 t16252)
(.stop 63 t16854 t16999)))))
(.left true 823437500000000000000000000
(.right false 514500000000000000000000000
(.left false 875000000000000000000000000
(.left true 614609375000000000000000000
(.right false 428750000000000000000000000
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 191 t16822 t16289)
(.stop 127 t16822 t16885))
(.right true 163750000000000000000000000
(.stop 159 t16823 t16289)
(.stop 127 t16823 t16885)))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 159 t16824 t16289)
(.stop 127 t16824 t16885))
(.right true 163750000000000000000000000
(.stop 127 t16825 t16289)
(.stop 127 t16825 t16885))))
(.left true 524433593750000000000000000
(.left false 812500000000000000000000000
(.right true 163750000000000000000000000
(.stop 191 t16822 t16294)
(.stop 127 t16822 t16896))
(.right true 163750000000000000000000000
(.stop 159 t16824 t16294)
(.stop 127 t16824 t16896)))
(.left false 812500000000000000000000000
(.right true 163750000000000000000000000
(.stop 159 t16823 t16294)
(.stop 127 t16823 t16896))
(.right true 163750000000000000000000000
(.stop 127 t16825 t16294)
(.stop 127 t16825 t16896)))))
(.right false 428750000000000000000000000
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t16826 t16289)
(.stop 95 t16826 t16885))
(.stop 95 t16827 t16888))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t16828 t16289)
(.stop 95 t16828 t16885))
(.stop 95 t16829 t16888)))
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t16826 t16294)
(.stop 95 t16826 t16896))
(.stop 95 t16827 t16893))
(.left true 714277343750000000000000000
(.stop 191 t16828 t16893)
(.stop 95 t16829 t16893)))))
(.left true 614609375000000000000000000
(.right false 428750000000000000000000000
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t16830 t16289)
(.stop 127 t16830 t16885))
(.right true 163750000000000000000000000
(.stop 127 t16831 t16289)
(.stop 95 t16831 t16885)))
(.right true 163750000000000000000000000
(.stop 159 t16832 t16289)
(.stop 127 t16832 t16885)))
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.stop 159 t16830 t16893)
(.stop 191 t16831 t16893))
(.left true 524433593750000000000000000
(.stop 127 t16833 t16893)
(.stop 127 t16834 t16893))))
(.right false 428750000000000000000000000
(.left false 937500000000000000000000000
(.left true 714277343750000000000000000
(.stop 159 t16835 t16888)
(.stop 95 t16836 t16888))
(.left true 714277343750000000000000000
(.stop 127 t16837 t16888)
(.stop 95 t16838 t16888)))
(.left false 937500000000000000000000000
(.left true 714277343750000000000000000
(.stop 127 t16835 t16893)
(.stop 95 t16836 t16893))
(.left true 714277343750000000000000000
(.stop 127 t16837 t16893)
(.stop 95 t16838 t16893))))))
(.left false 875000000000000000000000000
(.left true 614609375000000000000000000
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.left false 812500000000000000000000000
(.right true 163750000000000000000000000
(.stop 191 t16822 t16328)
(.stop 127 t16822 t16403))
(.right true 163750000000000000000000000
(.stop 159 t16824 t16328)
(.stop 127 t16824 t16403)))
(.left false 812500000000000000000000000
(.right true 163750000000000000000000000
(.stop 191 t16822 t16338)
(.stop 127 t16822 t16350))
(.stop 255 t16824 t16978)))
(.right false 600250000000000000000000000
(.left false 812500000000000000000000000
(.right true 163750000000000000000000000
(.stop 159 t16823 t16328)
(.stop 127 t16823 t16403))
(.stop 255 t16825 t16977))
(.left false 812500000000000000000000000
(.right true 163750000000000000000000000
(.stop 159 t16823 t16338)
(.stop 127 t16823 t16350))
(.stop 255 t16825 t16978))))
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t16826 t16328)
(.stop 95 t16826 t16403))
(.stop 255 t16826 t16978))
(.stop 191 t16827 t17003))
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.stop 159 t16828 t16977)
(.stop 159 t16828 t16978))
(.stop 191 t16829 t17003))))
(.left true 614609375000000000000000000
(.right false 600250000000000000000000000
(.left true 524433593750000000000000000
(.left false 937500000000000000000000000
(.stop 159 t16830 t16977)
(.stop 127 t16833 t16977))
(.left false 937500000000000000000000000
(.stop 159 t16831 t16977)
(.stop 127 t16834 t16977)))
(.left true 524433593750000000000000000
(.left false 937500000000000000000000000
(.stop 159 t16830 t16978)
(.stop 127 t16833 t16978))
(.left false 937500000000000000000000000
(.stop 159 t16831 t16978)
(.stop 127 t16834 t16978))))
(.left false 937500000000000000000000000
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.stop 127 t16835 t16977)
(.stop 127 t16835 t16978))
(.stop 191 t16836 t17003))
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.stop 127 t16837 t16977)
(.stop 127 t16837 t16978))
(.stop 127 t16838 t17003))))))
(.left false 875000000000000000000000000
(.right false 514500000000000000000000000
(.left true 1070234375000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t16839 t17002)
(.left true 942089843750000000000000000
(.stop 95 t16841 t17002)
(.stop 47 t16842 t17002)))
(.stop 47 t16843 t17002))
(.left true 1070234375000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t16839 t17003)
(.stop 95 t16840 t17003))
(.stop 47 t16843 t17003)))
(.right false 514500000000000000000000000
(.left true 1070234375000000000000000000
(.left false 937500000000000000000000000
(.right false 428750000000000000000000000
(.stop 95 t16846 t16888)
(.stop 95 t16846 t16893))
(.right false 428750000000000000000000000
(.stop 95 t16847 t16888)
(.stop 95 t16847 t16893)))
(.stop 63 t16854 t17002))
(.left true 1070234375000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t16846 t17003)
(.stop 127 t16847 t17003))
(.stop 63 t16854 t17003)))))))
(.left true 2873750000000000000000000000
(.left false 875000000000000000000000000
(.left true 2038437500000000000000000000
(.right false 343000000000000000000000000
(.left true 1677734375000000000000000000
(.stop 31 t16855 t17001)
(.stop 23 t16856 t17001))
(.left true 1677734375000000000000000000
(.stop 31 t16855 t17004)
(.stop 23 t16856 t17004)))
(.stop 31 t16857 t17056))
(.left true 2038437500000000000000000000
(.right false 343000000000000000000000000
(.left true 1677734375000000000000000000
(.stop 47 t16858 t17001)
(.stop 23 t16859 t17001))
(.left true 1677734375000000000000000000
(.stop 47 t16858 t17004)
(.stop 23 t16859 t17004)))
(.left true 2437109375000000000000000000
(.stop 23 t16860 t17056)
(.stop 23 t16861 t17056))))
(.left false 875000000000000000000000000
(.left true 3860937500000000000000000000
(.stop 23 t16862 t17056)
(.stop 15 t16863 t17056))
(.left true 3860937500000000000000000000
(.left true 3348359375000000000000000000
(.stop 15 t16864 t17056)
(.stop 15 t16865 t17056))
(.left true 4411484375000000000000000000
(.stop 15 t16866 t17056)
(.stop 11 t16867 t17056))))))))

theorem tree00_ok : Route.test 92 359 63251163797886 tree00 x0 y0 = true := by
  decide +kernel

theorem proved (h : row ∈ pairs) : Packed.Proved (valid_wide row.band) (valid_narrow row.band)
    (pairForm row h) 92 359 row.intermediate := by
  intro i j hi hj
  cases i <;> cases j
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y0_ok tree00_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y1_ok tree01_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y0_ok tree10_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y1_ok tree11_ok

end Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R034
