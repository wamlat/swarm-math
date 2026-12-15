import Subthree.CheckedTree
import Subthree.Sides.Part090
import Subthree.Sides.Part091
import Subthree.Sides.Part092
import Subthree.Sides.Part093
import Subthree.Sides.Part094
import Subthree.Sides.Part095
import Subthree.Sides.Part096

/-! All 1901 leaves for one intermediate bound. -/
noncomputable section
namespace Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R017
open Curve Tables Kernel

set_option maxHeartbeats 1500000000
set_option maxRecDepth 100000

def row : PairRow := ⟨.b0,13,1,-3,86206924,60662734024905⟩
theorem member : row ∈ pairs := by decide +kernel
def gx : Grid := ⟨260,92,0,30⟩
def gy : Grid := ⟨20,92,0,0⟩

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

def t06181 : Card gx false := ⟨Group090.side06181,Group090.side06181_sound⟩
def t06182 : Card gy true := ⟨Group090.side06182,Group090.side06182_sound⟩
def t06183 : Card gx false := ⟨Group090.side06183,Group090.side06183_sound⟩
def t06184 : Card gx false := ⟨Group090.side06184,Group090.side06184_sound⟩
def t06185 : Card gy true := ⟨Group090.side06185,Group090.side06185_sound⟩
def t06186 : Card gy true := ⟨Group090.side06186,Group090.side06186_sound⟩
def t06187 : Card gy true := ⟨Group090.side06187,Group090.side06187_sound⟩
def t06188 : Card gy true := ⟨Group090.side06188,Group090.side06188_sound⟩
def t06189 : Card gy true := ⟨Group090.side06189,Group090.side06189_sound⟩
def t06190 : Card gx false := ⟨Group090.side06190,Group090.side06190_sound⟩
def t06191 : Card gx false := ⟨Group090.side06191,Group090.side06191_sound⟩
def t06192 : Card gx false := ⟨Group090.side06192,Group090.side06192_sound⟩
def t06193 : Card gy true := ⟨Group090.side06193,Group090.side06193_sound⟩
def t06194 : Card gx false := ⟨Group090.side06194,Group090.side06194_sound⟩
def t06195 : Card gy true := ⟨Group090.side06195,Group090.side06195_sound⟩
def t06196 : Card gy true := ⟨Group090.side06196,Group090.side06196_sound⟩
def t06197 : Card gy true := ⟨Group090.side06197,Group090.side06197_sound⟩
def t06198 : Card gx false := ⟨Group090.side06198,Group090.side06198_sound⟩
def t06199 : Card gx false := ⟨Group090.side06199,Group090.side06199_sound⟩
def t06200 : Card gy true := ⟨Group090.side06200,Group090.side06200_sound⟩
def t06201 : Card gx false := ⟨Group090.side06201,Group090.side06201_sound⟩
def t06202 : Card gx false := ⟨Group090.side06202,Group090.side06202_sound⟩
def t06203 : Card gx false := ⟨Group090.side06203,Group090.side06203_sound⟩
def t06204 : Card gy true := ⟨Group090.side06204,Group090.side06204_sound⟩
def t06205 : Card gy true := ⟨Group090.side06205,Group090.side06205_sound⟩
def t06206 : Card gy true := ⟨Group090.side06206,Group090.side06206_sound⟩
def t06207 : Card gy true := ⟨Group090.side06207,Group090.side06207_sound⟩
def t06208 : Card gx false := ⟨Group090.side06208,Group090.side06208_sound⟩
def t06209 : Card gx false := ⟨Group090.side06209,Group090.side06209_sound⟩
def t06210 : Card gx false := ⟨Group090.side06210,Group090.side06210_sound⟩
def t06211 : Card gx false := ⟨Group090.side06211,Group090.side06211_sound⟩
def t06212 : Card gx false := ⟨Group090.side06212,Group090.side06212_sound⟩
def t06213 : Card gy true := ⟨Group090.side06213,Group090.side06213_sound⟩
def t06214 : Card gx false := ⟨Group090.side06214,Group090.side06214_sound⟩
def t06215 : Card gy true := ⟨Group090.side06215,Group090.side06215_sound⟩
def t06216 : Card gx false := ⟨Group090.side06216,Group090.side06216_sound⟩
def t06217 : Card gy true := ⟨Group090.side06217,Group090.side06217_sound⟩
def t06218 : Card gx false := ⟨Group090.side06218,Group090.side06218_sound⟩
def t06219 : Card gy true := ⟨Group090.side06219,Group090.side06219_sound⟩
def t06220 : Card gx false := ⟨Group090.side06220,Group090.side06220_sound⟩
def t06221 : Card gx false := ⟨Group090.side06221,Group090.side06221_sound⟩
def t06222 : Card gx false := ⟨Group090.side06222,Group090.side06222_sound⟩
def t06223 : Card gx false := ⟨Group090.side06223,Group090.side06223_sound⟩
def t06224 : Card gy true := ⟨Group090.side06224,Group090.side06224_sound⟩
def t06225 : Card gx false := ⟨Group090.side06225,Group090.side06225_sound⟩
def t06226 : Card gx false := ⟨Group090.side06226,Group090.side06226_sound⟩
def t06227 : Card gx false := ⟨Group090.side06227,Group090.side06227_sound⟩
def t06228 : Card gx false := ⟨Group090.side06228,Group090.side06228_sound⟩
def t06229 : Card gx false := ⟨Group090.side06229,Group090.side06229_sound⟩
def t06230 : Card gx false := ⟨Group090.side06230,Group090.side06230_sound⟩
def t06231 : Card gx false := ⟨Group090.side06231,Group090.side06231_sound⟩
def t06232 : Card gx false := ⟨Group090.side06232,Group090.side06232_sound⟩
def t06233 : Card gx false := ⟨Group090.side06233,Group090.side06233_sound⟩
def t06234 : Card gx false := ⟨Group090.side06234,Group090.side06234_sound⟩
def t06235 : Card gy true := ⟨Group090.side06235,Group090.side06235_sound⟩
def t06236 : Card gy true := ⟨Group090.side06236,Group090.side06236_sound⟩
def t06237 : Card gx false := ⟨Group090.side06237,Group090.side06237_sound⟩
def t06238 : Card gx false := ⟨Group090.side06238,Group090.side06238_sound⟩
def t06239 : Card gx false := ⟨Group090.side06239,Group090.side06239_sound⟩
def t06240 : Card gx false := ⟨Group090.side06240,Group090.side06240_sound⟩
def t06241 : Card gx false := ⟨Group090.side06241,Group090.side06241_sound⟩
def t06242 : Card gx false := ⟨Group090.side06242,Group090.side06242_sound⟩
def t06243 : Card gx false := ⟨Group090.side06243,Group090.side06243_sound⟩
def t06244 : Card gx false := ⟨Group090.side06244,Group090.side06244_sound⟩
def t06245 : Card gx false := ⟨Group090.side06245,Group090.side06245_sound⟩
def t06246 : Card gx false := ⟨Group090.side06246,Group090.side06246_sound⟩
def t06247 : Card gx false := ⟨Group090.side06247,Group090.side06247_sound⟩
def t06248 : Card gx false := ⟨Group090.side06248,Group090.side06248_sound⟩
def t06249 : Card gx false := ⟨Group090.side06249,Group090.side06249_sound⟩
def t06250 : Card gx false := ⟨Group090.side06250,Group090.side06250_sound⟩
def t06251 : Card gx false := ⟨Group090.side06251,Group090.side06251_sound⟩
def t06252 : Card gx false := ⟨Group090.side06252,Group090.side06252_sound⟩
def t06253 : Card gx false := ⟨Group090.side06253,Group090.side06253_sound⟩
def t06254 : Card gx false := ⟨Group090.side06254,Group090.side06254_sound⟩
def t06255 : Card gx false := ⟨Group091.side06255,Group091.side06255_sound⟩
def t06256 : Card gy true := ⟨Group091.side06256,Group091.side06256_sound⟩
def t06257 : Card gx false := ⟨Group091.side06257,Group091.side06257_sound⟩
def t06258 : Card gx false := ⟨Group091.side06258,Group091.side06258_sound⟩
def t06259 : Card gx false := ⟨Group091.side06259,Group091.side06259_sound⟩
def t06260 : Card gx false := ⟨Group091.side06260,Group091.side06260_sound⟩
def t06261 : Card gx false := ⟨Group091.side06261,Group091.side06261_sound⟩
def t06262 : Card gx false := ⟨Group091.side06262,Group091.side06262_sound⟩
def t06263 : Card gx false := ⟨Group091.side06263,Group091.side06263_sound⟩
def t06264 : Card gx false := ⟨Group091.side06264,Group091.side06264_sound⟩
def t06265 : Card gx false := ⟨Group091.side06265,Group091.side06265_sound⟩
def t06266 : Card gx false := ⟨Group091.side06266,Group091.side06266_sound⟩
def t06267 : Card gx false := ⟨Group091.side06267,Group091.side06267_sound⟩
def t06268 : Card gx false := ⟨Group091.side06268,Group091.side06268_sound⟩
def t06269 : Card gx false := ⟨Group091.side06269,Group091.side06269_sound⟩
def t06270 : Card gx false := ⟨Group091.side06270,Group091.side06270_sound⟩
def t06271 : Card gx false := ⟨Group091.side06271,Group091.side06271_sound⟩
def t06272 : Card gx false := ⟨Group091.side06272,Group091.side06272_sound⟩
def t06273 : Card gx false := ⟨Group091.side06273,Group091.side06273_sound⟩
def t06274 : Card gx false := ⟨Group091.side06274,Group091.side06274_sound⟩
def t06275 : Card gx false := ⟨Group091.side06275,Group091.side06275_sound⟩
def t06276 : Card gx false := ⟨Group091.side06276,Group091.side06276_sound⟩
def t06277 : Card gx false := ⟨Group091.side06277,Group091.side06277_sound⟩
def t06278 : Card gx false := ⟨Group091.side06278,Group091.side06278_sound⟩
def t06279 : Card gx false := ⟨Group091.side06279,Group091.side06279_sound⟩
def t06280 : Card gx false := ⟨Group091.side06280,Group091.side06280_sound⟩
def t06281 : Card gx false := ⟨Group091.side06281,Group091.side06281_sound⟩
def t06282 : Card gx false := ⟨Group091.side06282,Group091.side06282_sound⟩
def t06283 : Card gx false := ⟨Group091.side06283,Group091.side06283_sound⟩
def t06284 : Card gx false := ⟨Group091.side06284,Group091.side06284_sound⟩
def t06285 : Card gx false := ⟨Group091.side06285,Group091.side06285_sound⟩
def t06286 : Card gx false := ⟨Group091.side06286,Group091.side06286_sound⟩
def t06287 : Card gx false := ⟨Group091.side06287,Group091.side06287_sound⟩
def t06288 : Card gx false := ⟨Group091.side06288,Group091.side06288_sound⟩
def t06289 : Card gx false := ⟨Group091.side06289,Group091.side06289_sound⟩
def t06290 : Card gx false := ⟨Group091.side06290,Group091.side06290_sound⟩
def t06291 : Card gx false := ⟨Group091.side06291,Group091.side06291_sound⟩
def t06292 : Card gx false := ⟨Group091.side06292,Group091.side06292_sound⟩
def t06293 : Card gx false := ⟨Group091.side06293,Group091.side06293_sound⟩
def t06294 : Card gx false := ⟨Group091.side06294,Group091.side06294_sound⟩
def t06295 : Card gx false := ⟨Group091.side06295,Group091.side06295_sound⟩
def t06296 : Card gx false := ⟨Group091.side06296,Group091.side06296_sound⟩
def t06297 : Card gx false := ⟨Group091.side06297,Group091.side06297_sound⟩
def t06298 : Card gx false := ⟨Group091.side06298,Group091.side06298_sound⟩
def t06299 : Card gx false := ⟨Group091.side06299,Group091.side06299_sound⟩
def t06300 : Card gx false := ⟨Group091.side06300,Group091.side06300_sound⟩
def t06301 : Card gy true := ⟨Group091.side06301,Group091.side06301_sound⟩
def t06302 : Card gy true := ⟨Group091.side06302,Group091.side06302_sound⟩
def t06303 : Card gx false := ⟨Group091.side06303,Group091.side06303_sound⟩
def t06304 : Card gx false := ⟨Group091.side06304,Group091.side06304_sound⟩
def t06305 : Card gx false := ⟨Group091.side06305,Group091.side06305_sound⟩
def t06306 : Card gx false := ⟨Group091.side06306,Group091.side06306_sound⟩
def t06307 : Card gx false := ⟨Group091.side06307,Group091.side06307_sound⟩
def t06308 : Card gx false := ⟨Group091.side06308,Group091.side06308_sound⟩
def t06309 : Card gx false := ⟨Group091.side06309,Group091.side06309_sound⟩
def t06310 : Card gx false := ⟨Group091.side06310,Group091.side06310_sound⟩
def t06311 : Card gx false := ⟨Group091.side06311,Group091.side06311_sound⟩
def t06312 : Card gx false := ⟨Group091.side06312,Group091.side06312_sound⟩
def t06313 : Card gx false := ⟨Group091.side06313,Group091.side06313_sound⟩
def t06314 : Card gx false := ⟨Group091.side06314,Group091.side06314_sound⟩
def t06315 : Card gx false := ⟨Group091.side06315,Group091.side06315_sound⟩
def t06316 : Card gx false := ⟨Group091.side06316,Group091.side06316_sound⟩
def t06317 : Card gx false := ⟨Group091.side06317,Group091.side06317_sound⟩
def t06318 : Card gx false := ⟨Group091.side06318,Group091.side06318_sound⟩
def t06319 : Card gx false := ⟨Group091.side06319,Group091.side06319_sound⟩
def t06320 : Card gx false := ⟨Group091.side06320,Group091.side06320_sound⟩
def t06321 : Card gx false := ⟨Group091.side06321,Group091.side06321_sound⟩
def t06322 : Card gx false := ⟨Group091.side06322,Group091.side06322_sound⟩
def t06323 : Card gx false := ⟨Group091.side06323,Group091.side06323_sound⟩
def t06324 : Card gx false := ⟨Group091.side06324,Group091.side06324_sound⟩
def t06325 : Card gx false := ⟨Group091.side06325,Group091.side06325_sound⟩
def t06326 : Card gx false := ⟨Group091.side06326,Group091.side06326_sound⟩
def t06327 : Card gx false := ⟨Group091.side06327,Group091.side06327_sound⟩
def t06328 : Card gx false := ⟨Group091.side06328,Group091.side06328_sound⟩
def t06329 : Card gy true := ⟨Group091.side06329,Group091.side06329_sound⟩
def t06330 : Card gy true := ⟨Group091.side06330,Group091.side06330_sound⟩
def t06331 : Card gx false := ⟨Group091.side06331,Group091.side06331_sound⟩
def t06332 : Card gx false := ⟨Group091.side06332,Group091.side06332_sound⟩
def t06333 : Card gx false := ⟨Group091.side06333,Group091.side06333_sound⟩
def t06334 : Card gx false := ⟨Group091.side06334,Group091.side06334_sound⟩
def t06335 : Card gx false := ⟨Group091.side06335,Group091.side06335_sound⟩
def t06336 : Card gx false := ⟨Group091.side06336,Group091.side06336_sound⟩
def t06337 : Card gx false := ⟨Group091.side06337,Group091.side06337_sound⟩
def t06338 : Card gx false := ⟨Group091.side06338,Group091.side06338_sound⟩
def t06339 : Card gy true := ⟨Group091.side06339,Group091.side06339_sound⟩
def t06340 : Card gy true := ⟨Group091.side06340,Group091.side06340_sound⟩
def t06341 : Card gx false := ⟨Group091.side06341,Group091.side06341_sound⟩
def t06342 : Card gx false := ⟨Group091.side06342,Group091.side06342_sound⟩
def t06343 : Card gy true := ⟨Group091.side06343,Group091.side06343_sound⟩
def t06344 : Card gy true := ⟨Group091.side06344,Group091.side06344_sound⟩
def t06345 : Card gx false := ⟨Group091.side06345,Group091.side06345_sound⟩
def t06346 : Card gx false := ⟨Group091.side06346,Group091.side06346_sound⟩
def t06347 : Card gx false := ⟨Group091.side06347,Group091.side06347_sound⟩
def t06348 : Card gx false := ⟨Group091.side06348,Group091.side06348_sound⟩
def t06349 : Card gx false := ⟨Group091.side06349,Group091.side06349_sound⟩
def t06350 : Card gx false := ⟨Group091.side06350,Group091.side06350_sound⟩
def t06351 : Card gx false := ⟨Group091.side06351,Group091.side06351_sound⟩
def t06352 : Card gx false := ⟨Group091.side06352,Group091.side06352_sound⟩
def t06353 : Card gx false := ⟨Group091.side06353,Group091.side06353_sound⟩
def t06354 : Card gx false := ⟨Group091.side06354,Group091.side06354_sound⟩
def t06355 : Card gx false := ⟨Group091.side06355,Group091.side06355_sound⟩
def t06356 : Card gx false := ⟨Group091.side06356,Group091.side06356_sound⟩
def t06357 : Card gx false := ⟨Group091.side06357,Group091.side06357_sound⟩
def t06358 : Card gx false := ⟨Group091.side06358,Group091.side06358_sound⟩
def t06359 : Card gx false := ⟨Group091.side06359,Group091.side06359_sound⟩
def t06360 : Card gx false := ⟨Group091.side06360,Group091.side06360_sound⟩
def t06361 : Card gx false := ⟨Group091.side06361,Group091.side06361_sound⟩
def t06362 : Card gx false := ⟨Group091.side06362,Group091.side06362_sound⟩
def t06363 : Card gx false := ⟨Group091.side06363,Group091.side06363_sound⟩
def t06364 : Card gx false := ⟨Group091.side06364,Group091.side06364_sound⟩
def t06365 : Card gx false := ⟨Group091.side06365,Group091.side06365_sound⟩
def t06366 : Card gx false := ⟨Group091.side06366,Group091.side06366_sound⟩
def t06367 : Card gx false := ⟨Group091.side06367,Group091.side06367_sound⟩
def t06368 : Card gx false := ⟨Group091.side06368,Group091.side06368_sound⟩
def t06369 : Card gx false := ⟨Group091.side06369,Group091.side06369_sound⟩
def t06370 : Card gx false := ⟨Group092.side06370,Group092.side06370_sound⟩
def t06371 : Card gx false := ⟨Group092.side06371,Group092.side06371_sound⟩
def t06372 : Card gx false := ⟨Group092.side06372,Group092.side06372_sound⟩
def t06373 : Card gx false := ⟨Group092.side06373,Group092.side06373_sound⟩
def t06374 : Card gx false := ⟨Group092.side06374,Group092.side06374_sound⟩
def t06375 : Card gx false := ⟨Group092.side06375,Group092.side06375_sound⟩
def t06376 : Card gx false := ⟨Group092.side06376,Group092.side06376_sound⟩
def t06377 : Card gx false := ⟨Group092.side06377,Group092.side06377_sound⟩
def t06378 : Card gx false := ⟨Group092.side06378,Group092.side06378_sound⟩
def t06379 : Card gx false := ⟨Group092.side06379,Group092.side06379_sound⟩
def t06380 : Card gx false := ⟨Group092.side06380,Group092.side06380_sound⟩
def t06381 : Card gx false := ⟨Group092.side06381,Group092.side06381_sound⟩
def t06382 : Card gx false := ⟨Group092.side06382,Group092.side06382_sound⟩
def t06383 : Card gx false := ⟨Group092.side06383,Group092.side06383_sound⟩
def t06384 : Card gx false := ⟨Group092.side06384,Group092.side06384_sound⟩
def t06385 : Card gx false := ⟨Group092.side06385,Group092.side06385_sound⟩
def t06386 : Card gx false := ⟨Group092.side06386,Group092.side06386_sound⟩
def t06387 : Card gx false := ⟨Group092.side06387,Group092.side06387_sound⟩
def t06388 : Card gx false := ⟨Group092.side06388,Group092.side06388_sound⟩
def t06389 : Card gx false := ⟨Group092.side06389,Group092.side06389_sound⟩
def t06390 : Card gx false := ⟨Group092.side06390,Group092.side06390_sound⟩
def t06391 : Card gx false := ⟨Group092.side06391,Group092.side06391_sound⟩
def t06392 : Card gx false := ⟨Group092.side06392,Group092.side06392_sound⟩
def t06393 : Card gx false := ⟨Group092.side06393,Group092.side06393_sound⟩
def t06394 : Card gx false := ⟨Group092.side06394,Group092.side06394_sound⟩
def t06395 : Card gx false := ⟨Group092.side06395,Group092.side06395_sound⟩
def t06396 : Card gx false := ⟨Group092.side06396,Group092.side06396_sound⟩
def t06397 : Card gx false := ⟨Group092.side06397,Group092.side06397_sound⟩
def t06398 : Card gy true := ⟨Group092.side06398,Group092.side06398_sound⟩
def t06399 : Card gy true := ⟨Group092.side06399,Group092.side06399_sound⟩
def t06400 : Card gx false := ⟨Group092.side06400,Group092.side06400_sound⟩
def t06401 : Card gx false := ⟨Group092.side06401,Group092.side06401_sound⟩
def t06402 : Card gx false := ⟨Group092.side06402,Group092.side06402_sound⟩
def t06403 : Card gx false := ⟨Group092.side06403,Group092.side06403_sound⟩
def t06404 : Card gy true := ⟨Group092.side06404,Group092.side06404_sound⟩
def t06405 : Card gy true := ⟨Group092.side06405,Group092.side06405_sound⟩
def t06406 : Card gx false := ⟨Group092.side06406,Group092.side06406_sound⟩
def t06407 : Card gx false := ⟨Group092.side06407,Group092.side06407_sound⟩
def t06408 : Card gy true := ⟨Group092.side06408,Group092.side06408_sound⟩
def t06409 : Card gy true := ⟨Group092.side06409,Group092.side06409_sound⟩
def t06410 : Card gx false := ⟨Group092.side06410,Group092.side06410_sound⟩
def t06411 : Card gx false := ⟨Group092.side06411,Group092.side06411_sound⟩
def t06412 : Card gx false := ⟨Group092.side06412,Group092.side06412_sound⟩
def t06413 : Card gx false := ⟨Group092.side06413,Group092.side06413_sound⟩
def t06414 : Card gx false := ⟨Group092.side06414,Group092.side06414_sound⟩
def t06415 : Card gx false := ⟨Group092.side06415,Group092.side06415_sound⟩
def t06416 : Card gx false := ⟨Group092.side06416,Group092.side06416_sound⟩
def t06417 : Card gx false := ⟨Group092.side06417,Group092.side06417_sound⟩
def t06418 : Card gx false := ⟨Group092.side06418,Group092.side06418_sound⟩
def t06419 : Card gx false := ⟨Group092.side06419,Group092.side06419_sound⟩
def t06420 : Card gx false := ⟨Group092.side06420,Group092.side06420_sound⟩
def t06421 : Card gx false := ⟨Group092.side06421,Group092.side06421_sound⟩
def t06422 : Card gx false := ⟨Group092.side06422,Group092.side06422_sound⟩
def t06423 : Card gx false := ⟨Group092.side06423,Group092.side06423_sound⟩
def t06424 : Card gx false := ⟨Group092.side06424,Group092.side06424_sound⟩
def t06425 : Card gx false := ⟨Group092.side06425,Group092.side06425_sound⟩
def t06426 : Card gy true := ⟨Group092.side06426,Group092.side06426_sound⟩
def t06427 : Card gy true := ⟨Group092.side06427,Group092.side06427_sound⟩
def t06428 : Card gx false := ⟨Group092.side06428,Group092.side06428_sound⟩
def t06429 : Card gx false := ⟨Group092.side06429,Group092.side06429_sound⟩
def t06430 : Card gx false := ⟨Group092.side06430,Group092.side06430_sound⟩
def t06431 : Card gx false := ⟨Group092.side06431,Group092.side06431_sound⟩
def t06432 : Card gx false := ⟨Group092.side06432,Group092.side06432_sound⟩
def t06433 : Card gx false := ⟨Group092.side06433,Group092.side06433_sound⟩
def t06434 : Card gx false := ⟨Group092.side06434,Group092.side06434_sound⟩
def t06435 : Card gx false := ⟨Group092.side06435,Group092.side06435_sound⟩
def t06436 : Card gx false := ⟨Group092.side06436,Group092.side06436_sound⟩
def t06437 : Card gx false := ⟨Group092.side06437,Group092.side06437_sound⟩
def t06438 : Card gx false := ⟨Group092.side06438,Group092.side06438_sound⟩
def t06439 : Card gx false := ⟨Group092.side06439,Group092.side06439_sound⟩
def t06440 : Card gx false := ⟨Group092.side06440,Group092.side06440_sound⟩
def t06441 : Card gx false := ⟨Group092.side06441,Group092.side06441_sound⟩
def t06442 : Card gx false := ⟨Group092.side06442,Group092.side06442_sound⟩
def t06443 : Card gx false := ⟨Group092.side06443,Group092.side06443_sound⟩
def t06444 : Card gx false := ⟨Group092.side06444,Group092.side06444_sound⟩
def t06445 : Card gx false := ⟨Group092.side06445,Group092.side06445_sound⟩
def t06446 : Card gx false := ⟨Group092.side06446,Group092.side06446_sound⟩
def t06447 : Card gx false := ⟨Group092.side06447,Group092.side06447_sound⟩
def t06448 : Card gx false := ⟨Group092.side06448,Group092.side06448_sound⟩
def t06449 : Card gx false := ⟨Group092.side06449,Group092.side06449_sound⟩
def t06450 : Card gx false := ⟨Group093.side06450,Group093.side06450_sound⟩
def t06451 : Card gx false := ⟨Group093.side06451,Group093.side06451_sound⟩
def t06452 : Card gx false := ⟨Group093.side06452,Group093.side06452_sound⟩
def t06453 : Card gx false := ⟨Group093.side06453,Group093.side06453_sound⟩
def t06454 : Card gx false := ⟨Group093.side06454,Group093.side06454_sound⟩
def t06455 : Card gx false := ⟨Group093.side06455,Group093.side06455_sound⟩
def t06456 : Card gx false := ⟨Group093.side06456,Group093.side06456_sound⟩
def t06457 : Card gx false := ⟨Group093.side06457,Group093.side06457_sound⟩
def t06458 : Card gx false := ⟨Group093.side06458,Group093.side06458_sound⟩
def t06459 : Card gx false := ⟨Group093.side06459,Group093.side06459_sound⟩
def t06460 : Card gy true := ⟨Group093.side06460,Group093.side06460_sound⟩
def t06461 : Card gy true := ⟨Group093.side06461,Group093.side06461_sound⟩
def t06462 : Card gx false := ⟨Group093.side06462,Group093.side06462_sound⟩
def t06463 : Card gy true := ⟨Group093.side06463,Group093.side06463_sound⟩
def t06464 : Card gy true := ⟨Group093.side06464,Group093.side06464_sound⟩
def t06465 : Card gx false := ⟨Group093.side06465,Group093.side06465_sound⟩
def t06466 : Card gx false := ⟨Group093.side06466,Group093.side06466_sound⟩
def t06467 : Card gy true := ⟨Group093.side06467,Group093.side06467_sound⟩
def t06468 : Card gy true := ⟨Group093.side06468,Group093.side06468_sound⟩
def t06469 : Card gy true := ⟨Group093.side06469,Group093.side06469_sound⟩
def t06470 : Card gy true := ⟨Group093.side06470,Group093.side06470_sound⟩
def t06471 : Card gy true := ⟨Group093.side06471,Group093.side06471_sound⟩
def t06472 : Card gy true := ⟨Group093.side06472,Group093.side06472_sound⟩
def t06473 : Card gx false := ⟨Group093.side06473,Group093.side06473_sound⟩
def t06474 : Card gx false := ⟨Group093.side06474,Group093.side06474_sound⟩
def t06475 : Card gx false := ⟨Group093.side06475,Group093.side06475_sound⟩
def t06476 : Card gx false := ⟨Group093.side06476,Group093.side06476_sound⟩
def t06477 : Card gx false := ⟨Group093.side06477,Group093.side06477_sound⟩
def t06478 : Card gx false := ⟨Group093.side06478,Group093.side06478_sound⟩
def t06479 : Card gx false := ⟨Group093.side06479,Group093.side06479_sound⟩
def t06480 : Card gx false := ⟨Group093.side06480,Group093.side06480_sound⟩
def t06481 : Card gx false := ⟨Group093.side06481,Group093.side06481_sound⟩
def t06482 : Card gx false := ⟨Group093.side06482,Group093.side06482_sound⟩
def t06483 : Card gx false := ⟨Group093.side06483,Group093.side06483_sound⟩
def t06484 : Card gx false := ⟨Group093.side06484,Group093.side06484_sound⟩
def t06485 : Card gx false := ⟨Group093.side06485,Group093.side06485_sound⟩
def t06486 : Card gx false := ⟨Group093.side06486,Group093.side06486_sound⟩
def t06487 : Card gx false := ⟨Group093.side06487,Group093.side06487_sound⟩
def t06488 : Card gx false := ⟨Group093.side06488,Group093.side06488_sound⟩
def t06489 : Card gx false := ⟨Group093.side06489,Group093.side06489_sound⟩
def t06490 : Card gy true := ⟨Group093.side06490,Group093.side06490_sound⟩
def t06491 : Card gy true := ⟨Group093.side06491,Group093.side06491_sound⟩
def t06492 : Card gx false := ⟨Group093.side06492,Group093.side06492_sound⟩
def t06493 : Card gx false := ⟨Group093.side06493,Group093.side06493_sound⟩
def t06494 : Card gy true := ⟨Group093.side06494,Group093.side06494_sound⟩
def t06495 : Card gy true := ⟨Group093.side06495,Group093.side06495_sound⟩
def t06496 : Card gx false := ⟨Group093.side06496,Group093.side06496_sound⟩
def t06497 : Card gx false := ⟨Group093.side06497,Group093.side06497_sound⟩
def t06498 : Card gx false := ⟨Group094.side06498,Group094.side06498_sound⟩
def t06499 : Card gx false := ⟨Group094.side06499,Group094.side06499_sound⟩
def t06500 : Card gy true := ⟨Group094.side06500,Group094.side06500_sound⟩
def t06501 : Card gy true := ⟨Group094.side06501,Group094.side06501_sound⟩
def t06502 : Card gx false := ⟨Group094.side06502,Group094.side06502_sound⟩
def t06503 : Card gx false := ⟨Group094.side06503,Group094.side06503_sound⟩
def t06504 : Card gx false := ⟨Group094.side06504,Group094.side06504_sound⟩
def t06505 : Card gy true := ⟨Group094.side06505,Group094.side06505_sound⟩
def t06506 : Card gy true := ⟨Group094.side06506,Group094.side06506_sound⟩
def t06507 : Card gx false := ⟨Group094.side06507,Group094.side06507_sound⟩
def t06508 : Card gx false := ⟨Group094.side06508,Group094.side06508_sound⟩
def t06509 : Card gx false := ⟨Group094.side06509,Group094.side06509_sound⟩
def t06510 : Card gx false := ⟨Group094.side06510,Group094.side06510_sound⟩
def t06511 : Card gy true := ⟨Group094.side06511,Group094.side06511_sound⟩
def t06512 : Card gy true := ⟨Group094.side06512,Group094.side06512_sound⟩
def t06513 : Card gy true := ⟨Group094.side06513,Group094.side06513_sound⟩
def t06514 : Card gy true := ⟨Group094.side06514,Group094.side06514_sound⟩
def t06515 : Card gy true := ⟨Group094.side06515,Group094.side06515_sound⟩
def t06516 : Card gy true := ⟨Group094.side06516,Group094.side06516_sound⟩
def t06517 : Card gx false := ⟨Group094.side06517,Group094.side06517_sound⟩
def t06518 : Card gx false := ⟨Group094.side06518,Group094.side06518_sound⟩
def t06519 : Card gx false := ⟨Group094.side06519,Group094.side06519_sound⟩
def t06520 : Card gx false := ⟨Group094.side06520,Group094.side06520_sound⟩
def t06521 : Card gx false := ⟨Group094.side06521,Group094.side06521_sound⟩
def t06522 : Card gx false := ⟨Group094.side06522,Group094.side06522_sound⟩
def t06523 : Card gx false := ⟨Group094.side06523,Group094.side06523_sound⟩
def t06524 : Card gx false := ⟨Group094.side06524,Group094.side06524_sound⟩
def t06525 : Card gx false := ⟨Group094.side06525,Group094.side06525_sound⟩
def t06526 : Card gx false := ⟨Group094.side06526,Group094.side06526_sound⟩
def t06527 : Card gx false := ⟨Group094.side06527,Group094.side06527_sound⟩
def t06528 : Card gx false := ⟨Group094.side06528,Group094.side06528_sound⟩
def t06529 : Card gx false := ⟨Group094.side06529,Group094.side06529_sound⟩
def t06530 : Card gx false := ⟨Group094.side06530,Group094.side06530_sound⟩
def t06531 : Card gx false := ⟨Group094.side06531,Group094.side06531_sound⟩
def t06532 : Card gx false := ⟨Group094.side06532,Group094.side06532_sound⟩
def t06533 : Card gx false := ⟨Group094.side06533,Group094.side06533_sound⟩
def t06534 : Card gx false := ⟨Group094.side06534,Group094.side06534_sound⟩
def t06535 : Card gx false := ⟨Group094.side06535,Group094.side06535_sound⟩
def t06536 : Card gx false := ⟨Group094.side06536,Group094.side06536_sound⟩
def t06537 : Card gx false := ⟨Group094.side06537,Group094.side06537_sound⟩
def t06538 : Card gx false := ⟨Group094.side06538,Group094.side06538_sound⟩
def t06539 : Card gx false := ⟨Group094.side06539,Group094.side06539_sound⟩
def t06540 : Card gx false := ⟨Group094.side06540,Group094.side06540_sound⟩
def t06541 : Card gx false := ⟨Group095.side06541,Group095.side06541_sound⟩
def t06542 : Card gy true := ⟨Group095.side06542,Group095.side06542_sound⟩
def t06543 : Card gy true := ⟨Group095.side06543,Group095.side06543_sound⟩
def t06544 : Card gx false := ⟨Group095.side06544,Group095.side06544_sound⟩
def t06545 : Card gx false := ⟨Group095.side06545,Group095.side06545_sound⟩
def t06546 : Card gx false := ⟨Group095.side06546,Group095.side06546_sound⟩
def t06547 : Card gx false := ⟨Group095.side06547,Group095.side06547_sound⟩
def t06548 : Card gy true := ⟨Group095.side06548,Group095.side06548_sound⟩
def t06549 : Card gy true := ⟨Group095.side06549,Group095.side06549_sound⟩
def t06550 : Card gx false := ⟨Group095.side06550,Group095.side06550_sound⟩
def t06551 : Card gx false := ⟨Group095.side06551,Group095.side06551_sound⟩
def t06552 : Card gx false := ⟨Group095.side06552,Group095.side06552_sound⟩
def t06553 : Card gx false := ⟨Group095.side06553,Group095.side06553_sound⟩
def t06554 : Card gx false := ⟨Group095.side06554,Group095.side06554_sound⟩
def t06555 : Card gx false := ⟨Group095.side06555,Group095.side06555_sound⟩
def t06556 : Card gx false := ⟨Group095.side06556,Group095.side06556_sound⟩
def t06557 : Card gx false := ⟨Group095.side06557,Group095.side06557_sound⟩
def t06558 : Card gx false := ⟨Group095.side06558,Group095.side06558_sound⟩
def t06559 : Card gx false := ⟨Group095.side06559,Group095.side06559_sound⟩
def t06560 : Card gx false := ⟨Group095.side06560,Group095.side06560_sound⟩
def t06561 : Card gx false := ⟨Group095.side06561,Group095.side06561_sound⟩
def t06562 : Card gx false := ⟨Group095.side06562,Group095.side06562_sound⟩
def t06563 : Card gx false := ⟨Group095.side06563,Group095.side06563_sound⟩
def t06564 : Card gx false := ⟨Group095.side06564,Group095.side06564_sound⟩
def t06565 : Card gx false := ⟨Group095.side06565,Group095.side06565_sound⟩
def t06566 : Card gx false := ⟨Group095.side06566,Group095.side06566_sound⟩
def t06567 : Card gx false := ⟨Group095.side06567,Group095.side06567_sound⟩
def t06568 : Card gx false := ⟨Group095.side06568,Group095.side06568_sound⟩
def t06569 : Card gx false := ⟨Group095.side06569,Group095.side06569_sound⟩
def t06570 : Card gx false := ⟨Group095.side06570,Group095.side06570_sound⟩
def t06571 : Card gx false := ⟨Group095.side06571,Group095.side06571_sound⟩
def t06572 : Card gx false := ⟨Group095.side06572,Group095.side06572_sound⟩
def t06573 : Card gx false := ⟨Group095.side06573,Group095.side06573_sound⟩
def t06574 : Card gx false := ⟨Group095.side06574,Group095.side06574_sound⟩
def t06575 : Card gx false := ⟨Group095.side06575,Group095.side06575_sound⟩
def t06576 : Card gx false := ⟨Group095.side06576,Group095.side06576_sound⟩
def t06577 : Card gx false := ⟨Group095.side06577,Group095.side06577_sound⟩
def t06578 : Card gx false := ⟨Group095.side06578,Group095.side06578_sound⟩
def t06579 : Card gx false := ⟨Group095.side06579,Group095.side06579_sound⟩
def t06580 : Card gx false := ⟨Group096.side06580,Group096.side06580_sound⟩
def t06581 : Card gx false := ⟨Group096.side06581,Group096.side06581_sound⟩
def t06582 : Card gx false := ⟨Group096.side06582,Group096.side06582_sound⟩
def t06583 : Card gx false := ⟨Group096.side06583,Group096.side06583_sound⟩
def t06584 : Card gy true := ⟨Group096.side06584,Group096.side06584_sound⟩
def t06585 : Card gy true := ⟨Group096.side06585,Group096.side06585_sound⟩
def t06586 : Card gy true := ⟨Group096.side06586,Group096.side06586_sound⟩
def t06587 : Card gy true := ⟨Group096.side06587,Group096.side06587_sound⟩
def t06588 : Card gx false := ⟨Group096.side06588,Group096.side06588_sound⟩
def t06589 : Card gx false := ⟨Group096.side06589,Group096.side06589_sound⟩
def t06590 : Card gx false := ⟨Group096.side06590,Group096.side06590_sound⟩
def t06591 : Card gx false := ⟨Group096.side06591,Group096.side06591_sound⟩
def t06592 : Card gx false := ⟨Group096.side06592,Group096.side06592_sound⟩
def t06593 : Card gx false := ⟨Group096.side06593,Group096.side06593_sound⟩
def t06594 : Card gx false := ⟨Group096.side06594,Group096.side06594_sound⟩
def t06595 : Card gx false := ⟨Group096.side06595,Group096.side06595_sound⟩
def t06596 : Card gx false := ⟨Group096.side06596,Group096.side06596_sound⟩
def t06597 : Card gx false := ⟨Group096.side06597,Group096.side06597_sound⟩
def t06598 : Card gx false := ⟨Group096.side06598,Group096.side06598_sound⟩
def t06599 : Card gx false := ⟨Group096.side06599,Group096.side06599_sound⟩
def t06600 : Card gx false := ⟨Group096.side06600,Group096.side06600_sound⟩
def t06601 : Card gx false := ⟨Group096.side06601,Group096.side06601_sound⟩
def t06602 : Card gx false := ⟨Group096.side06602,Group096.side06602_sound⟩
def t06603 : Card gx false := ⟨Group096.side06603,Group096.side06603_sound⟩
def t06604 : Card gx false := ⟨Group096.side06604,Group096.side06604_sound⟩
def t06605 : Card gx false := ⟨Group096.side06605,Group096.side06605_sound⟩
def t06606 : Card gx false := ⟨Group096.side06606,Group096.side06606_sound⟩
def t06607 : Card gx false := ⟨Group096.side06607,Group096.side06607_sound⟩
def t06608 : Card gx false := ⟨Group096.side06608,Group096.side06608_sound⟩
def t06609 : Card gx false := ⟨Group096.side06609,Group096.side06609_sound⟩
def t06610 : Card gx false := ⟨Group096.side06610,Group096.side06610_sound⟩
def t06611 : Card gx false := ⟨Group096.side06611,Group096.side06611_sound⟩
def t06612 : Card gx false := ⟨Group096.side06612,Group096.side06612_sound⟩
def t06613 : Card gx false := ⟨Group096.side06613,Group096.side06613_sound⟩
def t06614 : Card gx false := ⟨Group096.side06614,Group096.side06614_sound⟩
def t06615 : Card gx false := ⟨Group096.side06615,Group096.side06615_sound⟩
def t06616 : Card gx false := ⟨Group096.side06616,Group096.side06616_sound⟩
def t06617 : Card gx false := ⟨Group096.side06617,Group096.side06617_sound⟩
def t06618 : Card gx false := ⟨Group096.side06618,Group096.side06618_sound⟩
def t06619 : Card gx false := ⟨Group096.side06619,Group096.side06619_sound⟩
def t06620 : Card gx false := ⟨Group096.side06620,Group096.side06620_sound⟩
def t06621 : Card gx false := ⟨Group096.side06621,Group096.side06621_sound⟩
def t06622 : Card gx false := ⟨Group096.side06622,Group096.side06622_sound⟩
def t06623 : Card gx false := ⟨Group096.side06623,Group096.side06623_sound⟩
def t06624 : Card gx false := ⟨Group096.side06624,Group096.side06624_sound⟩
def t06625 : Card gx false := ⟨Group096.side06625,Group096.side06625_sound⟩
def t06626 : Card gx false := ⟨Group096.side06626,Group096.side06626_sound⟩
def t06627 : Card gx false := ⟨Group096.side06627,Group096.side06627_sound⟩
def t06628 : Card gx false := ⟨Group096.side06628,Group096.side06628_sound⟩
def t06629 : Card gx false := ⟨Group096.side06629,Group096.side06629_sound⟩
def t06630 : Card gx false := ⟨Group096.side06630,Group096.side06630_sound⟩
def t06631 : Card gx false := ⟨Group096.side06631,Group096.side06631_sound⟩
def t06632 : Card gx false := ⟨Group096.side06632,Group096.side06632_sound⟩
def t06633 : Card gx false := ⟨Group096.side06633,Group096.side06633_sound⟩
def t06634 : Card gx false := ⟨Group096.side06634,Group096.side06634_sound⟩
def t06635 : Card gx false := ⟨Group096.side06635,Group096.side06635_sound⟩
def t06636 : Card gx false := ⟨Group096.side06636,Group096.side06636_sound⟩
def t06637 : Card gx false := ⟨Group096.side06637,Group096.side06637_sound⟩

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
(.stop 63 t06181 t06182)
(.stop 63 t06183 t06182))
(.right true 23203125000000000000000000
(.stop 63 t06184 t06185)
(.stop 95 t06184 t06186)))
(.right true 6875000000000000000000000
(.left true 9765625000000000000000000
(.stop 63 t06181 t06187)
(.stop 63 t06183 t06187))
(.right true 23203125000000000000000000
(.left true 9765625000000000000000000
(.stop 63 t06181 t06188)
(.stop 63 t06183 t06188))
(.left true 9765625000000000000000000
(.stop 63 t06181 t06189)
(.stop 95 t06183 t06189)))))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 9765625000000000000000000
(.stop 63 t06190 t06182)
(.left false 187500000000000000000000000
(.stop 63 t06191 t06182)
(.stop 63 t06192 t06182)))
(.left true 9765625000000000000000000
(.stop 95 t06190 t06193)
(.left false 187500000000000000000000000
(.right true 23203125000000000000000000
(.stop 63 t06191 t06185)
(.stop 63 t06191 t06186))
(.right true 23203125000000000000000000
(.stop 63 t06192 t06185)
(.stop 63 t06192 t06186)))))
(.right true 6875000000000000000000000
(.left true 9765625000000000000000000
(.stop 63 t06190 t06187)
(.stop 63 t06194 t06187))
(.left true 9765625000000000000000000
(.right true 23203125000000000000000000
(.stop 63 t06190 t06188)
(.stop 63 t06190 t06189))
(.right true 23203125000000000000000000
(.left false 187500000000000000000000000
(.stop 63 t06191 t06188)
(.stop 63 t06192 t06188))
(.left false 187500000000000000000000000
(.stop 95 t06191 t06189)
(.stop 95 t06192 t06189)))))))
(.left false 125000000000000000000000000
(.right false 249000000000000000000000000
(.left true 9765625000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t06181 t06195)
(.right true 23203125000000000000000000
(.stop 63 t06181 t06196)
(.stop 63 t06181 t06197)))
(.left false 62500000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t06198 t06195)
(.left true 32958984375000000000000000
(.stop 95 t06199 t06200)
(.stop 95 t06201 t06200)))
(.left true 32958984375000000000000000
(.right true 6875000000000000000000000
(.stop 63 t06202 t06195)
(.stop 95 t06202 t06200))
(.stop 95 t06203 t06204))))
(.left true 9765625000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t06181 t06205)
(.stop 95 t06181 t06206))
(.left false 62500000000000000000000000
(.left true 32958984375000000000000000
(.stop 95 t06199 t06207)
(.stop 95 t06201 t06207))
(.left true 32958984375000000000000000
(.stop 95 t06202 t06207)
(.stop 95 t06203 t06207)))))
(.right false 249000000000000000000000000
(.left true 9765625000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t06190 t06195)
(.stop 95 t06190 t06200))
(.left false 187500000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t06191 t06195)
(.left true 32958984375000000000000000
(.stop 95 t06208 t06200)
(.stop 95 t06209 t06200)))
(.right true 6875000000000000000000000
(.stop 63 t06192 t06195)
(.right true 23203125000000000000000000
(.stop 63 t06192 t06196)
(.stop 95 t06192 t06197)))))
(.left true 9765625000000000000000000
(.stop 95 t06190 t06207)
(.left false 187500000000000000000000000
(.left true 32958984375000000000000000
(.stop 95 t06208 t06207)
(.stop 95 t06209 t06207))
(.left true 32958984375000000000000000
(.stop 95 t06210 t06207)
(.stop 95 t06211 t06207)))))))
(.left true 263671875000000000000000000
(.left false 125000000000000000000000000
(.right false 166000000000000000000000000
(.left true 152587890625000000000000000
(.stop 95 t06212 t06213)
(.stop 63 t06214 t06213))
(.left true 152587890625000000000000000
(.stop 95 t06212 t06215)
(.stop 63 t06214 t06215)))
(.right false 166000000000000000000000000
(.left true 152587890625000000000000000
(.right false 83000000000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t06216 t06217)
(.stop 95 t06218 t06217))
(.left false 187500000000000000000000000
(.stop 95 t06216 t06219)
(.stop 95 t06218 t06219)))
(.left false 187500000000000000000000000
(.stop 63 t06220 t06213)
(.stop 95 t06221 t06213)))
(.left true 152587890625000000000000000
(.right false 249000000000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t06216 t06204)
(.stop 95 t06218 t06204))
(.stop 95 t06222 t06207))
(.left false 187500000000000000000000000
(.stop 63 t06220 t06215)
(.stop 95 t06221 t06215)))))
(.left false 125000000000000000000000000
(.left true 418701171875000000000000000
(.stop 63 t06223 t06224)
(.stop 63 t06225 t06224))
(.left true 418701171875000000000000000
(.right false 166000000000000000000000000
(.stop 95 t06226 t06213)
(.stop 95 t06226 t06215))
(.left false 187500000000000000000000000
(.stop 63 t06227 t06224)
(.stop 63 t06228 t06224))))))
(.left true 78125000000000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.left false 375000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t06229 t06182)
(.right true 23203125000000000000000000
(.stop 95 t06229 t06185)
(.stop 95 t06229 t06186)))
(.right true 6875000000000000000000000
(.stop 63 t06230 t06182)
(.right true 23203125000000000000000000
(.stop 63 t06230 t06185)
(.stop 95 t06230 t06186))))
(.left false 375000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t06229 t06187)
(.right true 23203125000000000000000000
(.left true 9765625000000000000000000
(.stop 63 t06231 t06188)
(.stop 63 t06232 t06188))
(.stop 95 t06229 t06189)))
(.right true 6875000000000000000000000
(.stop 63 t06230 t06187)
(.right true 23203125000000000000000000
(.stop 63 t06230 t06188)
(.stop 95 t06230 t06189)))))
(.right false 249000000000000000000000000
(.left false 375000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t06229 t06195)
(.right true 23203125000000000000000000
(.stop 95 t06229 t06196)
(.left true 9765625000000000000000000
(.stop 63 t06231 t06197)
(.stop 95 t06232 t06197))))
(.right true 6875000000000000000000000
(.stop 63 t06230 t06195)
(.right true 23203125000000000000000000
(.stop 95 t06230 t06196)
(.stop 95 t06230 t06197))))
(.left false 375000000000000000000000000
(.left true 9765625000000000000000000
(.stop 95 t06231 t06207)
(.right true 6875000000000000000000000
(.stop 63 t06232 t06205)
(.left true 32958984375000000000000000
(.stop 95 t06233 t06206)
(.stop 95 t06234 t06206))))
(.right true 6875000000000000000000000
(.stop 63 t06230 t06205)
(.right true 23203125000000000000000000
(.stop 95 t06230 t06235)
(.stop 95 t06230 t06236))))))
(.left true 263671875000000000000000000
(.left false 375000000000000000000000000
(.right false 166000000000000000000000000
(.left true 152587890625000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t06237 t06182)
(.stop 95 t06237 t06193))
(.right true 6875000000000000000000000
(.stop 63 t06237 t06187)
(.right true 23203125000000000000000000
(.stop 63 t06237 t06188)
(.stop 63 t06237 t06189))))
(.right false 83000000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t06238 t06217)
(.stop 95 t06239 t06217))
(.left false 312500000000000000000000000
(.stop 95 t06238 t06219)
(.stop 95 t06239 t06219))))
(.left true 152587890625000000000000000
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t06237 t06195)
(.left false 312500000000000000000000000
(.stop 95 t06240 t06200)
(.stop 95 t06241 t06200)))
(.left false 312500000000000000000000000
(.stop 95 t06240 t06207)
(.stop 95 t06241 t06207)))
(.right false 249000000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t06238 t06204)
(.stop 95 t06239 t06204))
(.left false 312500000000000000000000000
(.stop 95 t06238 t06207)
(.stop 95 t06239 t06207)))))
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.left true 152587890625000000000000000
(.right true 6875000000000000000000000
(.stop 63 t06242 t06182)
(.stop 95 t06242 t06193))
(.right true 6875000000000000000000000
(.stop 63 t06243 t06182)
(.right true 23203125000000000000000000
(.stop 63 t06243 t06185)
(.stop 95 t06243 t06186))))
(.left true 152587890625000000000000000
(.right true 6875000000000000000000000
(.stop 63 t06242 t06187)
(.right true 23203125000000000000000000
(.stop 63 t06242 t06188)
(.stop 95 t06242 t06189)))
(.right true 6875000000000000000000000
(.stop 63 t06243 t06187)
(.right true 23203125000000000000000000
(.stop 95 t06243 t06188)
(.stop 95 t06243 t06189)))))
(.right false 249000000000000000000000000
(.left true 152587890625000000000000000
(.right true 6875000000000000000000000
(.stop 63 t06242 t06195)
(.right true 23203125000000000000000000
(.stop 63 t06242 t06196)
(.stop 95 t06242 t06197)))
(.right true 6875000000000000000000000
(.stop 63 t06243 t06195)
(.right true 23203125000000000000000000
(.stop 95 t06243 t06196)
(.stop 95 t06243 t06197))))
(.left true 152587890625000000000000000
(.right true 6875000000000000000000000
(.stop 63 t06242 t06205)
(.stop 95 t06242 t06206))
(.left true 203094482421875000000000000
(.stop 95 t06244 t06207)
(.stop 95 t06245 t06207))))))
(.left false 375000000000000000000000000
(.left true 418701171875000000000000000
(.right false 166000000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t06246 t06213)
(.stop 95 t06247 t06213))
(.left false 312500000000000000000000000
(.stop 95 t06246 t06215)
(.right false 249000000000000000000000000
(.stop 95 t06247 t06204)
(.stop 95 t06247 t06207))))
(.left false 312500000000000000000000000
(.right false 166000000000000000000000000
(.stop 63 t06248 t06213)
(.stop 63 t06248 t06215))
(.right false 166000000000000000000000000
(.stop 95 t06249 t06213)
(.left true 514984130859375000000000000
(.stop 63 t06250 t06215)
(.stop 63 t06251 t06215)))))
(.left true 418701171875000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.left false 437500000000000000000000000
(.left true 335235595703125000000000000
(.stop 63 t06252 t06217)
(.stop 63 t06253 t06217))
(.right true 6875000000000000000000000
(.stop 63 t06254 t06182)
(.stop 95 t06254 t06193)))
(.left false 437500000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t06255 t06187)
(.stop 95 t06255 t06256))
(.right true 6875000000000000000000000
(.stop 63 t06254 t06187)
(.right true 23203125000000000000000000
(.stop 95 t06254 t06188)
(.stop 95 t06254 t06189)))))
(.right false 249000000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t06255 t06204)
(.left true 335235595703125000000000000
(.stop 95 t06257 t06204)
(.stop 95 t06258 t06204)))
(.left false 437500000000000000000000000
(.stop 95 t06255 t06207)
(.stop 95 t06254 t06207))))
(.right false 166000000000000000000000000
(.left false 437500000000000000000000000
(.left true 514984130859375000000000000
(.stop 63 t06259 t06213)
(.stop 63 t06260 t06213))
(.left true 514984130859375000000000000
(.stop 95 t06261 t06213)
(.stop 95 t06262 t06213)))
(.left false 437500000000000000000000000
(.left true 514984130859375000000000000
(.stop 95 t06259 t06215)
(.stop 63 t06260 t06215))
(.left true 514984130859375000000000000
(.stop 95 t06261 t06215)
(.stop 95 t06262 t06215)))))))))
(.left true 2109375000000000000000000000
(.left false 250000000000000000000000000
(.left true 1220703125000000000000000000
(.left false 125000000000000000000000000
(.left true 889892578125000000000000000
(.stop 47 t06263 t06224)
(.stop 47 t06264 t06224))
(.left true 889892578125000000000000000
(.stop 63 t06265 t06224)
(.stop 47 t06266 t06224)))
(.left true 1624755859375000000000000000
(.left false 125000000000000000000000000
(.stop 47 t06267 t06224)
(.stop 47 t06268 t06224))
(.stop 47 t06269 t06224)))
(.left true 1220703125000000000000000000
(.left false 375000000000000000000000000
(.left true 889892578125000000000000000
(.left false 312500000000000000000000000
(.stop 63 t06270 t06224)
(.stop 95 t06271 t06224))
(.left true 1046600341796875000000000000
(.stop 47 t06272 t06224)
(.stop 47 t06273 t06224)))
(.left true 889892578125000000000000000
(.left false 437500000000000000000000000
(.left true 749664306640625000000000000
(.stop 95 t06274 t06224)
(.stop 63 t06275 t06224))
(.right false 166000000000000000000000000
(.left true 749664306640625000000000000
(.stop 95 t06276 t06213)
(.stop 63 t06277 t06213))
(.left true 749664306640625000000000000
(.stop 95 t06276 t06215)
(.stop 63 t06277 t06215))))
(.left true 1046600341796875000000000000
(.left false 437500000000000000000000000
(.stop 47 t06278 t06224)
(.stop 63 t06279 t06224))
(.stop 95 t06280 t06224))))
(.left false 375000000000000000000000000
(.left true 1624755859375000000000000000
(.stop 47 t06281 t06224)
(.stop 31 t06282 t06224))
(.left true 1624755859375000000000000000
(.left true 1413116455078125000000000000
(.stop 47 t06283 t06224)
(.stop 47 t06284 t06224))
(.stop 31 t06285 t06224)))))
(.left true 3349609375000000000000000000
(.left false 250000000000000000000000000
(.left true 2681884765625000000000000000
(.stop 31 t06286 t06224)
(.stop 23 t06287 t06224))
(.left true 2681884765625000000000000000
(.left false 375000000000000000000000000
(.stop 23 t06288 t06224)
(.stop 23 t06289 t06224))
(.stop 23 t06290 t06224)))
(.left false 250000000000000000000000000
(.left true 4119873046875000000000000000
(.stop 23 t06291 t06224)
(.stop 15 t06292 t06224))
(.left true 4119873046875000000000000000
(.stop 23 t06293 t06224)
(.stop 15 t06294 t06224))))))
(.left true 625000000000000000000000000
(.left false 750000000000000000000000000
(.left true 78125000000000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t06295 t06182)
(.right true 23203125000000000000000000
(.stop 63 t06295 t06185)
(.stop 95 t06295 t06186)))
(.right true 6875000000000000000000000
(.stop 63 t06295 t06187)
(.right true 23203125000000000000000000
(.stop 95 t06295 t06188)
(.stop 95 t06295 t06189))))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t06295 t06195)
(.right true 23203125000000000000000000
(.stop 95 t06295 t06196)
(.stop 95 t06295 t06197)))
(.right true 6875000000000000000000000
(.stop 63 t06295 t06205)
(.right true 23203125000000000000000000
(.stop 95 t06295 t06235)
(.stop 95 t06295 t06236)))))
(.left true 263671875000000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.left false 625000000000000000000000000
(.right true 6875000000000000000000000
(.left true 152587890625000000000000000
(.stop 63 t06296 t06182)
(.stop 95 t06297 t06182))
(.left true 152587890625000000000000000
(.stop 95 t06296 t06193)
(.right true 23203125000000000000000000
(.stop 95 t06297 t06185)
(.stop 95 t06297 t06186))))
(.right true 6875000000000000000000000
(.left true 152587890625000000000000000
(.stop 63 t06298 t06182)
(.stop 95 t06299 t06182))
(.right true 23203125000000000000000000
(.left true 152587890625000000000000000
(.stop 63 t06298 t06185)
(.stop 95 t06299 t06185))
(.stop 95 t06300 t06186))))
(.left false 625000000000000000000000000
(.right true 6875000000000000000000000
(.left true 152587890625000000000000000
(.stop 63 t06296 t06187)
(.stop 95 t06297 t06187))
(.right true 23203125000000000000000000
(.left true 152587890625000000000000000
(.stop 63 t06296 t06188)
(.stop 95 t06297 t06188))
(.left true 152587890625000000000000000
(.stop 95 t06296 t06189)
(.stop 95 t06297 t06189))))
(.right true 6875000000000000000000000
(.left true 152587890625000000000000000
(.stop 63 t06298 t06187)
(.stop 95 t06299 t06187))
(.right true 23203125000000000000000000
(.left true 152587890625000000000000000
(.stop 63 t06298 t06188)
(.stop 95 t06299 t06188))
(.right false 124500000000000000000000000
(.stop 95 t06300 t06301)
(.stop 95 t06300 t06302))))))
(.right false 249000000000000000000000000
(.left false 625000000000000000000000000
(.left true 152587890625000000000000000
(.right true 6875000000000000000000000
(.stop 63 t06296 t06195)
(.right true 23203125000000000000000000
(.stop 63 t06296 t06196)
(.stop 95 t06296 t06197)))
(.right true 6875000000000000000000000
(.stop 95 t06297 t06195)
(.right true 23203125000000000000000000
(.stop 95 t06297 t06196)
(.stop 95 t06297 t06197))))
(.right true 6875000000000000000000000
(.stop 95 t06300 t06195)
(.left true 152587890625000000000000000
(.stop 95 t06298 t06200)
(.right true 23203125000000000000000000
(.stop 95 t06299 t06196)
(.stop 95 t06299 t06197)))))
(.left false 625000000000000000000000000
(.left true 152587890625000000000000000
(.stop 95 t06296 t06207)
(.right true 6875000000000000000000000
(.stop 95 t06297 t06205)
(.right true 23203125000000000000000000
(.stop 95 t06297 t06235)
(.stop 95 t06297 t06236))))
(.left true 152587890625000000000000000
(.stop 95 t06298 t06207)
(.right true 6875000000000000000000000
(.stop 95 t06299 t06205)
(.stop 95 t06299 t06206))))))
(.left false 625000000000000000000000000
(.right false 166000000000000000000000000
(.left true 418701171875000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t06303 t06182)
(.right true 23203125000000000000000000
(.stop 95 t06303 t06185)
(.stop 95 t06303 t06186)))
(.right true 6875000000000000000000000
(.stop 95 t06303 t06187)
(.right true 23203125000000000000000000
(.stop 95 t06303 t06188)
(.left true 335235595703125000000000000
(.stop 95 t06304 t06189)
(.stop 95 t06305 t06189)))))
(.right false 83000000000000000000000000
(.left true 514984130859375000000000000
(.right true 6875000000000000000000000
(.stop 95 t06306 t06182)
(.left false 562500000000000000000000000
(.stop 95 t06307 t06193)
(.stop 95 t06308 t06193)))
(.left false 562500000000000000000000000
(.stop 95 t06309 t06217)
(.right true 6875000000000000000000000
(.stop 95 t06310 t06182)
(.stop 95 t06310 t06193))))
(.left true 514984130859375000000000000
(.right true 6875000000000000000000000
(.stop 95 t06306 t06187)
(.right true 23203125000000000000000000
(.stop 95 t06306 t06188)
(.stop 95 t06306 t06189)))
(.left false 562500000000000000000000000
(.stop 95 t06309 t06219)
(.right true 6875000000000000000000000
(.stop 95 t06310 t06187)
(.stop 127 t06310 t06256))))))
(.left true 418701171875000000000000000
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t06303 t06195)
(.left true 335235595703125000000000000
(.stop 95 t06304 t06200)
(.stop 95 t06305 t06200)))
(.left true 335235595703125000000000000
(.stop 95 t06304 t06207)
(.stop 95 t06305 t06207)))
(.right false 249000000000000000000000000
(.left true 514984130859375000000000000
(.left false 562500000000000000000000000
(.stop 95 t06307 t06204)
(.stop 95 t06308 t06204))
(.left false 562500000000000000000000000
(.stop 95 t06309 t06204)
(.right true 6875000000000000000000000
(.stop 95 t06310 t06195)
(.stop 127 t06310 t06200))))
(.left true 514984130859375000000000000
(.left false 562500000000000000000000000
(.stop 95 t06307 t06207)
(.stop 95 t06308 t06207))
(.left false 562500000000000000000000000
(.stop 95 t06309 t06207)
(.stop 127 t06310 t06207))))))
(.right false 166000000000000000000000000
(.left true 418701171875000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t06311 t06182)
(.right true 23203125000000000000000000
(.stop 95 t06311 t06185)
(.stop 95 t06311 t06186)))
(.right true 6875000000000000000000000
(.stop 95 t06311 t06187)
(.right true 23203125000000000000000000
(.left true 335235595703125000000000000
(.stop 95 t06312 t06188)
(.stop 95 t06313 t06188))
(.right false 124500000000000000000000000
(.stop 95 t06311 t06301)
(.stop 127 t06311 t06302)))))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 514984130859375000000000000
(.stop 95 t06314 t06182)
(.stop 127 t06315 t06182))
(.left true 514984130859375000000000000
(.right true 23203125000000000000000000
(.stop 95 t06314 t06185)
(.stop 95 t06314 t06186))
(.right true 23203125000000000000000000
(.stop 127 t06315 t06185)
(.stop 127 t06315 t06186))))
(.right true 6875000000000000000000000
(.left true 514984130859375000000000000
(.stop 95 t06314 t06187)
(.stop 127 t06315 t06187))
(.left true 514984130859375000000000000
(.right true 23203125000000000000000000
(.stop 95 t06314 t06188)
(.stop 95 t06314 t06189))
(.right true 23203125000000000000000000
(.stop 127 t06315 t06188)
(.left false 687500000000000000000000000
(.stop 95 t06316 t06189)
(.stop 127 t06317 t06189)))))))
(.left true 418701171875000000000000000
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t06311 t06195)
(.right true 23203125000000000000000000
(.stop 95 t06311 t06196)
(.left true 335235595703125000000000000
(.stop 95 t06312 t06197)
(.stop 95 t06313 t06197))))
(.left true 335235595703125000000000000
(.stop 95 t06312 t06207)
(.right true 6875000000000000000000000
(.stop 95 t06313 t06205)
(.stop 127 t06313 t06206))))
(.right false 249000000000000000000000000
(.left true 514984130859375000000000000
(.right true 6875000000000000000000000
(.stop 95 t06314 t06195)
(.right true 23203125000000000000000000
(.stop 95 t06314 t06196)
(.stop 127 t06314 t06197)))
(.right true 6875000000000000000000000
(.stop 127 t06315 t06195)
(.left false 687500000000000000000000000
(.right true 23203125000000000000000000
(.stop 95 t06316 t06196)
(.stop 95 t06316 t06197))
(.right true 23203125000000000000000000
(.stop 95 t06317 t06196)
(.stop 127 t06317 t06197)))))
(.left true 514984130859375000000000000
(.right true 6875000000000000000000000
(.stop 95 t06314 t06205)
(.left false 687500000000000000000000000
(.stop 95 t06318 t06206)
(.stop 127 t06319 t06206)))
(.left false 687500000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t06316 t06205)
(.stop 127 t06316 t06206))
(.right true 6875000000000000000000000
(.stop 95 t06317 t06205)
(.right true 23203125000000000000000000
(.stop 95 t06317 t06235)
(.stop 127 t06317 t06236)))))))))))
(.left true 78125000000000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t06320 t06182)
(.stop 95 t06320 t06193))
(.right true 6875000000000000000000000
(.stop 63 t06320 t06187)
(.right true 23203125000000000000000000
(.stop 63 t06320 t06188)
(.stop 95 t06320 t06189))))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t06320 t06195)
(.right true 23203125000000000000000000
(.stop 63 t06320 t06196)
(.stop 95 t06320 t06197)))
(.right true 6875000000000000000000000
(.stop 63 t06320 t06205)
(.stop 95 t06320 t06206))))
(.left true 263671875000000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 152587890625000000000000000
(.stop 63 t06321 t06182)
(.stop 95 t06322 t06182))
(.right true 23203125000000000000000000
(.left true 152587890625000000000000000
(.stop 95 t06321 t06185)
(.stop 95 t06322 t06185))
(.left false 875000000000000000000000000
(.stop 95 t06323 t06186)
(.stop 95 t06324 t06186))))
(.right true 6875000000000000000000000
(.left true 152587890625000000000000000
(.stop 63 t06321 t06187)
(.stop 95 t06322 t06187))
(.right true 23203125000000000000000000
(.left true 152587890625000000000000000
(.stop 95 t06321 t06188)
(.stop 95 t06322 t06188))
(.right false 124500000000000000000000000
(.left true 152587890625000000000000000
(.stop 95 t06321 t06301)
(.stop 95 t06322 t06301))
(.left true 152587890625000000000000000
(.stop 95 t06321 t06302)
(.stop 95 t06322 t06302))))))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.left true 152587890625000000000000000
(.stop 63 t06321 t06195)
(.stop 95 t06322 t06195))
(.right true 23203125000000000000000000
(.left true 152587890625000000000000000
(.stop 95 t06321 t06196)
(.stop 95 t06322 t06196))
(.left true 152587890625000000000000000
(.stop 95 t06321 t06197)
(.left false 875000000000000000000000000
(.stop 95 t06325 t06197)
(.stop 95 t06326 t06197)))))
(.left true 152587890625000000000000000
(.right true 6875000000000000000000000
(.stop 63 t06321 t06205)
(.stop 95 t06321 t06206))
(.right true 6875000000000000000000000
(.stop 95 t06322 t06205)
(.right true 23203125000000000000000000
(.stop 95 t06322 t06235)
(.stop 127 t06322 t06236))))))
(.right false 166000000000000000000000000
(.left true 418701171875000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t06327 t06182)
(.stop 95 t06328 t06182))
(.left false 875000000000000000000000000
(.right true 23203125000000000000000000
(.stop 95 t06327 t06185)
(.stop 95 t06327 t06186))
(.right true 23203125000000000000000000
(.stop 95 t06328 t06185)
(.stop 95 t06328 t06186))))
(.right true 6875000000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t06327 t06187)
(.stop 95 t06328 t06187))
(.left false 875000000000000000000000000
(.right true 23203125000000000000000000
(.right false 124500000000000000000000000
(.stop 95 t06327 t06329)
(.stop 95 t06327 t06330))
(.right false 124500000000000000000000000
(.stop 95 t06327 t06301)
(.stop 95 t06327 t06302)))
(.right true 23203125000000000000000000
(.right false 124500000000000000000000000
(.stop 95 t06328 t06329)
(.stop 95 t06328 t06330))
(.right false 124500000000000000000000000
(.stop 95 t06328 t06301)
(.stop 95 t06328 t06302))))))
(.left false 875000000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 514984130859375000000000000
(.stop 95 t06331 t06182)
(.stop 159 t06332 t06182))
(.right true 23203125000000000000000000
(.left true 514984130859375000000000000
(.stop 95 t06331 t06185)
(.stop 127 t06332 t06185))
(.left true 514984130859375000000000000
(.stop 95 t06331 t06186)
(.left false 812500000000000000000000000
(.stop 95 t06333 t06186)
(.stop 127 t06334 t06186)))))
(.right true 6875000000000000000000000
(.left true 514984130859375000000000000
(.stop 95 t06331 t06187)
(.stop 159 t06332 t06187))
(.right true 23203125000000000000000000
(.left true 514984130859375000000000000
(.stop 95 t06331 t06188)
(.right false 124500000000000000000000000
(.stop 127 t06332 t06329)
(.stop 159 t06332 t06330)))
(.left true 514984130859375000000000000
(.stop 127 t06331 t06189)
(.right false 124500000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t06333 t06301)
(.stop 127 t06334 t06301))
(.left false 812500000000000000000000000
(.stop 127 t06333 t06302)
(.stop 127 t06334 t06302)))))))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 514984130859375000000000000
(.stop 95 t06335 t06182)
(.left false 937500000000000000000000000
(.stop 127 t06336 t06182)
(.stop 127 t06337 t06182)))
(.right true 23203125000000000000000000
(.left true 514984130859375000000000000
(.stop 95 t06335 t06185)
(.right false 41500000000000000000000000
(.stop 127 t06338 t06339)
(.stop 159 t06338 t06340)))
(.left true 514984130859375000000000000
(.stop 95 t06335 t06186)
(.left false 937500000000000000000000000
(.stop 127 t06336 t06186)
(.stop 127 t06337 t06186)))))
(.right true 6875000000000000000000000
(.left true 514984130859375000000000000
(.stop 95 t06335 t06187)
(.stop 159 t06338 t06187))
(.right true 23203125000000000000000000
(.left true 514984130859375000000000000
(.stop 95 t06335 t06188)
(.right false 124500000000000000000000000
(.stop 159 t06338 t06329)
(.stop 159 t06338 t06330)))
(.right false 124500000000000000000000000
(.left true 514984130859375000000000000
(.stop 95 t06335 t06301)
(.left false 937500000000000000000000000
(.stop 127 t06336 t06301)
(.stop 127 t06337 t06301)))
(.left true 514984130859375000000000000
(.stop 95 t06335 t06302)
(.left false 937500000000000000000000000
(.stop 127 t06336 t06302)
(.stop 127 t06337 t06302)))))))))
(.left true 418701171875000000000000000
(.right false 249000000000000000000000000
(.left false 875000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t06327 t06195)
(.right true 23203125000000000000000000
(.stop 95 t06327 t06196)
(.left true 335235595703125000000000000
(.stop 95 t06341 t06197)
(.stop 95 t06342 t06197))))
(.right true 6875000000000000000000000
(.stop 95 t06328 t06195)
(.right true 23203125000000000000000000
(.stop 95 t06328 t06196)
(.right false 207500000000000000000000000
(.stop 95 t06328 t06343)
(.stop 95 t06328 t06344)))))
(.left false 875000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t06327 t06205)
(.left true 335235595703125000000000000
(.stop 95 t06341 t06206)
(.stop 127 t06342 t06206)))
(.right true 6875000000000000000000000
(.stop 95 t06328 t06205)
(.right true 23203125000000000000000000
(.stop 95 t06328 t06235)
(.stop 127 t06328 t06236)))))
(.left false 875000000000000000000000000
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.left true 514984130859375000000000000
(.stop 95 t06331 t06195)
(.stop 159 t06332 t06195))
(.left true 514984130859375000000000000
(.right true 23203125000000000000000000
(.stop 95 t06331 t06196)
(.stop 127 t06331 t06197))
(.right true 23203125000000000000000000
(.stop 159 t06332 t06196)
(.left false 812500000000000000000000000
(.stop 127 t06333 t06197)
(.stop 159 t06334 t06197)))))
(.left true 514984130859375000000000000
(.right true 6875000000000000000000000
(.stop 95 t06331 t06205)
(.right true 23203125000000000000000000
(.stop 95 t06331 t06235)
(.stop 127 t06331 t06236)))
(.right true 6875000000000000000000000
(.stop 127 t06332 t06205)
(.right true 23203125000000000000000000
(.stop 159 t06332 t06235)
(.left false 812500000000000000000000000
(.stop 127 t06333 t06236)
(.stop 127 t06334 t06236))))))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.left true 514984130859375000000000000
(.stop 95 t06335 t06195)
(.stop 159 t06338 t06195))
(.right true 23203125000000000000000000
(.left true 514984130859375000000000000
(.stop 95 t06335 t06196)
(.stop 191 t06338 t06196))
(.left true 514984130859375000000000000
(.stop 127 t06335 t06197)
(.right false 207500000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t06336 t06343)
(.stop 127 t06337 t06343))
(.left false 937500000000000000000000000
(.stop 127 t06336 t06344)
(.stop 127 t06337 t06344))))))
(.left true 514984130859375000000000000
(.right true 6875000000000000000000000
(.stop 95 t06335 t06205)
(.right true 23203125000000000000000000
(.stop 95 t06335 t06235)
(.stop 127 t06335 t06236)))
(.right true 6875000000000000000000000
(.stop 159 t06338 t06205)
(.right true 23203125000000000000000000
(.stop 159 t06338 t06235)
(.left false 937500000000000000000000000
(.stop 127 t06336 t06236)
(.stop 127 t06337 t06236))))))))))))
(.left false 750000000000000000000000000
(.left true 2109375000000000000000000000
(.left true 1220703125000000000000000000
(.left false 625000000000000000000000000
(.left true 889892578125000000000000000
(.right false 166000000000000000000000000
(.left true 749664306640625000000000000
(.left false 562500000000000000000000000
(.right false 83000000000000000000000000
(.stop 95 t06345 t06217)
(.stop 95 t06345 t06219))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t06346 t06182)
(.stop 127 t06346 t06193))
(.right true 6875000000000000000000000
(.stop 95 t06346 t06187)
(.right true 23203125000000000000000000
(.stop 95 t06346 t06188)
(.stop 95 t06346 t06189)))))
(.left false 562500000000000000000000000
(.stop 95 t06347 t06213)
(.right false 83000000000000000000000000
(.stop 95 t06348 t06217)
(.right true 6875000000000000000000000
(.stop 95 t06348 t06187)
(.stop 95 t06348 t06256)))))
(.left true 749664306640625000000000000
(.left false 562500000000000000000000000
(.right false 249000000000000000000000000
(.stop 95 t06345 t06204)
(.stop 95 t06345 t06207))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t06346 t06195)
(.stop 159 t06346 t06200))
(.left true 685443878173828125000000000
(.stop 95 t06349 t06207)
(.stop 95 t06350 t06207))))
(.left false 562500000000000000000000000
(.stop 127 t06347 t06215)
(.right false 249000000000000000000000000
(.stop 127 t06348 t06204)
(.stop 127 t06348 t06207)))))
(.left true 1046600341796875000000000000
(.left false 562500000000000000000000000
(.right false 166000000000000000000000000
(.stop 63 t06351 t06213)
(.stop 63 t06351 t06215))
(.right false 166000000000000000000000000
(.stop 95 t06352 t06213)
(.right false 249000000000000000000000000
(.stop 95 t06352 t06204)
(.stop 95 t06352 t06207))))
(.left false 562500000000000000000000000
(.stop 63 t06353 t06224)
(.right false 166000000000000000000000000
(.stop 95 t06354 t06213)
(.stop 95 t06354 t06215)))))
(.left true 889892578125000000000000000
(.right false 166000000000000000000000000
(.left true 749664306640625000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t06355 t06182)
(.stop 127 t06356 t06182))
(.left false 687500000000000000000000000
(.right true 23203125000000000000000000
(.stop 95 t06355 t06185)
(.stop 95 t06355 t06186))
(.right true 23203125000000000000000000
(.stop 127 t06356 t06185)
(.stop 127 t06356 t06186))))
(.right true 6875000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t06355 t06187)
(.stop 127 t06356 t06187))
(.left false 687500000000000000000000000
(.right true 23203125000000000000000000
(.stop 95 t06355 t06188)
(.stop 127 t06355 t06189))
(.right true 23203125000000000000000000
(.stop 127 t06356 t06188)
(.right false 124500000000000000000000000
(.stop 127 t06356 t06301)
(.stop 127 t06356 t06302))))))
(.left false 687500000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t06357 t06182)
(.right true 23203125000000000000000000
(.stop 127 t06357 t06185)
(.stop 95 t06357 t06186)))
(.right true 6875000000000000000000000
(.stop 127 t06357 t06187)
(.right true 23203125000000000000000000
(.stop 127 t06357 t06188)
(.stop 127 t06357 t06189))))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 817775726318359375000000000
(.stop 127 t06358 t06182)
(.stop 127 t06359 t06182))
(.right true 23203125000000000000000000
(.left true 817775726318359375000000000
(.stop 95 t06358 t06185)
(.stop 127 t06359 t06185))
(.left true 817775726318359375000000000
(.stop 95 t06358 t06186)
(.stop 95 t06359 t06186))))
(.right true 6875000000000000000000000
(.left true 817775726318359375000000000
(.stop 127 t06358 t06187)
(.stop 127 t06359 t06187))
(.right true 23203125000000000000000000
(.left true 817775726318359375000000000
(.stop 127 t06358 t06188)
(.stop 127 t06359 t06188))
(.left true 817775726318359375000000000
(.stop 127 t06358 t06189)
(.stop 127 t06359 t06189)))))))
(.left true 749664306640625000000000000
(.right false 249000000000000000000000000
(.left false 687500000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t06355 t06195)
(.right true 23203125000000000000000000
(.stop 127 t06355 t06196)
(.stop 159 t06355 t06197)))
(.right true 6875000000000000000000000
(.stop 127 t06356 t06195)
(.right true 23203125000000000000000000
(.stop 127 t06356 t06196)
(.left true 685443878173828125000000000
(.stop 95 t06360 t06197)
(.stop 127 t06361 t06197)))))
(.left false 687500000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t06355 t06205)
(.left true 685443878173828125000000000
(.stop 127 t06362 t06206)
(.stop 127 t06363 t06206)))
(.right true 6875000000000000000000000
(.stop 127 t06356 t06205)
(.right true 23203125000000000000000000
(.stop 127 t06356 t06235)
(.left true 685443878173828125000000000
(.stop 127 t06360 t06236)
(.stop 127 t06361 t06236))))))
(.left false 687500000000000000000000000
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t06357 t06195)
(.left true 817775726318359375000000000
(.stop 127 t06364 t06200)
(.stop 127 t06365 t06200)))
(.left true 817775726318359375000000000
(.stop 159 t06364 t06207)
(.stop 127 t06365 t06207)))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 255 t06366 t06195)
(.right true 23203125000000000000000000
(.left true 817775726318359375000000000
(.stop 127 t06358 t06196)
(.stop 127 t06359 t06196))
(.left true 817775726318359375000000000
(.stop 159 t06358 t06197)
(.stop 159 t06359 t06197))))
(.left true 817775726318359375000000000
(.right true 6875000000000000000000000
(.stop 127 t06358 t06205)
(.right true 23203125000000000000000000
(.stop 127 t06358 t06235)
(.stop 159 t06358 t06236)))
(.right true 6875000000000000000000000
(.stop 127 t06359 t06205)
(.right true 23203125000000000000000000
(.stop 127 t06359 t06235)
(.stop 159 t06359 t06236))))))))
(.left true 1046600341796875000000000000
(.right false 166000000000000000000000000
(.left false 687500000000000000000000000
(.right false 83000000000000000000000000
(.left true 966129302978515625000000000
(.stop 127 t06367 t06217)
(.stop 95 t06368 t06217))
(.left true 966129302978515625000000000
(.stop 127 t06367 t06219)
(.stop 95 t06368 t06219)))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 966129302978515625000000000
(.stop 127 t06369 t06182)
(.stop 127 t06370 t06182))
(.left true 966129302978515625000000000
(.right true 23203125000000000000000000
(.stop 127 t06369 t06185)
(.stop 95 t06369 t06186))
(.right true 23203125000000000000000000
(.stop 127 t06370 t06185)
(.stop 95 t06370 t06186))))
(.right true 6875000000000000000000000
(.left true 966129302978515625000000000
(.stop 127 t06369 t06187)
(.stop 127 t06370 t06187))
(.left true 966129302978515625000000000
(.right true 23203125000000000000000000
(.stop 127 t06369 t06188)
(.stop 127 t06369 t06189))
(.right true 23203125000000000000000000
(.stop 127 t06370 t06188)
(.stop 95 t06370 t06189))))))
(.left false 687500000000000000000000000
(.right false 249000000000000000000000000
(.left true 966129302978515625000000000
(.stop 127 t06367 t06204)
(.stop 95 t06368 t06204))
(.left true 966129302978515625000000000
(.stop 127 t06367 t06207)
(.stop 95 t06368 t06207)))
(.right false 249000000000000000000000000
(.left true 966129302978515625000000000
(.right true 6875000000000000000000000
(.stop 127 t06369 t06195)
(.right true 23203125000000000000000000
(.stop 127 t06369 t06196)
(.stop 127 t06369 t06197)))
(.right true 6875000000000000000000000
(.stop 127 t06370 t06195)
(.right true 23203125000000000000000000
(.stop 127 t06370 t06196)
(.stop 127 t06370 t06197))))
(.left true 966129302978515625000000000
(.right true 6875000000000000000000000
(.stop 127 t06369 t06205)
(.stop 191 t06369 t06206))
(.left false 718750000000000000000000000
(.stop 95 t06371 t06207)
(.stop 127 t06372 t06207))))))
(.left false 687500000000000000000000000
(.right false 166000000000000000000000000
(.left true 1131420135498046875000000000
(.stop 95 t06373 t06213)
(.stop 95 t06374 t06213))
(.left true 1131420135498046875000000000
(.stop 159 t06373 t06215)
(.stop 95 t06374 t06215)))
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.left true 1131420135498046875000000000
(.right true 6875000000000000000000000
(.stop 127 t06375 t06182)
(.stop 127 t06375 t06193))
(.stop 127 t06376 t06217))
(.left true 1131420135498046875000000000
(.right true 6875000000000000000000000
(.stop 127 t06375 t06187)
(.right true 23203125000000000000000000
(.stop 127 t06375 t06188)
(.stop 95 t06375 t06189)))
(.right true 6875000000000000000000000
(.stop 95 t06376 t06187)
(.stop 95 t06376 t06256))))
(.right false 249000000000000000000000000
(.left true 1131420135498046875000000000
(.right true 6875000000000000000000000
(.stop 127 t06375 t06195)
(.stop 127 t06375 t06200))
(.stop 127 t06376 t06204))
(.left true 1131420135498046875000000000
(.stop 191 t06375 t06207)
(.stop 127 t06376 t06207))))))))
(.left false 625000000000000000000000000
(.left true 1624755859375000000000000000
(.left true 1413116455078125000000000000
(.left false 562500000000000000000000000
(.stop 47 t06377 t06224)
(.stop 63 t06378 t06224))
(.stop 47 t06379 t06224))
(.stop 47 t06380 t06224))
(.left true 1624755859375000000000000000
(.left true 1413116455078125000000000000
(.left false 687500000000000000000000000
(.right false 166000000000000000000000000
(.stop 63 t06381 t06213)
(.stop 63 t06381 t06215))
(.right false 166000000000000000000000000
(.left true 1314563751220703125000000000
(.stop 95 t06382 t06213)
(.stop 63 t06383 t06213))
(.left true 1314563751220703125000000000
(.stop 95 t06382 t06215)
(.stop 63 t06383 t06215))))
(.left false 687500000000000000000000000
(.stop 47 t06384 t06224)
(.stop 47 t06385 t06224)))
(.left true 1856536865234375000000000000
(.stop 47 t06386 t06224)
(.stop 31 t06387 t06224)))))
(.left true 3349609375000000000000000000
(.left false 625000000000000000000000000
(.left true 2681884765625000000000000000
(.stop 23 t06388 t06224)
(.stop 23 t06389 t06224))
(.left true 2681884765625000000000000000
(.stop 31 t06390 t06224)
(.stop 23 t06391 t06224)))
(.left false 625000000000000000000000000
(.left true 4119873046875000000000000000
(.stop 15 t06392 t06224)
(.stop 15 t06393 t06224))
(.left true 4119873046875000000000000000
(.stop 15 t06394 t06224)
(.stop 15 t06395 t06224)))))
(.left true 2109375000000000000000000000
(.left true 1220703125000000000000000000
(.left false 875000000000000000000000000
(.left true 889892578125000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.left true 749664306640625000000000000
(.right true 6875000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t06396 t06182)
(.stop 159 t06397 t06182))
(.right true 23203125000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t06396 t06185)
(.stop 159 t06397 t06185))
(.left false 812500000000000000000000000
(.stop 191 t06396 t06186)
(.right false 41500000000000000000000000
(.stop 127 t06397 t06398)
(.stop 159 t06397 t06399)))))
(.right true 6875000000000000000000000
(.left false 812500000000000000000000000
(.left true 817775726318359375000000000
(.stop 127 t06400 t06182)
(.stop 159 t06401 t06182))
(.left true 817775726318359375000000000
(.stop 159 t06402 t06182)
(.stop 191 t06403 t06182)))
(.left false 812500000000000000000000000
(.right true 23203125000000000000000000
(.left true 817775726318359375000000000
(.stop 127 t06400 t06185)
(.stop 159 t06401 t06185))
(.left true 817775726318359375000000000
(.stop 127 t06400 t06186)
(.stop 127 t06401 t06186)))
(.right true 23203125000000000000000000
(.left true 817775726318359375000000000
(.stop 159 t06402 t06185)
(.right false 41500000000000000000000000
(.stop 159 t06403 t06339)
(.stop 159 t06403 t06340)))
(.left true 817775726318359375000000000
(.stop 159 t06402 t06186)
(.right false 41500000000000000000000000
(.stop 127 t06403 t06398)
(.stop 159 t06403 t06399)))))))
(.left true 749664306640625000000000000
(.right true 6875000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t06396 t06187)
(.stop 159 t06397 t06187))
(.right true 23203125000000000000000000
(.left false 812500000000000000000000000
(.right false 124500000000000000000000000
(.stop 127 t06396 t06329)
(.stop 127 t06396 t06330))
(.right false 124500000000000000000000000
(.stop 159 t06397 t06329)
(.stop 159 t06397 t06330)))
(.left false 812500000000000000000000000
(.right false 124500000000000000000000000
(.stop 159 t06396 t06301)
(.stop 159 t06396 t06302))
(.right false 124500000000000000000000000
(.right true 36845703125000000000000000
(.stop 127 t06397 t06404)
(.stop 127 t06397 t06405))
(.left true 685443878173828125000000000
(.stop 127 t06406 t06302)
(.stop 127 t06407 t06302))))))
(.right true 6875000000000000000000000
(.left false 812500000000000000000000000
(.left true 817775726318359375000000000
(.stop 127 t06400 t06187)
(.stop 159 t06401 t06187))
(.left true 817775726318359375000000000
(.stop 159 t06402 t06187)
(.stop 191 t06403 t06187)))
(.left false 812500000000000000000000000
(.right true 23203125000000000000000000
(.left true 817775726318359375000000000
(.stop 127 t06400 t06188)
(.right false 124500000000000000000000000
(.stop 159 t06401 t06329)
(.stop 159 t06401 t06330)))
(.right false 124500000000000000000000000
(.left true 817775726318359375000000000
(.stop 127 t06400 t06301)
(.stop 127 t06401 t06301))
(.left true 817775726318359375000000000
(.stop 127 t06400 t06302)
(.stop 159 t06401 t06302))))
(.right true 23203125000000000000000000
(.left true 817775726318359375000000000
(.stop 159 t06402 t06188)
(.right false 124500000000000000000000000
(.stop 191 t06403 t06329)
(.stop 191 t06403 t06330)))
(.right false 124500000000000000000000000
(.left true 817775726318359375000000000
(.stop 159 t06402 t06301)
(.right true 36845703125000000000000000
(.stop 127 t06403 t06404)
(.stop 127 t06403 t06405)))
(.left true 817775726318359375000000000
(.stop 159 t06402 t06302)
(.right true 36845703125000000000000000
(.stop 159 t06403 t06408)
(.stop 127 t06403 t06409)))))))))
(.right false 249000000000000000000000000
(.left true 749664306640625000000000000
(.right true 6875000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t06396 t06195)
(.stop 159 t06397 t06195))
(.right true 23203125000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t06396 t06196)
(.stop 191 t06397 t06196))
(.left false 812500000000000000000000000
(.right false 207500000000000000000000000
(.stop 191 t06396 t06343)
(.stop 191 t06396 t06344))
(.right false 207500000000000000000000000
(.left true 685443878173828125000000000
(.stop 127 t06406 t06343)
(.stop 127 t06407 t06343))
(.left true 685443878173828125000000000
(.stop 127 t06406 t06344)
(.stop 159 t06407 t06344))))))
(.left false 812500000000000000000000000
(.right true 6875000000000000000000000
(.left true 817775726318359375000000000
(.stop 127 t06400 t06195)
(.stop 159 t06401 t06195))
(.right true 23203125000000000000000000
(.left true 817775726318359375000000000
(.stop 127 t06400 t06196)
(.stop 159 t06401 t06196))
(.left true 817775726318359375000000000
(.right false 207500000000000000000000000
(.stop 159 t06400 t06343)
(.stop 159 t06400 t06344))
(.right false 207500000000000000000000000
(.stop 159 t06401 t06343)
(.stop 159 t06401 t06344)))))
(.right true 6875000000000000000000000
(.left true 817775726318359375000000000
(.stop 159 t06402 t06195)
(.stop 191 t06403 t06195))
(.right true 23203125000000000000000000
(.left true 817775726318359375000000000
(.stop 159 t06402 t06196)
(.stop 255 t06403 t06196))
(.left true 817775726318359375000000000
(.right false 207500000000000000000000000
(.stop 159 t06402 t06343)
(.stop 191 t06402 t06344))
(.right false 207500000000000000000000000
(.left false 843750000000000000000000000
(.stop 159 t06410 t06343)
(.stop 159 t06411 t06343))
(.left false 843750000000000000000000000
(.stop 159 t06410 t06344)
(.stop 159 t06411 t06344))))))))
(.left true 749664306640625000000000000
(.left false 812500000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t06396 t06205)
(.right true 23203125000000000000000000
(.stop 159 t06396 t06235)
(.left true 685443878173828125000000000
(.stop 127 t06412 t06236)
(.stop 159 t06413 t06236))))
(.right true 6875000000000000000000000
(.stop 159 t06397 t06205)
(.right true 23203125000000000000000000
(.stop 159 t06397 t06235)
(.left true 685443878173828125000000000
(.stop 127 t06406 t06236)
(.stop 159 t06407 t06236)))))
(.left false 812500000000000000000000000
(.right true 6875000000000000000000000
(.left true 817775726318359375000000000
(.stop 127 t06400 t06205)
(.stop 159 t06401 t06205))
(.left true 817775726318359375000000000
(.right true 23203125000000000000000000
(.stop 127 t06400 t06235)
(.stop 191 t06400 t06236))
(.right true 23203125000000000000000000
(.stop 159 t06401 t06235)
(.left false 781250000000000000000000000
(.stop 127 t06414 t06236)
(.stop 159 t06415 t06236)))))
(.right true 6875000000000000000000000
(.left true 817775726318359375000000000
(.stop 159 t06402 t06205)
(.stop 191 t06403 t06205))
(.left true 817775726318359375000000000
(.right true 23203125000000000000000000
(.stop 159 t06402 t06235)
(.left false 843750000000000000000000000
(.stop 159 t06416 t06236)
(.stop 191 t06417 t06236)))
(.right true 23203125000000000000000000
(.stop 255 t06403 t06235)
(.left false 843750000000000000000000000
(.stop 191 t06410 t06236)
(.stop 255 t06411 t06236)))))))))
(.right false 166000000000000000000000000
(.left true 1046600341796875000000000000
(.left false 812500000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 966129302978515625000000000
(.left false 781250000000000000000000000
(.stop 127 t06418 t06182)
(.stop 159 t06419 t06182))
(.left false 781250000000000000000000000
(.stop 127 t06420 t06182)
(.stop 159 t06421 t06182)))
(.left true 966129302978515625000000000
(.right true 23203125000000000000000000
(.left false 781250000000000000000000000
(.stop 127 t06418 t06185)
(.stop 127 t06419 t06185))
(.stop 159 t06422 t06186))
(.right true 23203125000000000000000000
(.left false 781250000000000000000000000
(.stop 127 t06420 t06185)
(.stop 127 t06421 t06185))
(.stop 127 t06423 t06186))))
(.right true 6875000000000000000000000
(.left true 966129302978515625000000000
(.stop 319 t06422 t06187)
(.left false 781250000000000000000000000
(.stop 127 t06420 t06187)
(.stop 159 t06421 t06187)))
(.right true 23203125000000000000000000
(.left true 966129302978515625000000000
(.left false 781250000000000000000000000
(.stop 127 t06418 t06188)
(.stop 159 t06419 t06188))
(.left false 781250000000000000000000000
(.stop 127 t06420 t06188)
(.stop 159 t06421 t06188)))
(.left true 966129302978515625000000000
(.right false 124500000000000000000000000
(.stop 127 t06422 t06301)
(.stop 159 t06422 t06302))
(.left false 781250000000000000000000000
(.stop 95 t06420 t06189)
(.stop 127 t06421 t06189))))))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 966129302978515625000000000
(.left false 843750000000000000000000000
(.stop 191 t06424 t06182)
(.right false 41500000000000000000000000
(.stop 255 t06425 t06426)
(.stop 255 t06425 t06427)))
(.left false 843750000000000000000000000
(.left true 1005828380584716796875000000
(.stop 159 t06428 t06182)
(.stop 159 t06429 t06182))
(.left true 1005828380584716796875000000
(.stop 191 t06430 t06182)
(.stop 255 t06431 t06182))))
(.right true 23203125000000000000000000
(.left true 966129302978515625000000000
(.left false 843750000000000000000000000
(.stop 159 t06424 t06185)
(.right false 41500000000000000000000000
(.stop 159 t06425 t06339)
(.stop 159 t06425 t06340)))
(.left false 843750000000000000000000000
(.stop 255 t06432 t06185)
(.right false 41500000000000000000000000
(.stop 191 t06433 t06339)
(.left true 1005828380584716796875000000
(.stop 159 t06430 t06340)
(.stop 159 t06431 t06340)))))
(.left true 966129302978515625000000000
(.left false 843750000000000000000000000
(.stop 127 t06424 t06186)
(.stop 159 t06425 t06186))
(.left false 843750000000000000000000000
(.stop 127 t06432 t06186)
(.stop 159 t06433 t06186)))))
(.right true 6875000000000000000000000
(.left true 966129302978515625000000000
(.left false 843750000000000000000000000
(.stop 191 t06424 t06187)
(.stop 255 t06425 t06187))
(.left false 843750000000000000000000000
(.stop 319 t06432 t06187)
(.left true 1005828380584716796875000000
(.stop 191 t06430 t06187)
(.stop 255 t06431 t06187))))
(.right true 23203125000000000000000000
(.left true 966129302978515625000000000
(.right false 124500000000000000000000000
(.left false 843750000000000000000000000
(.stop 159 t06424 t06329)
(.stop 191 t06425 t06329))
(.left false 843750000000000000000000000
(.stop 159 t06424 t06330)
(.stop 191 t06425 t06330)))
(.left false 843750000000000000000000000
(.right false 124500000000000000000000000
(.stop 191 t06432 t06329)
(.stop 191 t06432 t06330))
(.right false 124500000000000000000000000
(.left true 1005828380584716796875000000
(.stop 159 t06430 t06329)
(.stop 159 t06431 t06329))
(.stop 255 t06433 t06330))))
(.left true 966129302978515625000000000
(.right false 124500000000000000000000000
(.left false 843750000000000000000000000
(.stop 127 t06424 t06301)
(.stop 159 t06425 t06301))
(.left false 843750000000000000000000000
(.stop 127 t06424 t06302)
(.stop 159 t06425 t06302)))
(.right false 124500000000000000000000000
(.left false 843750000000000000000000000
(.stop 127 t06432 t06301)
(.stop 127 t06433 t06301))
(.left false 843750000000000000000000000
(.stop 127 t06432 t06302)
(.stop 159 t06433 t06302))))))))
(.left false 812500000000000000000000000
(.right false 83000000000000000000000000
(.left true 1131420135498046875000000000
(.right true 6875000000000000000000000
(.left false 781250000000000000000000000
(.stop 127 t06434 t06182)
(.stop 127 t06435 t06182))
(.right true 23203125000000000000000000
(.left false 781250000000000000000000000
(.stop 95 t06434 t06185)
(.stop 127 t06435 t06185))
(.stop 127 t06436 t06186)))
(.right true 6875000000000000000000000
(.left false 781250000000000000000000000
(.stop 95 t06437 t06182)
(.stop 127 t06438 t06182))
(.left false 781250000000000000000000000
(.stop 95 t06437 t06193)
(.stop 127 t06438 t06193))))
(.left true 1131420135498046875000000000
(.right true 6875000000000000000000000
(.left false 781250000000000000000000000
(.stop 127 t06434 t06187)
(.stop 127 t06435 t06187))
(.right true 23203125000000000000000000
(.left false 781250000000000000000000000
(.stop 127 t06434 t06188)
(.stop 127 t06435 t06188))
(.stop 191 t06436 t06189)))
(.right true 6875000000000000000000000
(.stop 255 t06439 t06187)
(.left false 781250000000000000000000000
(.stop 95 t06437 t06256)
(.stop 191 t06438 t06256)))))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 1131420135498046875000000000
(.left false 843750000000000000000000000
(.stop 191 t06440 t06182)
(.left true 1088459491729736328125000000
(.stop 255 t06441 t06182)
(.stop 191 t06442 t06182)))
(.left false 843750000000000000000000000
(.stop 159 t06443 t06182)
(.left true 1175496578216552734375000000
(.stop 159 t06444 t06182)
(.stop 127 t06445 t06182))))
(.left true 1131420135498046875000000000
(.right true 23203125000000000000000000
(.left false 843750000000000000000000000
(.stop 159 t06440 t06185)
(.right false 41500000000000000000000000
(.stop 159 t06446 t06339)
(.stop 191 t06446 t06340)))
(.left false 843750000000000000000000000
(.stop 127 t06440 t06186)
(.stop 127 t06446 t06186)))
(.right true 23203125000000000000000000
(.left false 843750000000000000000000000
(.stop 127 t06443 t06185)
(.stop 159 t06447 t06185))
(.stop 127 t06448 t06186))))
(.right true 6875000000000000000000000
(.left true 1131420135498046875000000000
(.left false 843750000000000000000000000
(.stop 191 t06440 t06187)
(.left true 1088459491729736328125000000
(.stop 255 t06441 t06187)
(.stop 191 t06442 t06187)))
(.left false 843750000000000000000000000
(.stop 159 t06443 t06187)
(.left true 1175496578216552734375000000
(.stop 159 t06444 t06187)
(.stop 127 t06445 t06187))))
(.left true 1131420135498046875000000000
(.right true 23203125000000000000000000
(.left false 843750000000000000000000000
(.right false 124500000000000000000000000
(.stop 159 t06440 t06329)
(.stop 159 t06440 t06330))
(.right false 124500000000000000000000000
(.stop 255 t06446 t06329)
(.stop 191 t06446 t06330)))
(.left false 843750000000000000000000000
(.stop 127 t06440 t06189)
(.right false 124500000000000000000000000
(.stop 127 t06446 t06301)
(.stop 127 t06446 t06302))))
(.right true 23203125000000000000000000
(.left false 843750000000000000000000000
(.stop 127 t06443 t06188)
(.right false 124500000000000000000000000
(.stop 159 t06447 t06329)
(.stop 159 t06447 t06330)))
(.left false 843750000000000000000000000
(.stop 95 t06443 t06189)
(.stop 127 t06447 t06189))))))))
(.left true 1046600341796875000000000000
(.left false 812500000000000000000000000
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.left true 966129302978515625000000000
(.stop 255 t06422 t06195)
(.left false 781250000000000000000000000
(.stop 127 t06420 t06195)
(.stop 159 t06421 t06195)))
(.left true 966129302978515625000000000
(.right true 23203125000000000000000000
(.stop 319 t06422 t06196)
(.left false 781250000000000000000000000
(.stop 127 t06418 t06197)
(.stop 159 t06419 t06197)))
(.right true 23203125000000000000000000
(.left false 781250000000000000000000000
(.stop 127 t06420 t06196)
(.stop 159 t06421 t06196))
(.left false 781250000000000000000000000
(.stop 127 t06420 t06197)
(.stop 127 t06421 t06197)))))
(.left true 966129302978515625000000000
(.right true 6875000000000000000000000
(.stop 191 t06422 t06205)
(.right true 23203125000000000000000000
(.stop 255 t06422 t06235)
(.left false 781250000000000000000000000
(.stop 127 t06418 t06236)
(.stop 159 t06419 t06236))))
(.right true 6875000000000000000000000
(.left false 781250000000000000000000000
(.stop 127 t06420 t06205)
(.stop 159 t06421 t06205))
(.left false 781250000000000000000000000
(.stop 159 t06420 t06206)
(.right true 23203125000000000000000000
(.stop 159 t06421 t06235)
(.stop 127 t06421 t06236))))))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.left true 966129302978515625000000000
(.left false 843750000000000000000000000
(.stop 191 t06424 t06195)
(.stop 255 t06425 t06195))
(.left false 843750000000000000000000000
(.stop 255 t06432 t06195)
(.left true 1005828380584716796875000000
(.stop 191 t06430 t06195)
(.stop 191 t06431 t06195))))
(.right true 23203125000000000000000000
(.left true 966129302978515625000000000
(.left false 843750000000000000000000000
(.stop 191 t06424 t06196)
(.stop 255 t06425 t06196))
(.left false 843750000000000000000000000
(.stop 255 t06432 t06196)
(.left true 1005828380584716796875000000
(.stop 191 t06430 t06196)
(.stop 191 t06431 t06196))))
(.left true 966129302978515625000000000
(.right false 207500000000000000000000000
(.left false 843750000000000000000000000
(.stop 127 t06424 t06343)
(.stop 159 t06425 t06343))
(.left false 843750000000000000000000000
(.stop 159 t06424 t06344)
(.stop 159 t06425 t06344)))
(.left false 843750000000000000000000000
(.stop 191 t06432 t06197)
(.right false 207500000000000000000000000
(.stop 159 t06433 t06343)
(.stop 159 t06433 t06344))))))
(.left true 966129302978515625000000000
(.right true 6875000000000000000000000
(.left false 843750000000000000000000000
(.stop 191 t06424 t06205)
(.stop 191 t06425 t06205))
(.right true 23203125000000000000000000
(.left false 843750000000000000000000000
(.stop 159 t06424 t06235)
(.stop 255 t06425 t06235))
(.left false 843750000000000000000000000
(.stop 191 t06424 t06236)
(.stop 255 t06425 t06236))))
(.right true 6875000000000000000000000
(.left false 843750000000000000000000000
(.stop 255 t06432 t06205)
(.stop 359 t06433 t06205))
(.right true 23203125000000000000000000
(.left false 843750000000000000000000000
(.stop 191 t06432 t06235)
(.stop 319 t06433 t06235))
(.left false 843750000000000000000000000
(.stop 159 t06432 t06236)
(.stop 255 t06433 t06236)))))))
(.left false 812500000000000000000000000
(.right false 249000000000000000000000000
(.left true 1131420135498046875000000000
(.right true 6875000000000000000000000
(.left false 781250000000000000000000000
(.stop 127 t06434 t06195)
(.stop 127 t06435 t06195))
(.left false 781250000000000000000000000
(.stop 127 t06434 t06200)
(.right true 23203125000000000000000000
(.stop 127 t06435 t06196)
(.stop 127 t06435 t06197))))
(.right true 6875000000000000000000000
(.stop 255 t06439 t06195)
(.left false 781250000000000000000000000
(.stop 95 t06437 t06200)
(.stop 127 t06438 t06200))))
(.left true 1131420135498046875000000000
(.left false 781250000000000000000000000
(.stop 159 t06434 t06207)
(.right true 6875000000000000000000000
(.stop 127 t06435 t06205)
(.stop 191 t06435 t06206)))
(.left false 781250000000000000000000000
(.stop 127 t06437 t06207)
(.stop 191 t06438 t06207))))
(.right false 249000000000000000000000000
(.left true 1131420135498046875000000000
(.right true 6875000000000000000000000
(.left false 843750000000000000000000000
(.stop 191 t06440 t06195)
(.stop 319 t06446 t06195))
(.right true 23203125000000000000000000
(.left false 843750000000000000000000000
(.stop 191 t06440 t06196)
(.left true 1088459491729736328125000000
(.stop 191 t06441 t06196)
(.stop 159 t06442 t06196)))
(.left false 843750000000000000000000000
(.stop 127 t06440 t06197)
(.right false 207500000000000000000000000
(.stop 127 t06446 t06343)
(.stop 127 t06446 t06344)))))
(.right true 6875000000000000000000000
(.left false 843750000000000000000000000
(.stop 159 t06443 t06195)
(.stop 255 t06447 t06195))
(.left false 843750000000000000000000000
(.right true 23203125000000000000000000
(.stop 127 t06443 t06196)
(.stop 95 t06443 t06197))
(.right true 23203125000000000000000000
(.stop 191 t06447 t06196)
(.stop 127 t06447 t06197)))))
(.left true 1131420135498046875000000000
(.right true 6875000000000000000000000
(.left false 843750000000000000000000000
(.stop 191 t06440 t06205)
(.stop 319 t06446 t06205))
(.left false 843750000000000000000000000
(.right true 23203125000000000000000000
(.stop 159 t06440 t06235)
(.stop 127 t06440 t06236))
(.right true 23203125000000000000000000
(.stop 255 t06446 t06235)
(.stop 159 t06446 t06236))))
(.left false 843750000000000000000000000
(.right true 6875000000000000000000000
(.stop 159 t06443 t06205)
(.stop 191 t06443 t06206))
(.right true 6875000000000000000000000
(.stop 255 t06447 t06205)
(.right true 23203125000000000000000000
(.stop 159 t06447 t06235)
(.stop 127 t06447 t06236))))))))))
(.left true 889892578125000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.left true 749664306640625000000000000
(.right true 6875000000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t06449 t06182)
(.left true 685443878173828125000000000
(.stop 127 t06450 t06182)
(.stop 127 t06451 t06182)))
(.right true 23203125000000000000000000
(.left false 937500000000000000000000000
(.right false 41500000000000000000000000
(.stop 159 t06449 t06339)
(.stop 159 t06449 t06340))
(.right false 41500000000000000000000000
(.stop 159 t06452 t06339)
(.stop 159 t06452 t06340)))
(.left false 937500000000000000000000000
(.right false 41500000000000000000000000
(.stop 127 t06449 t06398)
(.stop 191 t06449 t06399))
(.right false 41500000000000000000000000
(.stop 159 t06452 t06398)
(.stop 191 t06452 t06399)))))
(.right true 6875000000000000000000000
(.left false 937500000000000000000000000
(.left true 817775726318359375000000000
(.stop 159 t06453 t06182)
(.right false 41500000000000000000000000
(.stop 255 t06454 t06426)
(.stop 255 t06454 t06427)))
(.left true 817775726318359375000000000
(.stop 159 t06455 t06182)
(.right false 41500000000000000000000000
(.left false 968750000000000000000000000
(.stop 191 t06456 t06426)
(.stop 191 t06457 t06426))
(.left false 968750000000000000000000000
(.stop 191 t06456 t06427)
(.stop 191 t06457 t06427)))))
(.left false 937500000000000000000000000
(.right true 23203125000000000000000000
(.left true 817775726318359375000000000
(.stop 159 t06453 t06185)
(.right false 41500000000000000000000000
(.stop 191 t06454 t06339)
(.left false 906250000000000000000000000
(.stop 159 t06458 t06340)
(.stop 159 t06459 t06340))))
(.right false 41500000000000000000000000
(.left true 817775726318359375000000000
(.stop 127 t06453 t06398)
(.stop 159 t06454 t06398))
(.left true 817775726318359375000000000
(.stop 159 t06453 t06399)
(.right true 36845703125000000000000000
(.stop 127 t06454 t06460)
(.stop 127 t06454 t06461)))))
(.right true 23203125000000000000000000
(.right false 41500000000000000000000000
(.left true 817775726318359375000000000
(.stop 159 t06455 t06339)
(.stop 255 t06462 t06339))
(.left true 817775726318359375000000000
(.stop 159 t06455 t06340)
(.right true 13427734375000000000000000
(.stop 191 t06462 t06463)
(.stop 159 t06462 t06464))))
(.right false 41500000000000000000000000
(.left true 817775726318359375000000000
(.stop 127 t06455 t06398)
(.stop 191 t06462 t06398))
(.left true 817775726318359375000000000
(.stop 159 t06455 t06399)
(.right true 36845703125000000000000000
(.stop 159 t06462 t06460)
(.stop 127 t06462 t06461))))))))
(.right true 6875000000000000000000000
(.left true 749664306640625000000000000
(.left false 937500000000000000000000000
(.stop 159 t06449 t06187)
(.stop 191 t06452 t06187))
(.left false 937500000000000000000000000
(.left true 817775726318359375000000000
(.stop 159 t06453 t06187)
(.left false 906250000000000000000000000
(.stop 159 t06458 t06187)
(.stop 191 t06459 t06187)))
(.left true 817775726318359375000000000
(.stop 159 t06455 t06187)
(.left false 968750000000000000000000000
(.stop 191 t06456 t06187)
(.stop 191 t06457 t06187)))))
(.left true 749664306640625000000000000
(.right true 23203125000000000000000000
(.left false 937500000000000000000000000
(.right false 124500000000000000000000000
(.stop 159 t06449 t06329)
(.stop 159 t06449 t06330))
(.right false 124500000000000000000000000
(.stop 159 t06452 t06329)
(.stop 191 t06452 t06330)))
(.right false 124500000000000000000000000
(.left false 937500000000000000000000000
(.right true 36845703125000000000000000
(.stop 127 t06449 t06404)
(.stop 127 t06449 t06405))
(.right true 36845703125000000000000000
(.stop 127 t06452 t06404)
(.stop 127 t06452 t06405)))
(.left false 937500000000000000000000000
(.right true 36845703125000000000000000
(.stop 127 t06449 t06408)
(.stop 127 t06449 t06409))
(.right true 36845703125000000000000000
(.stop 127 t06452 t06408)
(.stop 127 t06452 t06409)))))
(.right true 23203125000000000000000000
(.left false 937500000000000000000000000
(.right false 124500000000000000000000000
(.left true 817775726318359375000000000
(.stop 159 t06453 t06329)
(.left false 906250000000000000000000000
(.stop 159 t06458 t06329)
(.stop 159 t06459 t06329)))
(.left true 817775726318359375000000000
(.stop 159 t06453 t06330)
(.stop 255 t06454 t06330)))
(.right false 124500000000000000000000000
(.left true 817775726318359375000000000
(.stop 159 t06455 t06329)
(.left false 968750000000000000000000000
(.stop 191 t06456 t06329)
(.stop 191 t06457 t06329)))
(.left true 817775726318359375000000000
(.stop 159 t06455 t06330)
(.left false 968750000000000000000000000
(.stop 191 t06456 t06330)
(.stop 191 t06457 t06330)))))
(.left false 937500000000000000000000000
(.right false 124500000000000000000000000
(.left true 817775726318359375000000000
(.stop 255 t06453 t06301)
(.right true 36845703125000000000000000
(.stop 159 t06454 t06404)
(.stop 127 t06454 t06405)))
(.left true 817775726318359375000000000
(.stop 191 t06453 t06302)
(.right true 36845703125000000000000000
(.stop 159 t06454 t06408)
(.stop 159 t06454 t06409))))
(.right false 124500000000000000000000000
(.left true 817775726318359375000000000
(.right true 36845703125000000000000000
(.stop 127 t06455 t06404)
(.stop 127 t06455 t06405))
(.right true 36845703125000000000000000
(.stop 159 t06462 t06404)
(.stop 159 t06462 t06405)))
(.left true 817775726318359375000000000
(.right true 36845703125000000000000000
(.stop 159 t06455 t06408)
(.stop 127 t06455 t06409))
(.right true 36845703125000000000000000
(.stop 191 t06462 t06408)
(.stop 159 t06462 t06409)))))))))
(.right false 249000000000000000000000000
(.left true 749664306640625000000000000
(.right true 6875000000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t06449 t06195)
(.stop 159 t06452 t06195))
(.right true 23203125000000000000000000
(.left false 937500000000000000000000000
(.stop 191 t06449 t06196)
(.left true 685443878173828125000000000
(.stop 127 t06450 t06196)
(.stop 159 t06451 t06196)))
(.left false 937500000000000000000000000
(.right false 207500000000000000000000000
(.left true 685443878173828125000000000
(.stop 127 t06465 t06343)
(.stop 159 t06466 t06343))
(.left true 685443878173828125000000000
(.stop 127 t06465 t06344)
(.stop 159 t06466 t06344)))
(.right false 207500000000000000000000000
(.right true 36845703125000000000000000
(.stop 159 t06452 t06467)
(.stop 159 t06452 t06468))
(.left true 685443878173828125000000000
(.stop 127 t06450 t06344)
(.stop 159 t06451 t06344))))))
(.right true 6875000000000000000000000
(.left false 937500000000000000000000000
(.left true 817775726318359375000000000
(.stop 159 t06453 t06195)
(.stop 255 t06454 t06195))
(.left true 817775726318359375000000000
(.stop 159 t06455 t06195)
(.stop 255 t06462 t06195)))
(.left false 937500000000000000000000000
(.right true 23203125000000000000000000
(.left true 817775726318359375000000000
(.stop 191 t06453 t06196)
(.left false 906250000000000000000000000
(.stop 191 t06458 t06196)
(.stop 191 t06459 t06196)))
(.left true 817775726318359375000000000
(.right false 207500000000000000000000000
(.stop 191 t06453 t06343)
(.stop 255 t06453 t06344))
(.right false 207500000000000000000000000
(.right true 36845703125000000000000000
(.stop 191 t06454 t06467)
(.stop 159 t06454 t06468))
(.left false 906250000000000000000000000
(.stop 191 t06458 t06344)
(.stop 191 t06459 t06344)))))
(.right true 23203125000000000000000000
(.left true 817775726318359375000000000
(.stop 191 t06455 t06196)
(.left false 968750000000000000000000000
(.stop 255 t06456 t06196)
(.stop 255 t06457 t06196)))
(.right false 207500000000000000000000000
(.left true 817775726318359375000000000
(.stop 255 t06455 t06343)
(.right true 36845703125000000000000000
(.stop 191 t06462 t06467)
(.stop 191 t06462 t06468)))
(.left true 817775726318359375000000000
(.stop 255 t06455 t06344)
(.right true 36845703125000000000000000
(.stop 191 t06462 t06469)
(.stop 191 t06462 t06470))))))))
(.left true 749664306640625000000000000
(.right true 6875000000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t06449 t06205)
(.stop 159 t06452 t06205))
(.left false 937500000000000000000000000
(.right true 23203125000000000000000000
(.stop 191 t06449 t06235)
(.left true 685443878173828125000000000
(.stop 127 t06465 t06236)
(.stop 191 t06466 t06236)))
(.right true 23203125000000000000000000
(.stop 191 t06452 t06235)
(.left true 685443878173828125000000000
(.stop 127 t06450 t06236)
(.stop 191 t06451 t06236)))))
(.left false 937500000000000000000000000
(.right true 6875000000000000000000000
(.left true 817775726318359375000000000
(.stop 159 t06453 t06205)
(.stop 255 t06454 t06205))
(.right true 23203125000000000000000000
(.left true 817775726318359375000000000
(.stop 159 t06453 t06235)
(.stop 319 t06454 t06235))
(.left true 817775726318359375000000000
(.right true 36845703125000000000000000
(.stop 159 t06453 t06471)
(.stop 191 t06453 t06472))
(.left false 906250000000000000000000000
(.right true 36845703125000000000000000
(.stop 159 t06458 t06471)
(.stop 159 t06458 t06472))
(.right true 36845703125000000000000000
(.stop 159 t06459 t06471)
(.stop 191 t06459 t06472))))))
(.right true 6875000000000000000000000
(.left true 817775726318359375000000000
(.stop 159 t06455 t06205)
(.stop 255 t06462 t06205))
(.right true 23203125000000000000000000
(.left true 817775726318359375000000000
(.stop 191 t06455 t06235)
(.left false 968750000000000000000000000
(.stop 191 t06456 t06235)
(.stop 191 t06457 t06235)))
(.left true 817775726318359375000000000
(.right true 36845703125000000000000000
(.stop 191 t06455 t06471)
(.stop 191 t06455 t06472))
(.right true 36845703125000000000000000
(.stop 319 t06462 t06471)
(.left false 968750000000000000000000000
(.stop 191 t06456 t06472)
(.stop 191 t06457 t06472))))))))))
(.right false 166000000000000000000000000
(.left true 1046600341796875000000000000
(.right false 83000000000000000000000000
(.left false 937500000000000000000000000
(.right true 6875000000000000000000000
(.left true 966129302978515625000000000
(.left false 906250000000000000000000000
(.right false 41500000000000000000000000
(.stop 255 t06473 t06426)
(.stop 255 t06473 t06427))
(.right false 41500000000000000000000000
(.left true 927488803863525390625000000
(.stop 159 t06474 t06426)
(.stop 191 t06475 t06426))
(.left true 927488803863525390625000000
(.stop 159 t06474 t06427)
(.stop 191 t06475 t06427))))
(.left false 906250000000000000000000000
(.left true 1005828380584716796875000000
(.right false 41500000000000000000000000
(.stop 255 t06476 t06426)
(.stop 255 t06476 t06427))
(.right false 41500000000000000000000000
(.stop 319 t06477 t06426)
(.stop 319 t06477 t06427)))
(.right false 41500000000000000000000000
(.left true 1005828380584716796875000000
(.stop 255 t06478 t06426)
(.left false 921875000000000000000000000
(.stop 255 t06479 t06426)
(.stop 319 t06480 t06426)))
(.left true 1005828380584716796875000000
(.stop 255 t06478 t06427)
(.left false 921875000000000000000000000
(.stop 255 t06479 t06427)
(.stop 319 t06480 t06427))))))
(.right true 23203125000000000000000000
(.left true 966129302978515625000000000
(.right false 41500000000000000000000000
(.left false 906250000000000000000000000
(.stop 191 t06473 t06339)
(.stop 191 t06481 t06339))
(.left false 906250000000000000000000000
(.stop 255 t06473 t06340)
(.right true 13427734375000000000000000
(.stop 191 t06481 t06463)
(.stop 159 t06481 t06464))))
(.left false 906250000000000000000000000
(.right false 41500000000000000000000000
(.left true 1005828380584716796875000000
(.stop 159 t06476 t06339)
(.stop 191 t06477 t06339))
(.right true 13427734375000000000000000
(.stop 255 t06482 t06463)
(.stop 159 t06482 t06464)))
(.right false 41500000000000000000000000
(.left true 1005828380584716796875000000
(.stop 191 t06478 t06339)
(.stop 255 t06483 t06339))
(.right true 13427734375000000000000000
(.left true 1005828380584716796875000000
(.stop 159 t06478 t06463)
(.stop 191 t06483 t06463))
(.stop 191 t06484 t06464)))))
(.left true 966129302978515625000000000
(.right false 41500000000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t06473 t06398)
(.stop 127 t06481 t06398))
(.left false 906250000000000000000000000
(.stop 159 t06473 t06399)
(.stop 159 t06481 t06399)))
(.left false 906250000000000000000000000
(.right false 41500000000000000000000000
(.stop 127 t06482 t06398)
(.stop 159 t06482 t06399))
(.right false 41500000000000000000000000
(.stop 159 t06484 t06398)
(.stop 191 t06484 t06399))))))
(.right true 6875000000000000000000000
(.left true 966129302978515625000000000
(.left false 968750000000000000000000000
(.right false 41500000000000000000000000
(.left true 927488803863525390625000000
(.stop 191 t06485 t06426)
(.stop 255 t06486 t06426))
(.left true 927488803863525390625000000
(.stop 191 t06485 t06427)
(.stop 255 t06486 t06427)))
(.right false 41500000000000000000000000
(.left true 927488803863525390625000000
(.stop 191 t06487 t06426)
(.stop 255 t06488 t06426))
(.left true 927488803863525390625000000
(.stop 191 t06487 t06427)
(.stop 255 t06488 t06427))))
(.left false 968750000000000000000000000
(.right false 41500000000000000000000000
(.left true 1005828380584716796875000000
(.right true 859375000000000000000000
(.stop 255 t06489 t06490)
(.stop 255 t06489 t06491))
(.left false 953125000000000000000000000
(.right true 859375000000000000000000
(.stop 255 t06492 t06490)
(.stop 255 t06492 t06491))
(.right true 859375000000000000000000
(.stop 255 t06493 t06490)
(.stop 319 t06493 t06491))))
(.left true 1005828380584716796875000000
(.right true 859375000000000000000000
(.stop 255 t06489 t06494)
(.stop 255 t06489 t06495))
(.left false 953125000000000000000000000
(.right true 859375000000000000000000
(.stop 255 t06492 t06494)
(.stop 319 t06492 t06495))
(.right true 859375000000000000000000
(.stop 255 t06493 t06494)
(.stop 319 t06493 t06495)))))
(.right false 41500000000000000000000000
(.left true 1005828380584716796875000000
(.right true 859375000000000000000000
(.stop 255 t06496 t06490)
(.stop 319 t06496 t06491))
(.right true 859375000000000000000000
(.stop 359 t06497 t06490)
(.left false 984375000000000000000000000
(.stop 319 t06498 t06491)
(.stop 319 t06499 t06491))))
(.left true 1005828380584716796875000000
(.right true 859375000000000000000000
(.stop 255 t06496 t06494)
(.right false 62250000000000000000000000
(.stop 255 t06496 t06500)
(.stop 255 t06496 t06501)))
(.right true 859375000000000000000000
(.stop 359 t06497 t06494)
(.left false 984375000000000000000000000
(.right false 62250000000000000000000000
(.stop 319 t06498 t06500)
(.stop 319 t06498 t06501))
(.right false 62250000000000000000000000
(.stop 319 t06499 t06500)
(.stop 319 t06499 t06501))))))))
(.right true 23203125000000000000000000
(.left true 966129302978515625000000000
(.right false 41500000000000000000000000
(.left false 968750000000000000000000000
(.stop 255 t06502 t06339)
(.stop 255 t06503 t06339))
(.left false 968750000000000000000000000
(.right true 13427734375000000000000000
(.stop 191 t06502 t06463)
(.stop 159 t06502 t06464))
(.right true 13427734375000000000000000
(.stop 255 t06503 t06463)
(.stop 159 t06503 t06464))))
(.right false 41500000000000000000000000
(.left false 968750000000000000000000000
(.right true 13427734375000000000000000
(.stop 319 t06504 t06505)
(.stop 191 t06504 t06506))
(.right true 13427734375000000000000000
(.left true 1005828380584716796875000000
(.stop 191 t06496 t06505)
(.stop 191 t06497 t06505))
(.stop 191 t06507 t06506)))
(.left false 968750000000000000000000000
(.right true 13427734375000000000000000
(.left true 1005828380584716796875000000
(.stop 191 t06489 t06463)
(.stop 255 t06508 t06463))
(.stop 255 t06504 t06464))
(.right true 13427734375000000000000000
(.left true 1005828380584716796875000000
(.stop 191 t06496 t06463)
(.stop 255 t06497 t06463))
(.stop 319 t06507 t06464)))))
(.left true 966129302978515625000000000
(.right false 41500000000000000000000000
(.left false 968750000000000000000000000
(.stop 159 t06502 t06398)
(.stop 159 t06503 t06398))
(.left false 968750000000000000000000000
(.stop 191 t06502 t06399)
(.stop 255 t06503 t06399)))
(.left false 968750000000000000000000000
(.right false 41500000000000000000000000
(.stop 159 t06504 t06398)
(.right true 36845703125000000000000000
(.stop 159 t06504 t06460)
(.stop 127 t06504 t06461)))
(.right false 41500000000000000000000000
(.stop 191 t06507 t06398)
(.right true 36845703125000000000000000
(.stop 159 t06507 t06460)
(.stop 127 t06507 t06461))))))))
(.left false 937500000000000000000000000
(.right true 6875000000000000000000000
(.left true 966129302978515625000000000
(.left false 906250000000000000000000000
(.left true 927488803863525390625000000
(.stop 159 t06509 t06187)
(.stop 191 t06510 t06187))
(.left true 927488803863525390625000000
(.stop 191 t06474 t06187)
(.stop 255 t06475 t06187)))
(.left false 906250000000000000000000000
(.left true 1005828380584716796875000000
(.stop 319 t06476 t06187)
(.right false 124500000000000000000000000
(.stop 255 t06477 t06511)
(.stop 255 t06477 t06512)))
(.left true 1005828380584716796875000000
(.right false 124500000000000000000000000
(.stop 255 t06478 t06511)
(.stop 255 t06478 t06512))
(.right false 124500000000000000000000000
(.stop 359 t06483 t06511)
(.stop 319 t06483 t06512)))))
(.right true 23203125000000000000000000
(.left true 966129302978515625000000000
(.right false 124500000000000000000000000
(.left false 906250000000000000000000000
(.stop 255 t06473 t06329)
(.right true 13427734375000000000000000
(.stop 191 t06481 t06513)
(.stop 159 t06481 t06514)))
(.left false 906250000000000000000000000
(.stop 255 t06473 t06330)
(.stop 255 t06481 t06330)))
(.right false 124500000000000000000000000
(.left false 906250000000000000000000000
(.left true 1005828380584716796875000000
(.stop 191 t06476 t06329)
(.stop 255 t06477 t06329))
(.left true 1005828380584716796875000000
(.stop 255 t06478 t06329)
(.right true 13427734375000000000000000
(.stop 255 t06483 t06513)
(.stop 159 t06483 t06514))))
(.left false 906250000000000000000000000
(.left true 1005828380584716796875000000
(.stop 191 t06476 t06330)
(.stop 255 t06477 t06330))
(.left true 1005828380584716796875000000
(.stop 255 t06478 t06330)
(.stop 255 t06483 t06330)))))
(.right false 124500000000000000000000000
(.left true 966129302978515625000000000
(.left false 906250000000000000000000000
(.stop 159 t06473 t06301)
(.stop 319 t06481 t06301))
(.left false 906250000000000000000000000
(.stop 191 t06482 t06301)
(.right true 36845703125000000000000000
(.stop 159 t06484 t06404)
(.stop 127 t06484 t06405))))
(.left true 966129302978515625000000000
(.left false 906250000000000000000000000
(.stop 191 t06473 t06302)
(.stop 255 t06481 t06302))
(.left false 906250000000000000000000000
(.stop 191 t06482 t06302)
(.right true 36845703125000000000000000
(.stop 159 t06484 t06408)
(.stop 127 t06484 t06409)))))))
(.right true 6875000000000000000000000
(.left true 966129302978515625000000000
(.left false 968750000000000000000000000
(.right false 124500000000000000000000000
(.stop 319 t06502 t06511)
(.stop 319 t06502 t06512))
(.right false 124500000000000000000000000
(.stop 359 t06503 t06511)
(.stop 319 t06503 t06512)))
(.left false 968750000000000000000000000
(.left true 1005828380584716796875000000
(.right false 124500000000000000000000000
(.stop 319 t06489 t06511)
(.stop 255 t06489 t06512))
(.right false 124500000000000000000000000
(.left false 953125000000000000000000000
(.stop 319 t06492 t06511)
(.stop 319 t06493 t06511))
(.left false 953125000000000000000000000
(.stop 255 t06492 t06512)
(.stop 319 t06493 t06512))))
(.left true 1005828380584716796875000000
(.right false 124500000000000000000000000
(.stop 319 t06496 t06511)
(.stop 319 t06496 t06512))
(.right false 124500000000000000000000000
(.left false 984375000000000000000000000
(.stop 319 t06498 t06511)
(.stop 359 t06499 t06511))
(.left false 984375000000000000000000000
(.stop 319 t06498 t06512)
(.stop 319 t06499 t06512))))))
(.right true 23203125000000000000000000
(.left true 966129302978515625000000000
(.right false 124500000000000000000000000
(.left false 968750000000000000000000000
(.right true 13427734375000000000000000
(.stop 255 t06502 t06513)
(.stop 191 t06502 t06514))
(.right true 13427734375000000000000000
(.stop 255 t06503 t06513)
(.stop 191 t06503 t06514)))
(.left false 968750000000000000000000000
(.left true 927488803863525390625000000
(.stop 159 t06485 t06330)
(.stop 191 t06486 t06330))
(.right true 13427734375000000000000000
(.stop 255 t06503 t06515)
(.stop 191 t06503 t06516))))
(.right false 124500000000000000000000000
(.left false 968750000000000000000000000
(.right true 13427734375000000000000000
(.left true 1005828380584716796875000000
(.stop 191 t06489 t06513)
(.stop 255 t06508 t06513))
(.stop 319 t06504 t06514))
(.right true 13427734375000000000000000
(.left true 1005828380584716796875000000
(.stop 255 t06496 t06513)
(.stop 255 t06497 t06513))
(.left true 1005828380584716796875000000
(.stop 159 t06496 t06514)
(.stop 191 t06497 t06514))))
(.left false 968750000000000000000000000
(.left true 1005828380584716796875000000
(.stop 255 t06489 t06330)
(.right true 13427734375000000000000000
(.stop 255 t06508 t06515)
(.stop 191 t06508 t06516)))
(.left true 1005828380584716796875000000
(.stop 319 t06496 t06330)
(.right true 13427734375000000000000000
(.stop 255 t06497 t06515)
(.stop 255 t06497 t06516))))))
(.right false 124500000000000000000000000
(.left true 966129302978515625000000000
(.right true 36845703125000000000000000
(.left false 968750000000000000000000000
(.stop 159 t06502 t06404)
(.stop 159 t06503 t06404))
(.stop 255 t06517 t06405))
(.left false 968750000000000000000000000
(.right true 36845703125000000000000000
(.stop 159 t06504 t06404)
(.stop 127 t06504 t06405))
(.right true 36845703125000000000000000
(.stop 159 t06507 t06404)
(.stop 127 t06507 t06405))))
(.left true 966129302978515625000000000
(.right true 36845703125000000000000000
(.left false 968750000000000000000000000
(.stop 159 t06502 t06408)
(.stop 159 t06503 t06408))
(.stop 359 t06517 t06409))
(.left false 968750000000000000000000000
(.right true 36845703125000000000000000
(.stop 159 t06504 t06408)
(.stop 127 t06504 t06409))
(.right true 36845703125000000000000000
(.stop 191 t06507 t06408)
(.stop 127 t06507 t06409)))))))))
(.left false 937500000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 1131420135498046875000000000
(.left false 906250000000000000000000000
(.left true 1088459491729736328125000000
(.right false 41500000000000000000000000
(.left false 890625000000000000000000000
(.stop 191 t06518 t06426)
(.stop 255 t06519 t06426))
(.left false 890625000000000000000000000
(.stop 191 t06518 t06427)
(.stop 255 t06519 t06427)))
(.right false 41500000000000000000000000
(.stop 319 t06520 t06426)
(.stop 319 t06520 t06427)))
(.left true 1088459491729736328125000000
(.right false 41500000000000000000000000
(.left false 921875000000000000000000000
(.stop 319 t06521 t06426)
(.right true 859375000000000000000000
(.stop 255 t06522 t06490)
(.stop 255 t06522 t06491)))
(.left false 921875000000000000000000000
(.stop 319 t06521 t06427)
(.right true 859375000000000000000000
(.stop 255 t06522 t06494)
(.stop 319 t06522 t06495))))
(.right false 41500000000000000000000000
(.left false 921875000000000000000000000
(.stop 255 t06523 t06426)
(.stop 319 t06524 t06426))
(.left false 921875000000000000000000000
(.stop 255 t06523 t06427)
(.stop 319 t06524 t06427)))))
(.left false 906250000000000000000000000
(.left true 1175496578216552734375000000
(.right false 41500000000000000000000000
(.stop 255 t06525 t06426)
(.stop 255 t06525 t06427))
(.stop 191 t06526 t06182))
(.left true 1175496578216552734375000000
(.right false 41500000000000000000000000
(.left false 921875000000000000000000000
(.stop 191 t06527 t06426)
(.stop 255 t06528 t06426))
(.left false 921875000000000000000000000
(.stop 191 t06527 t06427)
(.stop 255 t06528 t06427)))
(.right false 41500000000000000000000000
(.stop 255 t06529 t06426)
(.stop 255 t06529 t06427)))))
(.left true 1131420135498046875000000000
(.right true 23203125000000000000000000
(.left false 906250000000000000000000000
(.right false 41500000000000000000000000
(.stop 319 t06530 t06339)
(.left true 1088459491729736328125000000
(.stop 191 t06531 t06340)
(.stop 191 t06520 t06340)))
(.right false 41500000000000000000000000
(.left true 1088459491729736328125000000
(.stop 255 t06532 t06339)
(.stop 191 t06533 t06339))
(.left true 1088459491729736328125000000
(.right true 13427734375000000000000000
(.stop 191 t06532 t06463)
(.stop 159 t06532 t06464))
(.right true 13427734375000000000000000
(.stop 191 t06533 t06463)
(.stop 127 t06533 t06464)))))
(.left false 906250000000000000000000000
(.stop 191 t06530 t06186)
(.right false 41500000000000000000000000
(.stop 127 t06534 t06398)
(.stop 159 t06534 t06399))))
(.right true 23203125000000000000000000
(.left false 906250000000000000000000000
(.right false 41500000000000000000000000
(.stop 191 t06535 t06339)
(.stop 191 t06535 t06340))
(.right false 41500000000000000000000000
(.left true 1175496578216552734375000000
(.stop 159 t06536 t06339)
(.stop 127 t06529 t06339))
(.left true 1175496578216552734375000000
(.stop 191 t06536 t06340)
(.stop 127 t06529 t06340))))
(.left false 906250000000000000000000000
(.stop 127 t06535 t06186)
(.stop 127 t06537 t06186)))))
(.right true 6875000000000000000000000
(.left true 1131420135498046875000000000
(.left false 906250000000000000000000000
(.left true 1088459491729736328125000000
(.right false 124500000000000000000000000
(.stop 319 t06531 t06511)
(.stop 255 t06531 t06512))
(.left false 890625000000000000000000000
(.stop 191 t06538 t06187)
(.stop 255 t06539 t06187)))
(.left true 1088459491729736328125000000
(.right false 124500000000000000000000000
(.left false 921875000000000000000000000
(.stop 255 t06521 t06511)
(.stop 319 t06522 t06511))
(.left false 921875000000000000000000000
(.stop 255 t06521 t06512)
(.stop 319 t06522 t06512)))
(.right false 124500000000000000000000000
(.left false 921875000000000000000000000
(.stop 255 t06523 t06511)
(.stop 319 t06524 t06511))
(.stop 359 t06533 t06512))))
(.left false 906250000000000000000000000
(.left true 1175496578216552734375000000
(.stop 255 t06525 t06187)
(.stop 191 t06526 t06187))
(.left true 1175496578216552734375000000
(.left false 921875000000000000000000000
(.stop 255 t06527 t06187)
(.right false 124500000000000000000000000
(.stop 255 t06528 t06511)
(.stop 255 t06528 t06512)))
(.stop 255 t06529 t06187))))
(.right true 23203125000000000000000000
(.left true 1131420135498046875000000000
(.left false 906250000000000000000000000
(.right false 124500000000000000000000000
(.left true 1088459491729736328125000000
(.stop 191 t06531 t06329)
(.stop 191 t06520 t06329))
(.left true 1088459491729736328125000000
(.stop 191 t06531 t06330)
(.stop 191 t06520 t06330)))
(.right false 124500000000000000000000000
(.left true 1088459491729736328125000000
(.right true 13427734375000000000000000
(.stop 255 t06532 t06513)
(.stop 159 t06532 t06514))
(.right true 13427734375000000000000000
(.stop 191 t06533 t06513)
(.stop 159 t06533 t06514)))
(.left true 1088459491729736328125000000
(.stop 319 t06532 t06330)
(.stop 255 t06533 t06330))))
(.left false 906250000000000000000000000
(.right false 124500000000000000000000000
(.stop 255 t06535 t06329)
(.stop 255 t06535 t06330))
(.right false 124500000000000000000000000
(.left true 1175496578216552734375000000
(.stop 191 t06536 t06329)
(.stop 159 t06529 t06329))
(.left true 1175496578216552734375000000
(.stop 191 t06536 t06330)
(.stop 159 t06529 t06330)))))
(.left true 1131420135498046875000000000
(.right false 124500000000000000000000000
(.left false 906250000000000000000000000
(.stop 159 t06530 t06301)
(.stop 255 t06534 t06301))
(.left false 906250000000000000000000000
(.stop 159 t06530 t06302)
(.stop 255 t06534 t06302)))
(.left false 906250000000000000000000000
(.stop 127 t06535 t06189)
(.right false 124500000000000000000000000
(.stop 127 t06537 t06301)
(.stop 127 t06537 t06302)))))))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 1131420135498046875000000000
(.left false 968750000000000000000000000
(.left true 1088459491729736328125000000
(.right false 41500000000000000000000000
(.left false 953125000000000000000000000
(.right true 859375000000000000000000
(.stop 319 t06540 t06490)
(.stop 319 t06540 t06491))
(.right true 859375000000000000000000
(.stop 319 t06541 t06490)
(.right false 20750000000000000000000000
(.stop 319 t06541 t06542)
(.stop 319 t06541 t06543))))
(.left false 953125000000000000000000000
(.right true 859375000000000000000000
(.stop 319 t06540 t06494)
(.right false 62250000000000000000000000
(.stop 319 t06540 t06500)
(.stop 319 t06540 t06501)))
(.right true 859375000000000000000000
(.stop 319 t06541 t06494)
(.right false 62250000000000000000000000
(.stop 319 t06541 t06500)
(.stop 319 t06541 t06501)))))
(.right false 41500000000000000000000000
(.left false 953125000000000000000000000
(.right true 859375000000000000000000
(.stop 255 t06544 t06490)
(.stop 255 t06544 t06491))
(.right true 859375000000000000000000
(.stop 319 t06545 t06490)
(.stop 319 t06545 t06491)))
(.left false 953125000000000000000000000
(.right true 859375000000000000000000
(.stop 255 t06544 t06494)
(.stop 319 t06544 t06495))
(.right true 859375000000000000000000
(.stop 319 t06545 t06494)
(.right false 62250000000000000000000000
(.stop 319 t06545 t06500)
(.stop 319 t06545 t06501))))))
(.right false 41500000000000000000000000
(.left true 1088459491729736328125000000
(.left false 984375000000000000000000000
(.right true 859375000000000000000000
(.stop 319 t06546 t06490)
(.right false 20750000000000000000000000
(.stop 319 t06546 t06542)
(.stop 319 t06546 t06543)))
(.right true 859375000000000000000000
(.stop 319 t06547 t06490)
(.right false 20750000000000000000000000
(.stop 319 t06547 t06542)
(.right true 2900390625000000000000000
(.stop 319 t06547 t06548)
(.stop 255 t06547 t06549)))))
(.left false 984375000000000000000000000
(.right true 859375000000000000000000
(.stop 319 t06550 t06490)
(.right false 20750000000000000000000000
(.stop 319 t06550 t06542)
(.stop 319 t06550 t06543)))
(.right true 859375000000000000000000
(.stop 319 t06551 t06490)
(.right false 20750000000000000000000000
(.stop 319 t06551 t06542)
(.stop 319 t06551 t06543)))))
(.left true 1088459491729736328125000000
(.left false 984375000000000000000000000
(.right true 859375000000000000000000
(.stop 319 t06546 t06494)
(.right false 62250000000000000000000000
(.stop 319 t06546 t06500)
(.stop 319 t06546 t06501)))
(.right true 859375000000000000000000
(.stop 319 t06547 t06494)
(.right false 62250000000000000000000000
(.stop 359 t06547 t06500)
(.stop 319 t06547 t06501))))
(.left false 984375000000000000000000000
(.right true 859375000000000000000000
(.stop 319 t06550 t06494)
(.right false 62250000000000000000000000
(.stop 319 t06550 t06500)
(.stop 319 t06550 t06501)))
(.right true 859375000000000000000000
(.stop 319 t06551 t06494)
(.right false 62250000000000000000000000
(.stop 319 t06551 t06500)
(.stop 319 t06551 t06501)))))))
(.left false 968750000000000000000000000
(.left true 1175496578216552734375000000
(.right false 41500000000000000000000000
(.left false 953125000000000000000000000
(.stop 319 t06552 t06426)
(.right true 859375000000000000000000
(.stop 255 t06553 t06490)
(.stop 255 t06553 t06491)))
(.left false 953125000000000000000000000
(.stop 359 t06552 t06427)
(.right true 859375000000000000000000
(.stop 255 t06553 t06494)
(.stop 319 t06553 t06495))))
(.right false 41500000000000000000000000
(.left false 953125000000000000000000000
(.stop 191 t06554 t06426)
(.stop 255 t06555 t06426))
(.left false 953125000000000000000000000
(.stop 191 t06554 t06427)
(.stop 255 t06555 t06427))))
(.left true 1175496578216552734375000000
(.right false 41500000000000000000000000
(.left false 984375000000000000000000000
(.right true 859375000000000000000000
(.stop 319 t06556 t06490)
(.stop 319 t06556 t06491))
(.right true 859375000000000000000000
(.stop 319 t06557 t06490)
(.right false 20750000000000000000000000
(.stop 319 t06557 t06542)
(.stop 319 t06557 t06543))))
(.left false 984375000000000000000000000
(.right true 859375000000000000000000
(.stop 319 t06556 t06494)
(.right false 62250000000000000000000000
(.stop 319 t06556 t06500)
(.stop 319 t06556 t06501)))
(.right true 859375000000000000000000
(.stop 319 t06557 t06494)
(.right false 62250000000000000000000000
(.stop 319 t06557 t06500)
(.stop 319 t06557 t06501)))))
(.right false 41500000000000000000000000
(.left false 984375000000000000000000000
(.stop 255 t06558 t06426)
(.stop 319 t06559 t06426))
(.left false 984375000000000000000000000
(.stop 255 t06558 t06427)
(.stop 359 t06559 t06427))))))
(.right true 23203125000000000000000000
(.left true 1131420135498046875000000000
(.left false 968750000000000000000000000
(.right false 41500000000000000000000000
(.left true 1088459491729736328125000000
(.right true 13427734375000000000000000
(.stop 191 t06560 t06505)
(.stop 159 t06560 t06506))
(.stop 319 t06561 t06339))
(.left true 1088459491729736328125000000
(.right true 13427734375000000000000000
(.stop 255 t06560 t06463)
(.stop 159 t06560 t06464))
(.right true 13427734375000000000000000
(.stop 255 t06561 t06463)
(.stop 159 t06561 t06464))))
(.right false 41500000000000000000000000
(.left true 1088459491729736328125000000
(.right true 13427734375000000000000000
(.stop 255 t06562 t06505)
(.stop 159 t06562 t06506))
(.right true 13427734375000000000000000
(.stop 255 t06563 t06505)
(.stop 159 t06563 t06506)))
(.right true 13427734375000000000000000
(.left true 1088459491729736328125000000
(.stop 255 t06562 t06463)
(.stop 255 t06563 t06463))
(.stop 255 t06564 t06464))))
(.left false 968750000000000000000000000
(.right false 41500000000000000000000000
(.left true 1175496578216552734375000000
(.stop 255 t06565 t06339)
(.stop 159 t06566 t06339))
(.left true 1175496578216552734375000000
(.right true 13427734375000000000000000
(.stop 191 t06565 t06463)
(.stop 127 t06565 t06464))
(.stop 159 t06566 t06340)))
(.right false 41500000000000000000000000
(.left true 1175496578216552734375000000
(.stop 359 t06567 t06339)
(.stop 191 t06568 t06339))
(.left true 1175496578216552734375000000
(.right true 13427734375000000000000000
(.stop 255 t06567 t06463)
(.stop 159 t06567 t06464))
(.stop 255 t06568 t06340)))))
(.left true 1131420135498046875000000000
(.left false 968750000000000000000000000
(.right false 41500000000000000000000000
(.stop 159 t06569 t06398)
(.stop 191 t06569 t06399))
(.right false 41500000000000000000000000
(.stop 159 t06564 t06398)
(.right true 36845703125000000000000000
(.stop 159 t06564 t06460)
(.stop 127 t06564 t06461))))
(.left false 968750000000000000000000000
(.stop 159 t06570 t06186)
(.right false 41500000000000000000000000
(.stop 127 t06571 t06398)
(.stop 127 t06571 t06399))))))
(.right true 6875000000000000000000000
(.left true 1131420135498046875000000000
(.left false 968750000000000000000000000
(.left true 1088459491729736328125000000
(.right false 124500000000000000000000000
(.left false 953125000000000000000000000
(.stop 359 t06540 t06511)
(.left true 1067393124103546142578125000
(.stop 319 t06572 t06511)
(.stop 319 t06573 t06511)))
(.left false 953125000000000000000000000
(.stop 319 t06540 t06512)
(.stop 319 t06541 t06512)))
(.right false 124500000000000000000000000
(.left false 953125000000000000000000000
(.stop 319 t06544 t06511)
(.stop 359 t06545 t06511))
(.left false 953125000000000000000000000
(.stop 319 t06544 t06512)
(.stop 319 t06545 t06512))))
(.left true 1088459491729736328125000000
(.right false 124500000000000000000000000
(.left false 984375000000000000000000000
(.left true 1067393124103546142578125000
(.stop 319 t06574 t06511)
(.stop 319 t06575 t06511))
(.left true 1067393124103546142578125000
(.stop 319 t06576 t06511)
(.stop 359 t06577 t06511)))
(.left false 984375000000000000000000000
(.stop 359 t06546 t06512)
(.left true 1067393124103546142578125000
(.stop 319 t06576 t06512)
(.stop 319 t06577 t06512))))
(.right false 124500000000000000000000000
(.left false 984375000000000000000000000
(.left true 1109801232814788818359375000
(.stop 319 t06578 t06511)
(.stop 319 t06579 t06511))
(.left true 1109801232814788818359375000
(.stop 359 t06580 t06511)
(.stop 319 t06581 t06511)))
(.left false 984375000000000000000000000
(.stop 359 t06550 t06512)
(.left true 1109801232814788818359375000
(.stop 319 t06580 t06512)
(.stop 319 t06581 t06512))))))
(.left false 968750000000000000000000000
(.left true 1175496578216552734375000000
(.right false 124500000000000000000000000
(.left false 953125000000000000000000000
(.stop 319 t06552 t06511)
(.stop 319 t06553 t06511))
(.left false 953125000000000000000000000
(.stop 255 t06552 t06512)
(.stop 319 t06553 t06512)))
(.left false 953125000000000000000000000
(.stop 255 t06554 t06187)
(.stop 319 t06555 t06187)))
(.left true 1175496578216552734375000000
(.right false 124500000000000000000000000
(.left false 984375000000000000000000000
(.stop 359 t06556 t06511)
(.left true 1153317987918853759765625000
(.stop 319 t06582 t06511)
(.stop 319 t06583 t06511)))
(.left false 984375000000000000000000000
(.stop 319 t06556 t06512)
(.stop 359 t06557 t06512)))
(.left false 984375000000000000000000000
(.right false 124500000000000000000000000
(.stop 255 t06558 t06511)
(.stop 255 t06558 t06512))
(.right false 124500000000000000000000000
(.stop 319 t06559 t06511)
(.stop 255 t06559 t06512))))))
(.right true 23203125000000000000000000
(.left true 1131420135498046875000000000
(.right false 124500000000000000000000000
(.left false 968750000000000000000000000
(.left true 1088459491729736328125000000
(.right true 13427734375000000000000000
(.stop 255 t06560 t06513)
(.stop 159 t06560 t06514))
(.right true 13427734375000000000000000
(.stop 255 t06561 t06513)
(.stop 159 t06561 t06514)))
(.left true 1088459491729736328125000000
(.right true 13427734375000000000000000
(.stop 319 t06562 t06513)
(.stop 191 t06562 t06514))
(.right true 13427734375000000000000000
(.stop 255 t06563 t06513)
(.stop 191 t06563 t06514))))
(.left false 968750000000000000000000000
(.left true 1088459491729736328125000000
(.right true 13427734375000000000000000
(.stop 255 t06560 t06515)
(.stop 191 t06560 t06516))
(.right true 13427734375000000000000000
(.stop 255 t06561 t06515)
(.stop 159 t06561 t06516)))
(.left true 1088459491729736328125000000
(.right true 13427734375000000000000000
(.stop 319 t06562 t06515)
(.stop 191 t06562 t06516))
(.right true 13427734375000000000000000
(.stop 255 t06563 t06515)
(.stop 191 t06563 t06516)))))
(.left false 968750000000000000000000000
(.right false 124500000000000000000000000
(.left true 1175496578216552734375000000
(.right true 13427734375000000000000000
(.stop 191 t06565 t06513)
(.stop 159 t06565 t06514))
(.stop 191 t06566 t06329))
(.left true 1175496578216552734375000000
(.stop 255 t06565 t06330)
(.stop 191 t06566 t06330)))
(.right false 124500000000000000000000000
(.left true 1175496578216552734375000000
(.right true 13427734375000000000000000
(.stop 255 t06567 t06513)
(.stop 159 t06567 t06514))
(.stop 255 t06568 t06329))
(.left true 1175496578216552734375000000
(.left false 984375000000000000000000000
(.stop 255 t06556 t06330)
(.stop 255 t06557 t06330))
(.stop 255 t06568 t06330)))))
(.left true 1131420135498046875000000000
(.right false 124500000000000000000000000
(.left false 968750000000000000000000000
(.right true 36845703125000000000000000
(.stop 159 t06569 t06404)
(.stop 127 t06569 t06405))
(.right true 36845703125000000000000000
(.stop 159 t06564 t06404)
(.stop 127 t06564 t06405)))
(.left false 968750000000000000000000000
(.right true 36845703125000000000000000
(.stop 159 t06569 t06408)
(.stop 127 t06569 t06409))
(.right true 36845703125000000000000000
(.stop 159 t06564 t06408)
(.stop 127 t06564 t06409))))
(.left false 968750000000000000000000000
(.right false 124500000000000000000000000
(.stop 127 t06570 t06301)
(.stop 159 t06570 t06302))
(.right false 124500000000000000000000000
(.stop 159 t06571 t06301)
(.stop 159 t06571 t06302)))))))))
(.left true 1046600341796875000000000000
(.right false 249000000000000000000000000
(.left false 937500000000000000000000000
(.right true 6875000000000000000000000
(.left true 966129302978515625000000000
(.left false 906250000000000000000000000
(.stop 255 t06473 t06195)
(.stop 319 t06481 t06195))
(.left false 906250000000000000000000000
(.left true 1005828380584716796875000000
(.stop 255 t06476 t06195)
(.stop 255 t06477 t06195))
(.left true 1005828380584716796875000000
(.stop 255 t06478 t06195)
(.stop 359 t06483 t06195))))
(.right true 23203125000000000000000000
(.left true 966129302978515625000000000
(.left false 906250000000000000000000000
(.left true 927488803863525390625000000
(.stop 159 t06509 t06196)
(.stop 191 t06510 t06196))
(.left true 927488803863525390625000000
(.stop 191 t06474 t06196)
(.stop 255 t06475 t06196)))
(.left false 906250000000000000000000000
(.left true 1005828380584716796875000000
(.stop 255 t06476 t06196)
(.right false 207500000000000000000000000
(.stop 255 t06477 t06584)
(.stop 255 t06477 t06585)))
(.left true 1005828380584716796875000000
(.right false 207500000000000000000000000
(.stop 255 t06478 t06584)
(.stop 255 t06478 t06585))
(.right false 207500000000000000000000000
(.stop 255 t06483 t06584)
(.stop 255 t06483 t06585)))))
(.left true 966129302978515625000000000
(.right false 207500000000000000000000000
(.left false 906250000000000000000000000
(.stop 191 t06473 t06343)
(.stop 255 t06481 t06343))
(.left false 906250000000000000000000000
(.stop 191 t06473 t06344)
(.stop 255 t06481 t06344)))
(.left false 906250000000000000000000000
(.right false 207500000000000000000000000
(.stop 191 t06482 t06343)
(.stop 255 t06482 t06344))
(.right false 207500000000000000000000000
(.right true 36845703125000000000000000
(.stop 159 t06484 t06467)
(.stop 127 t06484 t06468))
(.right true 36845703125000000000000000
(.stop 191 t06484 t06469)
(.stop 127 t06484 t06470)))))))
(.right true 6875000000000000000000000
(.left true 966129302978515625000000000
(.left false 968750000000000000000000000
(.stop 319 t06502 t06195)
(.stop 319 t06503 t06195))
(.left false 968750000000000000000000000
(.left true 1005828380584716796875000000
(.stop 319 t06489 t06195)
(.left false 953125000000000000000000000
(.stop 319 t06492 t06195)
(.stop 319 t06493 t06195)))
(.left true 1005828380584716796875000000
(.stop 319 t06496 t06195)
(.left false 984375000000000000000000000
(.stop 319 t06498 t06195)
(.stop 319 t06499 t06195)))))
(.right true 23203125000000000000000000
(.left true 966129302978515625000000000
(.left false 968750000000000000000000000
(.right false 207500000000000000000000000
(.stop 255 t06502 t06584)
(.stop 255 t06502 t06585))
(.right false 207500000000000000000000000
(.stop 319 t06503 t06584)
(.stop 319 t06503 t06585)))
(.left false 968750000000000000000000000
(.left true 1005828380584716796875000000
(.right false 207500000000000000000000000
(.stop 255 t06489 t06584)
(.stop 255 t06489 t06585))
(.right false 207500000000000000000000000
(.stop 319 t06508 t06584)
(.stop 319 t06508 t06585)))
(.left true 1005828380584716796875000000
(.right false 207500000000000000000000000
(.stop 255 t06496 t06584)
(.stop 255 t06496 t06585))
(.right false 207500000000000000000000000
(.right true 13427734375000000000000000
(.stop 255 t06497 t06586)
(.stop 255 t06497 t06587))
(.stop 319 t06497 t06585)))))
(.left true 966129302978515625000000000
(.right false 207500000000000000000000000
(.left false 968750000000000000000000000
(.right true 36845703125000000000000000
(.stop 159 t06502 t06467)
(.stop 159 t06502 t06468))
(.right true 36845703125000000000000000
(.stop 191 t06503 t06467)
(.stop 159 t06503 t06468)))
(.left false 968750000000000000000000000
(.stop 319 t06502 t06344)
(.right true 36845703125000000000000000
(.stop 191 t06503 t06469)
(.stop 159 t06503 t06470))))
(.right false 207500000000000000000000000
(.left false 968750000000000000000000000
(.right true 36845703125000000000000000
(.stop 191 t06504 t06467)
(.stop 159 t06504 t06468))
(.right true 36845703125000000000000000
(.stop 255 t06507 t06467)
(.stop 159 t06507 t06468)))
(.left false 968750000000000000000000000
(.right true 36845703125000000000000000
(.stop 255 t06504 t06469)
(.stop 159 t06504 t06470))
(.right true 36845703125000000000000000
(.stop 255 t06507 t06469)
(.stop 159 t06507 t06470))))))))
(.left false 937500000000000000000000000
(.right true 6875000000000000000000000
(.left true 966129302978515625000000000
(.left false 906250000000000000000000000
(.stop 255 t06473 t06205)
(.stop 255 t06481 t06205))
(.left false 906250000000000000000000000
(.left true 1005828380584716796875000000
(.stop 255 t06476 t06205)
(.stop 255 t06477 t06205))
(.left true 1005828380584716796875000000
(.stop 255 t06478 t06205)
(.stop 319 t06483 t06205))))
(.left true 966129302978515625000000000
(.right true 23203125000000000000000000
(.left false 906250000000000000000000000
(.stop 255 t06473 t06235)
(.stop 319 t06481 t06235))
(.left false 906250000000000000000000000
(.right true 36845703125000000000000000
(.stop 191 t06473 t06471)
(.stop 159 t06473 t06472))
(.right true 36845703125000000000000000
(.stop 255 t06481 t06471)
(.stop 191 t06481 t06472))))
(.right true 23203125000000000000000000
(.left false 906250000000000000000000000
(.left true 1005828380584716796875000000
(.stop 255 t06476 t06235)
(.stop 255 t06477 t06235))
(.left true 1005828380584716796875000000
(.stop 255 t06478 t06235)
(.stop 319 t06483 t06235)))
(.left false 906250000000000000000000000
(.right true 36845703125000000000000000
(.stop 191 t06482 t06471)
(.stop 159 t06482 t06472))
(.right true 36845703125000000000000000
(.stop 255 t06484 t06471)
(.stop 159 t06484 t06472))))))
(.right true 6875000000000000000000000
(.left true 966129302978515625000000000
(.left false 968750000000000000000000000
(.stop 319 t06502 t06205)
(.stop 319 t06503 t06205))
(.left false 968750000000000000000000000
(.left true 1005828380584716796875000000
(.stop 255 t06489 t06205)
(.stop 359 t06508 t06205))
(.left true 1005828380584716796875000000
(.stop 319 t06496 t06205)
(.left false 984375000000000000000000000
(.stop 319 t06498 t06205)
(.stop 319 t06499 t06205)))))
(.left true 966129302978515625000000000
(.right true 23203125000000000000000000
(.left false 968750000000000000000000000
(.stop 319 t06502 t06235)
(.stop 359 t06503 t06235))
(.left false 968750000000000000000000000
(.right true 36845703125000000000000000
(.stop 255 t06502 t06471)
(.stop 255 t06502 t06472))
(.right true 36845703125000000000000000
(.stop 255 t06503 t06471)
(.stop 255 t06503 t06472))))
(.right true 23203125000000000000000000
(.left false 968750000000000000000000000
(.left true 1005828380584716796875000000
(.stop 255 t06489 t06235)
(.stop 359 t06508 t06235))
(.left true 1005828380584716796875000000
(.stop 319 t06496 t06235)
(.left false 984375000000000000000000000
(.stop 319 t06498 t06235)
(.stop 319 t06499 t06235))))
(.left false 968750000000000000000000000
(.right true 36845703125000000000000000
(.stop 319 t06504 t06471)
(.stop 191 t06504 t06472))
(.right true 36845703125000000000000000
(.stop 359 t06507 t06471)
(.stop 255 t06507 t06472))))))))
(.left false 937500000000000000000000000
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.left true 1131420135498046875000000000
(.left false 906250000000000000000000000
(.left true 1088459491729736328125000000
(.stop 319 t06531 t06195)
(.stop 255 t06520 t06195))
(.left true 1088459491729736328125000000
(.left false 921875000000000000000000000
(.stop 255 t06521 t06195)
(.stop 319 t06522 t06195))
(.left false 921875000000000000000000000
(.stop 255 t06523 t06195)
(.stop 319 t06524 t06195))))
(.left false 906250000000000000000000000
(.left true 1175496578216552734375000000
(.stop 255 t06525 t06195)
(.stop 159 t06526 t06195))
(.left true 1175496578216552734375000000
(.stop 359 t06536 t06195)
(.stop 255 t06529 t06195))))
(.left true 1131420135498046875000000000
(.right true 23203125000000000000000000
(.left false 906250000000000000000000000
(.left true 1088459491729736328125000000
(.stop 319 t06531 t06196)
(.stop 255 t06520 t06196))
(.left true 1088459491729736328125000000
(.right false 207500000000000000000000000
(.stop 255 t06532 t06584)
(.stop 255 t06532 t06585))
(.right false 207500000000000000000000000
(.stop 255 t06533 t06584)
(.stop 255 t06533 t06585))))
(.left false 906250000000000000000000000
(.right false 207500000000000000000000000
(.stop 159 t06530 t06343)
(.stop 159 t06530 t06344))
(.right false 207500000000000000000000000
(.stop 255 t06534 t06343)
(.stop 255 t06534 t06344))))
(.right true 23203125000000000000000000
(.left false 906250000000000000000000000
(.left true 1175496578216552734375000000
(.stop 191 t06525 t06196)
(.stop 127 t06526 t06196))
(.left true 1175496578216552734375000000
(.stop 319 t06536 t06196)
(.stop 191 t06529 t06196)))
(.left false 906250000000000000000000000
(.stop 127 t06535 t06197)
(.right false 207500000000000000000000000
(.stop 127 t06537 t06343)
(.stop 127 t06537 t06344))))))
(.left true 1131420135498046875000000000
(.right true 6875000000000000000000000
(.left false 906250000000000000000000000
(.left true 1088459491729736328125000000
(.stop 255 t06531 t06205)
(.stop 255 t06520 t06205))
(.left true 1088459491729736328125000000
(.left false 921875000000000000000000000
(.stop 255 t06521 t06205)
(.stop 319 t06522 t06205))
(.stop 359 t06533 t06205)))
(.right true 23203125000000000000000000
(.left false 906250000000000000000000000
(.left true 1088459491729736328125000000
(.stop 255 t06531 t06235)
(.stop 191 t06520 t06235))
(.left true 1088459491729736328125000000
(.stop 319 t06532 t06235)
(.stop 319 t06533 t06235)))
(.left false 906250000000000000000000000
(.stop 319 t06530 t06236)
(.left true 1088459491729736328125000000
(.stop 255 t06532 t06236)
(.stop 159 t06533 t06236)))))
(.right true 6875000000000000000000000
(.left false 906250000000000000000000000
(.left true 1175496578216552734375000000
(.stop 255 t06525 t06205)
(.stop 159 t06526 t06205))
(.left true 1175496578216552734375000000
(.stop 319 t06536 t06205)
(.stop 191 t06529 t06205)))
(.left false 906250000000000000000000000
(.right true 23203125000000000000000000
(.stop 255 t06535 t06235)
(.stop 127 t06535 t06236))
(.right true 23203125000000000000000000
(.left true 1175496578216552734375000000
(.stop 255 t06536 t06235)
(.stop 159 t06529 t06235))
(.stop 159 t06537 t06236))))))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.left true 1131420135498046875000000000
(.left false 968750000000000000000000000
(.left true 1088459491729736328125000000
(.left false 953125000000000000000000000
(.stop 319 t06540 t06195)
(.left true 1067393124103546142578125000
(.stop 319 t06572 t06195)
(.stop 319 t06573 t06195)))
(.left false 953125000000000000000000000
(.stop 319 t06544 t06195)
(.stop 359 t06545 t06195)))
(.left true 1088459491729736328125000000
(.left false 984375000000000000000000000
(.left true 1067393124103546142578125000
(.stop 319 t06574 t06195)
(.stop 319 t06575 t06195))
(.left true 1067393124103546142578125000
(.stop 319 t06576 t06195)
(.stop 319 t06577 t06195)))
(.left false 984375000000000000000000000
(.left true 1109801232814788818359375000
(.stop 319 t06578 t06195)
(.stop 319 t06579 t06195))
(.left true 1109801232814788818359375000
(.stop 359 t06580 t06195)
(.stop 319 t06581 t06195)))))
(.left false 968750000000000000000000000
(.left true 1175496578216552734375000000
(.left false 953125000000000000000000000
(.stop 319 t06552 t06195)
(.stop 319 t06553 t06195))
(.stop 319 t06566 t06195))
(.left true 1175496578216552734375000000
(.left false 984375000000000000000000000
(.stop 359 t06556 t06195)
(.left true 1153317987918853759765625000
(.stop 319 t06582 t06195)
(.stop 319 t06583 t06195)))
(.left false 984375000000000000000000000
(.stop 255 t06558 t06195)
(.stop 319 t06559 t06195)))))
(.left true 1131420135498046875000000000
(.right true 23203125000000000000000000
(.left false 968750000000000000000000000
(.left true 1088459491729736328125000000
(.right false 207500000000000000000000000
(.stop 359 t06560 t06584)
(.stop 319 t06560 t06585))
(.right false 207500000000000000000000000
(.stop 319 t06561 t06584)
(.stop 319 t06561 t06585)))
(.left true 1088459491729736328125000000
(.right false 207500000000000000000000000
(.left false 984375000000000000000000000
(.stop 255 t06546 t06584)
(.stop 319 t06547 t06584))
(.left false 984375000000000000000000000
(.stop 255 t06546 t06585)
(.stop 319 t06547 t06585)))
(.right false 207500000000000000000000000
(.left false 984375000000000000000000000
(.stop 255 t06550 t06584)
(.stop 255 t06551 t06584))
(.stop 359 t06563 t06585))))
(.left false 968750000000000000000000000
(.right false 207500000000000000000000000
(.right true 36845703125000000000000000
(.stop 159 t06569 t06467)
(.stop 127 t06569 t06468))
(.stop 319 t06569 t06344))
(.right false 207500000000000000000000000
(.right true 36845703125000000000000000
(.stop 191 t06564 t06467)
(.stop 127 t06564 t06468))
(.right true 36845703125000000000000000
(.stop 191 t06564 t06469)
(.stop 159 t06564 t06470)))))
(.right true 23203125000000000000000000
(.left false 968750000000000000000000000
(.left true 1175496578216552734375000000
(.right false 207500000000000000000000000
(.stop 255 t06565 t06584)
(.stop 255 t06565 t06585))
(.stop 255 t06566 t06196))
(.left true 1175496578216552734375000000
(.right false 207500000000000000000000000
(.stop 319 t06567 t06584)
(.stop 319 t06567 t06585))
(.right false 207500000000000000000000000
(.stop 255 t06568 t06584)
(.stop 255 t06568 t06585))))
(.left false 968750000000000000000000000
(.right false 207500000000000000000000000
(.stop 159 t06570 t06343)
(.stop 159 t06570 t06344))
(.right false 207500000000000000000000000
(.stop 191 t06571 t06343)
(.stop 191 t06571 t06344))))))
(.left true 1131420135498046875000000000
(.right true 6875000000000000000000000
(.left false 968750000000000000000000000
(.left true 1088459491729736328125000000
(.left false 953125000000000000000000000
(.stop 319 t06540 t06205)
(.stop 319 t06541 t06205))
(.left false 953125000000000000000000000
(.stop 319 t06544 t06205)
(.stop 319 t06545 t06205)))
(.left true 1088459491729736328125000000
(.left false 984375000000000000000000000
(.stop 359 t06546 t06205)
(.stop 359 t06547 t06205))
(.left false 984375000000000000000000000
(.stop 319 t06550 t06205)
(.stop 359 t06551 t06205))))
(.right true 23203125000000000000000000
(.left false 968750000000000000000000000
(.left true 1088459491729736328125000000
(.left false 953125000000000000000000000
(.stop 255 t06540 t06235)
(.stop 319 t06541 t06235))
(.left false 953125000000000000000000000
(.stop 255 t06544 t06235)
(.stop 255 t06545 t06235)))
(.left true 1088459491729736328125000000
(.left false 984375000000000000000000000
(.stop 319 t06546 t06235)
(.stop 319 t06547 t06235))
(.left false 984375000000000000000000000
(.stop 319 t06550 t06235)
(.stop 319 t06551 t06235))))
(.left false 968750000000000000000000000
(.right true 36845703125000000000000000
(.stop 255 t06569 t06471)
(.stop 159 t06569 t06472))
(.right true 36845703125000000000000000
(.stop 255 t06564 t06471)
(.stop 191 t06564 t06472)))))
(.right true 6875000000000000000000000
(.left false 968750000000000000000000000
(.left true 1175496578216552734375000000
(.left false 953125000000000000000000000
(.stop 255 t06552 t06205)
(.stop 319 t06553 t06205))
(.stop 319 t06566 t06205))
(.left true 1175496578216552734375000000
(.left false 984375000000000000000000000
(.stop 319 t06556 t06205)
(.stop 319 t06557 t06205))
(.left false 984375000000000000000000000
(.stop 255 t06558 t06205)
(.stop 255 t06559 t06205))))
(.left false 968750000000000000000000000
(.right true 23203125000000000000000000
(.left true 1175496578216552734375000000
(.stop 319 t06565 t06235)
(.stop 191 t06566 t06235))
(.stop 255 t06570 t06236))
(.right true 23203125000000000000000000
(.left true 1175496578216552734375000000
(.left false 984375000000000000000000000
(.stop 255 t06556 t06235)
(.stop 255 t06557 t06235))
(.stop 255 t06568 t06235))
(.left true 1175496578216552734375000000
(.stop 191 t06567 t06236)
(.stop 127 t06568 t06236))))))))))))
(.left false 875000000000000000000000000
(.left true 1624755859375000000000000000
(.left true 1413116455078125000000000000
(.left false 812500000000000000000000000
(.right false 166000000000000000000000000
(.left true 1314563751220703125000000000
(.right false 83000000000000000000000000
(.left false 781250000000000000000000000
(.stop 95 t06588 t06217)
(.stop 95 t06589 t06217))
(.left false 781250000000000000000000000
(.stop 95 t06588 t06219)
(.stop 95 t06589 t06219)))
(.stop 95 t06590 t06213))
(.left true 1314563751220703125000000000
(.right false 249000000000000000000000000
(.left false 781250000000000000000000000
(.stop 95 t06588 t06204)
(.stop 95 t06589 t06204))
(.stop 127 t06591 t06207))
(.stop 95 t06590 t06215)))
(.right false 166000000000000000000000000
(.left true 1314563751220703125000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t06592 t06182)
(.stop 127 t06593 t06182))
(.left false 843750000000000000000000000
(.stop 95 t06592 t06193)
(.stop 127 t06593 t06193)))
(.right true 6875000000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t06592 t06187)
(.stop 127 t06593 t06187))
(.left false 843750000000000000000000000
(.stop 95 t06592 t06256)
(.stop 159 t06593 t06256))))
(.right false 83000000000000000000000000
(.stop 127 t06594 t06217)
(.left false 843750000000000000000000000
(.stop 95 t06595 t06219)
(.stop 95 t06596 t06219))))
(.right false 249000000000000000000000000
(.left true 1314563751220703125000000000
(.left false 843750000000000000000000000
(.stop 127 t06592 t06204)
(.right true 6875000000000000000000000
(.stop 127 t06593 t06195)
(.stop 127 t06593 t06200)))
(.stop 127 t06594 t06204))
(.left true 1314563751220703125000000000
(.left false 843750000000000000000000000
(.stop 127 t06592 t06207)
(.stop 191 t06593 t06207))
(.stop 95 t06594 t06207)))))
(.left false 812500000000000000000000000
(.stop 95 t06597 t06224)
(.right false 166000000000000000000000000
(.stop 95 t06598 t06213)
(.left true 1516475677490234375000000000
(.stop 63 t06599 t06215)
(.stop 47 t06600 t06215)))))
(.left true 1856536865234375000000000000
(.left false 812500000000000000000000000
(.stop 47 t06601 t06224)
(.stop 47 t06602 t06224))
(.stop 47 t06603 t06224)))
(.left true 1624755859375000000000000000
(.left true 1413116455078125000000000000
(.right false 166000000000000000000000000
(.left false 937500000000000000000000000
(.right false 83000000000000000000000000
(.left true 1314563751220703125000000000
(.right true 6875000000000000000000000
(.left false 906250000000000000000000000
(.stop 159 t06604 t06182)
(.stop 255 t06605 t06182))
(.left false 906250000000000000000000000
(.right true 23203125000000000000000000
(.stop 127 t06604 t06185)
(.stop 95 t06604 t06186))
(.right true 23203125000000000000000000
(.stop 127 t06605 t06185)
(.stop 95 t06605 t06186))))
(.right true 6875000000000000000000000
(.stop 159 t06606 t06182)
(.stop 191 t06606 t06193)))
(.left true 1314563751220703125000000000
(.right true 6875000000000000000000000
(.left false 906250000000000000000000000
(.stop 159 t06604 t06187)
(.stop 255 t06605 t06187))
(.right true 23203125000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t06604 t06188)
(.stop 159 t06605 t06188))
(.stop 127 t06607 t06189)))
(.right true 6875000000000000000000000
(.stop 159 t06606 t06187)
(.left false 906250000000000000000000000
(.stop 95 t06608 t06256)
(.stop 95 t06609 t06256)))))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 1314563751220703125000000000
(.left false 968750000000000000000000000
(.left true 1267054080963134765625000000
(.stop 191 t06610 t06182)
(.stop 127 t06611 t06182))
(.left true 1267054080963134765625000000
(.right false 41500000000000000000000000
(.stop 255 t06612 t06426)
(.stop 255 t06612 t06427))
(.stop 159 t06613 t06182)))
(.left false 968750000000000000000000000
(.stop 127 t06614 t06182)
(.stop 127 t06615 t06182)))
(.left true 1314563751220703125000000000
(.right true 23203125000000000000000000
(.left false 968750000000000000000000000
(.stop 191 t06616 t06185)
(.right false 41500000000000000000000000
(.stop 191 t06617 t06339)
(.stop 191 t06617 t06340)))
(.left false 968750000000000000000000000
(.stop 95 t06616 t06186)
(.stop 95 t06617 t06186)))
(.left false 968750000000000000000000000
(.stop 127 t06614 t06193)
(.stop 127 t06615 t06193))))
(.right true 6875000000000000000000000
(.left true 1314563751220703125000000000
(.left false 968750000000000000000000000
(.left true 1267054080963134765625000000
(.stop 191 t06610 t06187)
(.stop 127 t06611 t06187))
(.left true 1267054080963134765625000000
(.stop 319 t06612 t06187)
(.stop 159 t06613 t06187)))
(.left false 968750000000000000000000000
(.stop 127 t06614 t06187)
(.stop 127 t06615 t06187)))
(.left true 1314563751220703125000000000
(.right true 23203125000000000000000000
(.left false 968750000000000000000000000
(.right false 124500000000000000000000000
(.stop 159 t06616 t06329)
(.stop 159 t06616 t06330))
(.right false 124500000000000000000000000
(.stop 191 t06617 t06329)
(.stop 191 t06617 t06330)))
(.left false 968750000000000000000000000
(.stop 127 t06616 t06189)
(.stop 127 t06617 t06189)))
(.left false 968750000000000000000000000
(.stop 127 t06614 t06256)
(.right true 23203125000000000000000000
(.stop 127 t06615 t06188)
(.stop 95 t06615 t06189)))))))
(.left false 937500000000000000000000000
(.right false 249000000000000000000000000
(.left true 1314563751220703125000000000
(.right true 6875000000000000000000000
(.left false 906250000000000000000000000
(.stop 159 t06604 t06195)
(.stop 191 t06605 t06195))
(.left false 906250000000000000000000000
(.right true 23203125000000000000000000
(.stop 127 t06604 t06196)
(.stop 95 t06604 t06197))
(.right true 23203125000000000000000000
(.stop 159 t06605 t06196)
(.stop 95 t06605 t06197))))
(.left false 906250000000000000000000000
(.stop 95 t06608 t06204)
(.stop 127 t06609 t06204)))
(.left true 1314563751220703125000000000
(.left false 906250000000000000000000000
(.right true 6875000000000000000000000
(.stop 159 t06604 t06205)
(.stop 159 t06604 t06206))
(.right true 6875000000000000000000000
(.stop 191 t06605 t06205)
(.right true 23203125000000000000000000
(.stop 159 t06605 t06235)
(.stop 95 t06605 t06236))))
(.left false 906250000000000000000000000
(.stop 95 t06608 t06207)
(.stop 127 t06609 t06207))))
(.right false 249000000000000000000000000
(.left true 1314563751220703125000000000
(.right true 6875000000000000000000000
(.left false 968750000000000000000000000
(.stop 359 t06616 t06195)
(.left true 1267054080963134765625000000
(.stop 255 t06612 t06195)
(.stop 159 t06613 t06195)))
(.left false 968750000000000000000000000
(.right true 23203125000000000000000000
(.stop 191 t06616 t06196)
(.stop 127 t06616 t06197))
(.right true 23203125000000000000000000
(.left true 1267054080963134765625000000
(.stop 191 t06612 t06196)
(.stop 127 t06613 t06196))
(.stop 127 t06617 t06197))))
(.left false 968750000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t06614 t06195)
(.stop 127 t06614 t06200))
(.right true 6875000000000000000000000
(.stop 127 t06615 t06195)
(.stop 127 t06615 t06200))))
(.left true 1314563751220703125000000000
(.left false 968750000000000000000000000
(.right true 6875000000000000000000000
(.stop 319 t06616 t06205)
(.right true 23203125000000000000000000
(.stop 191 t06616 t06235)
(.stop 127 t06616 t06236)))
(.right true 6875000000000000000000000
(.left true 1267054080963134765625000000
(.stop 255 t06612 t06205)
(.stop 159 t06613 t06205))
(.right true 23203125000000000000000000
(.stop 255 t06617 t06235)
(.stop 127 t06617 t06236))))
(.left false 968750000000000000000000000
(.stop 159 t06614 t06207)
(.right true 6875000000000000000000000
(.stop 127 t06615 t06205)
(.stop 127 t06615 t06206)))))))
(.left false 937500000000000000000000000
(.right false 166000000000000000000000000
(.left true 1516475677490234375000000000
(.stop 95 t06618 t06213)
(.stop 63 t06619 t06213))
(.left true 1516475677490234375000000000
(.right false 249000000000000000000000000
(.stop 95 t06618 t06204)
(.stop 95 t06618 t06207))
(.stop 63 t06619 t06215)))
(.right false 166000000000000000000000000
(.left true 1516475677490234375000000000
(.right false 83000000000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t06620 t06217)
(.stop 95 t06621 t06217))
(.left false 968750000000000000000000000
(.stop 95 t06620 t06219)
(.stop 95 t06621 t06219)))
(.stop 95 t06622 t06213))
(.left true 1516475677490234375000000000
(.right false 249000000000000000000000000
(.stop 159 t06623 t06204)
(.stop 127 t06623 t06207))
(.stop 95 t06622 t06215)))))
(.left false 937500000000000000000000000
(.left true 1856536865234375000000000000
(.stop 47 t06624 t06224)
(.stop 31 t06625 t06224))
(.left true 1856536865234375000000000000
(.stop 63 t06626 t06224)
(.stop 31 t06627 t06224))))))
(.left true 3349609375000000000000000000
(.left false 875000000000000000000000000
(.left true 2681884765625000000000000000
(.stop 47 t06628 t06224)
(.stop 23 t06629 t06224))
(.left true 2681884765625000000000000000
(.left false 937500000000000000000000000
(.stop 31 t06630 t06224)
(.stop 31 t06631 t06224))
(.stop 47 t06632 t06224)))
(.left false 875000000000000000000000000
(.left true 4119873046875000000000000000
(.stop 15 t06633 t06224)
(.stop 15 t06634 t06224))
(.left true 4119873046875000000000000000
(.stop 23 t06635 t06224)
(.left false 937500000000000000000000000
(.stop 15 t06636 t06224)
(.stop 15 t06637 t06224)))))))))

theorem tree00_ok : Route.test 92 359 60662734024905 tree00 x0 y0 = true := by
  decide +kernel

theorem proved (h : row ∈ pairs) : Packed.Proved (valid_wide row.band) (valid_narrow row.band)
    (pairForm row h) 92 359 row.intermediate := by
  intro i j hi hj
  have ha : i = false := hi.resolve_right (by norm_num [wide,row,Band.L])
  have hb : j = false := hj.resolve_right (by norm_num [narrow,row,Band.L])
  subst i j
  exact Route.sound (gx_ok h) (gy_ok h) x0_ok y0_ok tree00_ok

end Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R017
