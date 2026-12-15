import Subthree.CheckedTree
import Subthree.Sides.Part326
import Subthree.Sides.Part327
import Subthree.Sides.Part328
import Subthree.Sides.Part329
import Subthree.Sides.Part330
import Subthree.Sides.Part331

/-! All 1919 leaves for one intermediate bound. -/
noncomputable section
namespace Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R052
open Curve Tables Kernel

set_option maxHeartbeats 1500000000
set_option maxRecDepth 100000

def row : PairRow := ⟨.b4,12,10,-3,87078508,61276058313644⟩
theorem member : row ∈ pairs := by decide +kernel
def gx : Grid := ⟨240,92,0,30⟩
def gy : Grid := ⟨200,92,0,0⟩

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

def t26154 : Card gx false := ⟨Group326.side26154,Group326.side26154_sound⟩
def t26155 : Card gy true := ⟨Group326.side26155,Group326.side26155_sound⟩
def t26156 : Card gy true := ⟨Group326.side26156,Group326.side26156_sound⟩
def t26157 : Card gx false := ⟨Group326.side26157,Group326.side26157_sound⟩
def t26158 : Card gy true := ⟨Group326.side26158,Group326.side26158_sound⟩
def t26159 : Card gx false := ⟨Group326.side26159,Group326.side26159_sound⟩
def t26160 : Card gx false := ⟨Group326.side26160,Group326.side26160_sound⟩
def t26161 : Card gx false := ⟨Group326.side26161,Group326.side26161_sound⟩
def t26162 : Card gy true := ⟨Group326.side26162,Group326.side26162_sound⟩
def t26163 : Card gy true := ⟨Group326.side26163,Group326.side26163_sound⟩
def t26164 : Card gx false := ⟨Group326.side26164,Group326.side26164_sound⟩
def t26165 : Card gx false := ⟨Group326.side26165,Group326.side26165_sound⟩
def t26166 : Card gy true := ⟨Group326.side26166,Group326.side26166_sound⟩
def t26167 : Card gy true := ⟨Group326.side26167,Group326.side26167_sound⟩
def t26168 : Card gy true := ⟨Group326.side26168,Group326.side26168_sound⟩
def t26169 : Card gy true := ⟨Group326.side26169,Group326.side26169_sound⟩
def t26170 : Card gy true := ⟨Group326.side26170,Group326.side26170_sound⟩
def t26171 : Card gx false := ⟨Group326.side26171,Group326.side26171_sound⟩
def t26172 : Card gx false := ⟨Group326.side26172,Group326.side26172_sound⟩
def t26173 : Card gy true := ⟨Group326.side26173,Group326.side26173_sound⟩
def t26174 : Card gy true := ⟨Group326.side26174,Group326.side26174_sound⟩
def t26175 : Card gy true := ⟨Group326.side26175,Group326.side26175_sound⟩
def t26176 : Card gy true := ⟨Group326.side26176,Group326.side26176_sound⟩
def t26177 : Card gy true := ⟨Group326.side26177,Group326.side26177_sound⟩
def t26178 : Card gy true := ⟨Group326.side26178,Group326.side26178_sound⟩
def t26179 : Card gx false := ⟨Group326.side26179,Group326.side26179_sound⟩
def t26180 : Card gx false := ⟨Group326.side26180,Group326.side26180_sound⟩
def t26181 : Card gx false := ⟨Group326.side26181,Group326.side26181_sound⟩
def t26182 : Card gx false := ⟨Group326.side26182,Group326.side26182_sound⟩
def t26183 : Card gx false := ⟨Group326.side26183,Group326.side26183_sound⟩
def t26184 : Card gx false := ⟨Group326.side26184,Group326.side26184_sound⟩
def t26185 : Card gy true := ⟨Group326.side26185,Group326.side26185_sound⟩
def t26186 : Card gy true := ⟨Group326.side26186,Group326.side26186_sound⟩
def t26187 : Card gx false := ⟨Group326.side26187,Group326.side26187_sound⟩
def t26188 : Card gx false := ⟨Group326.side26188,Group326.side26188_sound⟩
def t26189 : Card gx false := ⟨Group326.side26189,Group326.side26189_sound⟩
def t26190 : Card gx false := ⟨Group326.side26190,Group326.side26190_sound⟩
def t26191 : Card gx false := ⟨Group326.side26191,Group326.side26191_sound⟩
def t26192 : Card gy true := ⟨Group326.side26192,Group326.side26192_sound⟩
def t26193 : Card gy true := ⟨Group326.side26193,Group326.side26193_sound⟩
def t26194 : Card gx false := ⟨Group326.side26194,Group326.side26194_sound⟩
def t26195 : Card gx false := ⟨Group326.side26195,Group326.side26195_sound⟩
def t26196 : Card gx false := ⟨Group326.side26196,Group326.side26196_sound⟩
def t26197 : Card gx false := ⟨Group326.side26197,Group326.side26197_sound⟩
def t26198 : Card gx false := ⟨Group326.side26198,Group326.side26198_sound⟩
def t26199 : Card gy true := ⟨Group326.side26199,Group326.side26199_sound⟩
def t26200 : Card gy true := ⟨Group326.side26200,Group326.side26200_sound⟩
def t26201 : Card gx false := ⟨Group326.side26201,Group326.side26201_sound⟩
def t26202 : Card gx false := ⟨Group326.side26202,Group326.side26202_sound⟩
def t26203 : Card gx false := ⟨Group326.side26203,Group326.side26203_sound⟩
def t26204 : Card gx false := ⟨Group326.side26204,Group326.side26204_sound⟩
def t26205 : Card gx false := ⟨Group326.side26205,Group326.side26205_sound⟩
def t26206 : Card gx false := ⟨Group326.side26206,Group326.side26206_sound⟩
def t26207 : Card gy true := ⟨Group326.side26207,Group326.side26207_sound⟩
def t26208 : Card gy true := ⟨Group326.side26208,Group326.side26208_sound⟩
def t26209 : Card gx false := ⟨Group326.side26209,Group326.side26209_sound⟩
def t26210 : Card gx false := ⟨Group326.side26210,Group326.side26210_sound⟩
def t26211 : Card gy true := ⟨Group326.side26211,Group326.side26211_sound⟩
def t26212 : Card gy true := ⟨Group326.side26212,Group326.side26212_sound⟩
def t26213 : Card gx false := ⟨Group326.side26213,Group326.side26213_sound⟩
def t26214 : Card gy true := ⟨Group326.side26214,Group326.side26214_sound⟩
def t26215 : Card gx false := ⟨Group326.side26215,Group326.side26215_sound⟩
def t26216 : Card gy true := ⟨Group326.side26216,Group326.side26216_sound⟩
def t26217 : Card gx false := ⟨Group326.side26217,Group326.side26217_sound⟩
def t26218 : Card gx false := ⟨Group327.side26218,Group327.side26218_sound⟩
def t26219 : Card gx false := ⟨Group327.side26219,Group327.side26219_sound⟩
def t26220 : Card gx false := ⟨Group327.side26220,Group327.side26220_sound⟩
def t26221 : Card gy true := ⟨Group327.side26221,Group327.side26221_sound⟩
def t26222 : Card gy true := ⟨Group327.side26222,Group327.side26222_sound⟩
def t26223 : Card gx false := ⟨Group327.side26223,Group327.side26223_sound⟩
def t26224 : Card gx false := ⟨Group327.side26224,Group327.side26224_sound⟩
def t26225 : Card gx false := ⟨Group327.side26225,Group327.side26225_sound⟩
def t26226 : Card gx false := ⟨Group327.side26226,Group327.side26226_sound⟩
def t26227 : Card gx false := ⟨Group327.side26227,Group327.side26227_sound⟩
def t26228 : Card gx false := ⟨Group327.side26228,Group327.side26228_sound⟩
def t26229 : Card gx false := ⟨Group327.side26229,Group327.side26229_sound⟩
def t26230 : Card gy true := ⟨Group327.side26230,Group327.side26230_sound⟩
def t26231 : Card gx false := ⟨Group327.side26231,Group327.side26231_sound⟩
def t26232 : Card gx false := ⟨Group327.side26232,Group327.side26232_sound⟩
def t26233 : Card gy true := ⟨Group327.side26233,Group327.side26233_sound⟩
def t26234 : Card gy true := ⟨Group327.side26234,Group327.side26234_sound⟩
def t26235 : Card gy true := ⟨Group327.side26235,Group327.side26235_sound⟩
def t26236 : Card gy true := ⟨Group327.side26236,Group327.side26236_sound⟩
def t26237 : Card gy true := ⟨Group327.side26237,Group327.side26237_sound⟩
def t26238 : Card gy true := ⟨Group327.side26238,Group327.side26238_sound⟩
def t26239 : Card gy true := ⟨Group327.side26239,Group327.side26239_sound⟩
def t26240 : Card gy true := ⟨Group327.side26240,Group327.side26240_sound⟩
def t26241 : Card gx false := ⟨Group327.side26241,Group327.side26241_sound⟩
def t26242 : Card gy true := ⟨Group327.side26242,Group327.side26242_sound⟩
def t26243 : Card gx false := ⟨Group327.side26243,Group327.side26243_sound⟩
def t26244 : Card gy true := ⟨Group327.side26244,Group327.side26244_sound⟩
def t26245 : Card gy true := ⟨Group327.side26245,Group327.side26245_sound⟩
def t26246 : Card gx false := ⟨Group327.side26246,Group327.side26246_sound⟩
def t26247 : Card gx false := ⟨Group327.side26247,Group327.side26247_sound⟩
def t26248 : Card gx false := ⟨Group327.side26248,Group327.side26248_sound⟩
def t26249 : Card gx false := ⟨Group327.side26249,Group327.side26249_sound⟩
def t26250 : Card gx false := ⟨Group327.side26250,Group327.side26250_sound⟩
def t26251 : Card gx false := ⟨Group327.side26251,Group327.side26251_sound⟩
def t26252 : Card gx false := ⟨Group327.side26252,Group327.side26252_sound⟩
def t26253 : Card gx false := ⟨Group327.side26253,Group327.side26253_sound⟩
def t26254 : Card gy true := ⟨Group327.side26254,Group327.side26254_sound⟩
def t26255 : Card gy true := ⟨Group327.side26255,Group327.side26255_sound⟩
def t26256 : Card gx false := ⟨Group327.side26256,Group327.side26256_sound⟩
def t26257 : Card gx false := ⟨Group327.side26257,Group327.side26257_sound⟩
def t26258 : Card gx false := ⟨Group327.side26258,Group327.side26258_sound⟩
def t26259 : Card gy true := ⟨Group327.side26259,Group327.side26259_sound⟩
def t26260 : Card gx false := ⟨Group327.side26260,Group327.side26260_sound⟩
def t26261 : Card gy true := ⟨Group327.side26261,Group327.side26261_sound⟩
def t26262 : Card gy true := ⟨Group327.side26262,Group327.side26262_sound⟩
def t26263 : Card gy true := ⟨Group327.side26263,Group327.side26263_sound⟩
def t26264 : Card gy true := ⟨Group327.side26264,Group327.side26264_sound⟩
def t26265 : Card gy true := ⟨Group327.side26265,Group327.side26265_sound⟩
def t26266 : Card gx false := ⟨Group327.side26266,Group327.side26266_sound⟩
def t26267 : Card gx false := ⟨Group327.side26267,Group327.side26267_sound⟩
def t26268 : Card gx false := ⟨Group327.side26268,Group327.side26268_sound⟩
def t26269 : Card gx false := ⟨Group327.side26269,Group327.side26269_sound⟩
def t26270 : Card gx false := ⟨Group327.side26270,Group327.side26270_sound⟩
def t26271 : Card gx false := ⟨Group327.side26271,Group327.side26271_sound⟩
def t26272 : Card gx false := ⟨Group327.side26272,Group327.side26272_sound⟩
def t26273 : Card gx false := ⟨Group327.side26273,Group327.side26273_sound⟩
def t26274 : Card gy true := ⟨Group327.side26274,Group327.side26274_sound⟩
def t26275 : Card gy true := ⟨Group327.side26275,Group327.side26275_sound⟩
def t26276 : Card gy true := ⟨Group327.side26276,Group327.side26276_sound⟩
def t26277 : Card gx false := ⟨Group327.side26277,Group327.side26277_sound⟩
def t26278 : Card gx false := ⟨Group327.side26278,Group327.side26278_sound⟩
def t26279 : Card gx false := ⟨Group327.side26279,Group327.side26279_sound⟩
def t26280 : Card gx false := ⟨Group327.side26280,Group327.side26280_sound⟩
def t26281 : Card gx false := ⟨Group327.side26281,Group327.side26281_sound⟩
def t26282 : Card gx false := ⟨Group327.side26282,Group327.side26282_sound⟩
def t26283 : Card gx false := ⟨Group327.side26283,Group327.side26283_sound⟩
def t26284 : Card gx false := ⟨Group327.side26284,Group327.side26284_sound⟩
def t26285 : Card gy true := ⟨Group327.side26285,Group327.side26285_sound⟩
def t26286 : Card gx false := ⟨Group327.side26286,Group327.side26286_sound⟩
def t26287 : Card gy true := ⟨Group327.side26287,Group327.side26287_sound⟩
def t26288 : Card gy true := ⟨Group327.side26288,Group327.side26288_sound⟩
def t26289 : Card gx false := ⟨Group327.side26289,Group327.side26289_sound⟩
def t26290 : Card gx false := ⟨Group327.side26290,Group327.side26290_sound⟩
def t26291 : Card gx false := ⟨Group327.side26291,Group327.side26291_sound⟩
def t26292 : Card gx false := ⟨Group327.side26292,Group327.side26292_sound⟩
def t26293 : Card gy true := ⟨Group327.side26293,Group327.side26293_sound⟩
def t26294 : Card gy true := ⟨Group327.side26294,Group327.side26294_sound⟩
def t26295 : Card gx false := ⟨Group327.side26295,Group327.side26295_sound⟩
def t26296 : Card gx false := ⟨Group327.side26296,Group327.side26296_sound⟩
def t26297 : Card gx false := ⟨Group328.side26297,Group328.side26297_sound⟩
def t26298 : Card gx false := ⟨Group328.side26298,Group328.side26298_sound⟩
def t26299 : Card gx false := ⟨Group328.side26299,Group328.side26299_sound⟩
def t26300 : Card gx false := ⟨Group328.side26300,Group328.side26300_sound⟩
def t26301 : Card gx false := ⟨Group328.side26301,Group328.side26301_sound⟩
def t26302 : Card gx false := ⟨Group328.side26302,Group328.side26302_sound⟩
def t26303 : Card gy true := ⟨Group328.side26303,Group328.side26303_sound⟩
def t26304 : Card gx false := ⟨Group328.side26304,Group328.side26304_sound⟩
def t26305 : Card gx false := ⟨Group328.side26305,Group328.side26305_sound⟩
def t26306 : Card gx false := ⟨Group328.side26306,Group328.side26306_sound⟩
def t26307 : Card gx false := ⟨Group328.side26307,Group328.side26307_sound⟩
def t26308 : Card gx false := ⟨Group328.side26308,Group328.side26308_sound⟩
def t26309 : Card gx false := ⟨Group328.side26309,Group328.side26309_sound⟩
def t26310 : Card gx false := ⟨Group328.side26310,Group328.side26310_sound⟩
def t26311 : Card gx false := ⟨Group328.side26311,Group328.side26311_sound⟩
def t26312 : Card gx false := ⟨Group328.side26312,Group328.side26312_sound⟩
def t26313 : Card gx false := ⟨Group328.side26313,Group328.side26313_sound⟩
def t26314 : Card gx false := ⟨Group328.side26314,Group328.side26314_sound⟩
def t26315 : Card gx false := ⟨Group328.side26315,Group328.side26315_sound⟩
def t26316 : Card gx false := ⟨Group328.side26316,Group328.side26316_sound⟩
def t26317 : Card gx false := ⟨Group328.side26317,Group328.side26317_sound⟩
def t26318 : Card gx false := ⟨Group328.side26318,Group328.side26318_sound⟩
def t26319 : Card gx false := ⟨Group328.side26319,Group328.side26319_sound⟩
def t26320 : Card gx false := ⟨Group328.side26320,Group328.side26320_sound⟩
def t26321 : Card gx false := ⟨Group328.side26321,Group328.side26321_sound⟩
def t26322 : Card gx false := ⟨Group328.side26322,Group328.side26322_sound⟩
def t26323 : Card gx false := ⟨Group328.side26323,Group328.side26323_sound⟩
def t26324 : Card gx false := ⟨Group328.side26324,Group328.side26324_sound⟩
def t26325 : Card gx false := ⟨Group328.side26325,Group328.side26325_sound⟩
def t26326 : Card gx false := ⟨Group328.side26326,Group328.side26326_sound⟩
def t26327 : Card gy true := ⟨Group328.side26327,Group328.side26327_sound⟩
def t26328 : Card gx false := ⟨Group328.side26328,Group328.side26328_sound⟩
def t26329 : Card gx false := ⟨Group328.side26329,Group328.side26329_sound⟩
def t26330 : Card gx false := ⟨Group328.side26330,Group328.side26330_sound⟩
def t26331 : Card gx false := ⟨Group328.side26331,Group328.side26331_sound⟩
def t26332 : Card gx false := ⟨Group328.side26332,Group328.side26332_sound⟩
def t26333 : Card gx false := ⟨Group328.side26333,Group328.side26333_sound⟩
def t26334 : Card gy true := ⟨Group328.side26334,Group328.side26334_sound⟩
def t26335 : Card gy true := ⟨Group328.side26335,Group328.side26335_sound⟩
def t26336 : Card gy true := ⟨Group328.side26336,Group328.side26336_sound⟩
def t26337 : Card gy true := ⟨Group328.side26337,Group328.side26337_sound⟩
def t26338 : Card gx false := ⟨Group328.side26338,Group328.side26338_sound⟩
def t26339 : Card gx false := ⟨Group328.side26339,Group328.side26339_sound⟩
def t26340 : Card gx false := ⟨Group328.side26340,Group328.side26340_sound⟩
def t26341 : Card gx false := ⟨Group328.side26341,Group328.side26341_sound⟩
def t26342 : Card gx false := ⟨Group328.side26342,Group328.side26342_sound⟩
def t26343 : Card gx false := ⟨Group328.side26343,Group328.side26343_sound⟩
def t26344 : Card gx false := ⟨Group328.side26344,Group328.side26344_sound⟩
def t26345 : Card gx false := ⟨Group328.side26345,Group328.side26345_sound⟩
def t26346 : Card gx false := ⟨Group328.side26346,Group328.side26346_sound⟩
def t26347 : Card gx false := ⟨Group328.side26347,Group328.side26347_sound⟩
def t26348 : Card gx false := ⟨Group328.side26348,Group328.side26348_sound⟩
def t26349 : Card gx false := ⟨Group328.side26349,Group328.side26349_sound⟩
def t26350 : Card gx false := ⟨Group328.side26350,Group328.side26350_sound⟩
def t26351 : Card gx false := ⟨Group328.side26351,Group328.side26351_sound⟩
def t26352 : Card gx false := ⟨Group328.side26352,Group328.side26352_sound⟩
def t26353 : Card gx false := ⟨Group328.side26353,Group328.side26353_sound⟩
def t26354 : Card gx false := ⟨Group328.side26354,Group328.side26354_sound⟩
def t26355 : Card gx false := ⟨Group328.side26355,Group328.side26355_sound⟩
def t26356 : Card gx false := ⟨Group328.side26356,Group328.side26356_sound⟩
def t26357 : Card gx false := ⟨Group328.side26357,Group328.side26357_sound⟩
def t26358 : Card gx false := ⟨Group328.side26358,Group328.side26358_sound⟩
def t26359 : Card gx false := ⟨Group328.side26359,Group328.side26359_sound⟩
def t26360 : Card gx false := ⟨Group328.side26360,Group328.side26360_sound⟩
def t26361 : Card gx false := ⟨Group328.side26361,Group328.side26361_sound⟩
def t26362 : Card gx false := ⟨Group328.side26362,Group328.side26362_sound⟩
def t26363 : Card gx false := ⟨Group328.side26363,Group328.side26363_sound⟩
def t26364 : Card gx false := ⟨Group328.side26364,Group328.side26364_sound⟩
def t26365 : Card gx false := ⟨Group328.side26365,Group328.side26365_sound⟩
def t26366 : Card gx false := ⟨Group328.side26366,Group328.side26366_sound⟩
def t26367 : Card gx false := ⟨Group328.side26367,Group328.side26367_sound⟩
def t26368 : Card gx false := ⟨Group328.side26368,Group328.side26368_sound⟩
def t26369 : Card gx false := ⟨Group328.side26369,Group328.side26369_sound⟩
def t26370 : Card gx false := ⟨Group328.side26370,Group328.side26370_sound⟩
def t26371 : Card gx false := ⟨Group328.side26371,Group328.side26371_sound⟩
def t26372 : Card gx false := ⟨Group328.side26372,Group328.side26372_sound⟩
def t26373 : Card gx false := ⟨Group328.side26373,Group328.side26373_sound⟩
def t26374 : Card gx false := ⟨Group328.side26374,Group328.side26374_sound⟩
def t26375 : Card gx false := ⟨Group328.side26375,Group328.side26375_sound⟩
def t26376 : Card gx false := ⟨Group328.side26376,Group328.side26376_sound⟩
def t26377 : Card gx false := ⟨Group328.side26377,Group328.side26377_sound⟩
def t26378 : Card gx false := ⟨Group328.side26378,Group328.side26378_sound⟩
def t26379 : Card gy true := ⟨Group328.side26379,Group328.side26379_sound⟩
def t26380 : Card gx false := ⟨Group328.side26380,Group328.side26380_sound⟩
def t26381 : Card gx false := ⟨Group328.side26381,Group328.side26381_sound⟩
def t26382 : Card gy true := ⟨Group328.side26382,Group328.side26382_sound⟩
def t26383 : Card gx false := ⟨Group328.side26383,Group328.side26383_sound⟩
def t26384 : Card gx false := ⟨Group328.side26384,Group328.side26384_sound⟩
def t26385 : Card gx false := ⟨Group328.side26385,Group328.side26385_sound⟩
def t26386 : Card gx false := ⟨Group328.side26386,Group328.side26386_sound⟩
def t26387 : Card gx false := ⟨Group328.side26387,Group328.side26387_sound⟩
def t26388 : Card gx false := ⟨Group328.side26388,Group328.side26388_sound⟩
def t26389 : Card gx false := ⟨Group328.side26389,Group328.side26389_sound⟩
def t26390 : Card gx false := ⟨Group328.side26390,Group328.side26390_sound⟩
def t26391 : Card gx false := ⟨Group328.side26391,Group328.side26391_sound⟩
def t26392 : Card gx false := ⟨Group328.side26392,Group328.side26392_sound⟩
def t26393 : Card gx false := ⟨Group328.side26393,Group328.side26393_sound⟩
def t26394 : Card gx false := ⟨Group328.side26394,Group328.side26394_sound⟩
def t26395 : Card gx false := ⟨Group328.side26395,Group328.side26395_sound⟩
def t26396 : Card gx false := ⟨Group328.side26396,Group328.side26396_sound⟩
def t26397 : Card gx false := ⟨Group328.side26397,Group328.side26397_sound⟩
def t26398 : Card gx false := ⟨Group328.side26398,Group328.side26398_sound⟩
def t26399 : Card gx false := ⟨Group328.side26399,Group328.side26399_sound⟩
def t26400 : Card gx false := ⟨Group328.side26400,Group328.side26400_sound⟩
def t26401 : Card gx false := ⟨Group328.side26401,Group328.side26401_sound⟩
def t26402 : Card gx false := ⟨Group328.side26402,Group328.side26402_sound⟩
def t26403 : Card gx false := ⟨Group328.side26403,Group328.side26403_sound⟩
def t26404 : Card gx false := ⟨Group329.side26404,Group329.side26404_sound⟩
def t26405 : Card gx false := ⟨Group329.side26405,Group329.side26405_sound⟩
def t26406 : Card gy true := ⟨Group329.side26406,Group329.side26406_sound⟩
def t26407 : Card gx false := ⟨Group329.side26407,Group329.side26407_sound⟩
def t26408 : Card gx false := ⟨Group329.side26408,Group329.side26408_sound⟩
def t26409 : Card gx false := ⟨Group329.side26409,Group329.side26409_sound⟩
def t26410 : Card gx false := ⟨Group329.side26410,Group329.side26410_sound⟩
def t26411 : Card gx false := ⟨Group329.side26411,Group329.side26411_sound⟩
def t26412 : Card gx false := ⟨Group329.side26412,Group329.side26412_sound⟩
def t26413 : Card gx false := ⟨Group329.side26413,Group329.side26413_sound⟩
def t26414 : Card gx false := ⟨Group329.side26414,Group329.side26414_sound⟩
def t26415 : Card gx false := ⟨Group329.side26415,Group329.side26415_sound⟩
def t26416 : Card gx false := ⟨Group329.side26416,Group329.side26416_sound⟩
def t26417 : Card gx false := ⟨Group329.side26417,Group329.side26417_sound⟩
def t26418 : Card gy true := ⟨Group329.side26418,Group329.side26418_sound⟩
def t26419 : Card gx false := ⟨Group329.side26419,Group329.side26419_sound⟩
def t26420 : Card gx false := ⟨Group329.side26420,Group329.side26420_sound⟩
def t26421 : Card gx false := ⟨Group329.side26421,Group329.side26421_sound⟩
def t26422 : Card gy true := ⟨Group329.side26422,Group329.side26422_sound⟩
def t26423 : Card gy true := ⟨Group329.side26423,Group329.side26423_sound⟩
def t26424 : Card gy true := ⟨Group329.side26424,Group329.side26424_sound⟩
def t26425 : Card gx false := ⟨Group329.side26425,Group329.side26425_sound⟩
def t26426 : Card gx false := ⟨Group329.side26426,Group329.side26426_sound⟩
def t26427 : Card gx false := ⟨Group329.side26427,Group329.side26427_sound⟩
def t26428 : Card gx false := ⟨Group329.side26428,Group329.side26428_sound⟩
def t26429 : Card gx false := ⟨Group329.side26429,Group329.side26429_sound⟩
def t26430 : Card gx false := ⟨Group329.side26430,Group329.side26430_sound⟩
def t26431 : Card gx false := ⟨Group329.side26431,Group329.side26431_sound⟩
def t26432 : Card gx false := ⟨Group329.side26432,Group329.side26432_sound⟩
def t26433 : Card gx false := ⟨Group329.side26433,Group329.side26433_sound⟩
def t26434 : Card gx false := ⟨Group329.side26434,Group329.side26434_sound⟩
def t26435 : Card gx false := ⟨Group329.side26435,Group329.side26435_sound⟩
def t26436 : Card gy true := ⟨Group329.side26436,Group329.side26436_sound⟩
def t26437 : Card gy true := ⟨Group329.side26437,Group329.side26437_sound⟩
def t26438 : Card gx false := ⟨Group329.side26438,Group329.side26438_sound⟩
def t26439 : Card gx false := ⟨Group329.side26439,Group329.side26439_sound⟩
def t26440 : Card gx false := ⟨Group329.side26440,Group329.side26440_sound⟩
def t26441 : Card gx false := ⟨Group329.side26441,Group329.side26441_sound⟩
def t26442 : Card gx false := ⟨Group329.side26442,Group329.side26442_sound⟩
def t26443 : Card gx false := ⟨Group329.side26443,Group329.side26443_sound⟩
def t26444 : Card gx false := ⟨Group329.side26444,Group329.side26444_sound⟩
def t26445 : Card gx false := ⟨Group329.side26445,Group329.side26445_sound⟩
def t26446 : Card gx false := ⟨Group329.side26446,Group329.side26446_sound⟩
def t26447 : Card gx false := ⟨Group329.side26447,Group329.side26447_sound⟩
def t26448 : Card gx false := ⟨Group329.side26448,Group329.side26448_sound⟩
def t26449 : Card gx false := ⟨Group329.side26449,Group329.side26449_sound⟩
def t26450 : Card gy true := ⟨Group329.side26450,Group329.side26450_sound⟩
def t26451 : Card gy true := ⟨Group329.side26451,Group329.side26451_sound⟩
def t26452 : Card gx false := ⟨Group329.side26452,Group329.side26452_sound⟩
def t26453 : Card gx false := ⟨Group329.side26453,Group329.side26453_sound⟩
def t26454 : Card gx false := ⟨Group329.side26454,Group329.side26454_sound⟩
def t26455 : Card gx false := ⟨Group329.side26455,Group329.side26455_sound⟩
def t26456 : Card gx false := ⟨Group329.side26456,Group329.side26456_sound⟩
def t26457 : Card gx false := ⟨Group329.side26457,Group329.side26457_sound⟩
def t26458 : Card gy true := ⟨Group329.side26458,Group329.side26458_sound⟩
def t26459 : Card gx false := ⟨Group329.side26459,Group329.side26459_sound⟩
def t26460 : Card gx false := ⟨Group329.side26460,Group329.side26460_sound⟩
def t26461 : Card gx false := ⟨Group329.side26461,Group329.side26461_sound⟩
def t26462 : Card gx false := ⟨Group329.side26462,Group329.side26462_sound⟩
def t26463 : Card gx false := ⟨Group329.side26463,Group329.side26463_sound⟩
def t26464 : Card gy true := ⟨Group329.side26464,Group329.side26464_sound⟩
def t26465 : Card gx false := ⟨Group329.side26465,Group329.side26465_sound⟩
def t26466 : Card gx false := ⟨Group329.side26466,Group329.side26466_sound⟩
def t26467 : Card gx false := ⟨Group329.side26467,Group329.side26467_sound⟩
def t26468 : Card gx false := ⟨Group329.side26468,Group329.side26468_sound⟩
def t26469 : Card gx false := ⟨Group329.side26469,Group329.side26469_sound⟩
def t26470 : Card gy true := ⟨Group329.side26470,Group329.side26470_sound⟩
def t26471 : Card gx false := ⟨Group329.side26471,Group329.side26471_sound⟩
def t26472 : Card gx false := ⟨Group329.side26472,Group329.side26472_sound⟩
def t26473 : Card gx false := ⟨Group329.side26473,Group329.side26473_sound⟩
def t26474 : Card gx false := ⟨Group329.side26474,Group329.side26474_sound⟩
def t26475 : Card gx false := ⟨Group329.side26475,Group329.side26475_sound⟩
def t26476 : Card gx false := ⟨Group329.side26476,Group329.side26476_sound⟩
def t26477 : Card gx false := ⟨Group329.side26477,Group329.side26477_sound⟩
def t26478 : Card gx false := ⟨Group329.side26478,Group329.side26478_sound⟩
def t26479 : Card gx false := ⟨Group329.side26479,Group329.side26479_sound⟩
def t26480 : Card gx false := ⟨Group329.side26480,Group329.side26480_sound⟩
def t26481 : Card gx false := ⟨Group329.side26481,Group329.side26481_sound⟩
def t26482 : Card gx false := ⟨Group329.side26482,Group329.side26482_sound⟩
def t26483 : Card gx false := ⟨Group329.side26483,Group329.side26483_sound⟩
def t26484 : Card gx false := ⟨Group329.side26484,Group329.side26484_sound⟩
def t26485 : Card gx false := ⟨Group329.side26485,Group329.side26485_sound⟩
def t26486 : Card gx false := ⟨Group329.side26486,Group329.side26486_sound⟩
def t26487 : Card gx false := ⟨Group329.side26487,Group329.side26487_sound⟩
def t26488 : Card gx false := ⟨Group329.side26488,Group329.side26488_sound⟩
def t26489 : Card gx false := ⟨Group329.side26489,Group329.side26489_sound⟩
def t26490 : Card gx false := ⟨Group329.side26490,Group329.side26490_sound⟩
def t26491 : Card gx false := ⟨Group329.side26491,Group329.side26491_sound⟩
def t26492 : Card gx false := ⟨Group329.side26492,Group329.side26492_sound⟩
def t26493 : Card gx false := ⟨Group329.side26493,Group329.side26493_sound⟩
def t26494 : Card gx false := ⟨Group329.side26494,Group329.side26494_sound⟩
def t26495 : Card gx false := ⟨Group329.side26495,Group329.side26495_sound⟩
def t26496 : Card gx false := ⟨Group329.side26496,Group329.side26496_sound⟩
def t26497 : Card gx false := ⟨Group329.side26497,Group329.side26497_sound⟩
def t26498 : Card gx false := ⟨Group329.side26498,Group329.side26498_sound⟩
def t26499 : Card gx false := ⟨Group329.side26499,Group329.side26499_sound⟩
def t26500 : Card gx false := ⟨Group329.side26500,Group329.side26500_sound⟩
def t26501 : Card gx false := ⟨Group329.side26501,Group329.side26501_sound⟩
def t26502 : Card gx false := ⟨Group329.side26502,Group329.side26502_sound⟩
def t26503 : Card gx false := ⟨Group329.side26503,Group329.side26503_sound⟩
def t26504 : Card gx false := ⟨Group329.side26504,Group329.side26504_sound⟩
def t26505 : Card gx false := ⟨Group329.side26505,Group329.side26505_sound⟩
def t26506 : Card gx false := ⟨Group329.side26506,Group329.side26506_sound⟩
def t26507 : Card gx false := ⟨Group329.side26507,Group329.side26507_sound⟩
def t26508 : Card gx false := ⟨Group329.side26508,Group329.side26508_sound⟩
def t26509 : Card gx false := ⟨Group329.side26509,Group329.side26509_sound⟩
def t26510 : Card gx false := ⟨Group329.side26510,Group329.side26510_sound⟩
def t26511 : Card gx false := ⟨Group329.side26511,Group329.side26511_sound⟩
def t26512 : Card gx false := ⟨Group329.side26512,Group329.side26512_sound⟩
def t26513 : Card gx false := ⟨Group329.side26513,Group329.side26513_sound⟩
def t26514 : Card gy true := ⟨Group329.side26514,Group329.side26514_sound⟩
def t26515 : Card gy true := ⟨Group329.side26515,Group329.side26515_sound⟩
def t26516 : Card gx false := ⟨Group329.side26516,Group329.side26516_sound⟩
def t26517 : Card gx false := ⟨Group329.side26517,Group329.side26517_sound⟩
def t26518 : Card gx false := ⟨Group329.side26518,Group329.side26518_sound⟩
def t26519 : Card gx false := ⟨Group329.side26519,Group329.side26519_sound⟩
def t26520 : Card gx false := ⟨Group329.side26520,Group329.side26520_sound⟩
def t26521 : Card gx false := ⟨Group330.side26521,Group330.side26521_sound⟩
def t26522 : Card gx false := ⟨Group330.side26522,Group330.side26522_sound⟩
def t26523 : Card gx false := ⟨Group330.side26523,Group330.side26523_sound⟩
def t26524 : Card gx false := ⟨Group330.side26524,Group330.side26524_sound⟩
def t26525 : Card gx false := ⟨Group330.side26525,Group330.side26525_sound⟩
def t26526 : Card gx false := ⟨Group330.side26526,Group330.side26526_sound⟩
def t26527 : Card gx false := ⟨Group330.side26527,Group330.side26527_sound⟩
def t26528 : Card gx false := ⟨Group330.side26528,Group330.side26528_sound⟩
def t26529 : Card gx false := ⟨Group330.side26529,Group330.side26529_sound⟩
def t26530 : Card gx false := ⟨Group330.side26530,Group330.side26530_sound⟩
def t26531 : Card gx false := ⟨Group330.side26531,Group330.side26531_sound⟩
def t26532 : Card gy true := ⟨Group330.side26532,Group330.side26532_sound⟩
def t26533 : Card gy true := ⟨Group330.side26533,Group330.side26533_sound⟩
def t26534 : Card gy true := ⟨Group330.side26534,Group330.side26534_sound⟩
def t26535 : Card gy true := ⟨Group330.side26535,Group330.side26535_sound⟩
def t26536 : Card gy true := ⟨Group330.side26536,Group330.side26536_sound⟩
def t26537 : Card gy true := ⟨Group330.side26537,Group330.side26537_sound⟩
def t26538 : Card gx false := ⟨Group330.side26538,Group330.side26538_sound⟩
def t26539 : Card gx false := ⟨Group330.side26539,Group330.side26539_sound⟩
def t26540 : Card gx false := ⟨Group330.side26540,Group330.side26540_sound⟩
def t26541 : Card gx false := ⟨Group330.side26541,Group330.side26541_sound⟩
def t26542 : Card gx false := ⟨Group330.side26542,Group330.side26542_sound⟩
def t26543 : Card gx false := ⟨Group330.side26543,Group330.side26543_sound⟩
def t26544 : Card gx false := ⟨Group330.side26544,Group330.side26544_sound⟩
def t26545 : Card gx false := ⟨Group330.side26545,Group330.side26545_sound⟩
def t26546 : Card gx false := ⟨Group330.side26546,Group330.side26546_sound⟩
def t26547 : Card gx false := ⟨Group330.side26547,Group330.side26547_sound⟩
def t26548 : Card gx false := ⟨Group330.side26548,Group330.side26548_sound⟩
def t26549 : Card gx false := ⟨Group330.side26549,Group330.side26549_sound⟩
def t26550 : Card gx false := ⟨Group330.side26550,Group330.side26550_sound⟩
def t26551 : Card gx false := ⟨Group330.side26551,Group330.side26551_sound⟩
def t26552 : Card gx false := ⟨Group330.side26552,Group330.side26552_sound⟩
def t26553 : Card gx false := ⟨Group330.side26553,Group330.side26553_sound⟩
def t26554 : Card gy true := ⟨Group330.side26554,Group330.side26554_sound⟩
def t26555 : Card gx false := ⟨Group330.side26555,Group330.side26555_sound⟩
def t26556 : Card gy true := ⟨Group330.side26556,Group330.side26556_sound⟩
def t26557 : Card gx false := ⟨Group330.side26557,Group330.side26557_sound⟩
def t26558 : Card gx false := ⟨Group330.side26558,Group330.side26558_sound⟩
def t26559 : Card gx false := ⟨Group330.side26559,Group330.side26559_sound⟩
def t26560 : Card gx false := ⟨Group330.side26560,Group330.side26560_sound⟩
def t26561 : Card gx false := ⟨Group330.side26561,Group330.side26561_sound⟩
def t26562 : Card gx false := ⟨Group330.side26562,Group330.side26562_sound⟩
def t26563 : Card gx false := ⟨Group330.side26563,Group330.side26563_sound⟩
def t26564 : Card gx false := ⟨Group330.side26564,Group330.side26564_sound⟩
def t26565 : Card gx false := ⟨Group330.side26565,Group330.side26565_sound⟩
def t26566 : Card gx false := ⟨Group330.side26566,Group330.side26566_sound⟩
def t26567 : Card gx false := ⟨Group330.side26567,Group330.side26567_sound⟩
def t26568 : Card gx false := ⟨Group330.side26568,Group330.side26568_sound⟩
def t26569 : Card gx false := ⟨Group330.side26569,Group330.side26569_sound⟩
def t26570 : Card gx false := ⟨Group330.side26570,Group330.side26570_sound⟩
def t26571 : Card gx false := ⟨Group330.side26571,Group330.side26571_sound⟩
def t26572 : Card gx false := ⟨Group330.side26572,Group330.side26572_sound⟩
def t26573 : Card gx false := ⟨Group330.side26573,Group330.side26573_sound⟩
def t26574 : Card gx false := ⟨Group330.side26574,Group330.side26574_sound⟩
def t26575 : Card gx false := ⟨Group330.side26575,Group330.side26575_sound⟩
def t26576 : Card gx false := ⟨Group330.side26576,Group330.side26576_sound⟩
def t26577 : Card gx false := ⟨Group330.side26577,Group330.side26577_sound⟩
def t26578 : Card gx false := ⟨Group330.side26578,Group330.side26578_sound⟩
def t26579 : Card gx false := ⟨Group330.side26579,Group330.side26579_sound⟩
def t26580 : Card gx false := ⟨Group330.side26580,Group330.side26580_sound⟩
def t26581 : Card gx false := ⟨Group330.side26581,Group330.side26581_sound⟩
def t26582 : Card gy true := ⟨Group330.side26582,Group330.side26582_sound⟩
def t26583 : Card gy true := ⟨Group330.side26583,Group330.side26583_sound⟩
def t26584 : Card gx false := ⟨Group330.side26584,Group330.side26584_sound⟩
def t26585 : Card gx false := ⟨Group330.side26585,Group330.side26585_sound⟩
def t26586 : Card gx false := ⟨Group330.side26586,Group330.side26586_sound⟩
def t26587 : Card gx false := ⟨Group330.side26587,Group330.side26587_sound⟩
def t26588 : Card gx false := ⟨Group330.side26588,Group330.side26588_sound⟩
def t26589 : Card gx false := ⟨Group330.side26589,Group330.side26589_sound⟩
def t26590 : Card gx false := ⟨Group330.side26590,Group330.side26590_sound⟩
def t26591 : Card gx false := ⟨Group330.side26591,Group330.side26591_sound⟩
def t26592 : Card gx false := ⟨Group330.side26592,Group330.side26592_sound⟩
def t26593 : Card gx false := ⟨Group330.side26593,Group330.side26593_sound⟩
def t26594 : Card gx false := ⟨Group330.side26594,Group330.side26594_sound⟩
def t26595 : Card gx false := ⟨Group330.side26595,Group330.side26595_sound⟩
def t26596 : Card gx false := ⟨Group330.side26596,Group330.side26596_sound⟩
def t26597 : Card gx false := ⟨Group330.side26597,Group330.side26597_sound⟩
def t26598 : Card gx false := ⟨Group330.side26598,Group330.side26598_sound⟩
def t26599 : Card gx false := ⟨Group330.side26599,Group330.side26599_sound⟩
def t26600 : Card gx false := ⟨Group330.side26600,Group330.side26600_sound⟩
def t26601 : Card gx false := ⟨Group330.side26601,Group330.side26601_sound⟩
def t26602 : Card gx false := ⟨Group330.side26602,Group330.side26602_sound⟩
def t26603 : Card gx false := ⟨Group330.side26603,Group330.side26603_sound⟩
def t26604 : Card gx false := ⟨Group330.side26604,Group330.side26604_sound⟩
def t26605 : Card gx false := ⟨Group330.side26605,Group330.side26605_sound⟩
def t26606 : Card gx false := ⟨Group330.side26606,Group330.side26606_sound⟩
def t26607 : Card gx false := ⟨Group330.side26607,Group330.side26607_sound⟩
def t26608 : Card gx false := ⟨Group330.side26608,Group330.side26608_sound⟩
def t26609 : Card gx false := ⟨Group330.side26609,Group330.side26609_sound⟩
def t26610 : Card gx false := ⟨Group330.side26610,Group330.side26610_sound⟩
def t26611 : Card gx false := ⟨Group330.side26611,Group330.side26611_sound⟩
def t26612 : Card gx false := ⟨Group330.side26612,Group330.side26612_sound⟩
def t26613 : Card gx false := ⟨Group330.side26613,Group330.side26613_sound⟩
def t26614 : Card gx false := ⟨Group330.side26614,Group330.side26614_sound⟩
def t26615 : Card gx false := ⟨Group330.side26615,Group330.side26615_sound⟩
def t26616 : Card gx false := ⟨Group330.side26616,Group330.side26616_sound⟩
def t26617 : Card gx false := ⟨Group330.side26617,Group330.side26617_sound⟩
def t26618 : Card gx false := ⟨Group330.side26618,Group330.side26618_sound⟩
def t26619 : Card gx false := ⟨Group330.side26619,Group330.side26619_sound⟩
def t26620 : Card gx false := ⟨Group330.side26620,Group330.side26620_sound⟩
def t26621 : Card gx false := ⟨Group330.side26621,Group330.side26621_sound⟩
def t26622 : Card gx false := ⟨Group330.side26622,Group330.side26622_sound⟩
def t26623 : Card gx false := ⟨Group330.side26623,Group330.side26623_sound⟩
def t26624 : Card gx false := ⟨Group330.side26624,Group330.side26624_sound⟩
def t26625 : Card gx false := ⟨Group330.side26625,Group330.side26625_sound⟩
def t26626 : Card gx false := ⟨Group330.side26626,Group330.side26626_sound⟩
def t26627 : Card gx false := ⟨Group330.side26627,Group330.side26627_sound⟩
def t26628 : Card gx false := ⟨Group330.side26628,Group330.side26628_sound⟩
def t26629 : Card gx false := ⟨Group330.side26629,Group330.side26629_sound⟩
def t26630 : Card gx false := ⟨Group330.side26630,Group330.side26630_sound⟩
def t26631 : Card gx false := ⟨Group330.side26631,Group330.side26631_sound⟩
def t26632 : Card gx false := ⟨Group330.side26632,Group330.side26632_sound⟩
def t26633 : Card gx false := ⟨Group330.side26633,Group330.side26633_sound⟩
def t26634 : Card gx false := ⟨Group330.side26634,Group330.side26634_sound⟩
def t26635 : Card gx false := ⟨Group330.side26635,Group330.side26635_sound⟩
def t26636 : Card gx false := ⟨Group330.side26636,Group330.side26636_sound⟩
def t26637 : Card gx false := ⟨Group330.side26637,Group330.side26637_sound⟩
def t26638 : Card gx false := ⟨Group330.side26638,Group330.side26638_sound⟩
def t26639 : Card gy true := ⟨Group330.side26639,Group330.side26639_sound⟩
def t26640 : Card gy true := ⟨Group330.side26640,Group330.side26640_sound⟩
def t26641 : Card gx false := ⟨Group330.side26641,Group330.side26641_sound⟩
def t26642 : Card gx false := ⟨Group330.side26642,Group330.side26642_sound⟩
def t26643 : Card gx false := ⟨Group330.side26643,Group330.side26643_sound⟩
def t26644 : Card gx false := ⟨Group330.side26644,Group330.side26644_sound⟩
def t26645 : Card gx false := ⟨Group331.side26645,Group331.side26645_sound⟩
def t26646 : Card gx false := ⟨Group331.side26646,Group331.side26646_sound⟩
def t26647 : Card gx false := ⟨Group331.side26647,Group331.side26647_sound⟩
def t26648 : Card gx false := ⟨Group331.side26648,Group331.side26648_sound⟩
def t26649 : Card gx false := ⟨Group331.side26649,Group331.side26649_sound⟩
def t26650 : Card gx false := ⟨Group331.side26650,Group331.side26650_sound⟩
def t26651 : Card gx false := ⟨Group331.side26651,Group331.side26651_sound⟩
def t26652 : Card gx false := ⟨Group331.side26652,Group331.side26652_sound⟩
def t26653 : Card gx false := ⟨Group331.side26653,Group331.side26653_sound⟩
def t26654 : Card gx false := ⟨Group331.side26654,Group331.side26654_sound⟩
def t26655 : Card gx false := ⟨Group331.side26655,Group331.side26655_sound⟩
def t26656 : Card gx false := ⟨Group331.side26656,Group331.side26656_sound⟩
def t26657 : Card gx false := ⟨Group331.side26657,Group331.side26657_sound⟩
def t26658 : Card gx false := ⟨Group331.side26658,Group331.side26658_sound⟩
def t26659 : Card gy true := ⟨Group331.side26659,Group331.side26659_sound⟩
def t26660 : Card gy true := ⟨Group331.side26660,Group331.side26660_sound⟩
def t26661 : Card gx false := ⟨Group331.side26661,Group331.side26661_sound⟩
def t26662 : Card gx false := ⟨Group331.side26662,Group331.side26662_sound⟩
def t26663 : Card gx false := ⟨Group331.side26663,Group331.side26663_sound⟩
def t26664 : Card gx false := ⟨Group331.side26664,Group331.side26664_sound⟩
def t26665 : Card gx false := ⟨Group331.side26665,Group331.side26665_sound⟩
def t26666 : Card gx false := ⟨Group331.side26666,Group331.side26666_sound⟩
def t26667 : Card gx false := ⟨Group331.side26667,Group331.side26667_sound⟩
def t26668 : Card gx false := ⟨Group331.side26668,Group331.side26668_sound⟩
def t26669 : Card gx false := ⟨Group331.side26669,Group331.side26669_sound⟩
def t26670 : Card gx false := ⟨Group331.side26670,Group331.side26670_sound⟩

def tree11 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 412500000000000000000000000
(.left false 250000000000000000000000000
(.right false 206250000000000000000000000
(.stop 63 t26154 t26155)
(.right false 309375000000000000000000000
(.stop 63 t26154 t26156)
(.left false 125000000000000000000000000
(.stop 63 t26157 t26158)
(.stop 63 t26159 t26158))))
(.right false 206250000000000000000000000
(.left false 375000000000000000000000000
(.stop 63 t26160 t26155)
(.stop 95 t26161 t26155))
(.left false 375000000000000000000000000
(.right false 309375000000000000000000000
(.stop 63 t26160 t26156)
(.right true 213750000000000000000000000
(.stop 63 t26160 t26163)
(.stop 95 t26160 t26162)))
(.right false 309375000000000000000000000
(.left true 213750000000000000000000000
(.stop 63 t26165 t26156)
(.stop 95 t26164 t26156))
(.right true 213750000000000000000000000
(.stop 95 t26161 t26163)
(.left true 213750000000000000000000000
(.stop 63 t26165 t26162)
(.stop 95 t26164 t26162)))))))
(.right false 618750000000000000000000000
(.left false 250000000000000000000000000
(.left false 125000000000000000000000000
(.right false 515625000000000000000000000
(.stop 63 t26157 t26166)
(.right true 213750000000000000000000000
(.stop 63 t26157 t26168)
(.stop 63 t26157 t26167)))
(.right true 213750000000000000000000000
(.stop 95 t26159 t26170)
(.right false 515625000000000000000000000
(.stop 95 t26159 t26169)
(.stop 127 t26159 t26167))))
(.left false 375000000000000000000000000
(.right true 213750000000000000000000000
(.right false 515625000000000000000000000
(.stop 63 t26160 t26173)
(.stop 95 t26160 t26168))
(.right false 515625000000000000000000000
(.left true 213750000000000000000000000
(.stop 95 t26172 t26169)
(.stop 95 t26171 t26169))
(.left true 213750000000000000000000000
(.stop 95 t26172 t26167)
(.stop 127 t26171 t26167))))
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.stop 63 t26161 t26175)
(.left true 213750000000000000000000000
(.stop 63 t26165 t26174)
(.stop 95 t26164 t26174)))
(.right false 515625000000000000000000000
(.left true 213750000000000000000000000
(.stop 95 t26165 t26169)
(.stop 95 t26164 t26169))
(.left true 213750000000000000000000000
(.stop 95 t26165 t26167)
(.stop 127 t26164 t26167))))))
(.left false 250000000000000000000000000
(.left false 125000000000000000000000000
(.right true 213750000000000000000000000
(.stop 63 t26157 t26178)
(.right false 721875000000000000000000000
(.stop 95 t26157 t26176)
(.stop 95 t26157 t26177)))
(.right true 213750000000000000000000000
(.stop 95 t26159 t26178)
(.right false 721875000000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t26179 t26176)
(.stop 95 t26180 t26176))
(.left false 187500000000000000000000000
(.stop 95 t26179 t26177)
(.stop 127 t26180 t26177)))))
(.left false 375000000000000000000000000
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.stop 63 t26160 t26186)
(.stop 127 t26160 t26185))
(.left true 213750000000000000000000000
(.right false 721875000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t26184 t26176)
(.stop 95 t26183 t26176))
(.left true 124687500000000000000000000
(.stop 95 t26184 t26177)
(.stop 95 t26183 t26177)))
(.right false 721875000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t26181 t26176)
(.stop 95 t26182 t26176))
(.left false 312500000000000000000000000
(.stop 95 t26181 t26177)
(.stop 95 t26182 t26177)))))
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.stop 63 t26161 t26186)
(.left true 213750000000000000000000000
(.stop 63 t26165 t26185)
(.stop 95 t26164 t26185)))
(.left true 213750000000000000000000000
(.right false 721875000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t26190 t26176)
(.stop 95 t26189 t26176))
(.left true 124687500000000000000000000
(.stop 95 t26190 t26177)
(.stop 95 t26189 t26177)))
(.right false 721875000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t26187 t26176)
(.stop 95 t26188 t26176))
(.left false 437500000000000000000000000
(.stop 95 t26187 t26177)
(.stop 95 t26188 t26177)))))))))
(.right false 412500000000000000000000000
(.left false 750000000000000000000000000
(.right false 206250000000000000000000000
(.left false 625000000000000000000000000
(.right false 103125000000000000000000000
(.stop 63 t26191 t26192)
(.stop 95 t26191 t26193))
(.right false 103125000000000000000000000
(.stop 63 t26194 t26192)
(.left true 213750000000000000000000000
(.stop 63 t26196 t26193)
(.stop 63 t26195 t26193))))
(.right false 309375000000000000000000000
(.left false 625000000000000000000000000
(.left true 213750000000000000000000000
(.stop 63 t26198 t26156)
(.stop 95 t26197 t26156))
(.left true 213750000000000000000000000
(.stop 63 t26196 t26156)
(.right true 213750000000000000000000000
(.stop 63 t26195 t26200)
(.stop 95 t26195 t26199))))
(.left true 213750000000000000000000000
(.left false 625000000000000000000000000
(.right true 213750000000000000000000000
(.stop 63 t26198 t26163)
(.stop 95 t26198 t26162))
(.right true 213750000000000000000000000
(.stop 63 t26196 t26163)
(.stop 95 t26196 t26162)))
(.left false 625000000000000000000000000
(.right true 213750000000000000000000000
(.stop 63 t26197 t26163)
(.stop 95 t26197 t26162))
(.right true 213750000000000000000000000
(.stop 95 t26195 t26163)
(.stop 95 t26195 t26162))))))
(.right false 206250000000000000000000000
(.left false 875000000000000000000000000
(.right false 103125000000000000000000000
(.stop 63 t26201 t26192)
(.left true 213750000000000000000000000
(.stop 63 t26203 t26193)
(.stop 63 t26202 t26193)))
(.right false 103125000000000000000000000
(.stop 95 t26204 t26192)
(.left true 213750000000000000000000000
(.stop 63 t26206 t26193)
(.stop 63 t26205 t26193))))
(.right false 309375000000000000000000000
(.left true 213750000000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t26203 t26156)
(.stop 95 t26206 t26156))
(.left false 875000000000000000000000000
(.right true 213750000000000000000000000
(.stop 63 t26202 t26200)
(.stop 95 t26202 t26199))
(.right true 213750000000000000000000000
(.stop 63 t26205 t26200)
(.stop 95 t26205 t26199))))
(.left true 213750000000000000000000000
(.left false 875000000000000000000000000
(.right true 213750000000000000000000000
(.stop 63 t26203 t26163)
(.stop 95 t26203 t26162))
(.right true 213750000000000000000000000
(.stop 63 t26206 t26163)
(.stop 95 t26206 t26162)))
(.right true 213750000000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t26202 t26163)
(.stop 95 t26205 t26163))
(.left false 875000000000000000000000000
(.stop 95 t26202 t26162)
(.stop 95 t26205 t26162)))))))
(.left false 750000000000000000000000000
(.right false 618750000000000000000000000
(.right true 213750000000000000000000000
(.left false 625000000000000000000000000
(.left true 213750000000000000000000000
(.right false 515625000000000000000000000
(.stop 63 t26198 t26173)
(.stop 63 t26198 t26168))
(.right true 124687500000000000000000000
(.stop 63 t26197 t26175)
(.stop 95 t26197 t26174)))
(.left true 213750000000000000000000000
(.right false 515625000000000000000000000
(.stop 63 t26196 t26173)
(.stop 63 t26196 t26168))
(.right true 124687500000000000000000000
(.stop 63 t26195 t26175)
(.stop 95 t26195 t26174))))
(.left true 213750000000000000000000000
(.right false 515625000000000000000000000
(.left false 625000000000000000000000000
(.stop 95 t26198 t26169)
(.stop 95 t26196 t26169))
(.left false 625000000000000000000000000
(.stop 127 t26198 t26167)
(.left true 124687500000000000000000000
(.stop 63 t26210 t26167)
(.stop 95 t26209 t26167))))
(.left false 625000000000000000000000000
(.right false 515625000000000000000000000
(.stop 95 t26197 t26169)
(.right true 267187500000000000000000000
(.stop 95 t26197 t26208)
(.stop 127 t26197 t26207)))
(.right false 515625000000000000000000000
(.stop 127 t26195 t26169)
(.right true 267187500000000000000000000
(.stop 95 t26195 t26208)
(.stop 127 t26195 t26207))))))
(.right true 213750000000000000000000000
(.left true 213750000000000000000000000
(.left false 625000000000000000000000000
(.right true 124687500000000000000000000
(.stop 63 t26198 t26186)
(.stop 95 t26198 t26185))
(.right true 124687500000000000000000000
(.stop 63 t26196 t26186)
(.stop 95 t26196 t26185)))
(.left false 625000000000000000000000000
(.right true 124687500000000000000000000
(.stop 63 t26197 t26186)
(.stop 95 t26197 t26185))
(.right true 124687500000000000000000000
(.stop 63 t26195 t26186)
(.stop 95 t26195 t26185))))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.right false 721875000000000000000000000
(.left false 625000000000000000000000000
(.stop 95 t26220 t26176)
(.stop 95 t26210 t26176))
(.left false 625000000000000000000000000
(.stop 95 t26220 t26177)
(.stop 95 t26210 t26177)))
(.left false 625000000000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t26219 t26176)
(.stop 95 t26219 t26177))
(.right false 721875000000000000000000000
(.stop 95 t26209 t26176)
(.stop 95 t26209 t26177))))
(.left false 625000000000000000000000000
(.right false 721875000000000000000000000
(.right true 267187500000000000000000000
(.stop 95 t26197 t26212)
(.stop 127 t26197 t26211))
(.right true 267187500000000000000000000
(.stop 95 t26197 t26216)
(.left true 267187500000000000000000000
(.stop 95 t26215 t26214)
(.stop 127 t26213 t26214))))
(.right false 721875000000000000000000000
(.right true 267187500000000000000000000
(.stop 95 t26195 t26212)
(.left true 267187500000000000000000000
(.stop 95 t26218 t26211)
(.stop 95 t26217 t26211)))
(.right true 267187500000000000000000000
(.stop 95 t26195 t26216)
(.left true 267187500000000000000000000
(.stop 95 t26218 t26214)
(.stop 95 t26217 t26214))))))))
(.right false 618750000000000000000000000
(.right true 213750000000000000000000000
(.left true 213750000000000000000000000
(.left false 875000000000000000000000000
(.right false 515625000000000000000000000
(.stop 63 t26203 t26173)
(.stop 95 t26203 t26168))
(.right true 124687500000000000000000000
(.stop 63 t26206 t26175)
(.stop 95 t26206 t26174)))
(.left false 875000000000000000000000000
(.right true 124687500000000000000000000
(.stop 63 t26202 t26175)
(.stop 95 t26202 t26174))
(.right true 124687500000000000000000000
(.stop 63 t26205 t26175)
(.stop 95 t26205 t26174))))
(.left true 213750000000000000000000000
(.right false 515625000000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t26203 t26169)
(.stop 95 t26206 t26169))
(.left true 124687500000000000000000000
(.stop 95 t26227 t26167)
(.left false 875000000000000000000000000
(.stop 95 t26225 t26167)
(.stop 95 t26226 t26167))))
(.right false 515625000000000000000000000
(.left false 875000000000000000000000000
(.right true 267187500000000000000000000
(.stop 95 t26202 t26222)
(.stop 95 t26202 t26221))
(.right true 267187500000000000000000000
(.stop 95 t26205 t26222)
(.stop 95 t26205 t26221)))
(.left false 875000000000000000000000000
(.right true 267187500000000000000000000
(.stop 95 t26202 t26208)
(.stop 127 t26202 t26207))
(.right true 267187500000000000000000000
(.stop 95 t26205 t26208)
(.left true 267187500000000000000000000
(.stop 95 t26224 t26207)
(.stop 95 t26223 t26207)))))))
(.right true 213750000000000000000000000
(.left true 213750000000000000000000000
(.left false 875000000000000000000000000
(.right true 124687500000000000000000000
(.stop 63 t26203 t26186)
(.stop 95 t26203 t26185))
(.right true 124687500000000000000000000
(.stop 63 t26206 t26186)
(.stop 95 t26206 t26185)))
(.right true 124687500000000000000000000
(.left false 875000000000000000000000000
(.stop 63 t26202 t26186)
(.stop 63 t26205 t26186))
(.left false 875000000000000000000000000
(.stop 95 t26202 t26185)
(.stop 95 t26205 t26185))))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.right false 721875000000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t26231 t26176)
(.stop 95 t26232 t26176))
(.left false 875000000000000000000000000
(.stop 95 t26231 t26177)
(.stop 95 t26232 t26177)))
(.left false 875000000000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t26225 t26176)
(.stop 95 t26225 t26177))
(.right false 721875000000000000000000000
(.stop 95 t26226 t26176)
(.stop 95 t26226 t26177))))
(.left false 875000000000000000000000000
(.right true 267187500000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t26202 t26212)
(.stop 95 t26202 t26216))
(.right false 721875000000000000000000000
(.left true 267187500000000000000000000
(.stop 95 t26229 t26211)
(.stop 95 t26228 t26211))
(.left true 267187500000000000000000000
(.stop 95 t26229 t26214)
(.stop 95 t26228 t26214))))
(.right true 267187500000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t26205 t26212)
(.stop 95 t26205 t26216))
(.left true 267187500000000000000000000
(.stop 255 t26224 t26230)
(.right false 721875000000000000000000000
(.stop 95 t26223 t26211)
(.stop 95 t26223 t26214)))))))))))

theorem tree11_ok : Route.test 92 359 61276058313644 tree11 x1 y1 = true := by
  decide +kernel

def tree10 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 412500000000000000000000000
(.left false 250000000000000000000000000
(.right false 206250000000000000000000000
(.stop 63 t26154 t26233)
(.right false 309375000000000000000000000
(.stop 63 t26154 t26234)
(.left false 125000000000000000000000000
(.stop 63 t26157 t26235)
(.stop 63 t26159 t26235))))
(.right false 206250000000000000000000000
(.left false 375000000000000000000000000
(.stop 63 t26160 t26233)
(.right false 103125000000000000000000000
(.stop 63 t26161 t26236)
(.stop 63 t26161 t26237)))
(.left false 375000000000000000000000000
(.right false 309375000000000000000000000
(.stop 63 t26160 t26234)
(.left true 213750000000000000000000000
(.stop 63 t26172 t26235)
(.stop 95 t26171 t26235)))
(.right false 309375000000000000000000000
(.left true 213750000000000000000000000
(.stop 63 t26165 t26234)
(.stop 95 t26164 t26234))
(.left true 213750000000000000000000000
(.stop 95 t26165 t26235)
(.right false 360937500000000000000000000
(.stop 95 t26164 t26238)
(.stop 95 t26164 t26239)))))))
(.right false 618750000000000000000000000
(.left false 250000000000000000000000000
(.left false 125000000000000000000000000
(.right false 515625000000000000000000000
(.stop 63 t26157 t26240)
(.left false 62500000000000000000000000
(.stop 95 t26241 t26242)
(.stop 95 t26243 t26242)))
(.right false 515625000000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t26179 t26240)
(.stop 95 t26180 t26240))
(.left false 187500000000000000000000000
(.right false 567187500000000000000000000
(.stop 95 t26179 t26244)
(.stop 95 t26179 t26245))
(.left true 213750000000000000000000000
(.stop 95 t26247 t26242)
(.stop 127 t26246 t26242)))))
(.left false 375000000000000000000000000
(.right false 515625000000000000000000000
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 63 t26184 t26240)
(.stop 95 t26183 t26240))
(.left false 312500000000000000000000000
(.stop 95 t26181 t26240)
(.stop 95 t26182 t26240)))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t26184 t26242)
(.left false 312500000000000000000000000
(.stop 95 t26248 t26242)
(.stop 95 t26249 t26242)))
(.left false 312500000000000000000000000
(.stop 159 t26181 t26242)
(.right false 567187500000000000000000000
(.stop 95 t26182 t26244)
(.stop 127 t26182 t26245)))))
(.right false 515625000000000000000000000
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t26190 t26240)
(.stop 95 t26189 t26240))
(.left false 437500000000000000000000000
(.stop 127 t26187 t26240)
(.stop 127 t26188 t26240)))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t26190 t26242)
(.left false 437500000000000000000000000
(.stop 95 t26252 t26242)
(.stop 95 t26253 t26242)))
(.left false 437500000000000000000000000
(.right false 567187500000000000000000000
(.stop 127 t26187 t26244)
(.stop 127 t26187 t26245))
(.left true 267187500000000000000000000
(.stop 127 t26251 t26242)
(.stop 127 t26250 t26242)))))))
(.left false 250000000000000000000000000
(.left false 125000000000000000000000000
(.right false 721875000000000000000000000
(.left false 62500000000000000000000000
(.right false 670312500000000000000000000
(.stop 95 t26241 t26254)
(.stop 95 t26241 t26255))
(.right false 670312500000000000000000000
(.stop 95 t26243 t26254)
(.left true 213750000000000000000000000
(.stop 95 t26257 t26255)
(.stop 95 t26256 t26255))))
(.left false 62500000000000000000000000
(.right false 773437500000000000000000000
(.left false 31250000000000000000000000
(.stop 95 t26258 t26259)
(.stop 95 t26260 t26259))
(.left false 31250000000000000000000000
(.stop 95 t26258 t26261)
(.right true 298750000000000000000000000
(.stop 63 t26260 t26262)
(.right false 799218750000000000000000000
(.stop 95 t26260 t26263)
(.right true 315937500000000000000000000
(.stop 95 t26260 t26264)
(.stop 95 t26260 t26265))))))
(.right false 773437500000000000000000000
(.left true 213750000000000000000000000
(.left false 93750000000000000000000000
(.stop 95 t26268 t26259)
(.stop 95 t26269 t26259))
(.left false 93750000000000000000000000
(.stop 95 t26266 t26259)
(.stop 127 t26267 t26259)))
(.left true 213750000000000000000000000
(.left false 93750000000000000000000000
(.right true 298750000000000000000000000
(.stop 63 t26268 t26262)
(.right false 799218750000000000000000000
(.stop 95 t26268 t26263)
(.stop 127 t26268 t26276)))
(.left true 124687500000000000000000000
(.stop 95 t26278 t26261)
(.right true 298750000000000000000000000
(.stop 63 t26277 t26262)
(.right false 799218750000000000000000000
(.stop 95 t26277 t26263)
(.stop 95 t26277 t26276)))))
(.left false 93750000000000000000000000
(.right true 298750000000000000000000000
(.stop 63 t26266 t26262)
(.right false 799218750000000000000000000
(.stop 95 t26266 t26263)
(.right true 315937500000000000000000000
(.stop 95 t26266 t26264)
(.left false 78125000000000000000000000
(.stop 95 t26270 t26265)
(.stop 127 t26271 t26265)))))
(.right true 298750000000000000000000000
(.stop 95 t26267 t26262)
(.right false 799218750000000000000000000
(.stop 127 t26267 t26263)
(.right true 315937500000000000000000000
(.stop 95 t26267 t26264)
(.left false 109375000000000000000000000
(.stop 127 t26272 t26265)
(.right true 327109375000000000000000000
(.stop 95 t26273 t26274)
(.stop 127 t26273 t26275)))))))))))
(.right false 721875000000000000000000000
(.left false 187500000000000000000000000
(.left true 213750000000000000000000000
(.right false 670312500000000000000000000
(.stop 95 t26280 t26254)
(.stop 127 t26280 t26255))
(.right false 670312500000000000000000000
(.stop 95 t26279 t26254)
(.stop 159 t26279 t26255)))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t26284 t26285)
(.right false 670312500000000000000000000
(.stop 95 t26283 t26254)
(.stop 95 t26283 t26255)))
(.right false 670312500000000000000000000
(.stop 127 t26246 t26254)
(.left false 218750000000000000000000000
(.stop 127 t26281 t26255)
(.stop 127 t26282 t26255)))))
(.left false 187500000000000000000000000
(.left true 213750000000000000000000000
(.right false 773437500000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t26299 t26259)
(.stop 127 t26298 t26259))
(.left true 124687500000000000000000000
(.right true 298750000000000000000000000
(.stop 63 t26299 t26262)
(.left true 66796875000000000000000000
(.stop 95 t26304 t26303)
(.stop 95 t26302 t26303)))
(.left false 156250000000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t26300 t26262)
(.right false 799218750000000000000000000
(.stop 95 t26300 t26263)
(.stop 127 t26300 t26276)))
(.right true 298750000000000000000000000
(.stop 95 t26301 t26262)
(.right false 799218750000000000000000000
(.stop 95 t26301 t26263)
(.stop 127 t26301 t26276))))))
(.right false 773437500000000000000000000
(.left false 156250000000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t26286 t26287)
(.stop 127 t26286 t26288))
(.right true 298750000000000000000000000
(.stop 95 t26289 t26287)
(.stop 127 t26289 t26288)))
(.left false 156250000000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t26286 t26262)
(.right false 799218750000000000000000000
(.stop 159 t26286 t26263)
(.right true 315937500000000000000000000
(.stop 95 t26286 t26264)
(.left false 140625000000000000000000000
(.right true 327109375000000000000000000
(.stop 95 t26290 t26274)
(.stop 127 t26290 t26275))
(.left true 267187500000000000000000000
(.stop 127 t26292 t26265)
(.stop 127 t26291 t26265))))))
(.right true 298750000000000000000000000
(.stop 95 t26289 t26262)
(.right false 799218750000000000000000000
(.right true 315937500000000000000000000
(.stop 95 t26289 t26293)
(.stop 127 t26289 t26294))
(.right true 315937500000000000000000000
(.stop 95 t26289 t26264)
(.left false 171875000000000000000000000
(.left true 267187500000000000000000000
(.stop 127 t26296 t26265)
(.stop 127 t26295 t26265))
(.stop 127 t26297 t26265))))))))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.right false 773437500000000000000000000
(.stop 95 t26284 t26259)
(.left true 66796875000000000000000000
(.stop 95 t26312 t26261)
(.stop 127 t26311 t26261)))
(.right false 773437500000000000000000000
(.stop 159 t26283 t26259)
(.left false 218750000000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t26309 t26262)
(.stop 127 t26309 t26303))
(.stop 127 t26310 t26261))))
(.right false 773437500000000000000000000
(.left false 218750000000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t26281 t26287)
(.stop 159 t26281 t26288))
(.stop 159 t26282 t26259))
(.left false 218750000000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t26281 t26262)
(.right false 799218750000000000000000000
(.stop 159 t26281 t26263)
(.left true 267187500000000000000000000
(.stop 127 t26306 t26276)
(.stop 159 t26305 t26276))))
(.right true 298750000000000000000000000
(.stop 95 t26282 t26262)
(.left true 267187500000000000000000000
(.stop 127 t26308 t26303)
(.stop 159 t26307 t26303)))))))))
(.left false 375000000000000000000000000
(.left true 213750000000000000000000000
(.right false 721875000000000000000000000
(.left true 124687500000000000000000000
(.right false 670312500000000000000000000
(.stop 95 t26184 t26254)
(.left false 312500000000000000000000000
(.stop 95 t26317 t26255)
(.stop 95 t26318 t26255)))
(.left false 312500000000000000000000000
(.right false 670312500000000000000000000
(.stop 95 t26248 t26254)
(.stop 95 t26248 t26255))
(.stop 127 t26249 t26285)))
(.left true 124687500000000000000000000
(.left false 312500000000000000000000000
(.right false 773437500000000000000000000
(.stop 95 t26317 t26259)
(.left true 66796875000000000000000000
(.stop 95 t26322 t26261)
(.stop 95 t26321 t26261)))
(.right false 773437500000000000000000000
(.stop 95 t26318 t26259)
(.left true 66796875000000000000000000
(.stop 95 t26324 t26261)
(.stop 95 t26323 t26261))))
(.left false 312500000000000000000000000
(.right false 773437500000000000000000000
(.stop 127 t26248 t26259)
(.left true 173671875000000000000000000
(.stop 127 t26320 t26261)
(.stop 127 t26319 t26261)))
(.right false 773437500000000000000000000
(.stop 127 t26249 t26259)
(.stop 127 t26249 t26261)))))
(.right false 721875000000000000000000000
(.left false 312500000000000000000000000
(.right false 670312500000000000000000000
(.stop 127 t26181 t26254)
(.left false 281250000000000000000000000
(.stop 127 t26313 t26255)
(.stop 127 t26314 t26255)))
(.right false 670312500000000000000000000
(.stop 127 t26182 t26254)
(.stop 159 t26182 t26255)))
(.left false 312500000000000000000000000
(.right false 773437500000000000000000000
(.left false 281250000000000000000000000
(.stop 127 t26313 t26259)
(.stop 127 t26314 t26259))
(.left false 281250000000000000000000000
(.stop 159 t26313 t26261)
(.stop 127 t26314 t26261)))
(.left true 267187500000000000000000000
(.right false 773437500000000000000000000
(.stop 127 t26316 t26259)
(.stop 127 t26316 t26261))
(.right false 773437500000000000000000000
(.stop 127 t26315 t26259)
(.stop 159 t26315 t26261))))))
(.left true 213750000000000000000000000
(.right false 721875000000000000000000000
(.left true 124687500000000000000000000
(.left true 66796875000000000000000000
(.stop 95 t26329 t26285)
(.stop 127 t26328 t26285))
(.left false 437500000000000000000000000
(.stop 127 t26252 t26285)
(.stop 127 t26253 t26285)))
(.left true 124687500000000000000000000
(.left true 66796875000000000000000000
(.right false 773437500000000000000000000
(.stop 95 t26329 t26259)
(.left false 437500000000000000000000000
(.stop 95 t26332 t26261)
(.stop 95 t26333 t26261)))
(.right false 773437500000000000000000000
(.stop 95 t26328 t26259)
(.left false 437500000000000000000000000
(.stop 95 t26330 t26261)
(.stop 95 t26331 t26261))))
(.left false 437500000000000000000000000
(.right false 773437500000000000000000000
(.stop 127 t26252 t26259)
(.stop 127 t26252 t26261))
(.right false 773437500000000000000000000
(.stop 127 t26253 t26259)
(.stop 127 t26253 t26261)))))
(.right false 721875000000000000000000000
(.left false 437500000000000000000000000
(.left true 267187500000000000000000000
(.stop 159 t26326 t26285)
(.stop 159 t26325 t26285))
(.left true 267187500000000000000000000
(.stop 159 t26251 t26285)
(.stop 159 t26250 t26285)))
(.left false 437500000000000000000000000
(.left true 267187500000000000000000000
(.stop 159 t26326 t26327)
(.stop 159 t26325 t26327))
(.left true 267187500000000000000000000
(.stop 159 t26251 t26327)
(.stop 159 t26250 t26327)))))))))
(.right false 412500000000000000000000000
(.left false 750000000000000000000000000
(.right false 206250000000000000000000000
(.left false 625000000000000000000000000
(.right false 103125000000000000000000000
(.stop 63 t26191 t26236)
(.stop 95 t26191 t26237))
(.right false 103125000000000000000000000
(.stop 63 t26194 t26236)
(.left true 213750000000000000000000000
(.stop 63 t26196 t26237)
(.stop 95 t26195 t26237))))
(.right false 309375000000000000000000000
(.left false 625000000000000000000000000
(.left true 213750000000000000000000000
(.stop 63 t26198 t26234)
(.stop 95 t26197 t26234))
(.left true 213750000000000000000000000
(.stop 95 t26196 t26234)
(.right false 257812500000000000000000000
(.stop 95 t26195 t26334)
(.stop 95 t26195 t26335))))
(.left true 213750000000000000000000000
(.left false 625000000000000000000000000
(.stop 127 t26198 t26235)
(.left true 124687500000000000000000000
(.stop 63 t26210 t26235)
(.stop 95 t26209 t26235)))
(.left false 625000000000000000000000000
(.right false 360937500000000000000000000
(.stop 95 t26197 t26238)
(.stop 127 t26197 t26239))
(.right false 360937500000000000000000000
(.stop 95 t26195 t26238)
(.stop 127 t26195 t26239))))))
(.right false 206250000000000000000000000
(.left false 875000000000000000000000000
(.right false 103125000000000000000000000
(.stop 95 t26201 t26236)
(.left true 213750000000000000000000000
(.stop 63 t26203 t26237)
(.stop 95 t26202 t26237)))
(.right false 103125000000000000000000000
(.left true 213750000000000000000000000
(.stop 63 t26206 t26236)
(.stop 63 t26205 t26236))
(.left true 213750000000000000000000000
(.stop 63 t26206 t26237)
(.stop 95 t26205 t26237))))
(.right false 309375000000000000000000000
(.left true 213750000000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t26203 t26234)
(.stop 95 t26206 t26234))
(.left false 875000000000000000000000000
(.right false 257812500000000000000000000
(.stop 95 t26202 t26334)
(.stop 95 t26202 t26335))
(.right false 257812500000000000000000000
(.stop 95 t26205 t26334)
(.stop 95 t26205 t26335))))
(.left true 213750000000000000000000000
(.left false 875000000000000000000000000
(.left true 124687500000000000000000000
(.stop 63 t26231 t26235)
(.stop 95 t26225 t26235))
(.left true 124687500000000000000000000
(.stop 63 t26232 t26235)
(.stop 95 t26226 t26235)))
(.left false 875000000000000000000000000
(.right false 360937500000000000000000000
(.stop 127 t26202 t26238)
(.stop 159 t26202 t26239))
(.right false 360937500000000000000000000
(.stop 127 t26205 t26238)
(.left true 267187500000000000000000000
(.stop 95 t26224 t26239)
(.stop 127 t26223 t26239))))))))
(.left false 750000000000000000000000000
(.right false 618750000000000000000000000
(.left true 213750000000000000000000000
(.right false 515625000000000000000000000
(.left false 625000000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t26220 t26240)
(.stop 95 t26219 t26240))
(.left true 124687500000000000000000000
(.stop 95 t26210 t26240)
(.stop 95 t26209 t26240)))
(.left false 625000000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t26220 t26242)
(.stop 127 t26219 t26242))
(.left true 124687500000000000000000000
(.stop 95 t26210 t26242)
(.stop 127 t26209 t26242))))
(.right false 515625000000000000000000000
(.left false 625000000000000000000000000
(.right false 464062500000000000000000000
(.stop 159 t26197 t26336)
(.left true 267187500000000000000000000
(.stop 127 t26215 t26337)
(.stop 127 t26213 t26337)))
(.left true 267187500000000000000000000
(.stop 191 t26218 t26240)
(.right false 464062500000000000000000000
(.stop 127 t26217 t26336)
(.stop 127 t26217 t26337))))
(.left false 625000000000000000000000000
(.left true 267187500000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t26340 t26242)
(.stop 127 t26341 t26242))
(.left false 562500000000000000000000000
(.stop 127 t26338 t26242)
(.stop 159 t26339 t26242)))
(.left true 267187500000000000000000000
(.stop 255 t26218 t26242)
(.right false 567187500000000000000000000
(.stop 159 t26217 t26244)
(.stop 159 t26217 t26245))))))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.right false 721875000000000000000000000
(.left false 625000000000000000000000000
(.left true 66796875000000000000000000
(.stop 95 t26353 t26285)
(.stop 95 t26352 t26285))
(.left true 66796875000000000000000000
(.stop 95 t26355 t26285)
(.stop 95 t26354 t26285)))
(.left false 625000000000000000000000000
(.left true 66796875000000000000000000
(.right false 773437500000000000000000000
(.stop 95 t26353 t26259)
(.left false 562500000000000000000000000
(.stop 127 t26356 t26261)
(.stop 127 t26357 t26261)))
(.right false 773437500000000000000000000
(.stop 95 t26352 t26259)
(.stop 127 t26352 t26261)))
(.left true 66796875000000000000000000
(.right false 773437500000000000000000000
(.stop 95 t26355 t26259)
(.left true 34511718750000000000000000
(.stop 95 t26359 t26261)
(.stop 95 t26358 t26261)))
(.right false 773437500000000000000000000
(.stop 95 t26354 t26259)
(.stop 95 t26354 t26261)))))
(.left false 625000000000000000000000000
(.right false 721875000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t26346 t26285)
(.stop 127 t26347 t26285))
(.left true 173671875000000000000000000
(.stop 127 t26349 t26327)
(.stop 127 t26348 t26327)))
(.right false 721875000000000000000000000
(.left true 173671875000000000000000000
(.stop 95 t26351 t26285)
(.stop 127 t26350 t26285))
(.left true 173671875000000000000000000
(.stop 127 t26351 t26327)
(.stop 127 t26350 t26327)))))
(.left false 625000000000000000000000000
(.right false 721875000000000000000000000
(.left true 267187500000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t26340 t26285)
(.stop 127 t26341 t26285))
(.left false 562500000000000000000000000
(.stop 159 t26338 t26285)
(.stop 159 t26339 t26285)))
(.left true 267187500000000000000000000
(.left false 562500000000000000000000000
(.stop 159 t26340 t26327)
(.stop 159 t26341 t26327))
(.left false 562500000000000000000000000
(.stop 127 t26338 t26327)
(.stop 127 t26339 t26327))))
(.right false 721875000000000000000000000
(.left true 267187500000000000000000000
(.left true 244921875000000000000000000
(.stop 127 t26345 t26285)
(.stop 159 t26344 t26285))
(.left false 687500000000000000000000000
(.stop 159 t26342 t26285)
(.stop 159 t26343 t26285)))
(.left true 267187500000000000000000000
(.stop 255 t26218 t26327)
(.stop 159 t26217 t26327))))))
(.right false 618750000000000000000000000
(.left true 213750000000000000000000000
(.right false 515625000000000000000000000
(.left false 875000000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t26231 t26240)
(.stop 95 t26225 t26240))
(.left true 124687500000000000000000000
(.stop 95 t26232 t26240)
(.stop 95 t26226 t26240)))
(.left true 124687500000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t26231 t26242)
(.stop 95 t26232 t26242))
(.left false 875000000000000000000000000
(.stop 127 t26225 t26242)
(.stop 127 t26226 t26242))))
(.right false 515625000000000000000000000
(.left false 875000000000000000000000000
(.left true 267187500000000000000000000
(.stop 255 t26229 t26240)
(.right false 464062500000000000000000000
(.stop 127 t26228 t26336)
(.stop 159 t26228 t26337)))
(.left true 267187500000000000000000000
(.right false 464062500000000000000000000
(.stop 127 t26224 t26336)
(.stop 127 t26224 t26337))
(.right false 464062500000000000000000000
(.stop 127 t26223 t26336)
(.stop 159 t26223 t26337))))
(.left false 875000000000000000000000000
(.left true 267187500000000000000000000
(.stop 191 t26229 t26242)
(.right false 567187500000000000000000000
(.stop 159 t26228 t26244)
(.stop 159 t26228 t26245)))
(.left true 267187500000000000000000000
(.stop 191 t26224 t26242)
(.right false 567187500000000000000000000
(.stop 159 t26223 t26244)
(.stop 159 t26223 t26245))))))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.right false 721875000000000000000000000
(.left false 875000000000000000000000000
(.left true 66796875000000000000000000
(.stop 95 t26363 t26285)
(.stop 95 t26362 t26285))
(.left true 66796875000000000000000000
(.stop 95 t26365 t26285)
(.stop 95 t26364 t26285)))
(.left false 875000000000000000000000000
(.left true 66796875000000000000000000
(.right false 773437500000000000000000000
(.stop 95 t26363 t26259)
(.left true 34511718750000000000000000
(.stop 95 t26367 t26261)
(.stop 95 t26366 t26261)))
(.stop 127 t26362 t26327))
(.left true 66796875000000000000000000
(.right false 773437500000000000000000000
(.stop 95 t26365 t26259)
(.left true 34511718750000000000000000
(.stop 95 t26369 t26261)
(.stop 95 t26368 t26261)))
(.stop 127 t26364 t26327))))
(.left false 875000000000000000000000000
(.right false 721875000000000000000000000
(.left true 173671875000000000000000000
(.stop 95 t26361 t26285)
(.stop 127 t26360 t26285))
(.left true 173671875000000000000000000
(.stop 95 t26361 t26327)
(.stop 127 t26360 t26327)))
(.right false 721875000000000000000000000
(.stop 159 t26226 t26285)
(.stop 191 t26226 t26327))))
(.left false 875000000000000000000000000
(.right false 721875000000000000000000000
(.left true 267187500000000000000000000
(.stop 255 t26229 t26285)
(.stop 191 t26228 t26285))
(.left true 267187500000000000000000000
(.stop 159 t26229 t26327)
(.stop 159 t26228 t26327)))
(.right false 721875000000000000000000000
(.left true 267187500000000000000000000
(.stop 191 t26224 t26285)
(.stop 191 t26223 t26285))
(.left true 267187500000000000000000000
(.stop 159 t26224 t26327)
(.stop 159 t26223 t26327)))))))))

theorem tree10_ok : Route.test 92 359 61276058313644 tree10 x1 y0 = true := by
  decide +kernel

def tree01 : Route gx gy :=
(.left false 500000000000000000000000000
(.left true 1463750000000000000000000000
(.right false 412500000000000000000000000
(.left false 250000000000000000000000000
(.left true 579687500000000000000000000
(.right false 206250000000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t26370 t26155)
(.stop 63 t26371 t26155))
(.left false 125000000000000000000000000
(.left true 358671875000000000000000000
(.right false 309375000000000000000000000
(.stop 47 t26372 t26156)
(.stop 63 t26372 t26158))
(.right false 309375000000000000000000000
(.stop 47 t26373 t26156)
(.stop 63 t26373 t26158)))
(.left true 358671875000000000000000000
(.right false 309375000000000000000000000
(.stop 63 t26374 t26156)
(.stop 63 t26374 t26158))
(.right false 309375000000000000000000000
(.stop 63 t26375 t26156)
(.left true 450761718750000000000000000
(.stop 63 t26376 t26158)
(.stop 47 t26377 t26158))))))
(.left true 948046875000000000000000000
(.left false 125000000000000000000000000
(.right false 206250000000000000000000000
(.stop 47 t26378 t26155)
(.stop 47 t26378 t26379))
(.right false 206250000000000000000000000
(.stop 47 t26380 t26155)
(.stop 63 t26380 t26379)))
(.left false 125000000000000000000000000
(.stop 31 t26381 t26382)
(.stop 31 t26383 t26382))))
(.left true 579687500000000000000000000
(.left false 375000000000000000000000000
(.right false 206250000000000000000000000
(.left true 358671875000000000000000000
(.stop 63 t26384 t26155)
(.stop 63 t26385 t26155))
(.left true 358671875000000000000000000
(.right false 309375000000000000000000000
(.stop 63 t26384 t26156)
(.right true 213750000000000000000000000
(.stop 63 t26384 t26163)
(.stop 95 t26384 t26162)))
(.right false 309375000000000000000000000
(.left true 450761718750000000000000000
(.stop 63 t26386 t26156)
(.stop 47 t26387 t26156))
(.left true 450761718750000000000000000
(.left false 312500000000000000000000000
(.stop 63 t26388 t26158)
(.stop 63 t26389 t26158))
(.stop 63 t26387 t26158)))))
(.right false 206250000000000000000000000
(.left true 358671875000000000000000000
(.stop 63 t26390 t26155)
(.right false 103125000000000000000000000
(.stop 63 t26391 t26192)
(.stop 63 t26391 t26193)))
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.stop 95 t26390 t26156)
(.left true 450761718750000000000000000
(.stop 95 t26392 t26156)
(.stop 63 t26393 t26156)))
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.stop 63 t26390 t26163)
(.stop 95 t26390 t26162))
(.left true 450761718750000000000000000
(.right true 213750000000000000000000000
(.stop 63 t26392 t26163)
(.stop 95 t26392 t26162))
(.left false 437500000000000000000000000
(.stop 63 t26394 t26158)
(.stop 95 t26395 t26158)))))))
(.left true 948046875000000000000000000
(.left false 375000000000000000000000000
(.right false 206250000000000000000000000
(.stop 47 t26396 t26155)
(.left true 745449218750000000000000000
(.stop 63 t26397 t26379)
(.stop 47 t26398 t26379)))
(.right false 206250000000000000000000000
(.left true 745449218750000000000000000
(.stop 47 t26399 t26155)
(.stop 47 t26400 t26155))
(.left true 745449218750000000000000000
(.right false 309375000000000000000000000
(.stop 47 t26399 t26156)
(.stop 63 t26399 t26158))
(.stop 47 t26400 t26379))))
(.left false 375000000000000000000000000
(.stop 47 t26401 t26382)
(.left true 1187480468750000000000000000
(.stop 47 t26402 t26382)
(.stop 31 t26403 t26382))))))
(.left false 250000000000000000000000000
(.left true 579687500000000000000000000
(.right false 618750000000000000000000000
(.left false 125000000000000000000000000
(.left true 358671875000000000000000000
(.right false 515625000000000000000000000
(.stop 63 t26372 t26166)
(.right true 213750000000000000000000000
(.stop 63 t26372 t26168)
(.stop 63 t26372 t26167)))
(.right false 515625000000000000000000000
(.left true 450761718750000000000000000
(.stop 63 t26404 t26166)
(.stop 47 t26405 t26166))
(.left true 450761718750000000000000000
(.stop 95 t26404 t26406)
(.stop 63 t26405 t26406))))
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.stop 95 t26374 t26170)
(.right false 515625000000000000000000000
(.stop 95 t26374 t26169)
(.left false 187500000000000000000000000
(.stop 63 t26407 t26167)
(.stop 95 t26408 t26167))))
(.right false 515625000000000000000000000
(.left true 450761718750000000000000000
(.right true 213750000000000000000000000
(.stop 47 t26376 t26173)
(.stop 63 t26376 t26169))
(.stop 63 t26377 t26166))
(.left true 450761718750000000000000000
(.right true 213750000000000000000000000
(.stop 63 t26376 t26168)
(.stop 95 t26376 t26167))
(.left false 187500000000000000000000000
(.stop 63 t26409 t26406)
(.stop 63 t26410 t26406))))))
(.left false 125000000000000000000000000
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.stop 63 t26372 t26178)
(.right false 721875000000000000000000000
(.stop 95 t26372 t26176)
(.left false 62500000000000000000000000
(.stop 95 t26411 t26177)
(.stop 95 t26412 t26177))))
(.right true 213750000000000000000000000
(.stop 95 t26373 t26178)
(.right false 721875000000000000000000000
(.left true 450761718750000000000000000
(.stop 95 t26404 t26176)
(.stop 63 t26405 t26176))
(.left true 450761718750000000000000000
(.left false 62500000000000000000000000
(.stop 63 t26413 t26177)
(.stop 95 t26414 t26177))
(.stop 95 t26405 t26177)))))
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.stop 47 t26374 t26186)
(.stop 63 t26374 t26185))
(.right false 721875000000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t26407 t26176)
(.stop 95 t26408 t26176))
(.left false 187500000000000000000000000
(.stop 95 t26407 t26177)
(.stop 127 t26408 t26177))))
(.right true 213750000000000000000000000
(.left true 450761718750000000000000000
(.stop 95 t26376 t26178)
(.stop 63 t26377 t26178))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.left false 187500000000000000000000000
(.stop 63 t26415 t26176)
(.stop 95 t26416 t26176))
(.left false 187500000000000000000000000
(.stop 95 t26415 t26177)
(.stop 95 t26416 t26177)))
(.right false 721875000000000000000000000
(.left false 187500000000000000000000000
(.stop 63 t26409 t26176)
(.stop 63 t26410 t26176))
(.left false 187500000000000000000000000
(.stop 63 t26409 t26177)
(.stop 95 t26410 t26177))))))))
(.left true 948046875000000000000000000
(.right false 618750000000000000000000000
(.left false 125000000000000000000000000
(.left true 745449218750000000000000000
(.stop 47 t26417 t26418)
(.stop 47 t26419 t26418))
(.left true 745449218750000000000000000
(.right false 515625000000000000000000000
(.stop 47 t26420 t26166)
(.stop 47 t26420 t26406))
(.stop 47 t26421 t26418)))
(.left false 125000000000000000000000000
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.stop 47 t26417 t26422)
(.stop 63 t26417 t26423))
(.stop 47 t26419 t26424))
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.stop 63 t26420 t26422)
(.left false 187500000000000000000000000
(.stop 63 t26425 t26423)
(.stop 63 t26426 t26423)))
(.stop 47 t26421 t26424))))
(.right false 618750000000000000000000000
(.left false 125000000000000000000000000
(.stop 31 t26381 t26418)
(.stop 31 t26383 t26418))
(.left false 125000000000000000000000000
(.stop 47 t26381 t26424)
(.stop 47 t26383 t26424)))))
(.left true 579687500000000000000000000
(.right false 618750000000000000000000000
(.left false 375000000000000000000000000
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.right false 515625000000000000000000000
(.stop 63 t26384 t26173)
(.stop 95 t26384 t26168))
(.right false 515625000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t26427 t26169)
(.stop 95 t26428 t26169))
(.left false 312500000000000000000000000
(.stop 95 t26427 t26167)
(.stop 95 t26428 t26167))))
(.right true 213750000000000000000000000
(.left true 450761718750000000000000000
(.right false 515625000000000000000000000
(.stop 63 t26386 t26173)
(.stop 63 t26386 t26168))
(.right false 515625000000000000000000000
(.stop 63 t26387 t26173)
(.stop 63 t26387 t26168)))
(.right false 515625000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t26429 t26169)
(.left true 450761718750000000000000000
(.stop 95 t26389 t26169)
(.stop 63 t26430 t26169)))
(.left false 312500000000000000000000000
(.left true 450761718750000000000000000
(.stop 95 t26388 t26167)
(.stop 63 t26431 t26167))
(.left true 450761718750000000000000000
(.stop 95 t26389 t26167)
(.stop 95 t26430 t26167))))))
(.right true 213750000000000000000000000
(.left true 358671875000000000000000000
(.right true 124687500000000000000000000
(.stop 63 t26390 t26175)
(.right false 515625000000000000000000000
(.stop 63 t26390 t26436)
(.stop 95 t26390 t26437)))
(.left true 450761718750000000000000000
(.right false 515625000000000000000000000
(.stop 95 t26392 t26173)
(.stop 95 t26392 t26168))
(.right false 515625000000000000000000000
(.stop 63 t26393 t26173)
(.stop 95 t26393 t26168))))
(.left true 358671875000000000000000000
(.right false 515625000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t26432 t26169)
(.stop 95 t26433 t26169))
(.left false 437500000000000000000000000
(.stop 95 t26432 t26167)
(.stop 127 t26433 t26167)))
(.right false 515625000000000000000000000
(.left true 450761718750000000000000000
(.left false 437500000000000000000000000
(.stop 95 t26434 t26169)
(.stop 95 t26435 t26169))
(.left false 437500000000000000000000000
(.stop 63 t26394 t26169)
(.stop 95 t26395 t26169)))
(.left true 450761718750000000000000000
(.left false 437500000000000000000000000
(.stop 95 t26434 t26167)
(.stop 95 t26435 t26167))
(.left false 437500000000000000000000000
(.stop 95 t26394 t26167)
(.stop 95 t26395 t26167)))))))
(.left false 375000000000000000000000000
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.stop 63 t26384 t26186)
(.stop 95 t26384 t26185))
(.left false 312500000000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t26427 t26176)
(.right true 267187500000000000000000000
(.stop 95 t26427 t26216)
(.stop 127 t26427 t26214)))
(.right false 721875000000000000000000000
(.stop 127 t26428 t26176)
(.right true 267187500000000000000000000
(.stop 95 t26428 t26216)
(.stop 127 t26428 t26214)))))
(.right true 213750000000000000000000000
(.left false 312500000000000000000000000
(.left true 450761718750000000000000000
(.stop 95 t26388 t26178)
(.stop 63 t26431 t26178))
(.left true 450761718750000000000000000
(.right true 124687500000000000000000000
(.stop 47 t26389 t26186)
(.stop 95 t26389 t26185))
(.stop 95 t26430 t26178)))
(.left false 312500000000000000000000000
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.stop 95 t26388 t26176)
(.left true 400112304687500000000000000
(.stop 95 t26438 t26177)
(.stop 95 t26439 t26177)))
(.right false 721875000000000000000000000
(.stop 95 t26431 t26176)
(.left true 510620117187500000000000000
(.stop 95 t26440 t26177)
(.stop 63 t26441 t26177))))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.stop 95 t26389 t26176)
(.left true 400112304687500000000000000
(.stop 127 t26442 t26177)
(.stop 95 t26443 t26177)))
(.right false 721875000000000000000000000
(.stop 95 t26430 t26176)
(.left true 510620117187500000000000000
(.stop 95 t26444 t26177)
(.stop 95 t26445 t26177)))))))
(.right true 213750000000000000000000000
(.left true 358671875000000000000000000
(.right true 124687500000000000000000000
(.stop 63 t26390 t26186)
(.stop 127 t26390 t26185))
(.left true 450761718750000000000000000
(.right true 124687500000000000000000000
(.stop 63 t26392 t26186)
(.right false 721875000000000000000000000
(.stop 95 t26392 t26450)
(.stop 95 t26392 t26451)))
(.right true 124687500000000000000000000
(.stop 63 t26393 t26186)
(.left false 437500000000000000000000000
(.stop 95 t26394 t26185)
(.stop 95 t26395 t26185)))))
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.left false 437500000000000000000000000
(.stop 127 t26432 t26176)
(.stop 127 t26433 t26176))
(.left false 437500000000000000000000000
(.right true 267187500000000000000000000
(.stop 95 t26432 t26216)
(.stop 127 t26432 t26214))
(.right true 267187500000000000000000000
(.stop 95 t26433 t26216)
(.stop 127 t26433 t26214))))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.left false 437500000000000000000000000
(.stop 127 t26434 t26176)
(.right true 267187500000000000000000000
(.stop 95 t26435 t26212)
(.stop 127 t26435 t26211)))
(.left false 437500000000000000000000000
(.right true 267187500000000000000000000
(.stop 95 t26434 t26216)
(.stop 191 t26434 t26214))
(.right true 267187500000000000000000000
(.stop 127 t26435 t26216)
(.stop 159 t26435 t26214))))
(.left false 437500000000000000000000000
(.right false 721875000000000000000000000
(.stop 127 t26394 t26176)
(.left true 510620117187500000000000000
(.stop 127 t26446 t26177)
(.stop 95 t26447 t26177)))
(.right false 721875000000000000000000000
(.stop 127 t26395 t26176)
(.left true 510620117187500000000000000
(.stop 127 t26448 t26177)
(.stop 95 t26449 t26177)))))))))
(.left true 948046875000000000000000000
(.right false 618750000000000000000000000
(.left false 375000000000000000000000000
(.left true 745449218750000000000000000
(.right false 515625000000000000000000000
(.stop 63 t26397 t26166)
(.left false 312500000000000000000000000
(.stop 47 t26452 t26406)
(.stop 63 t26453 t26406)))
(.stop 47 t26398 t26418))
(.left true 745449218750000000000000000
(.right false 515625000000000000000000000
(.left false 437500000000000000000000000
(.stop 63 t26454 t26166)
(.stop 63 t26455 t26166))
(.left false 437500000000000000000000000
(.stop 95 t26454 t26406)
(.right true 213750000000000000000000000
(.stop 63 t26455 t26168)
(.stop 63 t26455 t26167))))
(.left false 437500000000000000000000000
(.stop 47 t26456 t26418)
(.stop 63 t26457 t26418))))
(.left false 375000000000000000000000000
(.left true 745449218750000000000000000
(.left false 312500000000000000000000000
(.right false 721875000000000000000000000
(.stop 63 t26452 t26422)
(.right true 213750000000000000000000000
(.stop 47 t26452 t26458)
(.stop 63 t26452 t26177)))
(.right false 721875000000000000000000000
(.stop 95 t26453 t26422)
(.right true 213750000000000000000000000
(.stop 47 t26453 t26458)
(.stop 63 t26453 t26177))))
(.left false 312500000000000000000000000
(.stop 47 t26459 t26424)
(.stop 63 t26460 t26424)))
(.left true 745449218750000000000000000
(.right true 213750000000000000000000000
(.left false 437500000000000000000000000
(.stop 63 t26454 t26178)
(.stop 95 t26455 t26178))
(.left false 437500000000000000000000000
(.right false 721875000000000000000000000
(.stop 63 t26454 t26176)
(.stop 95 t26454 t26177))
(.right false 721875000000000000000000000
(.stop 95 t26455 t26176)
(.stop 95 t26455 t26177))))
(.left false 437500000000000000000000000
(.stop 63 t26456 t26424)
(.right false 721875000000000000000000000
(.stop 47 t26457 t26422)
(.stop 63 t26457 t26423))))))
(.left false 375000000000000000000000000
(.right false 618750000000000000000000000
(.stop 47 t26401 t26418)
(.stop 47 t26401 t26424))
(.right false 618750000000000000000000000
(.stop 47 t26461 t26418)
(.left true 1187480468750000000000000000
(.stop 47 t26402 t26424)
(.stop 31 t26403 t26424))))))))
(.left true 2937187500000000000000000000
(.left false 250000000000000000000000000
(.right false 412500000000000000000000000
(.left true 2126796875000000000000000000
(.stop 31 t26462 t26382)
(.stop 23 t26463 t26382))
(.left true 2126796875000000000000000000
(.stop 47 t26462 t26464)
(.stop 23 t26463 t26464)))
(.left true 2126796875000000000000000000
(.right false 412500000000000000000000000
(.stop 31 t26465 t26382)
(.left false 375000000000000000000000000
(.stop 31 t26466 t26464)
(.stop 31 t26467 t26464)))
(.right false 412500000000000000000000000
(.stop 23 t26468 t26382)
(.stop 23 t26468 t26464))))
(.left false 250000000000000000000000000
(.left true 3894921875000000000000000000
(.stop 23 t26469 t26470)
(.stop 23 t26471 t26470))
(.left true 3894921875000000000000000000
(.right false 412500000000000000000000000
(.stop 23 t26472 t26382)
(.stop 23 t26472 t26464))
(.stop 23 t26473 t26470)))))
(.left true 1463750000000000000000000000
(.left false 750000000000000000000000000
(.right false 412500000000000000000000000
(.left true 579687500000000000000000000
(.right false 206250000000000000000000000
(.left false 625000000000000000000000000
(.left true 358671875000000000000000000
(.right false 103125000000000000000000000
(.stop 63 t26474 t26192)
(.stop 63 t26474 t26193))
(.right false 103125000000000000000000000
(.stop 63 t26475 t26192)
(.left true 450761718750000000000000000
(.stop 63 t26476 t26193)
(.stop 63 t26477 t26193))))
(.left true 358671875000000000000000000
(.right false 103125000000000000000000000
(.stop 63 t26478 t26192)
(.stop 95 t26478 t26193))
(.right false 103125000000000000000000000
(.stop 95 t26479 t26192)
(.left true 450761718750000000000000000
(.stop 95 t26480 t26193)
(.stop 95 t26481 t26193)))))
(.left false 625000000000000000000000000
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.stop 63 t26474 t26200)
(.stop 95 t26474 t26199))
(.left true 450761718750000000000000000
(.right true 213750000000000000000000000
(.stop 63 t26476 t26200)
(.stop 95 t26476 t26199))
(.left false 562500000000000000000000000
(.stop 63 t26482 t26156)
(.stop 95 t26483 t26156))))
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.stop 95 t26474 t26163)
(.stop 95 t26474 t26162))
(.right true 213750000000000000000000000
(.left true 450761718750000000000000000
(.stop 95 t26476 t26163)
(.stop 95 t26477 t26163))
(.left true 450761718750000000000000000
(.stop 95 t26476 t26162)
(.stop 95 t26477 t26162)))))
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.stop 95 t26478 t26200)
(.stop 95 t26478 t26199))
(.left true 450761718750000000000000000
(.right true 213750000000000000000000000
(.stop 95 t26480 t26200)
(.stop 95 t26480 t26199))
(.right true 213750000000000000000000000
(.stop 95 t26481 t26200)
(.stop 95 t26481 t26199))))
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.stop 95 t26478 t26163)
(.stop 127 t26478 t26162))
(.right true 213750000000000000000000000
(.left true 450761718750000000000000000
(.stop 95 t26480 t26163)
(.stop 95 t26481 t26163))
(.left true 450761718750000000000000000
(.stop 127 t26480 t26162)
(.stop 159 t26481 t26162)))))))
(.left true 948046875000000000000000000
(.left false 625000000000000000000000000
(.right false 206250000000000000000000000
(.left true 745449218750000000000000000
(.stop 63 t26484 t26155)
(.stop 47 t26485 t26155))
(.left true 745449218750000000000000000
(.right false 309375000000000000000000000
(.stop 95 t26484 t26156)
(.left false 562500000000000000000000000
(.stop 63 t26486 t26158)
(.stop 95 t26487 t26158)))
(.right false 309375000000000000000000000
(.stop 47 t26485 t26156)
(.stop 63 t26485 t26158))))
(.right false 206250000000000000000000000
(.left true 745449218750000000000000000
(.right false 103125000000000000000000000
(.stop 63 t26488 t26192)
(.stop 95 t26488 t26193))
(.stop 63 t26489 t26155))
(.left true 745449218750000000000000000
(.right false 309375000000000000000000000
(.left false 687500000000000000000000000
(.stop 63 t26490 t26156)
(.stop 95 t26491 t26156))
(.right true 213750000000000000000000000
(.stop 95 t26488 t26163)
(.stop 159 t26488 t26162)))
(.right false 309375000000000000000000000
(.stop 63 t26489 t26156)
(.stop 95 t26489 t26158)))))
(.left false 625000000000000000000000000
(.left true 1187480468750000000000000000
(.stop 47 t26492 t26382)
(.stop 31 t26493 t26382))
(.left true 1187480468750000000000000000
(.right false 206250000000000000000000000
(.stop 47 t26494 t26155)
(.stop 47 t26494 t26379))
(.stop 31 t26495 t26382)))))
(.left true 579687500000000000000000000
(.right false 618750000000000000000000000
(.left false 625000000000000000000000000
(.right true 213750000000000000000000000
(.left true 358671875000000000000000000
(.right true 124687500000000000000000000
(.stop 63 t26474 t26175)
(.right false 515625000000000000000000000
(.stop 95 t26474 t26436)
(.stop 95 t26474 t26437)))
(.right true 124687500000000000000000000
(.left true 450761718750000000000000000
(.stop 63 t26476 t26175)
(.stop 63 t26477 t26175))
(.right false 515625000000000000000000000
(.left true 450761718750000000000000000
(.stop 95 t26476 t26436)
(.stop 95 t26477 t26436))
(.left true 450761718750000000000000000
(.stop 95 t26476 t26437)
(.stop 95 t26477 t26437)))))
(.left true 358671875000000000000000000
(.right false 515625000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t26496 t26169)
(.stop 95 t26497 t26169))
(.right true 267187500000000000000000000
(.stop 127 t26474 t26208)
(.stop 159 t26474 t26207)))
(.right false 515625000000000000000000000
(.left true 450761718750000000000000000
(.left false 562500000000000000000000000
(.stop 95 t26498 t26169)
(.stop 95 t26499 t26169))
(.left false 562500000000000000000000000
(.stop 95 t26482 t26169)
(.stop 95 t26483 t26169)))
(.left true 450761718750000000000000000
(.left false 562500000000000000000000000
(.stop 127 t26498 t26167)
(.stop 127 t26499 t26167))
(.left false 562500000000000000000000000
(.stop 95 t26482 t26167)
(.stop 95 t26483 t26167))))))
(.right true 213750000000000000000000000
(.left true 358671875000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t26478 t26175)
(.right false 515625000000000000000000000
(.stop 95 t26478 t26436)
(.stop 95 t26478 t26437)))
(.right true 124687500000000000000000000
(.left true 450761718750000000000000000
(.stop 95 t26480 t26175)
(.stop 95 t26481 t26175))
(.right false 515625000000000000000000000
(.left true 450761718750000000000000000
(.stop 95 t26480 t26436)
(.stop 95 t26481 t26436))
(.left true 450761718750000000000000000
(.stop 95 t26480 t26437)
(.stop 95 t26481 t26437)))))
(.right false 515625000000000000000000000
(.left true 358671875000000000000000000
(.right true 267187500000000000000000000
(.stop 95 t26478 t26222)
(.stop 127 t26478 t26221))
(.left true 450761718750000000000000000
(.left false 687500000000000000000000000
(.stop 95 t26500 t26169)
(.stop 127 t26501 t26169))
(.left false 687500000000000000000000000
(.stop 95 t26502 t26169)
(.stop 95 t26503 t26169))))
(.left true 358671875000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t26478 t26208)
(.stop 127 t26478 t26207))
(.left true 450761718750000000000000000
(.right true 267187500000000000000000000
(.stop 127 t26480 t26208)
(.stop 159 t26480 t26207))
(.left false 687500000000000000000000000
(.stop 95 t26502 t26167)
(.stop 127 t26503 t26167)))))))
(.left false 625000000000000000000000000
(.right true 213750000000000000000000000
(.left true 358671875000000000000000000
(.right true 124687500000000000000000000
(.stop 63 t26474 t26186)
(.stop 127 t26474 t26185))
(.right true 124687500000000000000000000
(.left true 450761718750000000000000000
(.stop 63 t26476 t26186)
(.stop 63 t26477 t26186))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.stop 95 t26476 t26450)
(.stop 95 t26476 t26451))
(.right false 721875000000000000000000000
(.stop 95 t26477 t26450)
(.stop 95 t26477 t26451)))))
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t26474 t26212)
(.stop 191 t26474 t26211))
(.right true 267187500000000000000000000
(.stop 127 t26474 t26216)
(.left false 562500000000000000000000000
(.stop 127 t26496 t26214)
(.stop 127 t26497 t26214))))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.left false 562500000000000000000000000
(.right true 267187500000000000000000000
(.stop 95 t26498 t26212)
(.stop 127 t26498 t26211))
(.right true 267187500000000000000000000
(.stop 95 t26499 t26212)
(.stop 127 t26499 t26211)))
(.left false 562500000000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t26498 t26216)
(.stop 159 t26498 t26214))
(.right true 267187500000000000000000000
(.stop 127 t26499 t26216)
(.stop 127 t26499 t26214))))
(.right false 721875000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t26482 t26176)
(.stop 127 t26483 t26176))
(.left false 562500000000000000000000000
(.left true 510620117187500000000000000
(.stop 127 t26504 t26177)
(.stop 95 t26505 t26177))
(.right true 267187500000000000000000000
(.stop 95 t26483 t26216)
(.stop 127 t26483 t26214)))))))
(.right true 213750000000000000000000000
(.left true 358671875000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t26478 t26186)
(.stop 127 t26478 t26185))
(.right true 124687500000000000000000000
(.left true 450761718750000000000000000
(.stop 95 t26480 t26186)
(.stop 95 t26481 t26186))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.stop 95 t26480 t26450)
(.stop 95 t26480 t26451))
(.right false 721875000000000000000000000
(.stop 95 t26481 t26450)
(.stop 95 t26481 t26451)))))
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t26478 t26212)
(.stop 127 t26478 t26211))
(.right true 267187500000000000000000000
(.stop 127 t26478 t26216)
(.stop 127 t26478 t26214)))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t26480 t26212)
(.left false 687500000000000000000000000
(.stop 127 t26500 t26211)
(.stop 127 t26501 t26211)))
(.right true 267187500000000000000000000
(.stop 159 t26480 t26216)
(.left false 687500000000000000000000000
(.stop 127 t26500 t26214)
(.stop 127 t26501 t26214))))
(.right false 721875000000000000000000000
(.left false 687500000000000000000000000
(.right true 267187500000000000000000000
(.stop 95 t26502 t26212)
(.stop 127 t26502 t26211))
(.right true 267187500000000000000000000
(.stop 95 t26503 t26212)
(.stop 127 t26503 t26211)))
(.left false 687500000000000000000000000
(.right true 267187500000000000000000000
(.stop 95 t26502 t26216)
(.stop 127 t26502 t26214))
(.right true 267187500000000000000000000
(.stop 95 t26503 t26216)
(.stop 127 t26503 t26214)))))))))
(.left true 948046875000000000000000000
(.right false 618750000000000000000000000
(.left false 625000000000000000000000000
(.left true 745449218750000000000000000
(.right true 213750000000000000000000000
(.right false 515625000000000000000000000
(.stop 95 t26484 t26173)
(.stop 159 t26484 t26168))
(.right false 515625000000000000000000000
(.left false 562500000000000000000000000
(.stop 63 t26486 t26169)
(.stop 95 t26487 t26169))
(.left false 562500000000000000000000000
(.stop 95 t26486 t26167)
(.stop 95 t26487 t26167))))
(.right false 515625000000000000000000000
(.stop 63 t26485 t26166)
(.left false 562500000000000000000000000
(.stop 47 t26506 t26406)
(.stop 63 t26507 t26406))))
(.left true 745449218750000000000000000
(.right true 213750000000000000000000000
(.right false 515625000000000000000000000
(.left false 687500000000000000000000000
(.stop 63 t26490 t26173)
(.stop 95 t26491 t26173))
(.left false 687500000000000000000000000
(.stop 95 t26490 t26168)
(.stop 95 t26491 t26168)))
(.right false 515625000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t26490 t26169)
(.stop 95 t26491 t26169))
(.left false 687500000000000000000000000
(.stop 95 t26490 t26167)
(.stop 95 t26491 t26167))))
(.right true 213750000000000000000000000
(.left false 687500000000000000000000000
(.stop 63 t26508 t26170)
(.stop 63 t26509 t26170))
(.right false 515625000000000000000000000
(.stop 63 t26489 t26169)
(.stop 95 t26489 t26167)))))
(.left false 625000000000000000000000000
(.left true 745449218750000000000000000
(.right true 213750000000000000000000000
(.left false 562500000000000000000000000
(.right false 721875000000000000000000000
(.stop 63 t26486 t26514)
(.stop 63 t26486 t26458))
(.right true 124687500000000000000000000
(.stop 63 t26487 t26186)
(.stop 95 t26487 t26185)))
(.left false 562500000000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t26486 t26176)
(.left true 657963867187500000000000000
(.stop 95 t26510 t26177)
(.stop 63 t26511 t26177)))
(.right false 721875000000000000000000000
(.stop 95 t26487 t26176)
(.left true 657963867187500000000000000
(.stop 95 t26512 t26177)
(.stop 63 t26513 t26177)))))
(.right true 213750000000000000000000000
(.left false 562500000000000000000000000
(.stop 47 t26506 t26178)
(.stop 63 t26507 t26178))
(.left false 562500000000000000000000000
(.stop 63 t26506 t26515)
(.stop 95 t26507 t26515))))
(.left true 745449218750000000000000000
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t26488 t26186)
(.left false 687500000000000000000000000
(.stop 95 t26490 t26185)
(.stop 95 t26491 t26185)))
(.right false 721875000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t26490 t26176)
(.stop 95 t26491 t26176))
(.left false 687500000000000000000000000
(.left true 657963867187500000000000000
(.stop 95 t26516 t26177)
(.stop 95 t26517 t26177))
(.left true 657963867187500000000000000
(.stop 95 t26518 t26177)
(.stop 95 t26519 t26177)))))
(.right true 213750000000000000000000000
(.left false 687500000000000000000000000
(.stop 63 t26508 t26178)
(.stop 95 t26509 t26178))
(.left false 687500000000000000000000000
(.stop 95 t26508 t26515)
(.stop 127 t26509 t26515))))))
(.left false 625000000000000000000000000
(.right false 618750000000000000000000000
(.left true 1187480468750000000000000000
(.stop 47 t26492 t26418)
(.stop 31 t26493 t26418))
(.left true 1187480468750000000000000000
(.stop 47 t26492 t26424)
(.stop 31 t26493 t26424)))
(.right false 618750000000000000000000000
(.left true 1187480468750000000000000000
(.stop 47 t26494 t26418)
(.stop 31 t26495 t26418))
(.left true 1187480468750000000000000000
(.stop 63 t26494 t26424)
(.stop 31 t26495 t26424)))))))
(.right false 412500000000000000000000000
(.left true 579687500000000000000000000
(.right false 206250000000000000000000000
(.left false 875000000000000000000000000
(.left true 358671875000000000000000000
(.right false 103125000000000000000000000
(.stop 63 t26520 t26192)
(.stop 95 t26520 t26193))
(.right false 103125000000000000000000000
(.left true 450761718750000000000000000
(.stop 63 t26521 t26192)
(.stop 95 t26522 t26192))
(.left true 450761718750000000000000000
(.stop 95 t26521 t26193)
(.left false 812500000000000000000000000
(.stop 63 t26523 t26193)
(.stop 95 t26524 t26193)))))
(.right false 103125000000000000000000000
(.left true 358671875000000000000000000
(.stop 63 t26525 t26192)
(.left true 450761718750000000000000000
(.stop 95 t26526 t26192)
(.stop 127 t26527 t26192)))
(.left true 358671875000000000000000000
(.stop 95 t26525 t26193)
(.left true 450761718750000000000000000
(.left false 937500000000000000000000000
(.stop 95 t26528 t26193)
(.stop 95 t26529 t26193))
(.left false 937500000000000000000000000
(.stop 95 t26530 t26193)
(.stop 95 t26531 t26193))))))
(.left false 875000000000000000000000000
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.stop 95 t26520 t26200)
(.stop 95 t26520 t26199))
(.right true 213750000000000000000000000
(.left true 450761718750000000000000000
(.stop 95 t26521 t26200)
(.left false 812500000000000000000000000
(.stop 63 t26523 t26200)
(.stop 95 t26524 t26200)))
(.left true 450761718750000000000000000
(.stop 127 t26521 t26199)
(.left false 812500000000000000000000000
(.stop 95 t26523 t26199)
(.stop 95 t26524 t26199)))))
(.right true 213750000000000000000000000
(.left true 358671875000000000000000000
(.stop 95 t26520 t26163)
(.left true 450761718750000000000000000
(.stop 127 t26521 t26163)
(.left false 812500000000000000000000000
(.stop 95 t26523 t26163)
(.stop 95 t26524 t26163))))
(.left true 358671875000000000000000000
(.stop 127 t26520 t26162)
(.left true 450761718750000000000000000
(.right false 360937500000000000000000000
(.stop 95 t26521 t26532)
(.stop 95 t26521 t26533))
(.left false 812500000000000000000000000
(.stop 95 t26523 t26162)
(.stop 95 t26524 t26162))))))
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.stop 95 t26525 t26200)
(.stop 95 t26525 t26199))
(.right true 213750000000000000000000000
(.left true 450761718750000000000000000
(.stop 95 t26526 t26200)
(.left false 937500000000000000000000000
(.stop 95 t26530 t26200)
(.stop 95 t26531 t26200)))
(.left true 450761718750000000000000000
(.right false 257812500000000000000000000
(.stop 95 t26526 t26534)
(.stop 95 t26526 t26535))
(.left false 937500000000000000000000000
(.stop 95 t26530 t26199)
(.stop 95 t26531 t26199)))))
(.right true 213750000000000000000000000
(.left true 358671875000000000000000000
(.stop 95 t26525 t26163)
(.left true 450761718750000000000000000
(.right true 124687500000000000000000000
(.stop 95 t26526 t26537)
(.stop 95 t26526 t26536))
(.left false 937500000000000000000000000
(.stop 95 t26530 t26163)
(.stop 127 t26531 t26163))))
(.left true 358671875000000000000000000
(.stop 127 t26525 t26162)
(.left true 450761718750000000000000000
(.right false 360937500000000000000000000
(.stop 95 t26526 t26532)
(.stop 95 t26526 t26533))
(.left false 937500000000000000000000000
(.stop 95 t26530 t26162)
(.stop 95 t26531 t26162))))))))
(.left true 948046875000000000000000000
(.left false 875000000000000000000000000
(.right false 206250000000000000000000000
(.left true 745449218750000000000000000
(.right false 103125000000000000000000000
(.stop 95 t26538 t26192)
(.left false 812500000000000000000000000
(.stop 63 t26539 t26193)
(.stop 95 t26540 t26193)))
(.left false 812500000000000000000000000
(.stop 63 t26541 t26155)
(.stop 63 t26542 t26155)))
(.right false 309375000000000000000000000
(.left true 745449218750000000000000000
(.left false 812500000000000000000000000
(.stop 95 t26539 t26156)
(.right true 213750000000000000000000000
(.stop 95 t26540 t26200)
(.stop 95 t26540 t26199)))
(.left false 812500000000000000000000000
(.stop 63 t26541 t26156)
(.stop 63 t26542 t26156)))
(.left true 745449218750000000000000000
(.right true 213750000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t26539 t26163)
(.stop 95 t26540 t26163))
(.left false 812500000000000000000000000
(.stop 95 t26539 t26162)
(.stop 95 t26540 t26162)))
(.left false 812500000000000000000000000
(.stop 63 t26541 t26158)
(.stop 95 t26542 t26158)))))
(.right false 206250000000000000000000000
(.left true 745449218750000000000000000
(.right false 103125000000000000000000000
(.left false 937500000000000000000000000
(.stop 63 t26543 t26192)
(.stop 63 t26544 t26192))
(.left false 937500000000000000000000000
(.stop 95 t26543 t26193)
(.stop 95 t26544 t26193)))
(.left false 937500000000000000000000000
(.stop 95 t26545 t26155)
(.right false 103125000000000000000000000
(.stop 63 t26546 t26192)
(.stop 63 t26546 t26193))))
(.right false 309375000000000000000000000
(.left true 745449218750000000000000000
(.left false 937500000000000000000000000
(.right true 213750000000000000000000000
(.stop 95 t26543 t26200)
(.stop 95 t26543 t26199))
(.right true 213750000000000000000000000
(.stop 95 t26544 t26200)
(.stop 95 t26544 t26199)))
(.left false 937500000000000000000000000
(.stop 95 t26545 t26156)
(.right true 213750000000000000000000000
(.stop 63 t26546 t26200)
(.stop 63 t26546 t26199))))
(.left true 745449218750000000000000000
(.right true 213750000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t26543 t26163)
(.stop 95 t26544 t26163))
(.left false 937500000000000000000000000
(.stop 95 t26543 t26162)
(.stop 95 t26544 t26162)))
(.left false 937500000000000000000000000
(.right true 213750000000000000000000000
(.stop 63 t26545 t26163)
(.stop 63 t26545 t26162))
(.right true 213750000000000000000000000
(.stop 95 t26546 t26163)
(.stop 95 t26546 t26162)))))))
(.left false 875000000000000000000000000
(.right false 206250000000000000000000000
(.left true 1187480468750000000000000000
(.stop 47 t26547 t26155)
(.stop 47 t26548 t26155))
(.left true 1187480468750000000000000000
(.left false 812500000000000000000000000
(.stop 47 t26549 t26379)
(.stop 47 t26550 t26379))
(.stop 47 t26548 t26379)))
(.right false 206250000000000000000000000
(.left true 1187480468750000000000000000
(.left false 937500000000000000000000000
(.stop 47 t26551 t26155)
(.stop 47 t26552 t26155))
(.stop 47 t26553 t26155))
(.left true 1187480468750000000000000000
(.left false 937500000000000000000000000
(.stop 63 t26551 t26379)
(.right false 309375000000000000000000000
(.stop 47 t26552 t26156)
(.stop 63 t26552 t26158)))
(.stop 47 t26553 t26379))))))
(.left true 579687500000000000000000000
(.right false 618750000000000000000000000
(.right true 213750000000000000000000000
(.left false 875000000000000000000000000
(.right true 124687500000000000000000000
(.left true 358671875000000000000000000
(.stop 95 t26520 t26175)
(.left true 450761718750000000000000000
(.stop 95 t26521 t26175)
(.left false 812500000000000000000000000
(.stop 95 t26523 t26175)
(.stop 95 t26524 t26175))))
(.left true 358671875000000000000000000
(.right false 515625000000000000000000000
(.stop 95 t26520 t26436)
(.stop 95 t26520 t26437))
(.right false 515625000000000000000000000
(.left true 450761718750000000000000000
(.stop 95 t26521 t26436)
(.stop 95 t26522 t26436))
(.left true 450761718750000000000000000
(.stop 95 t26521 t26437)
(.stop 95 t26522 t26437)))))
(.right true 124687500000000000000000000
(.left true 358671875000000000000000000
(.stop 95 t26525 t26175)
(.left true 450761718750000000000000000
(.stop 95 t26526 t26175)
(.left false 937500000000000000000000000
(.stop 95 t26530 t26175)
(.stop 95 t26531 t26175))))
(.left true 358671875000000000000000000
(.right false 515625000000000000000000000
(.stop 95 t26525 t26436)
(.stop 95 t26525 t26437))
(.right false 515625000000000000000000000
(.left true 450761718750000000000000000
(.stop 95 t26526 t26436)
(.stop 127 t26527 t26436))
(.left true 450761718750000000000000000
(.stop 95 t26526 t26437)
(.stop 127 t26527 t26437))))))
(.left false 875000000000000000000000000
(.right false 515625000000000000000000000
(.left true 358671875000000000000000000
(.right true 267187500000000000000000000
(.stop 95 t26520 t26222)
(.stop 127 t26520 t26221))
(.left true 450761718750000000000000000
(.right true 267187500000000000000000000
(.stop 127 t26521 t26222)
(.stop 127 t26521 t26221))
(.left false 812500000000000000000000000
(.stop 95 t26523 t26169)
(.stop 95 t26524 t26169))))
(.left true 358671875000000000000000000
(.right true 267187500000000000000000000
(.stop 95 t26520 t26208)
(.stop 127 t26520 t26207))
(.left true 450761718750000000000000000
(.right true 267187500000000000000000000
(.stop 127 t26521 t26208)
(.stop 127 t26521 t26207))
(.left false 812500000000000000000000000
(.stop 127 t26523 t26167)
(.stop 127 t26524 t26167)))))
(.right false 515625000000000000000000000
(.left true 358671875000000000000000000
(.stop 159 t26525 t26169)
(.left true 450761718750000000000000000
(.right true 267187500000000000000000000
(.stop 127 t26526 t26222)
(.stop 127 t26526 t26221))
(.left false 937500000000000000000000000
(.stop 127 t26530 t26169)
(.stop 127 t26531 t26169))))
(.left true 358671875000000000000000000
(.right true 267187500000000000000000000
(.stop 95 t26525 t26208)
(.stop 127 t26525 t26207))
(.left true 450761718750000000000000000
(.right true 267187500000000000000000000
(.stop 127 t26526 t26208)
(.stop 127 t26526 t26207))
(.right true 267187500000000000000000000
(.stop 159 t26527 t26208)
(.stop 159 t26527 t26207)))))))
(.right true 213750000000000000000000000
(.left false 875000000000000000000000000
(.right true 124687500000000000000000000
(.left true 358671875000000000000000000
(.stop 95 t26520 t26186)
(.left true 450761718750000000000000000
(.stop 95 t26521 t26186)
(.stop 127 t26522 t26186)))
(.left true 358671875000000000000000000
(.stop 95 t26520 t26185)
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.stop 95 t26521 t26450)
(.stop 95 t26521 t26451))
(.right false 721875000000000000000000000
(.stop 95 t26522 t26450)
(.stop 95 t26522 t26451)))))
(.right true 124687500000000000000000000
(.left true 358671875000000000000000000
(.stop 95 t26525 t26186)
(.left true 450761718750000000000000000
(.stop 95 t26526 t26186)
(.left false 937500000000000000000000000
(.stop 95 t26530 t26186)
(.stop 95 t26531 t26186))))
(.left true 358671875000000000000000000
(.stop 95 t26525 t26185)
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.stop 95 t26526 t26450)
(.stop 95 t26526 t26451))
(.right false 721875000000000000000000000
(.stop 127 t26527 t26450)
(.stop 127 t26527 t26451))))))
(.left false 875000000000000000000000000
(.left true 358671875000000000000000000
(.right true 267187500000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t26520 t26212)
(.stop 127 t26520 t26216))
(.right false 721875000000000000000000000
(.stop 127 t26520 t26211)
(.stop 127 t26520 t26214)))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t26521 t26212)
(.stop 127 t26521 t26211))
(.right true 267187500000000000000000000
(.stop 127 t26521 t26216)
(.stop 127 t26521 t26214)))
(.right false 721875000000000000000000000
(.right true 267187500000000000000000000
(.stop 159 t26522 t26212)
(.left false 812500000000000000000000000
(.stop 127 t26523 t26211)
(.stop 127 t26524 t26211)))
(.right true 267187500000000000000000000
(.stop 159 t26522 t26216)
(.left false 812500000000000000000000000
(.stop 127 t26523 t26214)
(.stop 127 t26524 t26214))))))
(.left true 358671875000000000000000000
(.right true 267187500000000000000000000
(.stop 191 t26525 t26554)
(.right false 721875000000000000000000000
(.stop 127 t26525 t26211)
(.stop 127 t26525 t26214)))
(.right true 267187500000000000000000000
(.right false 721875000000000000000000000
(.left true 450761718750000000000000000
(.stop 127 t26526 t26212)
(.stop 159 t26527 t26212))
(.left true 450761718750000000000000000
(.stop 127 t26526 t26216)
(.stop 159 t26527 t26216)))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.stop 127 t26526 t26211)
(.stop 127 t26526 t26214))
(.right false 721875000000000000000000000
(.stop 159 t26527 t26211)
(.stop 159 t26527 t26214))))))))
(.left true 948046875000000000000000000
(.right false 618750000000000000000000000
(.left false 875000000000000000000000000
(.right true 213750000000000000000000000
(.left true 745449218750000000000000000
(.right true 124687500000000000000000000
(.left false 812500000000000000000000000
(.stop 63 t26539 t26175)
(.stop 95 t26540 t26175))
(.right false 515625000000000000000000000
(.stop 95 t26538 t26436)
(.stop 95 t26538 t26437)))
(.left false 812500000000000000000000000
(.stop 95 t26541 t26170)
(.right false 515625000000000000000000000
(.stop 63 t26542 t26173)
(.stop 63 t26542 t26168))))
(.left true 745449218750000000000000000
(.right false 515625000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t26539 t26169)
(.stop 95 t26540 t26169))
(.left false 812500000000000000000000000
(.stop 95 t26539 t26167)
(.stop 95 t26540 t26167)))
(.right false 515625000000000000000000000
(.stop 127 t26555 t26169)
(.left false 812500000000000000000000000
(.stop 63 t26541 t26167)
(.stop 95 t26542 t26167)))))
(.right true 213750000000000000000000000
(.left true 745449218750000000000000000
(.right true 124687500000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t26543 t26175)
(.stop 95 t26544 t26175))
(.right false 515625000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t26543 t26436)
(.stop 95 t26544 t26436))
(.left false 937500000000000000000000000
(.stop 95 t26543 t26437)
(.stop 95 t26544 t26437))))
(.left false 937500000000000000000000000
(.right false 515625000000000000000000000
(.stop 95 t26545 t26173)
(.stop 95 t26545 t26168))
(.right true 124687500000000000000000000
(.stop 95 t26546 t26175)
(.right false 515625000000000000000000000
(.stop 95 t26546 t26436)
(.stop 95 t26546 t26437)))))
(.left true 745449218750000000000000000
(.right false 515625000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t26543 t26169)
(.stop 95 t26544 t26169))
(.left false 937500000000000000000000000
(.stop 127 t26543 t26167)
(.stop 127 t26544 t26167)))
(.right false 515625000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t26545 t26169)
(.stop 95 t26546 t26169))
(.left false 937500000000000000000000000
(.stop 95 t26545 t26167)
(.stop 95 t26546 t26167))))))
(.left false 875000000000000000000000000
(.right true 213750000000000000000000000
(.left true 745449218750000000000000000
(.right true 124687500000000000000000000
(.left false 812500000000000000000000000
(.stop 63 t26539 t26186)
(.stop 95 t26540 t26186))
(.left false 812500000000000000000000000
(.stop 95 t26539 t26185)
(.stop 127 t26540 t26185)))
(.left false 812500000000000000000000000
(.stop 95 t26541 t26178)
(.right true 124687500000000000000000000
(.stop 63 t26542 t26186)
(.stop 95 t26542 t26185))))
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t26539 t26176)
(.stop 127 t26540 t26176))
(.left false 812500000000000000000000000
(.stop 127 t26539 t26177)
(.right true 267187500000000000000000000
(.stop 95 t26540 t26216)
(.stop 95 t26540 t26214))))
(.left false 812500000000000000000000000
(.right false 721875000000000000000000000
(.stop 63 t26541 t26176)
(.stop 95 t26541 t26177))
(.right false 721875000000000000000000000
(.stop 95 t26542 t26176)
(.stop 95 t26542 t26177)))))
(.right true 213750000000000000000000000
(.left true 745449218750000000000000000
(.right true 124687500000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t26543 t26186)
(.stop 95 t26544 t26186))
(.left false 937500000000000000000000000
(.stop 127 t26543 t26185)
(.stop 127 t26544 t26185)))
(.left false 937500000000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t26545 t26186)
(.stop 95 t26545 t26185))
(.right true 124687500000000000000000000
(.stop 95 t26546 t26186)
(.stop 95 t26546 t26185))))
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t26543 t26176)
(.stop 127 t26544 t26176))
(.right true 267187500000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t26543 t26216)
(.stop 95 t26544 t26216))
(.left false 937500000000000000000000000
(.stop 95 t26543 t26214)
(.stop 95 t26544 t26214))))
(.left false 937500000000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t26545 t26176)
(.stop 95 t26545 t26177))
(.right false 721875000000000000000000000
(.stop 95 t26546 t26176)
(.stop 95 t26546 t26177)))))))
(.left false 875000000000000000000000000
(.right false 618750000000000000000000000
(.left true 1187480468750000000000000000
(.left false 812500000000000000000000000
(.stop 47 t26549 t26418)
(.stop 63 t26550 t26418))
(.stop 47 t26548 t26418))
(.left true 1187480468750000000000000000
(.right true 213750000000000000000000000
(.stop 95 t26547 t26178)
(.stop 95 t26547 t26515))
(.stop 47 t26548 t26424)))
(.right false 618750000000000000000000000
(.left true 1187480468750000000000000000
(.right true 213750000000000000000000000
(.left false 937500000000000000000000000
(.stop 63 t26551 t26170)
(.stop 95 t26552 t26170))
(.left false 937500000000000000000000000
(.stop 63 t26551 t26556)
(.stop 63 t26552 t26556)))
(.left false 937500000000000000000000000
(.stop 47 t26557 t26418)
(.stop 47 t26558 t26418)))
(.left true 1187480468750000000000000000
(.right true 213750000000000000000000000
(.left false 937500000000000000000000000
(.stop 63 t26551 t26178)
(.stop 95 t26552 t26178))
(.left false 937500000000000000000000000
(.stop 63 t26551 t26515)
(.stop 63 t26552 t26515)))
(.left false 937500000000000000000000000
(.stop 47 t26557 t26424)
(.stop 47 t26558 t26424)))))))))
(.left false 750000000000000000000000000
(.left true 2937187500000000000000000000
(.left true 2126796875000000000000000000
(.right false 412500000000000000000000000
(.left false 625000000000000000000000000
(.stop 31 t26559 t26382)
(.stop 31 t26560 t26382))
(.left false 625000000000000000000000000
(.stop 31 t26559 t26464)
(.right false 618750000000000000000000000
(.stop 31 t26560 t26418)
(.stop 31 t26560 t26424))))
(.right false 412500000000000000000000000
(.left false 625000000000000000000000000
(.stop 23 t26561 t26382)
(.stop 23 t26562 t26382))
(.left false 625000000000000000000000000
(.stop 23 t26561 t26464)
(.stop 23 t26562 t26464))))
(.left true 3894921875000000000000000000
(.left false 625000000000000000000000000
(.stop 23 t26563 t26470)
(.stop 23 t26564 t26470))
(.left false 625000000000000000000000000
(.stop 15 t26565 t26470)
(.stop 15 t26566 t26470))))
(.left true 2937187500000000000000000000
(.left false 875000000000000000000000000
(.left true 2126796875000000000000000000
(.right false 412500000000000000000000000
(.left true 1776855468750000000000000000
(.stop 31 t26567 t26382)
(.stop 23 t26568 t26382))
(.right false 618750000000000000000000000
(.stop 47 t26569 t26418)
(.stop 47 t26569 t26424)))
(.right false 412500000000000000000000000
(.stop 23 t26570 t26382)
(.stop 23 t26570 t26464)))
(.left true 2126796875000000000000000000
(.right false 412500000000000000000000000
(.left true 1776855468750000000000000000
(.stop 31 t26571 t26382)
(.stop 23 t26572 t26382))
(.right false 618750000000000000000000000
(.left true 1776855468750000000000000000
(.stop 31 t26571 t26418)
(.stop 23 t26572 t26418))
(.left true 1776855468750000000000000000
(.stop 31 t26571 t26424)
(.stop 23 t26572 t26424))))
(.right false 412500000000000000000000000
(.stop 31 t26573 t26382)
(.left true 2513574218750000000000000000
(.stop 23 t26574 t26464)
(.stop 23 t26575 t26464)))))
(.left false 875000000000000000000000000
(.left true 3894921875000000000000000000
(.right false 412500000000000000000000000
(.stop 15 t26576 t26382)
(.stop 15 t26576 t26464))
(.left true 4429042968750000000000000000
(.stop 15 t26577 t26470)
(.stop 11 t26578 t26470)))
(.left true 3894921875000000000000000000
(.right false 412500000000000000000000000
(.stop 23 t26579 t26382)
(.stop 23 t26579 t26464))
(.left true 4429042968750000000000000000
(.stop 15 t26580 t26470)
(.stop 15 t26581 t26470))))))))

theorem tree01_ok : Route.test 92 359 61276058313644 tree01 x0 y1 = true := by
  decide +kernel

def tree00 : Route gx gy :=
(.left false 500000000000000000000000000
(.left true 1463750000000000000000000000
(.right false 412500000000000000000000000
(.left false 250000000000000000000000000
(.left true 579687500000000000000000000
(.right false 206250000000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t26370 t26233)
(.left true 358671875000000000000000000
(.stop 47 t26374 t26233)
(.stop 47 t26375 t26233)))
(.left false 125000000000000000000000000
(.right false 309375000000000000000000000
(.stop 63 t26370 t26234)
(.left true 358671875000000000000000000
(.stop 63 t26372 t26235)
(.stop 63 t26373 t26235)))
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.stop 63 t26374 t26234)
(.stop 47 t26375 t26234))
(.left true 358671875000000000000000000
(.stop 63 t26374 t26235)
(.stop 95 t26375 t26235)))))
(.left true 948046875000000000000000000
(.right false 206250000000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t26378 t26233)
(.stop 47 t26380 t26233))
(.left false 125000000000000000000000000
(.stop 47 t26378 t26582)
(.stop 63 t26380 t26582)))
(.left false 125000000000000000000000000
(.stop 31 t26381 t26583)
(.stop 31 t26383 t26583))))
(.left true 579687500000000000000000000
(.right false 206250000000000000000000000
(.left false 375000000000000000000000000
(.left true 358671875000000000000000000
(.stop 63 t26384 t26233)
(.stop 63 t26385 t26233))
(.left true 358671875000000000000000000
(.stop 95 t26390 t26233)
(.right false 103125000000000000000000000
(.stop 63 t26391 t26236)
(.stop 63 t26391 t26237))))
(.left false 375000000000000000000000000
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.stop 63 t26384 t26234)
(.stop 95 t26385 t26234))
(.left true 358671875000000000000000000
(.left false 312500000000000000000000000
(.stop 63 t26427 t26235)
(.stop 95 t26428 t26235))
(.left true 450761718750000000000000000
(.stop 95 t26386 t26235)
(.stop 63 t26387 t26235))))
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.stop 95 t26390 t26234)
(.left true 450761718750000000000000000
(.stop 63 t26392 t26234)
(.stop 63 t26393 t26234)))
(.left true 358671875000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t26432 t26235)
(.stop 95 t26433 t26235))
(.left true 450761718750000000000000000
(.stop 127 t26392 t26235)
(.stop 95 t26393 t26235))))))
(.left true 948046875000000000000000000
(.left false 375000000000000000000000000
(.right false 206250000000000000000000000
(.stop 47 t26396 t26233)
(.left true 745449218750000000000000000
(.stop 63 t26397 t26582)
(.stop 47 t26398 t26582)))
(.right false 206250000000000000000000000
(.left true 745449218750000000000000000
(.stop 47 t26399 t26233)
(.stop 47 t26400 t26233))
(.left true 745449218750000000000000000
(.right false 309375000000000000000000000
(.stop 47 t26399 t26234)
(.stop 63 t26399 t26235))
(.stop 47 t26400 t26582))))
(.left false 375000000000000000000000000
(.stop 47 t26401 t26583)
(.left true 1187480468750000000000000000
(.stop 47 t26402 t26583)
(.stop 31 t26403 t26583))))))
(.left false 250000000000000000000000000
(.left true 579687500000000000000000000
(.right false 618750000000000000000000000
(.left false 125000000000000000000000000
(.left true 358671875000000000000000000
(.right false 515625000000000000000000000
(.stop 63 t26372 t26240)
(.left false 62500000000000000000000000
(.stop 95 t26411 t26242)
(.stop 95 t26412 t26242)))
(.right false 515625000000000000000000000
(.stop 63 t26373 t26240)
(.left true 450761718750000000000000000
(.stop 63 t26404 t26242)
(.stop 63 t26405 t26242))))
(.left true 358671875000000000000000000
(.right false 515625000000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t26407 t26240)
(.stop 95 t26408 t26240))
(.left false 187500000000000000000000000
(.right false 567187500000000000000000000
(.stop 95 t26407 t26244)
(.stop 95 t26407 t26245))
(.right false 567187500000000000000000000
(.stop 95 t26408 t26244)
(.stop 95 t26408 t26245))))
(.right false 515625000000000000000000000
(.left true 450761718750000000000000000
(.stop 95 t26376 t26240)
(.stop 63 t26377 t26240))
(.left true 450761718750000000000000000
(.left false 187500000000000000000000000
(.stop 63 t26415 t26242)
(.stop 95 t26416 t26242))
(.stop 63 t26377 t26242)))))
(.left false 125000000000000000000000000
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.left false 62500000000000000000000000
(.right false 670312500000000000000000000
(.stop 95 t26411 t26254)
(.stop 95 t26411 t26255))
(.right false 670312500000000000000000000
(.stop 95 t26412 t26254)
(.left true 303417968750000000000000000
(.stop 95 t26584 t26255)
(.stop 95 t26585 t26255))))
(.left false 62500000000000000000000000
(.right false 773437500000000000000000000
(.left true 303417968750000000000000000
(.stop 127 t26586 t26259)
(.stop 95 t26587 t26259))
(.left true 303417968750000000000000000
(.left false 31250000000000000000000000
(.stop 127 t26588 t26261)
(.right true 298750000000000000000000000
(.stop 63 t26589 t26262)
(.right false 799218750000000000000000000
(.stop 95 t26589 t26263)
(.stop 127 t26589 t26276))))
(.left false 31250000000000000000000000
(.stop 95 t26590 t26261)
(.left true 326440429687500000000000000
(.stop 95 t26591 t26261)
(.stop 95 t26592 t26261)))))
(.right false 773437500000000000000000000
(.left true 303417968750000000000000000
(.left false 93750000000000000000000000
(.stop 95 t26593 t26259)
(.stop 127 t26594 t26259))
(.left false 93750000000000000000000000
(.stop 95 t26595 t26259)
(.stop 127 t26596 t26259)))
(.left true 303417968750000000000000000
(.left false 93750000000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t26593 t26262)
(.right false 799218750000000000000000000
(.stop 95 t26593 t26263)
(.right true 315937500000000000000000000
(.stop 95 t26593 t26264)
(.left false 78125000000000000000000000
(.stop 95 t26597 t26265)
(.stop 127 t26598 t26265)))))
(.right true 298750000000000000000000000
(.stop 95 t26594 t26262)
(.right false 799218750000000000000000000
(.stop 127 t26594 t26263)
(.right true 315937500000000000000000000
(.stop 95 t26594 t26264)
(.left false 109375000000000000000000000
(.stop 127 t26599 t26265)
(.right true 327109375000000000000000000
(.stop 95 t26600 t26274)
(.stop 127 t26600 t26275)))))))
(.left false 93750000000000000000000000
(.left true 326440429687500000000000000
(.right true 298750000000000000000000000
(.stop 63 t26601 t26262)
(.right false 799218750000000000000000000
(.stop 95 t26601 t26263)
(.stop 95 t26601 t26276)))
(.stop 95 t26602 t26261))
(.left true 326440429687500000000000000
(.right true 298750000000000000000000000
(.stop 95 t26603 t26262)
(.right false 799218750000000000000000000
(.stop 95 t26603 t26263)
(.right true 315937500000000000000000000
(.stop 95 t26603 t26264)
(.stop 127 t26603 t26265))))
(.stop 95 t26604 t26261)))))))
(.right false 721875000000000000000000000
(.left true 450761718750000000000000000
(.left false 62500000000000000000000000
(.stop 63 t26413 t26285)
(.stop 95 t26414 t26285))
(.stop 63 t26405 t26285))
(.left true 450761718750000000000000000
(.left false 62500000000000000000000000
(.right false 773437500000000000000000000
(.stop 95 t26413 t26259)
(.stop 95 t26413 t26261))
(.right false 773437500000000000000000000
(.stop 95 t26414 t26259)
(.left true 400112304687500000000000000
(.stop 95 t26605 t26261)
(.stop 63 t26606 t26261))))
(.stop 95 t26405 t26327))))
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.left false 187500000000000000000000000
(.right false 670312500000000000000000000
(.left false 156250000000000000000000000
(.stop 95 t26607 t26254)
(.stop 95 t26608 t26254))
(.left false 156250000000000000000000000
(.left true 303417968750000000000000000
(.stop 95 t26609 t26255)
(.stop 95 t26610 t26255))
(.left true 303417968750000000000000000
(.stop 95 t26611 t26255)
(.stop 95 t26612 t26255))))
(.right false 670312500000000000000000000
(.left false 218750000000000000000000000
(.stop 95 t26613 t26254)
(.stop 127 t26614 t26254))
(.left false 218750000000000000000000000
(.left true 303417968750000000000000000
(.stop 127 t26615 t26255)
(.stop 95 t26616 t26255))
(.left true 303417968750000000000000000
(.stop 127 t26617 t26255)
(.stop 127 t26618 t26255)))))
(.left false 187500000000000000000000000
(.right false 773437500000000000000000000
(.left false 156250000000000000000000000
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.stop 95 t26609 t26287)
(.stop 127 t26609 t26288))
(.left true 326440429687500000000000000
(.stop 95 t26619 t26259)
(.stop 95 t26620 t26259)))
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.stop 95 t26611 t26287)
(.stop 127 t26611 t26288))
(.left true 326440429687500000000000000
(.stop 127 t26621 t26259)
(.stop 95 t26622 t26259))))
(.left false 156250000000000000000000000
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.stop 95 t26609 t26262)
(.right false 799218750000000000000000000
(.stop 159 t26609 t26263)
(.right true 315937500000000000000000000
(.stop 95 t26609 t26264)
(.left false 140625000000000000000000000
(.right true 327109375000000000000000000
(.stop 95 t26623 t26274)
(.stop 127 t26623 t26275))
(.right true 327109375000000000000000000
(.stop 95 t26624 t26274)
(.stop 127 t26624 t26275))))))
(.left true 326440429687500000000000000
(.right true 298750000000000000000000000
(.stop 95 t26619 t26262)
(.right false 799218750000000000000000000
(.stop 95 t26619 t26263)
(.right true 315937500000000000000000000
(.stop 95 t26619 t26264)
(.stop 127 t26619 t26265))))
(.right true 298750000000000000000000000
(.stop 95 t26620 t26262)
(.stop 127 t26620 t26303))))
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.stop 95 t26611 t26262)
(.right false 799218750000000000000000000
(.stop 159 t26611 t26263)
(.right true 315937500000000000000000000
(.stop 95 t26611 t26264)
(.left false 171875000000000000000000000
(.stop 159 t26625 t26265)
(.stop 127 t26626 t26265)))))
(.left true 326440429687500000000000000
(.right true 298750000000000000000000000
(.stop 95 t26621 t26262)
(.right false 799218750000000000000000000
(.stop 127 t26621 t26263)
(.right true 315937500000000000000000000
(.stop 95 t26621 t26264)
(.stop 127 t26621 t26265))))
(.right true 298750000000000000000000000
(.stop 95 t26622 t26262)
(.stop 127 t26622 t26303))))))
(.right false 773437500000000000000000000
(.left false 218750000000000000000000000
(.left true 303417968750000000000000000
(.stop 159 t26615 t26259)
(.left true 326440429687500000000000000
(.stop 127 t26627 t26259)
(.stop 95 t26628 t26259)))
(.left true 303417968750000000000000000
(.stop 127 t26617 t26259)
(.left true 326440429687500000000000000
(.stop 127 t26629 t26259)
(.stop 127 t26630 t26259))))
(.left false 218750000000000000000000000
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.stop 95 t26615 t26262)
(.right false 799218750000000000000000000
(.stop 127 t26615 t26263)
(.right true 315937500000000000000000000
(.stop 95 t26615 t26264)
(.stop 159 t26615 t26265))))
(.left true 326440429687500000000000000
(.right true 298750000000000000000000000
(.stop 95 t26627 t26262)
(.right false 799218750000000000000000000
(.stop 127 t26627 t26263)
(.stop 191 t26627 t26276)))
(.right true 298750000000000000000000000
(.stop 95 t26628 t26262)
(.stop 159 t26628 t26303))))
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.stop 95 t26617 t26262)
(.stop 159 t26617 t26303))
(.left true 326440429687500000000000000
(.right true 298750000000000000000000000
(.stop 95 t26629 t26262)
(.stop 159 t26629 t26303))
(.right true 298750000000000000000000000
(.stop 95 t26630 t26262)
(.stop 127 t26630 t26303))))))))
(.right false 721875000000000000000000000
(.left true 450761718750000000000000000
(.left false 187500000000000000000000000
(.stop 127 t26415 t26285)
(.right false 670312500000000000000000000
(.stop 95 t26416 t26254)
(.stop 95 t26416 t26255)))
(.left false 187500000000000000000000000
(.stop 63 t26409 t26285)
(.stop 63 t26410 t26285)))
(.left true 450761718750000000000000000
(.left false 187500000000000000000000000
(.right false 773437500000000000000000000
(.left true 400112304687500000000000000
(.stop 95 t26631 t26259)
(.stop 63 t26632 t26259))
(.left true 400112304687500000000000000
(.left false 156250000000000000000000000
(.stop 95 t26633 t26261)
(.stop 95 t26634 t26261))
(.stop 95 t26632 t26261)))
(.right false 773437500000000000000000000
(.left true 400112304687500000000000000
(.stop 95 t26635 t26259)
(.stop 95 t26636 t26259))
(.left true 400112304687500000000000000
(.left false 218750000000000000000000000
(.stop 95 t26637 t26261)
(.stop 95 t26638 t26261))
(.stop 95 t26636 t26261))))
(.left false 187500000000000000000000000
(.stop 63 t26409 t26327)
(.stop 95 t26410 t26327)))))))
(.left true 948046875000000000000000000
(.right false 618750000000000000000000000
(.left false 125000000000000000000000000
(.left true 745449218750000000000000000
(.stop 47 t26417 t26639)
(.stop 47 t26419 t26639))
(.left true 745449218750000000000000000
(.stop 63 t26420 t26639)
(.stop 47 t26421 t26639)))
(.left false 125000000000000000000000000
(.left true 745449218750000000000000000
(.stop 95 t26417 t26640)
(.stop 47 t26419 t26640))
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.stop 63 t26420 t26285)
(.stop 63 t26420 t26327))
(.stop 47 t26421 t26640))))
(.right false 618750000000000000000000000
(.left false 125000000000000000000000000
(.stop 31 t26381 t26639)
(.stop 31 t26383 t26639))
(.left false 125000000000000000000000000
(.stop 47 t26381 t26640)
(.stop 47 t26383 t26640)))))
(.left true 579687500000000000000000000
(.right false 618750000000000000000000000
(.left false 375000000000000000000000000
(.left true 358671875000000000000000000
(.right false 515625000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t26427 t26240)
(.stop 127 t26428 t26240))
(.left false 312500000000000000000000000
(.right false 567187500000000000000000000
(.stop 95 t26427 t26244)
(.stop 127 t26427 t26245))
(.right false 567187500000000000000000000
(.stop 127 t26428 t26244)
(.stop 127 t26428 t26245))))
(.right false 515625000000000000000000000
(.left false 312500000000000000000000000
(.left true 450761718750000000000000000
(.stop 63 t26388 t26240)
(.stop 63 t26431 t26240))
(.left true 450761718750000000000000000
(.stop 95 t26389 t26240)
(.stop 63 t26430 t26240)))
(.left false 312500000000000000000000000
(.left true 450761718750000000000000000
(.stop 95 t26388 t26242)
(.stop 63 t26431 t26242))
(.left true 450761718750000000000000000
(.stop 95 t26389 t26242)
(.stop 95 t26430 t26242)))))
(.left true 358671875000000000000000000
(.right false 515625000000000000000000000
(.left false 437500000000000000000000000
(.stop 127 t26432 t26240)
(.stop 159 t26433 t26240))
(.left false 437500000000000000000000000
(.right false 567187500000000000000000000
(.stop 127 t26432 t26244)
(.stop 127 t26432 t26245))
(.stop 159 t26433 t26242)))
(.right false 515625000000000000000000000
(.left true 450761718750000000000000000
(.left false 437500000000000000000000000
(.stop 95 t26434 t26240)
(.stop 95 t26435 t26240))
(.left false 437500000000000000000000000
(.stop 63 t26394 t26240)
(.stop 95 t26395 t26240)))
(.left true 450761718750000000000000000
(.left false 437500000000000000000000000
(.stop 127 t26434 t26242)
(.stop 127 t26435 t26242))
(.left false 437500000000000000000000000
(.stop 95 t26394 t26242)
(.stop 95 t26395 t26242))))))
(.left false 375000000000000000000000000
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.left false 312500000000000000000000000
(.right false 670312500000000000000000000
(.left false 281250000000000000000000000
(.stop 127 t26641 t26254)
(.stop 127 t26642 t26254))
(.left false 281250000000000000000000000
(.stop 159 t26641 t26255)
(.stop 159 t26642 t26255)))
(.right false 670312500000000000000000000
(.stop 159 t26428 t26254)
(.left true 303417968750000000000000000
(.stop 127 t26643 t26255)
(.stop 159 t26644 t26255))))
(.left false 312500000000000000000000000
(.right false 773437500000000000000000000
(.left false 281250000000000000000000000
(.left true 303417968750000000000000000
(.stop 127 t26645 t26259)
(.stop 159 t26646 t26259))
(.stop 159 t26642 t26259))
(.left false 281250000000000000000000000
(.left true 303417968750000000000000000
(.stop 159 t26645 t26261)
(.left true 326440429687500000000000000
(.stop 159 t26647 t26261)
(.stop 127 t26648 t26261)))
(.left true 303417968750000000000000000
(.stop 127 t26649 t26261)
(.stop 159 t26650 t26261))))
(.right false 773437500000000000000000000
(.left true 303417968750000000000000000
(.stop 159 t26643 t26259)
(.stop 191 t26644 t26259))
(.left true 303417968750000000000000000
(.stop 159 t26643 t26261)
(.left false 343750000000000000000000000
(.stop 127 t26651 t26261)
(.stop 127 t26652 t26261))))))
(.left false 312500000000000000000000000
(.right false 721875000000000000000000000
(.left true 450761718750000000000000000
(.right false 670312500000000000000000000
(.stop 95 t26388 t26254)
(.stop 127 t26388 t26255))
(.stop 95 t26431 t26285))
(.left true 450761718750000000000000000
(.left true 400112304687500000000000000
(.right false 773437500000000000000000000
(.stop 127 t26438 t26259)
(.left false 281250000000000000000000000
(.stop 127 t26653 t26261)
(.stop 127 t26654 t26261)))
(.right false 773437500000000000000000000
(.stop 95 t26439 t26259)
(.stop 95 t26439 t26261)))
(.left true 510620117187500000000000000
(.stop 95 t26440 t26327)
(.stop 63 t26441 t26327))))
(.right false 721875000000000000000000000
(.left true 450761718750000000000000000
(.left true 400112304687500000000000000
(.stop 127 t26442 t26285)
(.stop 95 t26443 t26285))
(.stop 95 t26430 t26285))
(.left true 450761718750000000000000000
(.left true 400112304687500000000000000
(.right false 773437500000000000000000000
(.stop 127 t26442 t26259)
(.stop 159 t26442 t26261))
(.right false 773437500000000000000000000
(.stop 95 t26443 t26259)
(.stop 127 t26443 t26261)))
(.left true 510620117187500000000000000
(.stop 95 t26444 t26327)
(.stop 95 t26445 t26327))))))
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.left false 437500000000000000000000000
(.right false 670312500000000000000000000
(.stop 127 t26432 t26254)
(.stop 159 t26432 t26255))
(.stop 191 t26433 t26285))
(.left false 437500000000000000000000000
(.left true 303417968750000000000000000
(.stop 159 t26655 t26327)
(.right false 773437500000000000000000000
(.stop 159 t26656 t26259)
(.stop 159 t26656 t26261)))
(.stop 255 t26433 t26327)))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.left false 437500000000000000000000000
(.left true 400112304687500000000000000
(.stop 127 t26657 t26285)
(.stop 95 t26658 t26285))
(.stop 159 t26435 t26285))
(.left false 437500000000000000000000000
(.left true 400112304687500000000000000
(.stop 159 t26657 t26327)
(.stop 127 t26658 t26327))
(.stop 255 t26435 t26327)))
(.right false 721875000000000000000000000
(.left false 437500000000000000000000000
(.stop 127 t26394 t26285)
(.stop 127 t26395 t26285))
(.left false 437500000000000000000000000
(.left true 510620117187500000000000000
(.stop 95 t26446 t26327)
(.stop 95 t26447 t26327))
(.left true 510620117187500000000000000
(.stop 127 t26448 t26327)
(.stop 95 t26449 t26327))))))))
(.left true 948046875000000000000000000
(.right false 618750000000000000000000000
(.left false 375000000000000000000000000
(.left true 745449218750000000000000000
(.right false 515625000000000000000000000
(.stop 63 t26397 t26240)
(.stop 63 t26397 t26242))
(.stop 47 t26398 t26639))
(.left true 745449218750000000000000000
(.right false 515625000000000000000000000
(.stop 95 t26399 t26240)
(.left false 437500000000000000000000000
(.stop 63 t26454 t26242)
(.stop 63 t26455 t26242)))
(.stop 63 t26400 t26639)))
(.left false 375000000000000000000000000
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.left false 312500000000000000000000000
(.stop 63 t26452 t26285)
(.stop 63 t26453 t26285))
(.left false 312500000000000000000000000
(.stop 63 t26452 t26327)
(.stop 63 t26453 t26327)))
(.stop 63 t26398 t26640))
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.left false 437500000000000000000000000
(.stop 63 t26454 t26285)
(.stop 95 t26455 t26285))
(.left false 437500000000000000000000000
(.stop 95 t26454 t26327)
(.stop 95 t26455 t26327)))
(.left false 437500000000000000000000000
(.stop 63 t26456 t26640)
(.stop 63 t26457 t26640)))))
(.right false 618750000000000000000000000
(.left false 375000000000000000000000000
(.stop 47 t26401 t26639)
(.stop 47 t26461 t26639))
(.left false 375000000000000000000000000
(.stop 47 t26401 t26640)
(.left true 1187480468750000000000000000
(.stop 47 t26402 t26640)
(.stop 31 t26403 t26640))))))))
(.left true 2937187500000000000000000000
(.left false 250000000000000000000000000
(.right false 412500000000000000000000000
(.left true 2126796875000000000000000000
(.stop 31 t26462 t26583)
(.stop 23 t26463 t26583))
(.left true 2126796875000000000000000000
(.stop 47 t26462 t26659)
(.stop 23 t26463 t26659)))
(.right false 412500000000000000000000000
(.left true 2126796875000000000000000000
(.stop 31 t26465 t26583)
(.stop 23 t26468 t26583))
(.left true 2126796875000000000000000000
(.left false 375000000000000000000000000
(.stop 31 t26466 t26659)
(.stop 31 t26467 t26659))
(.stop 23 t26468 t26659))))
(.left false 250000000000000000000000000
(.left true 3894921875000000000000000000
(.stop 23 t26469 t26660)
(.stop 23 t26471 t26660))
(.left true 3894921875000000000000000000
(.right false 412500000000000000000000000
(.stop 23 t26472 t26583)
(.stop 15 t26472 t26659))
(.stop 23 t26473 t26660)))))
(.left true 1463750000000000000000000000
(.left false 750000000000000000000000000
(.right false 412500000000000000000000000
(.left true 579687500000000000000000000
(.right false 206250000000000000000000000
(.left false 625000000000000000000000000
(.left true 358671875000000000000000000
(.right false 103125000000000000000000000
(.stop 63 t26474 t26236)
(.stop 63 t26474 t26237))
(.right false 103125000000000000000000000
(.stop 63 t26475 t26236)
(.stop 95 t26475 t26237)))
(.right false 103125000000000000000000000
(.left true 358671875000000000000000000
(.stop 63 t26478 t26236)
(.stop 95 t26479 t26236))
(.left true 358671875000000000000000000
(.stop 95 t26478 t26237)
(.left true 450761718750000000000000000
(.stop 95 t26480 t26237)
(.stop 95 t26481 t26237)))))
(.left false 625000000000000000000000000
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.right false 257812500000000000000000000
(.stop 95 t26474 t26334)
(.stop 95 t26474 t26335))
(.left true 450761718750000000000000000
(.stop 95 t26476 t26234)
(.stop 95 t26477 t26234)))
(.left true 358671875000000000000000000
(.right false 360937500000000000000000000
(.stop 95 t26474 t26238)
(.stop 127 t26474 t26239))
(.left true 450761718750000000000000000
(.left false 562500000000000000000000000
(.stop 95 t26498 t26235)
(.stop 95 t26499 t26235))
(.stop 127 t26477 t26235))))
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.right false 257812500000000000000000000
(.stop 95 t26478 t26334)
(.stop 95 t26478 t26335))
(.left true 450761718750000000000000000
(.right false 257812500000000000000000000
(.stop 95 t26480 t26334)
(.stop 95 t26480 t26335))
(.stop 127 t26481 t26234)))
(.left true 358671875000000000000000000
(.right false 360937500000000000000000000
(.stop 127 t26478 t26238)
(.stop 127 t26478 t26239))
(.left true 450761718750000000000000000
(.right false 360937500000000000000000000
(.stop 95 t26480 t26238)
(.stop 127 t26480 t26239))
(.left false 687500000000000000000000000
(.stop 95 t26502 t26235)
(.stop 95 t26503 t26235)))))))
(.left true 948046875000000000000000000
(.left false 625000000000000000000000000
(.right false 206250000000000000000000000
(.left true 745449218750000000000000000
(.stop 63 t26484 t26233)
(.stop 47 t26485 t26233))
(.left true 745449218750000000000000000
(.right false 309375000000000000000000000
(.stop 63 t26484 t26234)
(.stop 95 t26484 t26235))
(.stop 63 t26485 t26582)))
(.right false 206250000000000000000000000
(.left true 745449218750000000000000000
(.right false 103125000000000000000000000
(.stop 63 t26488 t26236)
(.stop 95 t26488 t26237))
(.stop 63 t26489 t26233))
(.right false 309375000000000000000000000
(.left true 745449218750000000000000000
(.stop 127 t26488 t26234)
(.stop 63 t26489 t26234))
(.left true 745449218750000000000000000
(.left false 687500000000000000000000000
(.stop 95 t26490 t26235)
(.stop 95 t26491 t26235))
(.stop 63 t26489 t26235)))))
(.left false 625000000000000000000000000
(.right false 206250000000000000000000000
(.stop 47 t26661 t26233)
(.left true 1187480468750000000000000000
(.stop 47 t26492 t26582)
(.stop 31 t26493 t26582)))
(.right false 206250000000000000000000000
(.left true 1187480468750000000000000000
(.stop 47 t26494 t26233)
(.stop 31 t26495 t26233))
(.left true 1187480468750000000000000000
(.stop 47 t26494 t26582)
(.stop 31 t26495 t26582))))))
(.left true 579687500000000000000000000
(.right false 618750000000000000000000000
(.left false 625000000000000000000000000
(.right false 515625000000000000000000000
(.left true 358671875000000000000000000
(.left false 562500000000000000000000000
(.stop 159 t26496 t26240)
(.stop 159 t26497 t26240))
(.left true 450761718750000000000000000
(.left false 562500000000000000000000000
(.stop 95 t26498 t26240)
(.stop 127 t26499 t26240))
(.left false 562500000000000000000000000
(.stop 95 t26482 t26240)
(.stop 95 t26483 t26240))))
(.left true 358671875000000000000000000
(.left false 562500000000000000000000000
(.stop 159 t26496 t26242)
(.stop 191 t26497 t26242))
(.left true 450761718750000000000000000
(.left false 562500000000000000000000000
(.stop 127 t26498 t26242)
(.stop 127 t26499 t26242))
(.left false 562500000000000000000000000
(.stop 95 t26482 t26242)
(.stop 95 t26483 t26242)))))
(.right false 515625000000000000000000000
(.left true 358671875000000000000000000
(.right false 464062500000000000000000000
(.stop 159 t26478 t26336)
(.stop 191 t26478 t26337))
(.left true 450761718750000000000000000
(.left false 687500000000000000000000000
(.stop 127 t26500 t26240)
(.stop 127 t26501 t26240))
(.left false 687500000000000000000000000
(.stop 95 t26502 t26240)
(.stop 95 t26503 t26240))))
(.left true 358671875000000000000000000
(.left false 687500000000000000000000000
(.stop 191 t26662 t26242)
(.stop 191 t26663 t26242))
(.left true 450761718750000000000000000
(.left false 687500000000000000000000000
(.stop 127 t26500 t26242)
(.stop 127 t26501 t26242))
(.left false 687500000000000000000000000
(.stop 95 t26502 t26242)
(.stop 95 t26503 t26242))))))
(.left false 625000000000000000000000000
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.left false 562500000000000000000000000
(.stop 159 t26496 t26285)
(.stop 159 t26497 t26285))
(.left false 562500000000000000000000000
(.stop 159 t26496 t26327)
(.stop 159 t26497 t26327)))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t26498 t26285)
(.stop 127 t26499 t26285))
(.left false 562500000000000000000000000
(.stop 159 t26498 t26327)
(.stop 127 t26499 t26327)))
(.right false 721875000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t26482 t26285)
(.stop 127 t26483 t26285))
(.left false 562500000000000000000000000
(.stop 159 t26482 t26327)
(.stop 159 t26483 t26327)))))
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.left false 687500000000000000000000000
(.stop 159 t26662 t26285)
(.stop 159 t26663 t26285))
(.stop 191 t26478 t26327))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t26500 t26285)
(.stop 127 t26501 t26285))
(.left false 687500000000000000000000000
(.stop 127 t26500 t26327)
(.stop 127 t26501 t26327)))
(.right false 721875000000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t26502 t26285)
(.stop 127 t26503 t26285))
(.left false 687500000000000000000000000
(.stop 159 t26502 t26327)
(.stop 127 t26503 t26327)))))))
(.left true 948046875000000000000000000
(.right false 618750000000000000000000000
(.left false 625000000000000000000000000
(.left true 745449218750000000000000000
(.right false 515625000000000000000000000
(.left false 562500000000000000000000000
(.stop 63 t26486 t26240)
(.stop 95 t26487 t26240))
(.left false 562500000000000000000000000
(.stop 95 t26486 t26242)
(.stop 95 t26487 t26242)))
(.right false 515625000000000000000000000
(.stop 63 t26485 t26240)
(.stop 63 t26485 t26242)))
(.left true 745449218750000000000000000
(.right false 515625000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t26490 t26240)
(.stop 95 t26491 t26240))
(.left false 687500000000000000000000000
(.stop 95 t26490 t26242)
(.stop 95 t26491 t26242)))
(.right false 515625000000000000000000000
(.stop 95 t26489 t26240)
(.stop 95 t26489 t26242))))
(.left false 625000000000000000000000000
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t26486 t26285)
(.stop 95 t26487 t26285))
(.left false 562500000000000000000000000
(.stop 127 t26486 t26327)
(.stop 127 t26487 t26327)))
(.right false 721875000000000000000000000
(.stop 63 t26485 t26285)
(.stop 95 t26485 t26327)))
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t26490 t26285)
(.stop 95 t26491 t26285))
(.left false 687500000000000000000000000
(.stop 127 t26490 t26327)
(.stop 127 t26491 t26327)))
(.right false 721875000000000000000000000
(.stop 95 t26489 t26285)
(.stop 159 t26489 t26327)))))
(.left false 625000000000000000000000000
(.right false 618750000000000000000000000
(.left true 1187480468750000000000000000
(.stop 47 t26492 t26639)
(.stop 31 t26493 t26639))
(.left true 1187480468750000000000000000
(.stop 47 t26492 t26640)
(.stop 31 t26493 t26640)))
(.right false 618750000000000000000000000
(.left true 1187480468750000000000000000
(.stop 47 t26494 t26639)
(.stop 31 t26495 t26639))
(.left true 1187480468750000000000000000
(.stop 63 t26494 t26640)
(.stop 31 t26495 t26640)))))))
(.right false 412500000000000000000000000
(.left true 579687500000000000000000000
(.right false 206250000000000000000000000
(.left false 875000000000000000000000000
(.right false 103125000000000000000000000
(.left true 358671875000000000000000000
(.stop 63 t26520 t26236)
(.left true 450761718750000000000000000
(.stop 63 t26521 t26236)
(.stop 95 t26522 t26236)))
(.left true 358671875000000000000000000
(.stop 95 t26520 t26237)
(.left true 450761718750000000000000000
(.stop 95 t26521 t26237)
(.stop 127 t26522 t26237))))
(.right false 103125000000000000000000000
(.left true 358671875000000000000000000
(.stop 63 t26525 t26236)
(.left true 450761718750000000000000000
(.stop 95 t26526 t26236)
(.left false 937500000000000000000000000
(.stop 63 t26530 t26236)
(.stop 63 t26531 t26236))))
(.left true 358671875000000000000000000
(.stop 95 t26525 t26237)
(.left true 450761718750000000000000000
(.stop 95 t26526 t26237)
(.left false 937500000000000000000000000
(.stop 95 t26530 t26237)
(.stop 95 t26531 t26237))))))
(.left false 875000000000000000000000000
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.right false 257812500000000000000000000
(.stop 95 t26520 t26334)
(.stop 95 t26520 t26335))
(.left true 450761718750000000000000000
(.right false 257812500000000000000000000
(.stop 95 t26521 t26334)
(.stop 95 t26521 t26335))
(.left false 812500000000000000000000000
(.stop 95 t26523 t26234)
(.stop 95 t26524 t26234))))
(.left true 358671875000000000000000000
(.right false 360937500000000000000000000
(.stop 127 t26520 t26238)
(.stop 127 t26520 t26239))
(.left true 450761718750000000000000000
(.right false 360937500000000000000000000
(.stop 95 t26521 t26238)
(.stop 127 t26521 t26239))
(.left false 812500000000000000000000000
(.stop 95 t26523 t26235)
(.stop 95 t26524 t26235)))))
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.right false 257812500000000000000000000
(.stop 95 t26525 t26334)
(.stop 95 t26525 t26335))
(.left true 450761718750000000000000000
(.right false 257812500000000000000000000
(.stop 95 t26526 t26334)
(.stop 95 t26526 t26335))
(.left false 937500000000000000000000000
(.stop 95 t26530 t26234)
(.stop 127 t26531 t26234))))
(.left true 358671875000000000000000000
(.right false 360937500000000000000000000
(.stop 127 t26525 t26238)
(.stop 159 t26525 t26239))
(.left true 450761718750000000000000000
(.right false 360937500000000000000000000
(.stop 127 t26526 t26238)
(.stop 127 t26526 t26239))
(.left false 937500000000000000000000000
(.stop 95 t26530 t26235)
(.stop 127 t26531 t26235)))))))
(.left true 948046875000000000000000000
(.left false 875000000000000000000000000
(.right false 206250000000000000000000000
(.left true 745449218750000000000000000
(.right false 103125000000000000000000000
(.stop 95 t26538 t26236)
(.left false 812500000000000000000000000
(.stop 63 t26539 t26237)
(.stop 63 t26540 t26237)))
(.left false 812500000000000000000000000
(.stop 63 t26541 t26233)
(.stop 63 t26542 t26233)))
(.right false 309375000000000000000000000
(.left true 745449218750000000000000000
(.left false 812500000000000000000000000
(.stop 95 t26539 t26234)
(.stop 95 t26540 t26234))
(.stop 95 t26555 t26234))
(.left true 745449218750000000000000000
(.left false 812500000000000000000000000
(.stop 95 t26539 t26235)
(.stop 95 t26540 t26235))
(.stop 127 t26555 t26235))))
(.right false 206250000000000000000000000
(.left true 745449218750000000000000000
(.right false 103125000000000000000000000
(.left false 937500000000000000000000000
(.stop 63 t26543 t26236)
(.stop 63 t26544 t26236))
(.left false 937500000000000000000000000
(.stop 95 t26543 t26237)
(.stop 95 t26544 t26237)))
(.left false 937500000000000000000000000
(.stop 95 t26545 t26233)
(.right false 103125000000000000000000000
(.stop 63 t26546 t26236)
(.stop 63 t26546 t26237))))
(.right false 309375000000000000000000000
(.left true 745449218750000000000000000
(.left false 937500000000000000000000000
(.stop 95 t26543 t26234)
(.stop 127 t26544 t26234))
(.left false 937500000000000000000000000
(.stop 63 t26545 t26234)
(.stop 95 t26546 t26234)))
(.left true 745449218750000000000000000
(.left false 937500000000000000000000000
(.stop 95 t26543 t26235)
(.stop 95 t26544 t26235))
(.left false 937500000000000000000000000
(.stop 95 t26545 t26235)
(.stop 95 t26546 t26235))))))
(.left false 875000000000000000000000000
(.right false 206250000000000000000000000
(.left true 1187480468750000000000000000
(.stop 47 t26547 t26233)
(.stop 47 t26548 t26233))
(.left true 1187480468750000000000000000
(.stop 95 t26547 t26582)
(.stop 47 t26548 t26582)))
(.right false 206250000000000000000000000
(.left true 1187480468750000000000000000
(.left false 937500000000000000000000000
(.stop 47 t26551 t26233)
(.stop 47 t26552 t26233))
(.stop 47 t26553 t26233))
(.left true 1187480468750000000000000000
(.right false 309375000000000000000000000
(.stop 63 t26664 t26234)
(.stop 63 t26664 t26235))
(.stop 47 t26553 t26582))))))
(.left true 579687500000000000000000000
(.right false 618750000000000000000000000
(.left false 875000000000000000000000000
(.right false 515625000000000000000000000
(.left true 358671875000000000000000000
(.right false 464062500000000000000000000
(.stop 159 t26520 t26336)
(.stop 191 t26520 t26337))
(.left true 450761718750000000000000000
(.right false 464062500000000000000000000
(.stop 127 t26521 t26336)
(.stop 159 t26521 t26337))
(.left false 812500000000000000000000000
(.stop 95 t26523 t26240)
(.stop 95 t26524 t26240))))
(.left true 358671875000000000000000000
(.right false 567187500000000000000000000
(.stop 191 t26520 t26244)
(.stop 159 t26520 t26245))
(.left true 450761718750000000000000000
(.left false 812500000000000000000000000
(.stop 127 t26665 t26242)
(.stop 127 t26666 t26242))
(.left false 812500000000000000000000000
(.stop 127 t26523 t26242)
(.stop 127 t26524 t26242)))))
(.right false 515625000000000000000000000
(.left true 358671875000000000000000000
(.right false 464062500000000000000000000
(.stop 159 t26525 t26336)
(.stop 191 t26525 t26337))
(.left true 450761718750000000000000000
(.right false 464062500000000000000000000
(.stop 159 t26526 t26336)
(.stop 159 t26526 t26337))
(.left false 937500000000000000000000000
(.stop 127 t26530 t26240)
(.stop 127 t26531 t26240))))
(.left true 358671875000000000000000000
(.right false 567187500000000000000000000
(.stop 159 t26525 t26244)
(.stop 159 t26525 t26245))
(.left true 450761718750000000000000000
(.left false 937500000000000000000000000
(.stop 127 t26528 t26242)
(.stop 127 t26529 t26242))
(.stop 159 t26527 t26242)))))
(.left false 875000000000000000000000000
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.stop 255 t26520 t26285)
(.stop 159 t26520 t26327))
(.right false 721875000000000000000000000
(.left true 450761718750000000000000000
(.stop 159 t26521 t26285)
(.left false 812500000000000000000000000
(.stop 127 t26523 t26285)
(.stop 127 t26524 t26285)))
(.left true 450761718750000000000000000
(.stop 127 t26521 t26327)
(.left false 812500000000000000000000000
(.stop 127 t26523 t26327)
(.stop 127 t26524 t26327)))))
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.stop 191 t26525 t26285)
(.stop 127 t26525 t26327))
(.right false 721875000000000000000000000
(.left true 450761718750000000000000000
(.stop 159 t26526 t26285)
(.stop 159 t26527 t26285))
(.left true 450761718750000000000000000
(.stop 127 t26526 t26327)
(.stop 159 t26527 t26327))))))
(.left true 948046875000000000000000000
(.right false 618750000000000000000000000
(.left false 875000000000000000000000000
(.left true 745449218750000000000000000
(.right false 515625000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t26539 t26240)
(.stop 95 t26540 t26240))
(.left false 812500000000000000000000000
(.stop 95 t26539 t26242)
(.stop 95 t26540 t26242)))
(.right false 515625000000000000000000000
(.stop 95 t26555 t26240)
(.stop 127 t26555 t26242)))
(.left true 745449218750000000000000000
(.right false 515625000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t26543 t26240)
(.stop 95 t26544 t26240))
(.left false 937500000000000000000000000
(.stop 95 t26543 t26242)
(.stop 95 t26544 t26242)))
(.right false 515625000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t26545 t26240)
(.stop 95 t26546 t26240))
(.left false 937500000000000000000000000
(.stop 95 t26545 t26242)
(.stop 95 t26546 t26242)))))
(.left false 875000000000000000000000000
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t26539 t26285)
(.stop 95 t26540 t26285))
(.left false 812500000000000000000000000
(.stop 95 t26539 t26327)
(.stop 95 t26540 t26327)))
(.right false 721875000000000000000000000
(.stop 159 t26555 t26285)
(.left false 812500000000000000000000000
(.stop 95 t26541 t26327)
(.stop 95 t26542 t26327))))
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.stop 159 t26667 t26285)
(.stop 159 t26667 t26327))
(.right false 721875000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t26545 t26285)
(.stop 95 t26546 t26285))
(.left false 937500000000000000000000000
(.stop 95 t26545 t26327)
(.stop 95 t26546 t26327))))))
(.left false 875000000000000000000000000
(.right false 618750000000000000000000000
(.left true 1187480468750000000000000000
(.stop 95 t26547 t26639)
(.stop 47 t26548 t26639))
(.left true 1187480468750000000000000000
(.stop 63 t26547 t26640)
(.stop 47 t26548 t26640)))
(.right false 618750000000000000000000000
(.left true 1187480468750000000000000000
(.left false 937500000000000000000000000
(.stop 63 t26551 t26639)
(.stop 63 t26552 t26639))
(.stop 47 t26553 t26639))
(.left true 1187480468750000000000000000
(.left false 937500000000000000000000000
(.stop 63 t26551 t26640)
(.stop 63 t26552 t26640))
(.stop 47 t26553 t26640))))))))
(.left false 750000000000000000000000000
(.left true 2937187500000000000000000000
(.left true 2126796875000000000000000000
(.right false 412500000000000000000000000
(.left false 625000000000000000000000000
(.stop 31 t26559 t26583)
(.stop 31 t26560 t26583))
(.left false 625000000000000000000000000
(.stop 31 t26559 t26659)
(.right false 618750000000000000000000000
(.stop 31 t26560 t26639)
(.stop 31 t26560 t26640))))
(.right false 412500000000000000000000000
(.left false 625000000000000000000000000
(.stop 23 t26561 t26583)
(.stop 23 t26562 t26583))
(.left false 625000000000000000000000000
(.stop 23 t26561 t26659)
(.stop 23 t26562 t26659))))
(.left true 3894921875000000000000000000
(.left false 625000000000000000000000000
(.stop 23 t26563 t26660)
(.stop 23 t26564 t26660))
(.left false 625000000000000000000000000
(.stop 15 t26565 t26660)
(.stop 15 t26566 t26660))))
(.left true 2937187500000000000000000000
(.left false 875000000000000000000000000
(.left true 2126796875000000000000000000
(.right false 412500000000000000000000000
(.left true 1776855468750000000000000000
(.stop 31 t26567 t26583)
(.stop 23 t26568 t26583))
(.right false 618750000000000000000000000
(.stop 31 t26569 t26639)
(.stop 31 t26569 t26640)))
(.right false 412500000000000000000000000
(.stop 23 t26570 t26583)
(.stop 23 t26570 t26659)))
(.left true 2126796875000000000000000000
(.right false 412500000000000000000000000
(.left true 1776855468750000000000000000
(.stop 31 t26571 t26583)
(.stop 23 t26572 t26583))
(.right false 618750000000000000000000000
(.left true 1776855468750000000000000000
(.stop 31 t26571 t26639)
(.stop 23 t26572 t26639))
(.stop 63 t26668 t26640)))
(.right false 412500000000000000000000000
(.stop 31 t26573 t26583)
(.stop 31 t26573 t26659))))
(.left false 875000000000000000000000000
(.left true 3894921875000000000000000000
(.right false 412500000000000000000000000
(.stop 15 t26576 t26583)
(.stop 15 t26576 t26659))
(.right false 412500000000000000000000000
(.stop 15 t26669 t26583)
(.stop 15 t26669 t26659)))
(.left true 3894921875000000000000000000
(.right false 412500000000000000000000000
(.stop 23 t26579 t26583)
(.stop 23 t26579 t26659))
(.right false 412500000000000000000000000
(.stop 23 t26670 t26583)
(.stop 23 t26670 t26659))))))))

theorem tree00_ok : Route.test 92 359 61276058313644 tree00 x0 y0 = true := by
  decide +kernel

theorem proved (h : row ∈ pairs) : Packed.Proved (valid_wide row.band) (valid_narrow row.band)
    (pairForm row h) 92 359 row.intermediate := by
  intro i j hi hj
  cases i <;> cases j
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y0_ok tree00_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y1_ok tree01_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y0_ok tree10_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y1_ok tree11_ok

end Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R052
