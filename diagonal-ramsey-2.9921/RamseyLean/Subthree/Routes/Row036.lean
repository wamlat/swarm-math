import Subthree.CheckedTree
import Subthree.Sides.Part235
import Subthree.Sides.Part236
import Subthree.Sides.Part237
import Subthree.Sides.Part238
import Subthree.Sides.Part239
import Subthree.Sides.Part240
import Subthree.Sides.Part241
import Subthree.Sides.Part242
import Subthree.Sides.Part243
import Subthree.Sides.Part244
import Subthree.Sides.Part245
import Subthree.Sides.Part246
import Subthree.Sides.Part247
import Subthree.Sides.Part248
import Subthree.Sides.Part249
import Subthree.Sides.Part250

/-! All 6973 leaves for one intermediate bound. -/
noncomputable section
namespace Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R036
open Curve Tables Kernel

set_option maxHeartbeats 1500000000
set_option maxRecDepth 100000

def row : PairRow := ⟨.b2,14,11,3,88846441,62520131546532⟩
theorem member : row ∈ pairs := by decide +kernel
def gx : Grid := ⟨280,92,30,0⟩
def gy : Grid := ⟨220,92,0,0⟩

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

def t18155 : Card gx false := ⟨Group235.side18155,Group235.side18155_sound⟩
def t18156 : Card gy true := ⟨Group235.side18156,Group235.side18156_sound⟩
def t18157 : Card gx false := ⟨Group235.side18157,Group235.side18157_sound⟩
def t18158 : Card gy true := ⟨Group235.side18158,Group235.side18158_sound⟩
def t18159 : Card gx false := ⟨Group235.side18159,Group235.side18159_sound⟩
def t18160 : Card gx false := ⟨Group235.side18160,Group235.side18160_sound⟩
def t18161 : Card gx false := ⟨Group235.side18161,Group235.side18161_sound⟩
def t18162 : Card gy true := ⟨Group235.side18162,Group235.side18162_sound⟩
def t18163 : Card gy true := ⟨Group235.side18163,Group235.side18163_sound⟩
def t18164 : Card gy true := ⟨Group236.side18164,Group236.side18164_sound⟩
def t18165 : Card gy true := ⟨Group236.side18165,Group236.side18165_sound⟩
def t18166 : Card gx false := ⟨Group236.side18166,Group236.side18166_sound⟩
def t18167 : Card gy true := ⟨Group236.side18167,Group236.side18167_sound⟩
def t18168 : Card gx false := ⟨Group236.side18168,Group236.side18168_sound⟩
def t18169 : Card gy true := ⟨Group236.side18169,Group236.side18169_sound⟩
def t18170 : Card gx false := ⟨Group236.side18170,Group236.side18170_sound⟩
def t18171 : Card gx false := ⟨Group236.side18171,Group236.side18171_sound⟩
def t18172 : Card gy true := ⟨Group236.side18172,Group236.side18172_sound⟩
def t18173 : Card gy true := ⟨Group236.side18173,Group236.side18173_sound⟩
def t18174 : Card gx false := ⟨Group236.side18174,Group236.side18174_sound⟩
def t18175 : Card gx false := ⟨Group236.side18175,Group236.side18175_sound⟩
def t18176 : Card gx false := ⟨Group236.side18176,Group236.side18176_sound⟩
def t18177 : Card gx false := ⟨Group236.side18177,Group236.side18177_sound⟩
def t18178 : Card gy true := ⟨Group236.side18178,Group236.side18178_sound⟩
def t18179 : Card gy true := ⟨Group236.side18179,Group236.side18179_sound⟩
def t18180 : Card gx false := ⟨Group236.side18180,Group236.side18180_sound⟩
def t18181 : Card gy true := ⟨Group236.side18181,Group236.side18181_sound⟩
def t18182 : Card gy true := ⟨Group236.side18182,Group236.side18182_sound⟩
def t18183 : Card gx false := ⟨Group236.side18183,Group236.side18183_sound⟩
def t18184 : Card gx false := ⟨Group236.side18184,Group236.side18184_sound⟩
def t18185 : Card gy true := ⟨Group236.side18185,Group236.side18185_sound⟩
def t18186 : Card gx false := ⟨Group236.side18186,Group236.side18186_sound⟩
def t18187 : Card gy true := ⟨Group236.side18187,Group236.side18187_sound⟩
def t18188 : Card gx false := ⟨Group236.side18188,Group236.side18188_sound⟩
def t18189 : Card gy true := ⟨Group236.side18189,Group236.side18189_sound⟩
def t18190 : Card gy true := ⟨Group236.side18190,Group236.side18190_sound⟩
def t18191 : Card gy true := ⟨Group236.side18191,Group236.side18191_sound⟩
def t18192 : Card gy true := ⟨Group236.side18192,Group236.side18192_sound⟩
def t18193 : Card gy true := ⟨Group236.side18193,Group236.side18193_sound⟩
def t18194 : Card gy true := ⟨Group236.side18194,Group236.side18194_sound⟩
def t18195 : Card gy true := ⟨Group236.side18195,Group236.side18195_sound⟩
def t18196 : Card gy true := ⟨Group236.side18196,Group236.side18196_sound⟩
def t18197 : Card gy true := ⟨Group236.side18197,Group236.side18197_sound⟩
def t18198 : Card gy true := ⟨Group236.side18198,Group236.side18198_sound⟩
def t18199 : Card gy true := ⟨Group236.side18199,Group236.side18199_sound⟩
def t18200 : Card gx false := ⟨Group236.side18200,Group236.side18200_sound⟩
def t18201 : Card gy true := ⟨Group236.side18201,Group236.side18201_sound⟩
def t18202 : Card gy true := ⟨Group236.side18202,Group236.side18202_sound⟩
def t18203 : Card gx false := ⟨Group236.side18203,Group236.side18203_sound⟩
def t18204 : Card gy true := ⟨Group236.side18204,Group236.side18204_sound⟩
def t18205 : Card gx false := ⟨Group236.side18205,Group236.side18205_sound⟩
def t18206 : Card gy true := ⟨Group236.side18206,Group236.side18206_sound⟩
def t18207 : Card gx false := ⟨Group236.side18207,Group236.side18207_sound⟩
def t18208 : Card gy true := ⟨Group236.side18208,Group236.side18208_sound⟩
def t18209 : Card gy true := ⟨Group236.side18209,Group236.side18209_sound⟩
def t18210 : Card gx false := ⟨Group236.side18210,Group236.side18210_sound⟩
def t18211 : Card gx false := ⟨Group236.side18211,Group236.side18211_sound⟩
def t18212 : Card gy true := ⟨Group236.side18212,Group236.side18212_sound⟩
def t18213 : Card gx false := ⟨Group236.side18213,Group236.side18213_sound⟩
def t18214 : Card gy true := ⟨Group236.side18214,Group236.side18214_sound⟩
def t18215 : Card gx false := ⟨Group236.side18215,Group236.side18215_sound⟩
def t18216 : Card gx false := ⟨Group236.side18216,Group236.side18216_sound⟩
def t18217 : Card gx false := ⟨Group236.side18217,Group236.side18217_sound⟩
def t18218 : Card gy true := ⟨Group236.side18218,Group236.side18218_sound⟩
def t18219 : Card gy true := ⟨Group236.side18219,Group236.side18219_sound⟩
def t18220 : Card gy true := ⟨Group236.side18220,Group236.side18220_sound⟩
def t18221 : Card gy true := ⟨Group236.side18221,Group236.side18221_sound⟩
def t18222 : Card gy true := ⟨Group236.side18222,Group236.side18222_sound⟩
def t18223 : Card gy true := ⟨Group236.side18223,Group236.side18223_sound⟩
def t18224 : Card gy true := ⟨Group236.side18224,Group236.side18224_sound⟩
def t18225 : Card gy true := ⟨Group236.side18225,Group236.side18225_sound⟩
def t18226 : Card gy true := ⟨Group236.side18226,Group236.side18226_sound⟩
def t18227 : Card gy true := ⟨Group236.side18227,Group236.side18227_sound⟩
def t18228 : Card gx false := ⟨Group236.side18228,Group236.side18228_sound⟩
def t18229 : Card gx false := ⟨Group236.side18229,Group236.side18229_sound⟩
def t18230 : Card gy true := ⟨Group236.side18230,Group236.side18230_sound⟩
def t18231 : Card gx false := ⟨Group236.side18231,Group236.side18231_sound⟩
def t18232 : Card gy true := ⟨Group237.side18232,Group237.side18232_sound⟩
def t18233 : Card gx false := ⟨Group237.side18233,Group237.side18233_sound⟩
def t18234 : Card gx false := ⟨Group237.side18234,Group237.side18234_sound⟩
def t18235 : Card gx false := ⟨Group237.side18235,Group237.side18235_sound⟩
def t18236 : Card gy true := ⟨Group237.side18236,Group237.side18236_sound⟩
def t18237 : Card gy true := ⟨Group237.side18237,Group237.side18237_sound⟩
def t18238 : Card gy true := ⟨Group237.side18238,Group237.side18238_sound⟩
def t18239 : Card gy true := ⟨Group237.side18239,Group237.side18239_sound⟩
def t18240 : Card gy true := ⟨Group237.side18240,Group237.side18240_sound⟩
def t18241 : Card gy true := ⟨Group237.side18241,Group237.side18241_sound⟩
def t18242 : Card gy true := ⟨Group237.side18242,Group237.side18242_sound⟩
def t18243 : Card gy true := ⟨Group237.side18243,Group237.side18243_sound⟩
def t18244 : Card gy true := ⟨Group237.side18244,Group237.side18244_sound⟩
def t18245 : Card gy true := ⟨Group237.side18245,Group237.side18245_sound⟩
def t18246 : Card gx false := ⟨Group237.side18246,Group237.side18246_sound⟩
def t18247 : Card gx false := ⟨Group237.side18247,Group237.side18247_sound⟩
def t18248 : Card gy true := ⟨Group237.side18248,Group237.side18248_sound⟩
def t18249 : Card gy true := ⟨Group237.side18249,Group237.side18249_sound⟩
def t18250 : Card gy true := ⟨Group237.side18250,Group237.side18250_sound⟩
def t18251 : Card gy true := ⟨Group237.side18251,Group237.side18251_sound⟩
def t18252 : Card gy true := ⟨Group237.side18252,Group237.side18252_sound⟩
def t18253 : Card gy true := ⟨Group237.side18253,Group237.side18253_sound⟩
def t18254 : Card gy true := ⟨Group237.side18254,Group237.side18254_sound⟩
def t18255 : Card gx false := ⟨Group237.side18255,Group237.side18255_sound⟩
def t18256 : Card gx false := ⟨Group237.side18256,Group237.side18256_sound⟩
def t18257 : Card gx false := ⟨Group237.side18257,Group237.side18257_sound⟩
def t18258 : Card gx false := ⟨Group237.side18258,Group237.side18258_sound⟩
def t18259 : Card gx false := ⟨Group237.side18259,Group237.side18259_sound⟩
def t18260 : Card gx false := ⟨Group237.side18260,Group237.side18260_sound⟩
def t18261 : Card gx false := ⟨Group237.side18261,Group237.side18261_sound⟩
def t18262 : Card gy true := ⟨Group237.side18262,Group237.side18262_sound⟩
def t18263 : Card gy true := ⟨Group237.side18263,Group237.side18263_sound⟩
def t18264 : Card gy true := ⟨Group237.side18264,Group237.side18264_sound⟩
def t18265 : Card gy true := ⟨Group237.side18265,Group237.side18265_sound⟩
def t18266 : Card gx false := ⟨Group237.side18266,Group237.side18266_sound⟩
def t18267 : Card gx false := ⟨Group237.side18267,Group237.side18267_sound⟩
def t18268 : Card gy true := ⟨Group237.side18268,Group237.side18268_sound⟩
def t18269 : Card gy true := ⟨Group237.side18269,Group237.side18269_sound⟩
def t18270 : Card gx false := ⟨Group237.side18270,Group237.side18270_sound⟩
def t18271 : Card gx false := ⟨Group237.side18271,Group237.side18271_sound⟩
def t18272 : Card gy true := ⟨Group237.side18272,Group237.side18272_sound⟩
def t18273 : Card gy true := ⟨Group237.side18273,Group237.side18273_sound⟩
def t18274 : Card gx false := ⟨Group237.side18274,Group237.side18274_sound⟩
def t18275 : Card gx false := ⟨Group237.side18275,Group237.side18275_sound⟩
def t18276 : Card gx false := ⟨Group237.side18276,Group237.side18276_sound⟩
def t18277 : Card gx false := ⟨Group237.side18277,Group237.side18277_sound⟩
def t18278 : Card gx false := ⟨Group237.side18278,Group237.side18278_sound⟩
def t18279 : Card gy true := ⟨Group237.side18279,Group237.side18279_sound⟩
def t18280 : Card gy true := ⟨Group237.side18280,Group237.side18280_sound⟩
def t18281 : Card gx false := ⟨Group237.side18281,Group237.side18281_sound⟩
def t18282 : Card gx false := ⟨Group237.side18282,Group237.side18282_sound⟩
def t18283 : Card gx false := ⟨Group237.side18283,Group237.side18283_sound⟩
def t18284 : Card gx false := ⟨Group237.side18284,Group237.side18284_sound⟩
def t18285 : Card gy true := ⟨Group237.side18285,Group237.side18285_sound⟩
def t18286 : Card gy true := ⟨Group237.side18286,Group237.side18286_sound⟩
def t18287 : Card gx false := ⟨Group238.side18287,Group238.side18287_sound⟩
def t18288 : Card gx false := ⟨Group238.side18288,Group238.side18288_sound⟩
def t18289 : Card gx false := ⟨Group238.side18289,Group238.side18289_sound⟩
def t18290 : Card gx false := ⟨Group238.side18290,Group238.side18290_sound⟩
def t18291 : Card gx false := ⟨Group238.side18291,Group238.side18291_sound⟩
def t18292 : Card gx false := ⟨Group238.side18292,Group238.side18292_sound⟩
def t18293 : Card gx false := ⟨Group238.side18293,Group238.side18293_sound⟩
def t18294 : Card gx false := ⟨Group238.side18294,Group238.side18294_sound⟩
def t18295 : Card gx false := ⟨Group238.side18295,Group238.side18295_sound⟩
def t18296 : Card gx false := ⟨Group238.side18296,Group238.side18296_sound⟩
def t18297 : Card gx false := ⟨Group238.side18297,Group238.side18297_sound⟩
def t18298 : Card gx false := ⟨Group238.side18298,Group238.side18298_sound⟩
def t18299 : Card gx false := ⟨Group238.side18299,Group238.side18299_sound⟩
def t18300 : Card gy true := ⟨Group238.side18300,Group238.side18300_sound⟩
def t18301 : Card gy true := ⟨Group238.side18301,Group238.side18301_sound⟩
def t18302 : Card gx false := ⟨Group238.side18302,Group238.side18302_sound⟩
def t18303 : Card gx false := ⟨Group238.side18303,Group238.side18303_sound⟩
def t18304 : Card gx false := ⟨Group238.side18304,Group238.side18304_sound⟩
def t18305 : Card gx false := ⟨Group238.side18305,Group238.side18305_sound⟩
def t18306 : Card gx false := ⟨Group238.side18306,Group238.side18306_sound⟩
def t18307 : Card gx false := ⟨Group238.side18307,Group238.side18307_sound⟩
def t18308 : Card gy true := ⟨Group238.side18308,Group238.side18308_sound⟩
def t18309 : Card gx false := ⟨Group238.side18309,Group238.side18309_sound⟩
def t18310 : Card gx false := ⟨Group238.side18310,Group238.side18310_sound⟩
def t18311 : Card gx false := ⟨Group238.side18311,Group238.side18311_sound⟩
def t18312 : Card gx false := ⟨Group238.side18312,Group238.side18312_sound⟩
def t18313 : Card gx false := ⟨Group238.side18313,Group238.side18313_sound⟩
def t18314 : Card gx false := ⟨Group238.side18314,Group238.side18314_sound⟩
def t18315 : Card gx false := ⟨Group238.side18315,Group238.side18315_sound⟩
def t18316 : Card gx false := ⟨Group238.side18316,Group238.side18316_sound⟩
def t18317 : Card gx false := ⟨Group238.side18317,Group238.side18317_sound⟩
def t18318 : Card gx false := ⟨Group238.side18318,Group238.side18318_sound⟩
def t18319 : Card gx false := ⟨Group238.side18319,Group238.side18319_sound⟩
def t18320 : Card gy true := ⟨Group238.side18320,Group238.side18320_sound⟩
def t18321 : Card gy true := ⟨Group238.side18321,Group238.side18321_sound⟩
def t18322 : Card gy true := ⟨Group238.side18322,Group238.side18322_sound⟩
def t18323 : Card gy true := ⟨Group238.side18323,Group238.side18323_sound⟩
def t18324 : Card gy true := ⟨Group238.side18324,Group238.side18324_sound⟩
def t18325 : Card gx false := ⟨Group238.side18325,Group238.side18325_sound⟩
def t18326 : Card gx false := ⟨Group238.side18326,Group238.side18326_sound⟩
def t18327 : Card gx false := ⟨Group238.side18327,Group238.side18327_sound⟩
def t18328 : Card gx false := ⟨Group238.side18328,Group238.side18328_sound⟩
def t18329 : Card gx false := ⟨Group238.side18329,Group238.side18329_sound⟩
def t18330 : Card gx false := ⟨Group238.side18330,Group238.side18330_sound⟩
def t18331 : Card gx false := ⟨Group238.side18331,Group238.side18331_sound⟩
def t18332 : Card gx false := ⟨Group238.side18332,Group238.side18332_sound⟩
def t18333 : Card gx false := ⟨Group238.side18333,Group238.side18333_sound⟩
def t18334 : Card gx false := ⟨Group238.side18334,Group238.side18334_sound⟩
def t18335 : Card gx false := ⟨Group238.side18335,Group238.side18335_sound⟩
def t18336 : Card gx false := ⟨Group238.side18336,Group238.side18336_sound⟩
def t18337 : Card gx false := ⟨Group238.side18337,Group238.side18337_sound⟩
def t18338 : Card gx false := ⟨Group238.side18338,Group238.side18338_sound⟩
def t18339 : Card gx false := ⟨Group238.side18339,Group238.side18339_sound⟩
def t18340 : Card gy true := ⟨Group238.side18340,Group238.side18340_sound⟩
def t18341 : Card gx false := ⟨Group238.side18341,Group238.side18341_sound⟩
def t18342 : Card gx false := ⟨Group238.side18342,Group238.side18342_sound⟩
def t18343 : Card gx false := ⟨Group238.side18343,Group238.side18343_sound⟩
def t18344 : Card gx false := ⟨Group238.side18344,Group238.side18344_sound⟩
def t18345 : Card gx false := ⟨Group238.side18345,Group238.side18345_sound⟩
def t18346 : Card gx false := ⟨Group238.side18346,Group238.side18346_sound⟩
def t18347 : Card gx false := ⟨Group238.side18347,Group238.side18347_sound⟩
def t18348 : Card gy true := ⟨Group238.side18348,Group238.side18348_sound⟩
def t18349 : Card gx false := ⟨Group238.side18349,Group238.side18349_sound⟩
def t18350 : Card gx false := ⟨Group238.side18350,Group238.side18350_sound⟩
def t18351 : Card gx false := ⟨Group238.side18351,Group238.side18351_sound⟩
def t18352 : Card gx false := ⟨Group238.side18352,Group238.side18352_sound⟩
def t18353 : Card gx false := ⟨Group238.side18353,Group238.side18353_sound⟩
def t18354 : Card gx false := ⟨Group238.side18354,Group238.side18354_sound⟩
def t18355 : Card gx false := ⟨Group238.side18355,Group238.side18355_sound⟩
def t18356 : Card gx false := ⟨Group238.side18356,Group238.side18356_sound⟩
def t18357 : Card gx false := ⟨Group238.side18357,Group238.side18357_sound⟩
def t18358 : Card gx false := ⟨Group238.side18358,Group238.side18358_sound⟩
def t18359 : Card gx false := ⟨Group238.side18359,Group238.side18359_sound⟩
def t18360 : Card gx false := ⟨Group238.side18360,Group238.side18360_sound⟩
def t18361 : Card gy true := ⟨Group238.side18361,Group238.side18361_sound⟩
def t18362 : Card gy true := ⟨Group238.side18362,Group238.side18362_sound⟩
def t18363 : Card gx false := ⟨Group238.side18363,Group238.side18363_sound⟩
def t18364 : Card gx false := ⟨Group239.side18364,Group239.side18364_sound⟩
def t18365 : Card gx false := ⟨Group239.side18365,Group239.side18365_sound⟩
def t18366 : Card gx false := ⟨Group239.side18366,Group239.side18366_sound⟩
def t18367 : Card gx false := ⟨Group239.side18367,Group239.side18367_sound⟩
def t18368 : Card gx false := ⟨Group239.side18368,Group239.side18368_sound⟩
def t18369 : Card gx false := ⟨Group239.side18369,Group239.side18369_sound⟩
def t18370 : Card gx false := ⟨Group239.side18370,Group239.side18370_sound⟩
def t18371 : Card gy true := ⟨Group239.side18371,Group239.side18371_sound⟩
def t18372 : Card gy true := ⟨Group239.side18372,Group239.side18372_sound⟩
def t18373 : Card gx false := ⟨Group239.side18373,Group239.side18373_sound⟩
def t18374 : Card gx false := ⟨Group239.side18374,Group239.side18374_sound⟩
def t18375 : Card gy true := ⟨Group239.side18375,Group239.side18375_sound⟩
def t18376 : Card gy true := ⟨Group239.side18376,Group239.side18376_sound⟩
def t18377 : Card gx false := ⟨Group239.side18377,Group239.side18377_sound⟩
def t18378 : Card gx false := ⟨Group239.side18378,Group239.side18378_sound⟩
def t18379 : Card gx false := ⟨Group239.side18379,Group239.side18379_sound⟩
def t18380 : Card gx false := ⟨Group239.side18380,Group239.side18380_sound⟩
def t18381 : Card gx false := ⟨Group239.side18381,Group239.side18381_sound⟩
def t18382 : Card gx false := ⟨Group239.side18382,Group239.side18382_sound⟩
def t18383 : Card gy true := ⟨Group239.side18383,Group239.side18383_sound⟩
def t18384 : Card gy true := ⟨Group239.side18384,Group239.side18384_sound⟩
def t18385 : Card gx false := ⟨Group239.side18385,Group239.side18385_sound⟩
def t18386 : Card gx false := ⟨Group239.side18386,Group239.side18386_sound⟩
def t18387 : Card gx false := ⟨Group239.side18387,Group239.side18387_sound⟩
def t18388 : Card gx false := ⟨Group239.side18388,Group239.side18388_sound⟩
def t18389 : Card gx false := ⟨Group239.side18389,Group239.side18389_sound⟩
def t18390 : Card gx false := ⟨Group239.side18390,Group239.side18390_sound⟩
def t18391 : Card gx false := ⟨Group239.side18391,Group239.side18391_sound⟩
def t18392 : Card gx false := ⟨Group239.side18392,Group239.side18392_sound⟩
def t18393 : Card gx false := ⟨Group239.side18393,Group239.side18393_sound⟩
def t18394 : Card gx false := ⟨Group239.side18394,Group239.side18394_sound⟩
def t18395 : Card gx false := ⟨Group239.side18395,Group239.side18395_sound⟩
def t18396 : Card gx false := ⟨Group239.side18396,Group239.side18396_sound⟩
def t18397 : Card gx false := ⟨Group239.side18397,Group239.side18397_sound⟩
def t18398 : Card gx false := ⟨Group239.side18398,Group239.side18398_sound⟩
def t18399 : Card gx false := ⟨Group239.side18399,Group239.side18399_sound⟩
def t18400 : Card gx false := ⟨Group239.side18400,Group239.side18400_sound⟩
def t18401 : Card gx false := ⟨Group239.side18401,Group239.side18401_sound⟩
def t18402 : Card gx false := ⟨Group239.side18402,Group239.side18402_sound⟩
def t18403 : Card gx false := ⟨Group239.side18403,Group239.side18403_sound⟩
def t18404 : Card gx false := ⟨Group239.side18404,Group239.side18404_sound⟩
def t18405 : Card gx false := ⟨Group239.side18405,Group239.side18405_sound⟩
def t18406 : Card gx false := ⟨Group239.side18406,Group239.side18406_sound⟩
def t18407 : Card gx false := ⟨Group239.side18407,Group239.side18407_sound⟩
def t18408 : Card gx false := ⟨Group239.side18408,Group239.side18408_sound⟩
def t18409 : Card gx false := ⟨Group239.side18409,Group239.side18409_sound⟩
def t18410 : Card gx false := ⟨Group239.side18410,Group239.side18410_sound⟩
def t18411 : Card gx false := ⟨Group239.side18411,Group239.side18411_sound⟩
def t18412 : Card gy true := ⟨Group239.side18412,Group239.side18412_sound⟩
def t18413 : Card gx false := ⟨Group239.side18413,Group239.side18413_sound⟩
def t18414 : Card gx false := ⟨Group239.side18414,Group239.side18414_sound⟩
def t18415 : Card gx false := ⟨Group239.side18415,Group239.side18415_sound⟩
def t18416 : Card gx false := ⟨Group239.side18416,Group239.side18416_sound⟩
def t18417 : Card gx false := ⟨Group239.side18417,Group239.side18417_sound⟩
def t18418 : Card gx false := ⟨Group239.side18418,Group239.side18418_sound⟩
def t18419 : Card gx false := ⟨Group239.side18419,Group239.side18419_sound⟩
def t18420 : Card gx false := ⟨Group239.side18420,Group239.side18420_sound⟩
def t18421 : Card gx false := ⟨Group239.side18421,Group239.side18421_sound⟩
def t18422 : Card gx false := ⟨Group239.side18422,Group239.side18422_sound⟩
def t18423 : Card gx false := ⟨Group239.side18423,Group239.side18423_sound⟩
def t18424 : Card gx false := ⟨Group239.side18424,Group239.side18424_sound⟩
def t18425 : Card gx false := ⟨Group239.side18425,Group239.side18425_sound⟩
def t18426 : Card gx false := ⟨Group239.side18426,Group239.side18426_sound⟩
def t18427 : Card gx false := ⟨Group239.side18427,Group239.side18427_sound⟩
def t18428 : Card gx false := ⟨Group239.side18428,Group239.side18428_sound⟩
def t18429 : Card gx false := ⟨Group239.side18429,Group239.side18429_sound⟩
def t18430 : Card gx false := ⟨Group239.side18430,Group239.side18430_sound⟩
def t18431 : Card gx false := ⟨Group239.side18431,Group239.side18431_sound⟩
def t18432 : Card gx false := ⟨Group239.side18432,Group239.side18432_sound⟩
def t18433 : Card gx false := ⟨Group239.side18433,Group239.side18433_sound⟩
def t18434 : Card gy true := ⟨Group239.side18434,Group239.side18434_sound⟩
def t18435 : Card gy true := ⟨Group239.side18435,Group239.side18435_sound⟩
def t18436 : Card gy true := ⟨Group239.side18436,Group239.side18436_sound⟩
def t18437 : Card gy true := ⟨Group239.side18437,Group239.side18437_sound⟩
def t18438 : Card gy true := ⟨Group239.side18438,Group239.side18438_sound⟩
def t18439 : Card gy true := ⟨Group239.side18439,Group239.side18439_sound⟩
def t18440 : Card gx false := ⟨Group239.side18440,Group239.side18440_sound⟩
def t18441 : Card gx false := ⟨Group239.side18441,Group239.side18441_sound⟩
def t18442 : Card gy true := ⟨Group240.side18442,Group240.side18442_sound⟩
def t18443 : Card gy true := ⟨Group240.side18443,Group240.side18443_sound⟩
def t18444 : Card gy true := ⟨Group240.side18444,Group240.side18444_sound⟩
def t18445 : Card gy true := ⟨Group240.side18445,Group240.side18445_sound⟩
def t18446 : Card gy true := ⟨Group240.side18446,Group240.side18446_sound⟩
def t18447 : Card gy true := ⟨Group240.side18447,Group240.side18447_sound⟩
def t18448 : Card gx false := ⟨Group240.side18448,Group240.side18448_sound⟩
def t18449 : Card gx false := ⟨Group240.side18449,Group240.side18449_sound⟩
def t18450 : Card gy true := ⟨Group240.side18450,Group240.side18450_sound⟩
def t18451 : Card gy true := ⟨Group240.side18451,Group240.side18451_sound⟩
def t18452 : Card gy true := ⟨Group240.side18452,Group240.side18452_sound⟩
def t18453 : Card gy true := ⟨Group240.side18453,Group240.side18453_sound⟩
def t18454 : Card gy true := ⟨Group240.side18454,Group240.side18454_sound⟩
def t18455 : Card gy true := ⟨Group240.side18455,Group240.side18455_sound⟩
def t18456 : Card gy true := ⟨Group240.side18456,Group240.side18456_sound⟩
def t18457 : Card gy true := ⟨Group240.side18457,Group240.side18457_sound⟩
def t18458 : Card gx false := ⟨Group240.side18458,Group240.side18458_sound⟩
def t18459 : Card gx false := ⟨Group240.side18459,Group240.side18459_sound⟩
def t18460 : Card gy true := ⟨Group240.side18460,Group240.side18460_sound⟩
def t18461 : Card gy true := ⟨Group240.side18461,Group240.side18461_sound⟩
def t18462 : Card gy true := ⟨Group240.side18462,Group240.side18462_sound⟩
def t18463 : Card gy true := ⟨Group240.side18463,Group240.side18463_sound⟩
def t18464 : Card gy true := ⟨Group240.side18464,Group240.side18464_sound⟩
def t18465 : Card gy true := ⟨Group240.side18465,Group240.side18465_sound⟩
def t18466 : Card gy true := ⟨Group240.side18466,Group240.side18466_sound⟩
def t18467 : Card gy true := ⟨Group240.side18467,Group240.side18467_sound⟩
def t18468 : Card gx false := ⟨Group240.side18468,Group240.side18468_sound⟩
def t18469 : Card gx false := ⟨Group240.side18469,Group240.side18469_sound⟩
def t18470 : Card gx false := ⟨Group240.side18470,Group240.side18470_sound⟩
def t18471 : Card gx false := ⟨Group240.side18471,Group240.side18471_sound⟩
def t18472 : Card gx false := ⟨Group240.side18472,Group240.side18472_sound⟩
def t18473 : Card gx false := ⟨Group240.side18473,Group240.side18473_sound⟩
def t18474 : Card gx false := ⟨Group240.side18474,Group240.side18474_sound⟩
def t18475 : Card gx false := ⟨Group240.side18475,Group240.side18475_sound⟩
def t18476 : Card gx false := ⟨Group240.side18476,Group240.side18476_sound⟩
def t18477 : Card gx false := ⟨Group240.side18477,Group240.side18477_sound⟩
def t18478 : Card gx false := ⟨Group240.side18478,Group240.side18478_sound⟩
def t18479 : Card gy true := ⟨Group240.side18479,Group240.side18479_sound⟩
def t18480 : Card gy true := ⟨Group240.side18480,Group240.side18480_sound⟩
def t18481 : Card gx false := ⟨Group240.side18481,Group240.side18481_sound⟩
def t18482 : Card gy true := ⟨Group240.side18482,Group240.side18482_sound⟩
def t18483 : Card gx false := ⟨Group240.side18483,Group240.side18483_sound⟩
def t18484 : Card gy true := ⟨Group240.side18484,Group240.side18484_sound⟩
def t18485 : Card gx false := ⟨Group240.side18485,Group240.side18485_sound⟩
def t18486 : Card gx false := ⟨Group240.side18486,Group240.side18486_sound⟩
def t18487 : Card gx false := ⟨Group240.side18487,Group240.side18487_sound⟩
def t18488 : Card gx false := ⟨Group240.side18488,Group240.side18488_sound⟩
def t18489 : Card gx false := ⟨Group240.side18489,Group240.side18489_sound⟩
def t18490 : Card gx false := ⟨Group240.side18490,Group240.side18490_sound⟩
def t18491 : Card gx false := ⟨Group240.side18491,Group240.side18491_sound⟩
def t18492 : Card gx false := ⟨Group240.side18492,Group240.side18492_sound⟩
def t18493 : Card gx false := ⟨Group240.side18493,Group240.side18493_sound⟩
def t18494 : Card gx false := ⟨Group240.side18494,Group240.side18494_sound⟩
def t18495 : Card gx false := ⟨Group241.side18495,Group241.side18495_sound⟩
def t18496 : Card gy true := ⟨Group241.side18496,Group241.side18496_sound⟩
def t18497 : Card gy true := ⟨Group241.side18497,Group241.side18497_sound⟩
def t18498 : Card gx false := ⟨Group241.side18498,Group241.side18498_sound⟩
def t18499 : Card gx false := ⟨Group241.side18499,Group241.side18499_sound⟩
def t18500 : Card gx false := ⟨Group241.side18500,Group241.side18500_sound⟩
def t18501 : Card gx false := ⟨Group241.side18501,Group241.side18501_sound⟩
def t18502 : Card gx false := ⟨Group241.side18502,Group241.side18502_sound⟩
def t18503 : Card gx false := ⟨Group241.side18503,Group241.side18503_sound⟩
def t18504 : Card gy true := ⟨Group241.side18504,Group241.side18504_sound⟩
def t18505 : Card gy true := ⟨Group241.side18505,Group241.side18505_sound⟩
def t18506 : Card gx false := ⟨Group241.side18506,Group241.side18506_sound⟩
def t18507 : Card gx false := ⟨Group241.side18507,Group241.side18507_sound⟩
def t18508 : Card gx false := ⟨Group241.side18508,Group241.side18508_sound⟩
def t18509 : Card gx false := ⟨Group241.side18509,Group241.side18509_sound⟩
def t18510 : Card gx false := ⟨Group241.side18510,Group241.side18510_sound⟩
def t18511 : Card gx false := ⟨Group241.side18511,Group241.side18511_sound⟩
def t18512 : Card gy true := ⟨Group241.side18512,Group241.side18512_sound⟩
def t18513 : Card gy true := ⟨Group241.side18513,Group241.side18513_sound⟩
def t18514 : Card gy true := ⟨Group241.side18514,Group241.side18514_sound⟩
def t18515 : Card gy true := ⟨Group241.side18515,Group241.side18515_sound⟩
def t18516 : Card gx false := ⟨Group241.side18516,Group241.side18516_sound⟩
def t18517 : Card gx false := ⟨Group241.side18517,Group241.side18517_sound⟩
def t18518 : Card gx false := ⟨Group241.side18518,Group241.side18518_sound⟩
def t18519 : Card gx false := ⟨Group241.side18519,Group241.side18519_sound⟩
def t18520 : Card gx false := ⟨Group241.side18520,Group241.side18520_sound⟩
def t18521 : Card gx false := ⟨Group241.side18521,Group241.side18521_sound⟩
def t18522 : Card gx false := ⟨Group241.side18522,Group241.side18522_sound⟩
def t18523 : Card gx false := ⟨Group241.side18523,Group241.side18523_sound⟩
def t18524 : Card gx false := ⟨Group241.side18524,Group241.side18524_sound⟩
def t18525 : Card gx false := ⟨Group241.side18525,Group241.side18525_sound⟩
def t18526 : Card gx false := ⟨Group241.side18526,Group241.side18526_sound⟩
def t18527 : Card gx false := ⟨Group241.side18527,Group241.side18527_sound⟩
def t18528 : Card gx false := ⟨Group241.side18528,Group241.side18528_sound⟩
def t18529 : Card gx false := ⟨Group241.side18529,Group241.side18529_sound⟩
def t18530 : Card gx false := ⟨Group241.side18530,Group241.side18530_sound⟩
def t18531 : Card gx false := ⟨Group241.side18531,Group241.side18531_sound⟩
def t18532 : Card gx false := ⟨Group241.side18532,Group241.side18532_sound⟩
def t18533 : Card gy true := ⟨Group241.side18533,Group241.side18533_sound⟩
def t18534 : Card gy true := ⟨Group241.side18534,Group241.side18534_sound⟩
def t18535 : Card gx false := ⟨Group241.side18535,Group241.side18535_sound⟩
def t18536 : Card gx false := ⟨Group241.side18536,Group241.side18536_sound⟩
def t18537 : Card gx false := ⟨Group241.side18537,Group241.side18537_sound⟩
def t18538 : Card gx false := ⟨Group241.side18538,Group241.side18538_sound⟩
def t18539 : Card gx false := ⟨Group241.side18539,Group241.side18539_sound⟩
def t18540 : Card gx false := ⟨Group241.side18540,Group241.side18540_sound⟩
def t18541 : Card gx false := ⟨Group241.side18541,Group241.side18541_sound⟩
def t18542 : Card gx false := ⟨Group241.side18542,Group241.side18542_sound⟩
def t18543 : Card gx false := ⟨Group241.side18543,Group241.side18543_sound⟩
def t18544 : Card gx false := ⟨Group241.side18544,Group241.side18544_sound⟩
def t18545 : Card gx false := ⟨Group241.side18545,Group241.side18545_sound⟩
def t18546 : Card gx false := ⟨Group241.side18546,Group241.side18546_sound⟩
def t18547 : Card gx false := ⟨Group241.side18547,Group241.side18547_sound⟩
def t18548 : Card gy true := ⟨Group241.side18548,Group241.side18548_sound⟩
def t18549 : Card gy true := ⟨Group241.side18549,Group241.side18549_sound⟩
def t18550 : Card gx false := ⟨Group241.side18550,Group241.side18550_sound⟩
def t18551 : Card gx false := ⟨Group241.side18551,Group241.side18551_sound⟩
def t18552 : Card gx false := ⟨Group241.side18552,Group241.side18552_sound⟩
def t18553 : Card gx false := ⟨Group241.side18553,Group241.side18553_sound⟩
def t18554 : Card gy true := ⟨Group241.side18554,Group241.side18554_sound⟩
def t18555 : Card gy true := ⟨Group241.side18555,Group241.side18555_sound⟩
def t18556 : Card gy true := ⟨Group241.side18556,Group241.side18556_sound⟩
def t18557 : Card gy true := ⟨Group241.side18557,Group241.side18557_sound⟩
def t18558 : Card gx false := ⟨Group241.side18558,Group241.side18558_sound⟩
def t18559 : Card gx false := ⟨Group241.side18559,Group241.side18559_sound⟩
def t18560 : Card gx false := ⟨Group241.side18560,Group241.side18560_sound⟩
def t18561 : Card gx false := ⟨Group241.side18561,Group241.side18561_sound⟩
def t18562 : Card gx false := ⟨Group241.side18562,Group241.side18562_sound⟩
def t18563 : Card gx false := ⟨Group241.side18563,Group241.side18563_sound⟩
def t18564 : Card gx false := ⟨Group241.side18564,Group241.side18564_sound⟩
def t18565 : Card gx false := ⟨Group242.side18565,Group242.side18565_sound⟩
def t18566 : Card gx false := ⟨Group242.side18566,Group242.side18566_sound⟩
def t18567 : Card gx false := ⟨Group242.side18567,Group242.side18567_sound⟩
def t18568 : Card gx false := ⟨Group242.side18568,Group242.side18568_sound⟩
def t18569 : Card gx false := ⟨Group242.side18569,Group242.side18569_sound⟩
def t18570 : Card gx false := ⟨Group242.side18570,Group242.side18570_sound⟩
def t18571 : Card gx false := ⟨Group242.side18571,Group242.side18571_sound⟩
def t18572 : Card gy true := ⟨Group242.side18572,Group242.side18572_sound⟩
def t18573 : Card gy true := ⟨Group242.side18573,Group242.side18573_sound⟩
def t18574 : Card gy true := ⟨Group242.side18574,Group242.side18574_sound⟩
def t18575 : Card gy true := ⟨Group242.side18575,Group242.side18575_sound⟩
def t18576 : Card gx false := ⟨Group242.side18576,Group242.side18576_sound⟩
def t18577 : Card gx false := ⟨Group242.side18577,Group242.side18577_sound⟩
def t18578 : Card gx false := ⟨Group242.side18578,Group242.side18578_sound⟩
def t18579 : Card gx false := ⟨Group242.side18579,Group242.side18579_sound⟩
def t18580 : Card gx false := ⟨Group242.side18580,Group242.side18580_sound⟩
def t18581 : Card gx false := ⟨Group242.side18581,Group242.side18581_sound⟩
def t18582 : Card gx false := ⟨Group242.side18582,Group242.side18582_sound⟩
def t18583 : Card gx false := ⟨Group242.side18583,Group242.side18583_sound⟩
def t18584 : Card gx false := ⟨Group242.side18584,Group242.side18584_sound⟩
def t18585 : Card gx false := ⟨Group242.side18585,Group242.side18585_sound⟩
def t18586 : Card gx false := ⟨Group242.side18586,Group242.side18586_sound⟩
def t18587 : Card gx false := ⟨Group242.side18587,Group242.side18587_sound⟩
def t18588 : Card gx false := ⟨Group242.side18588,Group242.side18588_sound⟩
def t18589 : Card gx false := ⟨Group242.side18589,Group242.side18589_sound⟩
def t18590 : Card gx false := ⟨Group242.side18590,Group242.side18590_sound⟩
def t18591 : Card gx false := ⟨Group242.side18591,Group242.side18591_sound⟩
def t18592 : Card gx false := ⟨Group242.side18592,Group242.side18592_sound⟩
def t18593 : Card gy true := ⟨Group242.side18593,Group242.side18593_sound⟩
def t18594 : Card gy true := ⟨Group242.side18594,Group242.side18594_sound⟩
def t18595 : Card gx false := ⟨Group242.side18595,Group242.side18595_sound⟩
def t18596 : Card gx false := ⟨Group242.side18596,Group242.side18596_sound⟩
def t18597 : Card gx false := ⟨Group242.side18597,Group242.side18597_sound⟩
def t18598 : Card gx false := ⟨Group242.side18598,Group242.side18598_sound⟩
def t18599 : Card gx false := ⟨Group242.side18599,Group242.side18599_sound⟩
def t18600 : Card gx false := ⟨Group242.side18600,Group242.side18600_sound⟩
def t18601 : Card gx false := ⟨Group242.side18601,Group242.side18601_sound⟩
def t18602 : Card gx false := ⟨Group242.side18602,Group242.side18602_sound⟩
def t18603 : Card gx false := ⟨Group242.side18603,Group242.side18603_sound⟩
def t18604 : Card gx false := ⟨Group242.side18604,Group242.side18604_sound⟩
def t18605 : Card gx false := ⟨Group242.side18605,Group242.side18605_sound⟩
def t18606 : Card gx false := ⟨Group242.side18606,Group242.side18606_sound⟩
def t18607 : Card gx false := ⟨Group242.side18607,Group242.side18607_sound⟩
def t18608 : Card gx false := ⟨Group242.side18608,Group242.side18608_sound⟩
def t18609 : Card gx false := ⟨Group242.side18609,Group242.side18609_sound⟩
def t18610 : Card gy true := ⟨Group242.side18610,Group242.side18610_sound⟩
def t18611 : Card gy true := ⟨Group242.side18611,Group242.side18611_sound⟩
def t18612 : Card gx false := ⟨Group242.side18612,Group242.side18612_sound⟩
def t18613 : Card gx false := ⟨Group242.side18613,Group242.side18613_sound⟩
def t18614 : Card gx false := ⟨Group242.side18614,Group242.side18614_sound⟩
def t18615 : Card gx false := ⟨Group242.side18615,Group242.side18615_sound⟩
def t18616 : Card gy true := ⟨Group242.side18616,Group242.side18616_sound⟩
def t18617 : Card gy true := ⟨Group242.side18617,Group242.side18617_sound⟩
def t18618 : Card gy true := ⟨Group242.side18618,Group242.side18618_sound⟩
def t18619 : Card gy true := ⟨Group242.side18619,Group242.side18619_sound⟩
def t18620 : Card gy true := ⟨Group242.side18620,Group242.side18620_sound⟩
def t18621 : Card gy true := ⟨Group242.side18621,Group242.side18621_sound⟩
def t18622 : Card gx false := ⟨Group242.side18622,Group242.side18622_sound⟩
def t18623 : Card gy true := ⟨Group242.side18623,Group242.side18623_sound⟩
def t18624 : Card gy true := ⟨Group242.side18624,Group242.side18624_sound⟩
def t18625 : Card gx false := ⟨Group242.side18625,Group242.side18625_sound⟩
def t18626 : Card gy true := ⟨Group242.side18626,Group242.side18626_sound⟩
def t18627 : Card gy true := ⟨Group242.side18627,Group242.side18627_sound⟩
def t18628 : Card gx false := ⟨Group242.side18628,Group242.side18628_sound⟩
def t18629 : Card gx false := ⟨Group242.side18629,Group242.side18629_sound⟩
def t18630 : Card gx false := ⟨Group242.side18630,Group242.side18630_sound⟩
def t18631 : Card gx false := ⟨Group242.side18631,Group242.side18631_sound⟩
def t18632 : Card gx false := ⟨Group243.side18632,Group243.side18632_sound⟩
def t18633 : Card gx false := ⟨Group243.side18633,Group243.side18633_sound⟩
def t18634 : Card gx false := ⟨Group243.side18634,Group243.side18634_sound⟩
def t18635 : Card gx false := ⟨Group243.side18635,Group243.side18635_sound⟩
def t18636 : Card gx false := ⟨Group243.side18636,Group243.side18636_sound⟩
def t18637 : Card gx false := ⟨Group243.side18637,Group243.side18637_sound⟩
def t18638 : Card gx false := ⟨Group243.side18638,Group243.side18638_sound⟩
def t18639 : Card gx false := ⟨Group243.side18639,Group243.side18639_sound⟩
def t18640 : Card gx false := ⟨Group243.side18640,Group243.side18640_sound⟩
def t18641 : Card gx false := ⟨Group243.side18641,Group243.side18641_sound⟩
def t18642 : Card gx false := ⟨Group243.side18642,Group243.side18642_sound⟩
def t18643 : Card gx false := ⟨Group243.side18643,Group243.side18643_sound⟩
def t18644 : Card gx false := ⟨Group243.side18644,Group243.side18644_sound⟩
def t18645 : Card gx false := ⟨Group243.side18645,Group243.side18645_sound⟩
def t18646 : Card gx false := ⟨Group243.side18646,Group243.side18646_sound⟩
def t18647 : Card gx false := ⟨Group243.side18647,Group243.side18647_sound⟩
def t18648 : Card gy true := ⟨Group243.side18648,Group243.side18648_sound⟩
def t18649 : Card gy true := ⟨Group243.side18649,Group243.side18649_sound⟩
def t18650 : Card gy true := ⟨Group243.side18650,Group243.side18650_sound⟩
def t18651 : Card gy true := ⟨Group243.side18651,Group243.side18651_sound⟩
def t18652 : Card gx false := ⟨Group243.side18652,Group243.side18652_sound⟩
def t18653 : Card gx false := ⟨Group243.side18653,Group243.side18653_sound⟩
def t18654 : Card gx false := ⟨Group243.side18654,Group243.side18654_sound⟩
def t18655 : Card gx false := ⟨Group243.side18655,Group243.side18655_sound⟩
def t18656 : Card gx false := ⟨Group243.side18656,Group243.side18656_sound⟩
def t18657 : Card gx false := ⟨Group243.side18657,Group243.side18657_sound⟩
def t18658 : Card gx false := ⟨Group243.side18658,Group243.side18658_sound⟩
def t18659 : Card gx false := ⟨Group243.side18659,Group243.side18659_sound⟩
def t18660 : Card gx false := ⟨Group243.side18660,Group243.side18660_sound⟩
def t18661 : Card gx false := ⟨Group243.side18661,Group243.side18661_sound⟩
def t18662 : Card gx false := ⟨Group243.side18662,Group243.side18662_sound⟩
def t18663 : Card gx false := ⟨Group243.side18663,Group243.side18663_sound⟩
def t18664 : Card gx false := ⟨Group243.side18664,Group243.side18664_sound⟩
def t18665 : Card gx false := ⟨Group243.side18665,Group243.side18665_sound⟩
def t18666 : Card gx false := ⟨Group243.side18666,Group243.side18666_sound⟩
def t18667 : Card gx false := ⟨Group243.side18667,Group243.side18667_sound⟩
def t18668 : Card gx false := ⟨Group243.side18668,Group243.side18668_sound⟩
def t18669 : Card gx false := ⟨Group243.side18669,Group243.side18669_sound⟩
def t18670 : Card gx false := ⟨Group243.side18670,Group243.side18670_sound⟩
def t18671 : Card gx false := ⟨Group243.side18671,Group243.side18671_sound⟩
def t18672 : Card gx false := ⟨Group243.side18672,Group243.side18672_sound⟩
def t18673 : Card gx false := ⟨Group243.side18673,Group243.side18673_sound⟩
def t18674 : Card gx false := ⟨Group243.side18674,Group243.side18674_sound⟩
def t18675 : Card gx false := ⟨Group243.side18675,Group243.side18675_sound⟩
def t18676 : Card gx false := ⟨Group243.side18676,Group243.side18676_sound⟩
def t18677 : Card gx false := ⟨Group243.side18677,Group243.side18677_sound⟩
def t18678 : Card gx false := ⟨Group243.side18678,Group243.side18678_sound⟩
def t18679 : Card gx false := ⟨Group243.side18679,Group243.side18679_sound⟩
def t18680 : Card gx false := ⟨Group243.side18680,Group243.side18680_sound⟩
def t18681 : Card gx false := ⟨Group243.side18681,Group243.side18681_sound⟩
def t18682 : Card gx false := ⟨Group243.side18682,Group243.side18682_sound⟩
def t18683 : Card gx false := ⟨Group243.side18683,Group243.side18683_sound⟩
def t18684 : Card gx false := ⟨Group243.side18684,Group243.side18684_sound⟩
def t18685 : Card gx false := ⟨Group243.side18685,Group243.side18685_sound⟩
def t18686 : Card gx false := ⟨Group243.side18686,Group243.side18686_sound⟩
def t18687 : Card gx false := ⟨Group243.side18687,Group243.side18687_sound⟩
def t18688 : Card gx false := ⟨Group243.side18688,Group243.side18688_sound⟩
def t18689 : Card gx false := ⟨Group243.side18689,Group243.side18689_sound⟩
def t18690 : Card gx false := ⟨Group243.side18690,Group243.side18690_sound⟩
def t18691 : Card gx false := ⟨Group243.side18691,Group243.side18691_sound⟩
def t18692 : Card gx false := ⟨Group243.side18692,Group243.side18692_sound⟩
def t18693 : Card gx false := ⟨Group243.side18693,Group243.side18693_sound⟩
def t18694 : Card gx false := ⟨Group243.side18694,Group243.side18694_sound⟩
def t18695 : Card gx false := ⟨Group243.side18695,Group243.side18695_sound⟩
def t18696 : Card gx false := ⟨Group243.side18696,Group243.side18696_sound⟩
def t18697 : Card gx false := ⟨Group243.side18697,Group243.side18697_sound⟩
def t18698 : Card gy true := ⟨Group243.side18698,Group243.side18698_sound⟩
def t18699 : Card gy true := ⟨Group243.side18699,Group243.side18699_sound⟩
def t18700 : Card gx false := ⟨Group243.side18700,Group243.side18700_sound⟩
def t18701 : Card gx false := ⟨Group243.side18701,Group243.side18701_sound⟩
def t18702 : Card gx false := ⟨Group243.side18702,Group243.side18702_sound⟩
def t18703 : Card gx false := ⟨Group243.side18703,Group243.side18703_sound⟩
def t18704 : Card gx false := ⟨Group243.side18704,Group243.side18704_sound⟩
def t18705 : Card gx false := ⟨Group243.side18705,Group243.side18705_sound⟩
def t18706 : Card gx false := ⟨Group243.side18706,Group243.side18706_sound⟩
def t18707 : Card gx false := ⟨Group243.side18707,Group243.side18707_sound⟩
def t18708 : Card gx false := ⟨Group244.side18708,Group244.side18708_sound⟩
def t18709 : Card gx false := ⟨Group244.side18709,Group244.side18709_sound⟩
def t18710 : Card gx false := ⟨Group244.side18710,Group244.side18710_sound⟩
def t18711 : Card gx false := ⟨Group244.side18711,Group244.side18711_sound⟩
def t18712 : Card gx false := ⟨Group244.side18712,Group244.side18712_sound⟩
def t18713 : Card gx false := ⟨Group244.side18713,Group244.side18713_sound⟩
def t18714 : Card gx false := ⟨Group244.side18714,Group244.side18714_sound⟩
def t18715 : Card gx false := ⟨Group244.side18715,Group244.side18715_sound⟩
def t18716 : Card gx false := ⟨Group244.side18716,Group244.side18716_sound⟩
def t18717 : Card gx false := ⟨Group244.side18717,Group244.side18717_sound⟩
def t18718 : Card gx false := ⟨Group244.side18718,Group244.side18718_sound⟩
def t18719 : Card gx false := ⟨Group244.side18719,Group244.side18719_sound⟩
def t18720 : Card gx false := ⟨Group244.side18720,Group244.side18720_sound⟩
def t18721 : Card gx false := ⟨Group244.side18721,Group244.side18721_sound⟩
def t18722 : Card gx false := ⟨Group244.side18722,Group244.side18722_sound⟩
def t18723 : Card gx false := ⟨Group244.side18723,Group244.side18723_sound⟩
def t18724 : Card gx false := ⟨Group244.side18724,Group244.side18724_sound⟩
def t18725 : Card gx false := ⟨Group244.side18725,Group244.side18725_sound⟩
def t18726 : Card gx false := ⟨Group244.side18726,Group244.side18726_sound⟩
def t18727 : Card gx false := ⟨Group244.side18727,Group244.side18727_sound⟩
def t18728 : Card gx false := ⟨Group244.side18728,Group244.side18728_sound⟩
def t18729 : Card gx false := ⟨Group244.side18729,Group244.side18729_sound⟩
def t18730 : Card gx false := ⟨Group244.side18730,Group244.side18730_sound⟩
def t18731 : Card gx false := ⟨Group244.side18731,Group244.side18731_sound⟩
def t18732 : Card gx false := ⟨Group244.side18732,Group244.side18732_sound⟩
def t18733 : Card gx false := ⟨Group244.side18733,Group244.side18733_sound⟩
def t18734 : Card gx false := ⟨Group244.side18734,Group244.side18734_sound⟩
def t18735 : Card gx false := ⟨Group244.side18735,Group244.side18735_sound⟩
def t18736 : Card gx false := ⟨Group244.side18736,Group244.side18736_sound⟩
def t18737 : Card gx false := ⟨Group244.side18737,Group244.side18737_sound⟩
def t18738 : Card gx false := ⟨Group244.side18738,Group244.side18738_sound⟩
def t18739 : Card gx false := ⟨Group244.side18739,Group244.side18739_sound⟩
def t18740 : Card gx false := ⟨Group244.side18740,Group244.side18740_sound⟩
def t18741 : Card gx false := ⟨Group244.side18741,Group244.side18741_sound⟩
def t18742 : Card gx false := ⟨Group244.side18742,Group244.side18742_sound⟩
def t18743 : Card gx false := ⟨Group244.side18743,Group244.side18743_sound⟩
def t18744 : Card gx false := ⟨Group244.side18744,Group244.side18744_sound⟩
def t18745 : Card gx false := ⟨Group244.side18745,Group244.side18745_sound⟩
def t18746 : Card gx false := ⟨Group244.side18746,Group244.side18746_sound⟩
def t18747 : Card gx false := ⟨Group244.side18747,Group244.side18747_sound⟩
def t18748 : Card gx false := ⟨Group244.side18748,Group244.side18748_sound⟩
def t18749 : Card gy true := ⟨Group244.side18749,Group244.side18749_sound⟩
def t18750 : Card gy true := ⟨Group244.side18750,Group244.side18750_sound⟩
def t18751 : Card gx false := ⟨Group244.side18751,Group244.side18751_sound⟩
def t18752 : Card gx false := ⟨Group244.side18752,Group244.side18752_sound⟩
def t18753 : Card gx false := ⟨Group244.side18753,Group244.side18753_sound⟩
def t18754 : Card gx false := ⟨Group244.side18754,Group244.side18754_sound⟩
def t18755 : Card gx false := ⟨Group244.side18755,Group244.side18755_sound⟩
def t18756 : Card gy true := ⟨Group244.side18756,Group244.side18756_sound⟩
def t18757 : Card gy true := ⟨Group244.side18757,Group244.side18757_sound⟩
def t18758 : Card gx false := ⟨Group244.side18758,Group244.side18758_sound⟩
def t18759 : Card gx false := ⟨Group244.side18759,Group244.side18759_sound⟩
def t18760 : Card gx false := ⟨Group244.side18760,Group244.side18760_sound⟩
def t18761 : Card gx false := ⟨Group244.side18761,Group244.side18761_sound⟩
def t18762 : Card gx false := ⟨Group244.side18762,Group244.side18762_sound⟩
def t18763 : Card gx false := ⟨Group244.side18763,Group244.side18763_sound⟩
def t18764 : Card gy true := ⟨Group244.side18764,Group244.side18764_sound⟩
def t18765 : Card gy true := ⟨Group244.side18765,Group244.side18765_sound⟩
def t18766 : Card gy true := ⟨Group244.side18766,Group244.side18766_sound⟩
def t18767 : Card gy true := ⟨Group244.side18767,Group244.side18767_sound⟩
def t18768 : Card gy true := ⟨Group244.side18768,Group244.side18768_sound⟩
def t18769 : Card gy true := ⟨Group244.side18769,Group244.side18769_sound⟩
def t18770 : Card gy true := ⟨Group244.side18770,Group244.side18770_sound⟩
def t18771 : Card gy true := ⟨Group244.side18771,Group244.side18771_sound⟩
def t18772 : Card gy true := ⟨Group244.side18772,Group244.side18772_sound⟩
def t18773 : Card gy true := ⟨Group244.side18773,Group244.side18773_sound⟩
def t18774 : Card gy true := ⟨Group244.side18774,Group244.side18774_sound⟩
def t18775 : Card gy true := ⟨Group244.side18775,Group244.side18775_sound⟩
def t18776 : Card gy true := ⟨Group245.side18776,Group245.side18776_sound⟩
def t18777 : Card gy true := ⟨Group245.side18777,Group245.side18777_sound⟩
def t18778 : Card gy true := ⟨Group245.side18778,Group245.side18778_sound⟩
def t18779 : Card gy true := ⟨Group245.side18779,Group245.side18779_sound⟩
def t18780 : Card gx false := ⟨Group245.side18780,Group245.side18780_sound⟩
def t18781 : Card gx false := ⟨Group245.side18781,Group245.side18781_sound⟩
def t18782 : Card gx false := ⟨Group245.side18782,Group245.side18782_sound⟩
def t18783 : Card gx false := ⟨Group245.side18783,Group245.side18783_sound⟩
def t18784 : Card gx false := ⟨Group245.side18784,Group245.side18784_sound⟩
def t18785 : Card gy true := ⟨Group245.side18785,Group245.side18785_sound⟩
def t18786 : Card gy true := ⟨Group245.side18786,Group245.side18786_sound⟩
def t18787 : Card gy true := ⟨Group245.side18787,Group245.side18787_sound⟩
def t18788 : Card gy true := ⟨Group245.side18788,Group245.side18788_sound⟩
def t18789 : Card gy true := ⟨Group245.side18789,Group245.side18789_sound⟩
def t18790 : Card gy true := ⟨Group245.side18790,Group245.side18790_sound⟩
def t18791 : Card gx false := ⟨Group245.side18791,Group245.side18791_sound⟩
def t18792 : Card gx false := ⟨Group245.side18792,Group245.side18792_sound⟩
def t18793 : Card gx false := ⟨Group245.side18793,Group245.side18793_sound⟩
def t18794 : Card gx false := ⟨Group245.side18794,Group245.side18794_sound⟩
def t18795 : Card gx false := ⟨Group245.side18795,Group245.side18795_sound⟩
def t18796 : Card gx false := ⟨Group245.side18796,Group245.side18796_sound⟩
def t18797 : Card gx false := ⟨Group245.side18797,Group245.side18797_sound⟩
def t18798 : Card gx false := ⟨Group245.side18798,Group245.side18798_sound⟩
def t18799 : Card gx false := ⟨Group245.side18799,Group245.side18799_sound⟩
def t18800 : Card gx false := ⟨Group245.side18800,Group245.side18800_sound⟩
def t18801 : Card gx false := ⟨Group245.side18801,Group245.side18801_sound⟩
def t18802 : Card gx false := ⟨Group245.side18802,Group245.side18802_sound⟩
def t18803 : Card gx false := ⟨Group245.side18803,Group245.side18803_sound⟩
def t18804 : Card gx false := ⟨Group245.side18804,Group245.side18804_sound⟩
def t18805 : Card gx false := ⟨Group245.side18805,Group245.side18805_sound⟩
def t18806 : Card gx false := ⟨Group245.side18806,Group245.side18806_sound⟩
def t18807 : Card gx false := ⟨Group245.side18807,Group245.side18807_sound⟩
def t18808 : Card gx false := ⟨Group245.side18808,Group245.side18808_sound⟩
def t18809 : Card gx false := ⟨Group245.side18809,Group245.side18809_sound⟩
def t18810 : Card gx false := ⟨Group245.side18810,Group245.side18810_sound⟩
def t18811 : Card gx false := ⟨Group245.side18811,Group245.side18811_sound⟩
def t18812 : Card gx false := ⟨Group245.side18812,Group245.side18812_sound⟩
def t18813 : Card gx false := ⟨Group245.side18813,Group245.side18813_sound⟩
def t18814 : Card gx false := ⟨Group245.side18814,Group245.side18814_sound⟩
def t18815 : Card gx false := ⟨Group245.side18815,Group245.side18815_sound⟩
def t18816 : Card gx false := ⟨Group245.side18816,Group245.side18816_sound⟩
def t18817 : Card gx false := ⟨Group245.side18817,Group245.side18817_sound⟩
def t18818 : Card gx false := ⟨Group245.side18818,Group245.side18818_sound⟩
def t18819 : Card gx false := ⟨Group245.side18819,Group245.side18819_sound⟩
def t18820 : Card gx false := ⟨Group245.side18820,Group245.side18820_sound⟩
def t18821 : Card gx false := ⟨Group245.side18821,Group245.side18821_sound⟩
def t18822 : Card gx false := ⟨Group245.side18822,Group245.side18822_sound⟩
def t18823 : Card gx false := ⟨Group245.side18823,Group245.side18823_sound⟩
def t18824 : Card gx false := ⟨Group245.side18824,Group245.side18824_sound⟩
def t18825 : Card gx false := ⟨Group245.side18825,Group245.side18825_sound⟩
def t18826 : Card gx false := ⟨Group245.side18826,Group245.side18826_sound⟩
def t18827 : Card gx false := ⟨Group245.side18827,Group245.side18827_sound⟩
def t18828 : Card gx false := ⟨Group245.side18828,Group245.side18828_sound⟩
def t18829 : Card gx false := ⟨Group245.side18829,Group245.side18829_sound⟩
def t18830 : Card gx false := ⟨Group245.side18830,Group245.side18830_sound⟩
def t18831 : Card gx false := ⟨Group245.side18831,Group245.side18831_sound⟩
def t18832 : Card gx false := ⟨Group245.side18832,Group245.side18832_sound⟩
def t18833 : Card gx false := ⟨Group245.side18833,Group245.side18833_sound⟩
def t18834 : Card gy true := ⟨Group245.side18834,Group245.side18834_sound⟩
def t18835 : Card gy true := ⟨Group245.side18835,Group245.side18835_sound⟩
def t18836 : Card gx false := ⟨Group245.side18836,Group245.side18836_sound⟩
def t18837 : Card gy true := ⟨Group245.side18837,Group245.side18837_sound⟩
def t18838 : Card gx false := ⟨Group245.side18838,Group245.side18838_sound⟩
def t18839 : Card gx false := ⟨Group245.side18839,Group245.side18839_sound⟩
def t18840 : Card gy true := ⟨Group245.side18840,Group245.side18840_sound⟩
def t18841 : Card gx false := ⟨Group245.side18841,Group245.side18841_sound⟩
def t18842 : Card gx false := ⟨Group245.side18842,Group245.side18842_sound⟩
def t18843 : Card gx false := ⟨Group245.side18843,Group245.side18843_sound⟩
def t18844 : Card gx false := ⟨Group245.side18844,Group245.side18844_sound⟩
def t18845 : Card gx false := ⟨Group245.side18845,Group245.side18845_sound⟩
def t18846 : Card gx false := ⟨Group245.side18846,Group245.side18846_sound⟩
def t18847 : Card gx false := ⟨Group245.side18847,Group245.side18847_sound⟩
def t18848 : Card gx false := ⟨Group245.side18848,Group245.side18848_sound⟩
def t18849 : Card gx false := ⟨Group245.side18849,Group245.side18849_sound⟩
def t18850 : Card gx false := ⟨Group245.side18850,Group245.side18850_sound⟩
def t18851 : Card gx false := ⟨Group245.side18851,Group245.side18851_sound⟩
def t18852 : Card gx false := ⟨Group245.side18852,Group245.side18852_sound⟩
def t18853 : Card gx false := ⟨Group245.side18853,Group245.side18853_sound⟩
def t18854 : Card gy true := ⟨Group245.side18854,Group245.side18854_sound⟩
def t18855 : Card gy true := ⟨Group245.side18855,Group245.side18855_sound⟩
def t18856 : Card gx false := ⟨Group245.side18856,Group245.side18856_sound⟩
def t18857 : Card gx false := ⟨Group245.side18857,Group245.side18857_sound⟩
def t18858 : Card gx false := ⟨Group245.side18858,Group245.side18858_sound⟩
def t18859 : Card gx false := ⟨Group245.side18859,Group245.side18859_sound⟩
def t18860 : Card gx false := ⟨Group245.side18860,Group245.side18860_sound⟩
def t18861 : Card gx false := ⟨Group245.side18861,Group245.side18861_sound⟩
def t18862 : Card gx false := ⟨Group245.side18862,Group245.side18862_sound⟩
def t18863 : Card gx false := ⟨Group245.side18863,Group245.side18863_sound⟩
def t18864 : Card gx false := ⟨Group245.side18864,Group245.side18864_sound⟩
def t18865 : Card gx false := ⟨Group245.side18865,Group245.side18865_sound⟩
def t18866 : Card gx false := ⟨Group245.side18866,Group245.side18866_sound⟩
def t18867 : Card gx false := ⟨Group245.side18867,Group245.side18867_sound⟩
def t18868 : Card gx false := ⟨Group245.side18868,Group245.side18868_sound⟩
def t18869 : Card gx false := ⟨Group245.side18869,Group245.side18869_sound⟩
def t18870 : Card gx false := ⟨Group245.side18870,Group245.side18870_sound⟩
def t18871 : Card gx false := ⟨Group245.side18871,Group245.side18871_sound⟩
def t18872 : Card gx false := ⟨Group245.side18872,Group245.side18872_sound⟩
def t18873 : Card gy true := ⟨Group245.side18873,Group245.side18873_sound⟩
def t18874 : Card gy true := ⟨Group245.side18874,Group245.side18874_sound⟩
def t18875 : Card gy true := ⟨Group245.side18875,Group245.side18875_sound⟩
def t18876 : Card gy true := ⟨Group245.side18876,Group245.side18876_sound⟩
def t18877 : Card gy true := ⟨Group245.side18877,Group245.side18877_sound⟩
def t18878 : Card gx false := ⟨Group245.side18878,Group245.side18878_sound⟩
def t18879 : Card gx false := ⟨Group245.side18879,Group245.side18879_sound⟩
def t18880 : Card gx false := ⟨Group245.side18880,Group245.side18880_sound⟩
def t18881 : Card gx false := ⟨Group246.side18881,Group246.side18881_sound⟩
def t18882 : Card gx false := ⟨Group246.side18882,Group246.side18882_sound⟩
def t18883 : Card gx false := ⟨Group246.side18883,Group246.side18883_sound⟩
def t18884 : Card gx false := ⟨Group246.side18884,Group246.side18884_sound⟩
def t18885 : Card gx false := ⟨Group246.side18885,Group246.side18885_sound⟩
def t18886 : Card gx false := ⟨Group246.side18886,Group246.side18886_sound⟩
def t18887 : Card gx false := ⟨Group246.side18887,Group246.side18887_sound⟩
def t18888 : Card gx false := ⟨Group246.side18888,Group246.side18888_sound⟩
def t18889 : Card gx false := ⟨Group246.side18889,Group246.side18889_sound⟩
def t18890 : Card gx false := ⟨Group246.side18890,Group246.side18890_sound⟩
def t18891 : Card gx false := ⟨Group246.side18891,Group246.side18891_sound⟩
def t18892 : Card gx false := ⟨Group246.side18892,Group246.side18892_sound⟩
def t18893 : Card gx false := ⟨Group246.side18893,Group246.side18893_sound⟩
def t18894 : Card gx false := ⟨Group246.side18894,Group246.side18894_sound⟩
def t18895 : Card gx false := ⟨Group246.side18895,Group246.side18895_sound⟩
def t18896 : Card gy true := ⟨Group246.side18896,Group246.side18896_sound⟩
def t18897 : Card gy true := ⟨Group246.side18897,Group246.side18897_sound⟩
def t18898 : Card gx false := ⟨Group246.side18898,Group246.side18898_sound⟩
def t18899 : Card gx false := ⟨Group246.side18899,Group246.side18899_sound⟩
def t18900 : Card gx false := ⟨Group246.side18900,Group246.side18900_sound⟩
def t18901 : Card gx false := ⟨Group246.side18901,Group246.side18901_sound⟩
def t18902 : Card gx false := ⟨Group246.side18902,Group246.side18902_sound⟩
def t18903 : Card gx false := ⟨Group246.side18903,Group246.side18903_sound⟩
def t18904 : Card gx false := ⟨Group246.side18904,Group246.side18904_sound⟩
def t18905 : Card gx false := ⟨Group246.side18905,Group246.side18905_sound⟩
def t18906 : Card gx false := ⟨Group246.side18906,Group246.side18906_sound⟩
def t18907 : Card gx false := ⟨Group246.side18907,Group246.side18907_sound⟩
def t18908 : Card gy true := ⟨Group246.side18908,Group246.side18908_sound⟩
def t18909 : Card gy true := ⟨Group246.side18909,Group246.side18909_sound⟩
def t18910 : Card gx false := ⟨Group246.side18910,Group246.side18910_sound⟩
def t18911 : Card gx false := ⟨Group246.side18911,Group246.side18911_sound⟩
def t18912 : Card gx false := ⟨Group246.side18912,Group246.side18912_sound⟩
def t18913 : Card gx false := ⟨Group246.side18913,Group246.side18913_sound⟩
def t18914 : Card gx false := ⟨Group246.side18914,Group246.side18914_sound⟩
def t18915 : Card gy true := ⟨Group246.side18915,Group246.side18915_sound⟩
def t18916 : Card gx false := ⟨Group246.side18916,Group246.side18916_sound⟩
def t18917 : Card gx false := ⟨Group246.side18917,Group246.side18917_sound⟩
def t18918 : Card gy true := ⟨Group246.side18918,Group246.side18918_sound⟩
def t18919 : Card gy true := ⟨Group246.side18919,Group246.side18919_sound⟩
def t18920 : Card gx false := ⟨Group246.side18920,Group246.side18920_sound⟩
def t18921 : Card gx false := ⟨Group246.side18921,Group246.side18921_sound⟩
def t18922 : Card gx false := ⟨Group246.side18922,Group246.side18922_sound⟩
def t18923 : Card gx false := ⟨Group246.side18923,Group246.side18923_sound⟩
def t18924 : Card gy true := ⟨Group246.side18924,Group246.side18924_sound⟩
def t18925 : Card gy true := ⟨Group246.side18925,Group246.side18925_sound⟩
def t18926 : Card gy true := ⟨Group246.side18926,Group246.side18926_sound⟩
def t18927 : Card gx false := ⟨Group246.side18927,Group246.side18927_sound⟩
def t18928 : Card gy true := ⟨Group246.side18928,Group246.side18928_sound⟩
def t18929 : Card gx false := ⟨Group246.side18929,Group246.side18929_sound⟩
def t18930 : Card gy true := ⟨Group246.side18930,Group246.side18930_sound⟩
def t18931 : Card gy true := ⟨Group246.side18931,Group246.side18931_sound⟩
def t18932 : Card gy true := ⟨Group246.side18932,Group246.side18932_sound⟩
def t18933 : Card gx false := ⟨Group246.side18933,Group246.side18933_sound⟩
def t18934 : Card gy true := ⟨Group246.side18934,Group246.side18934_sound⟩
def t18935 : Card gx false := ⟨Group246.side18935,Group246.side18935_sound⟩
def t18936 : Card gx false := ⟨Group246.side18936,Group246.side18936_sound⟩
def t18937 : Card gx false := ⟨Group246.side18937,Group246.side18937_sound⟩
def t18938 : Card gy true := ⟨Group246.side18938,Group246.side18938_sound⟩
def t18939 : Card gy true := ⟨Group246.side18939,Group246.side18939_sound⟩
def t18940 : Card gx false := ⟨Group246.side18940,Group246.side18940_sound⟩
def t18941 : Card gx false := ⟨Group247.side18941,Group247.side18941_sound⟩
def t18942 : Card gy true := ⟨Group247.side18942,Group247.side18942_sound⟩
def t18943 : Card gy true := ⟨Group247.side18943,Group247.side18943_sound⟩
def t18944 : Card gx false := ⟨Group247.side18944,Group247.side18944_sound⟩
def t18945 : Card gx false := ⟨Group247.side18945,Group247.side18945_sound⟩
def t18946 : Card gx false := ⟨Group247.side18946,Group247.side18946_sound⟩
def t18947 : Card gx false := ⟨Group247.side18947,Group247.side18947_sound⟩
def t18948 : Card gx false := ⟨Group247.side18948,Group247.side18948_sound⟩
def t18949 : Card gx false := ⟨Group247.side18949,Group247.side18949_sound⟩
def t18950 : Card gy true := ⟨Group247.side18950,Group247.side18950_sound⟩
def t18951 : Card gy true := ⟨Group247.side18951,Group247.side18951_sound⟩
def t18952 : Card gy true := ⟨Group247.side18952,Group247.side18952_sound⟩
def t18953 : Card gy true := ⟨Group247.side18953,Group247.side18953_sound⟩
def t18954 : Card gy true := ⟨Group247.side18954,Group247.side18954_sound⟩
def t18955 : Card gy true := ⟨Group247.side18955,Group247.side18955_sound⟩
def t18956 : Card gx false := ⟨Group247.side18956,Group247.side18956_sound⟩
def t18957 : Card gx false := ⟨Group247.side18957,Group247.side18957_sound⟩
def t18958 : Card gx false := ⟨Group247.side18958,Group247.side18958_sound⟩
def t18959 : Card gx false := ⟨Group247.side18959,Group247.side18959_sound⟩
def t18960 : Card gx false := ⟨Group247.side18960,Group247.side18960_sound⟩
def t18961 : Card gx false := ⟨Group247.side18961,Group247.side18961_sound⟩
def t18962 : Card gx false := ⟨Group247.side18962,Group247.side18962_sound⟩
def t18963 : Card gx false := ⟨Group247.side18963,Group247.side18963_sound⟩
def t18964 : Card gx false := ⟨Group247.side18964,Group247.side18964_sound⟩
def t18965 : Card gy true := ⟨Group247.side18965,Group247.side18965_sound⟩
def t18966 : Card gy true := ⟨Group247.side18966,Group247.side18966_sound⟩
def t18967 : Card gx false := ⟨Group247.side18967,Group247.side18967_sound⟩
def t18968 : Card gx false := ⟨Group247.side18968,Group247.side18968_sound⟩
def t18969 : Card gx false := ⟨Group247.side18969,Group247.side18969_sound⟩
def t18970 : Card gx false := ⟨Group247.side18970,Group247.side18970_sound⟩
def t18971 : Card gx false := ⟨Group247.side18971,Group247.side18971_sound⟩
def t18972 : Card gx false := ⟨Group247.side18972,Group247.side18972_sound⟩
def t18973 : Card gx false := ⟨Group247.side18973,Group247.side18973_sound⟩
def t18974 : Card gx false := ⟨Group247.side18974,Group247.side18974_sound⟩
def t18975 : Card gx false := ⟨Group247.side18975,Group247.side18975_sound⟩
def t18976 : Card gx false := ⟨Group247.side18976,Group247.side18976_sound⟩
def t18977 : Card gx false := ⟨Group247.side18977,Group247.side18977_sound⟩
def t18978 : Card gx false := ⟨Group247.side18978,Group247.side18978_sound⟩
def t18979 : Card gx false := ⟨Group247.side18979,Group247.side18979_sound⟩
def t18980 : Card gx false := ⟨Group247.side18980,Group247.side18980_sound⟩
def t18981 : Card gx false := ⟨Group247.side18981,Group247.side18981_sound⟩
def t18982 : Card gx false := ⟨Group247.side18982,Group247.side18982_sound⟩
def t18983 : Card gx false := ⟨Group247.side18983,Group247.side18983_sound⟩
def t18984 : Card gx false := ⟨Group247.side18984,Group247.side18984_sound⟩
def t18985 : Card gx false := ⟨Group247.side18985,Group247.side18985_sound⟩
def t18986 : Card gx false := ⟨Group247.side18986,Group247.side18986_sound⟩
def t18987 : Card gx false := ⟨Group247.side18987,Group247.side18987_sound⟩
def t18988 : Card gx false := ⟨Group247.side18988,Group247.side18988_sound⟩
def t18989 : Card gx false := ⟨Group247.side18989,Group247.side18989_sound⟩
def t18990 : Card gx false := ⟨Group247.side18990,Group247.side18990_sound⟩
def t18991 : Card gx false := ⟨Group247.side18991,Group247.side18991_sound⟩
def t18992 : Card gx false := ⟨Group247.side18992,Group247.side18992_sound⟩
def t18993 : Card gy true := ⟨Group247.side18993,Group247.side18993_sound⟩
def t18994 : Card gy true := ⟨Group247.side18994,Group247.side18994_sound⟩
def t18995 : Card gy true := ⟨Group247.side18995,Group247.side18995_sound⟩
def t18996 : Card gy true := ⟨Group247.side18996,Group247.side18996_sound⟩
def t18997 : Card gy true := ⟨Group247.side18997,Group247.side18997_sound⟩
def t18998 : Card gy true := ⟨Group247.side18998,Group247.side18998_sound⟩
def t18999 : Card gy true := ⟨Group247.side18999,Group247.side18999_sound⟩
def t19000 : Card gy true := ⟨Group247.side19000,Group247.side19000_sound⟩
def t19001 : Card gx false := ⟨Group247.side19001,Group247.side19001_sound⟩
def t19002 : Card gx false := ⟨Group247.side19002,Group247.side19002_sound⟩
def t19003 : Card gx false := ⟨Group248.side19003,Group248.side19003_sound⟩
def t19004 : Card gx false := ⟨Group248.side19004,Group248.side19004_sound⟩
def t19005 : Card gx false := ⟨Group248.side19005,Group248.side19005_sound⟩
def t19006 : Card gx false := ⟨Group248.side19006,Group248.side19006_sound⟩
def t19007 : Card gy true := ⟨Group248.side19007,Group248.side19007_sound⟩
def t19008 : Card gy true := ⟨Group248.side19008,Group248.side19008_sound⟩
def t19009 : Card gx false := ⟨Group248.side19009,Group248.side19009_sound⟩
def t19010 : Card gx false := ⟨Group248.side19010,Group248.side19010_sound⟩
def t19011 : Card gy true := ⟨Group248.side19011,Group248.side19011_sound⟩
def t19012 : Card gy true := ⟨Group248.side19012,Group248.side19012_sound⟩
def t19013 : Card gx false := ⟨Group248.side19013,Group248.side19013_sound⟩
def t19014 : Card gx false := ⟨Group248.side19014,Group248.side19014_sound⟩
def t19015 : Card gx false := ⟨Group248.side19015,Group248.side19015_sound⟩
def t19016 : Card gx false := ⟨Group248.side19016,Group248.side19016_sound⟩
def t19017 : Card gx false := ⟨Group248.side19017,Group248.side19017_sound⟩
def t19018 : Card gx false := ⟨Group248.side19018,Group248.side19018_sound⟩
def t19019 : Card gx false := ⟨Group248.side19019,Group248.side19019_sound⟩
def t19020 : Card gy true := ⟨Group248.side19020,Group248.side19020_sound⟩
def t19021 : Card gy true := ⟨Group248.side19021,Group248.side19021_sound⟩
def t19022 : Card gx false := ⟨Group248.side19022,Group248.side19022_sound⟩
def t19023 : Card gx false := ⟨Group248.side19023,Group248.side19023_sound⟩
def t19024 : Card gy true := ⟨Group248.side19024,Group248.side19024_sound⟩
def t19025 : Card gy true := ⟨Group248.side19025,Group248.side19025_sound⟩
def t19026 : Card gx false := ⟨Group248.side19026,Group248.side19026_sound⟩
def t19027 : Card gx false := ⟨Group248.side19027,Group248.side19027_sound⟩
def t19028 : Card gx false := ⟨Group248.side19028,Group248.side19028_sound⟩
def t19029 : Card gx false := ⟨Group248.side19029,Group248.side19029_sound⟩
def t19030 : Card gy true := ⟨Group248.side19030,Group248.side19030_sound⟩
def t19031 : Card gy true := ⟨Group248.side19031,Group248.side19031_sound⟩
def t19032 : Card gx false := ⟨Group248.side19032,Group248.side19032_sound⟩
def t19033 : Card gx false := ⟨Group248.side19033,Group248.side19033_sound⟩
def t19034 : Card gx false := ⟨Group248.side19034,Group248.side19034_sound⟩
def t19035 : Card gy true := ⟨Group248.side19035,Group248.side19035_sound⟩
def t19036 : Card gy true := ⟨Group248.side19036,Group248.side19036_sound⟩
def t19037 : Card gx false := ⟨Group248.side19037,Group248.side19037_sound⟩
def t19038 : Card gx false := ⟨Group248.side19038,Group248.side19038_sound⟩
def t19039 : Card gx false := ⟨Group248.side19039,Group248.side19039_sound⟩
def t19040 : Card gx false := ⟨Group248.side19040,Group248.side19040_sound⟩
def t19041 : Card gx false := ⟨Group248.side19041,Group248.side19041_sound⟩
def t19042 : Card gx false := ⟨Group248.side19042,Group248.side19042_sound⟩
def t19043 : Card gx false := ⟨Group248.side19043,Group248.side19043_sound⟩
def t19044 : Card gx false := ⟨Group248.side19044,Group248.side19044_sound⟩
def t19045 : Card gx false := ⟨Group248.side19045,Group248.side19045_sound⟩
def t19046 : Card gx false := ⟨Group248.side19046,Group248.side19046_sound⟩
def t19047 : Card gx false := ⟨Group248.side19047,Group248.side19047_sound⟩
def t19048 : Card gx false := ⟨Group248.side19048,Group248.side19048_sound⟩
def t19049 : Card gy true := ⟨Group248.side19049,Group248.side19049_sound⟩
def t19050 : Card gy true := ⟨Group248.side19050,Group248.side19050_sound⟩
def t19051 : Card gx false := ⟨Group248.side19051,Group248.side19051_sound⟩
def t19052 : Card gx false := ⟨Group248.side19052,Group248.side19052_sound⟩
def t19053 : Card gx false := ⟨Group248.side19053,Group248.side19053_sound⟩
def t19054 : Card gx false := ⟨Group248.side19054,Group248.side19054_sound⟩
def t19055 : Card gx false := ⟨Group248.side19055,Group248.side19055_sound⟩
def t19056 : Card gx false := ⟨Group248.side19056,Group248.side19056_sound⟩
def t19057 : Card gx false := ⟨Group248.side19057,Group248.side19057_sound⟩
def t19058 : Card gx false := ⟨Group248.side19058,Group248.side19058_sound⟩
def t19059 : Card gx false := ⟨Group248.side19059,Group248.side19059_sound⟩
def t19060 : Card gx false := ⟨Group248.side19060,Group248.side19060_sound⟩
def t19061 : Card gx false := ⟨Group248.side19061,Group248.side19061_sound⟩
def t19062 : Card gx false := ⟨Group248.side19062,Group248.side19062_sound⟩
def t19063 : Card gx false := ⟨Group248.side19063,Group248.side19063_sound⟩
def t19064 : Card gx false := ⟨Group249.side19064,Group249.side19064_sound⟩
def t19065 : Card gx false := ⟨Group249.side19065,Group249.side19065_sound⟩
def t19066 : Card gx false := ⟨Group249.side19066,Group249.side19066_sound⟩
def t19067 : Card gx false := ⟨Group249.side19067,Group249.side19067_sound⟩
def t19068 : Card gx false := ⟨Group249.side19068,Group249.side19068_sound⟩
def t19069 : Card gx false := ⟨Group249.side19069,Group249.side19069_sound⟩
def t19070 : Card gx false := ⟨Group249.side19070,Group249.side19070_sound⟩
def t19071 : Card gx false := ⟨Group249.side19071,Group249.side19071_sound⟩
def t19072 : Card gx false := ⟨Group249.side19072,Group249.side19072_sound⟩
def t19073 : Card gx false := ⟨Group249.side19073,Group249.side19073_sound⟩
def t19074 : Card gx false := ⟨Group249.side19074,Group249.side19074_sound⟩
def t19075 : Card gx false := ⟨Group249.side19075,Group249.side19075_sound⟩
def t19076 : Card gx false := ⟨Group249.side19076,Group249.side19076_sound⟩
def t19077 : Card gx false := ⟨Group249.side19077,Group249.side19077_sound⟩
def t19078 : Card gx false := ⟨Group249.side19078,Group249.side19078_sound⟩
def t19079 : Card gx false := ⟨Group249.side19079,Group249.side19079_sound⟩
def t19080 : Card gx false := ⟨Group249.side19080,Group249.side19080_sound⟩
def t19081 : Card gx false := ⟨Group249.side19081,Group249.side19081_sound⟩
def t19082 : Card gx false := ⟨Group249.side19082,Group249.side19082_sound⟩
def t19083 : Card gx false := ⟨Group249.side19083,Group249.side19083_sound⟩
def t19084 : Card gx false := ⟨Group249.side19084,Group249.side19084_sound⟩
def t19085 : Card gx false := ⟨Group249.side19085,Group249.side19085_sound⟩
def t19086 : Card gx false := ⟨Group249.side19086,Group249.side19086_sound⟩
def t19087 : Card gx false := ⟨Group249.side19087,Group249.side19087_sound⟩
def t19088 : Card gx false := ⟨Group249.side19088,Group249.side19088_sound⟩
def t19089 : Card gx false := ⟨Group249.side19089,Group249.side19089_sound⟩
def t19090 : Card gx false := ⟨Group249.side19090,Group249.side19090_sound⟩
def t19091 : Card gx false := ⟨Group249.side19091,Group249.side19091_sound⟩
def t19092 : Card gx false := ⟨Group249.side19092,Group249.side19092_sound⟩
def t19093 : Card gx false := ⟨Group249.side19093,Group249.side19093_sound⟩
def t19094 : Card gx false := ⟨Group249.side19094,Group249.side19094_sound⟩
def t19095 : Card gx false := ⟨Group249.side19095,Group249.side19095_sound⟩
def t19096 : Card gx false := ⟨Group249.side19096,Group249.side19096_sound⟩
def t19097 : Card gx false := ⟨Group249.side19097,Group249.side19097_sound⟩
def t19098 : Card gx false := ⟨Group249.side19098,Group249.side19098_sound⟩
def t19099 : Card gx false := ⟨Group249.side19099,Group249.side19099_sound⟩
def t19100 : Card gx false := ⟨Group249.side19100,Group249.side19100_sound⟩
def t19101 : Card gx false := ⟨Group249.side19101,Group249.side19101_sound⟩
def t19102 : Card gx false := ⟨Group249.side19102,Group249.side19102_sound⟩
def t19103 : Card gx false := ⟨Group249.side19103,Group249.side19103_sound⟩
def t19104 : Card gx false := ⟨Group249.side19104,Group249.side19104_sound⟩
def t19105 : Card gx false := ⟨Group249.side19105,Group249.side19105_sound⟩
def t19106 : Card gx false := ⟨Group249.side19106,Group249.side19106_sound⟩
def t19107 : Card gx false := ⟨Group249.side19107,Group249.side19107_sound⟩
def t19108 : Card gx false := ⟨Group249.side19108,Group249.side19108_sound⟩
def t19109 : Card gx false := ⟨Group249.side19109,Group249.side19109_sound⟩
def t19110 : Card gx false := ⟨Group249.side19110,Group249.side19110_sound⟩
def t19111 : Card gx false := ⟨Group249.side19111,Group249.side19111_sound⟩
def t19112 : Card gx false := ⟨Group249.side19112,Group249.side19112_sound⟩
def t19113 : Card gx false := ⟨Group249.side19113,Group249.side19113_sound⟩
def t19114 : Card gx false := ⟨Group249.side19114,Group249.side19114_sound⟩
def t19115 : Card gx false := ⟨Group249.side19115,Group249.side19115_sound⟩
def t19116 : Card gx false := ⟨Group249.side19116,Group249.side19116_sound⟩
def t19117 : Card gx false := ⟨Group249.side19117,Group249.side19117_sound⟩
def t19118 : Card gx false := ⟨Group249.side19118,Group249.side19118_sound⟩
def t19119 : Card gx false := ⟨Group249.side19119,Group249.side19119_sound⟩
def t19120 : Card gx false := ⟨Group249.side19120,Group249.side19120_sound⟩
def t19121 : Card gx false := ⟨Group249.side19121,Group249.side19121_sound⟩
def t19122 : Card gx false := ⟨Group249.side19122,Group249.side19122_sound⟩
def t19123 : Card gx false := ⟨Group249.side19123,Group249.side19123_sound⟩
def t19124 : Card gx false := ⟨Group249.side19124,Group249.side19124_sound⟩
def t19125 : Card gx false := ⟨Group249.side19125,Group249.side19125_sound⟩
def t19126 : Card gx false := ⟨Group249.side19126,Group249.side19126_sound⟩
def t19127 : Card gx false := ⟨Group249.side19127,Group249.side19127_sound⟩
def t19128 : Card gx false := ⟨Group249.side19128,Group249.side19128_sound⟩
def t19129 : Card gx false := ⟨Group249.side19129,Group249.side19129_sound⟩
def t19130 : Card gx false := ⟨Group249.side19130,Group249.side19130_sound⟩
def t19131 : Card gx false := ⟨Group249.side19131,Group249.side19131_sound⟩
def t19132 : Card gx false := ⟨Group249.side19132,Group249.side19132_sound⟩
def t19133 : Card gy true := ⟨Group250.side19133,Group250.side19133_sound⟩
def t19134 : Card gy true := ⟨Group250.side19134,Group250.side19134_sound⟩
def t19135 : Card gy true := ⟨Group250.side19135,Group250.side19135_sound⟩
def t19136 : Card gy true := ⟨Group250.side19136,Group250.side19136_sound⟩
def t19137 : Card gx false := ⟨Group250.side19137,Group250.side19137_sound⟩
def t19138 : Card gx false := ⟨Group250.side19138,Group250.side19138_sound⟩
def t19139 : Card gx false := ⟨Group250.side19139,Group250.side19139_sound⟩
def t19140 : Card gx false := ⟨Group250.side19140,Group250.side19140_sound⟩
def t19141 : Card gx false := ⟨Group250.side19141,Group250.side19141_sound⟩
def t19142 : Card gx false := ⟨Group250.side19142,Group250.side19142_sound⟩
def t19143 : Card gx false := ⟨Group250.side19143,Group250.side19143_sound⟩
def t19144 : Card gx false := ⟨Group250.side19144,Group250.side19144_sound⟩
def t19145 : Card gx false := ⟨Group250.side19145,Group250.side19145_sound⟩
def t19146 : Card gx false := ⟨Group250.side19146,Group250.side19146_sound⟩
def t19147 : Card gx false := ⟨Group250.side19147,Group250.side19147_sound⟩
def t19148 : Card gx false := ⟨Group250.side19148,Group250.side19148_sound⟩
def t19149 : Card gx false := ⟨Group250.side19149,Group250.side19149_sound⟩

def tree11 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 343000000000000000000000000
(.left false 250000000000000000000000000
(.right false 171500000000000000000000000
(.stop 63 t18155 t18156)
(.left false 125000000000000000000000000
(.stop 63 t18157 t18158)
(.stop 95 t18159 t18158)))
(.right false 171500000000000000000000000
(.left false 375000000000000000000000000
(.stop 95 t18160 t18156)
(.stop 95 t18161 t18156))
(.left false 375000000000000000000000000
(.right false 257250000000000000000000000
(.stop 95 t18160 t18162)
(.stop 95 t18160 t18163))
(.right false 257250000000000000000000000
(.stop 95 t18161 t18162)
(.stop 95 t18161 t18163)))))
(.left false 250000000000000000000000000
(.right false 514500000000000000000000000
(.left false 125000000000000000000000000
(.stop 95 t18157 t18164)
(.stop 95 t18159 t18164))
(.left false 125000000000000000000000000
(.stop 95 t18157 t18165)
(.stop 95 t18159 t18165)))
(.right false 514500000000000000000000000
(.left false 375000000000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t18160 t18169)
(.left true 105000000000000000000000000
(.stop 95 t18168 t18167)
(.stop 95 t18166 t18167)))
(.right true 105000000000000000000000000
(.stop 95 t18161 t18169)
(.left true 105000000000000000000000000
(.stop 95 t18171 t18167)
(.stop 95 t18170 t18167))))
(.left false 375000000000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t18160 t18173)
(.stop 95 t18160 t18172))
(.right true 105000000000000000000000000
(.stop 95 t18161 t18173)
(.left true 105000000000000000000000000
(.stop 95 t18171 t18172)
(.stop 95 t18170 t18172)))))))
(.right false 343000000000000000000000000
(.left false 750000000000000000000000000
(.right false 171500000000000000000000000
(.left false 625000000000000000000000000
(.stop 95 t18174 t18156)
(.stop 95 t18175 t18156))
(.right false 257250000000000000000000000
(.left true 105000000000000000000000000
(.stop 95 t18177 t18162)
(.stop 95 t18176 t18162))
(.left true 105000000000000000000000000
(.stop 95 t18177 t18163)
(.right true 105000000000000000000000000
(.stop 95 t18176 t18179)
(.stop 95 t18176 t18178)))))
(.right false 171500000000000000000000000
(.right false 85750000000000000000000000
(.stop 95 t18180 t18181)
(.stop 95 t18180 t18182))
(.right false 257250000000000000000000000
(.left true 105000000000000000000000000
(.stop 95 t18184 t18162)
(.stop 95 t18183 t18162))
(.left true 105000000000000000000000000
(.stop 95 t18184 t18163)
(.right true 105000000000000000000000000
(.stop 95 t18183 t18179)
(.stop 95 t18183 t18178))))))
(.left false 750000000000000000000000000
(.right false 514500000000000000000000000
(.right true 105000000000000000000000000
(.left true 105000000000000000000000000
(.stop 95 t18177 t18169)
(.left false 625000000000000000000000000
(.stop 95 t18186 t18169)
(.stop 95 t18188 t18169)))
(.left true 105000000000000000000000000
(.stop 127 t18177 t18167)
(.right false 428750000000000000000000000
(.stop 127 t18176 t18185)
(.left false 625000000000000000000000000
(.stop 95 t18186 t18187)
(.stop 95 t18188 t18187)))))
(.right true 105000000000000000000000000
(.left true 105000000000000000000000000
(.stop 95 t18177 t18173)
(.right true 61250000000000000000000000
(.stop 95 t18176 t18190)
(.stop 95 t18176 t18189)))
(.left true 105000000000000000000000000
(.stop 127 t18177 t18172)
(.left false 625000000000000000000000000
(.stop 95 t18186 t18172)
(.stop 95 t18188 t18172)))))
(.right false 514500000000000000000000000
(.right true 105000000000000000000000000
(.left true 105000000000000000000000000
(.stop 95 t18184 t18169)
(.stop 191 t18183 t18169))
(.left true 105000000000000000000000000
(.stop 127 t18184 t18167)
(.right false 428750000000000000000000000
(.stop 95 t18183 t18185)
(.stop 127 t18183 t18187))))
(.right true 105000000000000000000000000
(.left true 105000000000000000000000000
(.stop 95 t18184 t18173)
(.stop 159 t18183 t18173))
(.left true 105000000000000000000000000
(.stop 127 t18184 t18172)
(.right true 131250000000000000000000000
(.stop 127 t18183 t18192)
(.stop 127 t18183 t18191))))))))

theorem tree11_ok : Route.test 92 359 62520131546532 tree11 x1 y1 = true := by
  decide +kernel

def tree10 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 343000000000000000000000000
(.left false 250000000000000000000000000
(.right false 171500000000000000000000000
(.right false 85750000000000000000000000
(.left false 125000000000000000000000000
(.stop 95 t18157 t18193)
(.stop 95 t18159 t18193))
(.left false 125000000000000000000000000
(.stop 95 t18157 t18194)
(.right true 163750000000000000000000000
(.stop 63 t18159 t18195)
(.right false 128625000000000000000000000
(.stop 95 t18159 t18196)
(.stop 95 t18159 t18197)))))
(.right false 257250000000000000000000000
(.left false 125000000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t18157 t18198)
(.stop 95 t18157 t18199))
(.right true 163750000000000000000000000
(.stop 95 t18159 t18198)
(.left false 187500000000000000000000000
(.right false 214375000000000000000000000
(.stop 95 t18200 t18201)
(.stop 95 t18200 t18202))
(.right false 214375000000000000000000000
(.stop 95 t18203 t18201)
(.stop 159 t18203 t18202)))))
(.left false 125000000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t18157 t18204)
(.left false 62500000000000000000000000
(.stop 95 t18205 t18206)
(.stop 127 t18207 t18206)))
(.left false 187500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18200 t18204)
(.right false 300125000000000000000000000
(.stop 127 t18200 t18208)
(.stop 127 t18200 t18209)))
(.right true 163750000000000000000000000
(.stop 95 t18203 t18204)
(.left true 105000000000000000000000000
(.right false 300125000000000000000000000
(.stop 95 t18211 t18208)
(.stop 127 t18211 t18209))
(.right false 300125000000000000000000000
(.stop 127 t18210 t18208)
(.stop 127 t18210 t18209))))))))
(.right false 171500000000000000000000000
(.left false 375000000000000000000000000
(.right false 85750000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t18160 t18212)
(.left false 312500000000000000000000000
(.stop 95 t18213 t18214)
(.stop 95 t18215 t18214)))
(.right true 163750000000000000000000000
(.stop 95 t18160 t18195)
(.right false 128625000000000000000000000
(.left true 105000000000000000000000000
(.stop 95 t18168 t18196)
(.stop 95 t18166 t18196))
(.left true 105000000000000000000000000
(.stop 95 t18168 t18197)
(.left false 312500000000000000000000000
(.stop 95 t18216 t18197)
(.stop 127 t18217 t18197))))))
(.right false 85750000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18161 t18212)
(.left true 105000000000000000000000000
(.stop 95 t18171 t18214)
(.right false 42875000000000000000000000
(.stop 95 t18170 t18218)
(.stop 95 t18170 t18219))))
(.right true 163750000000000000000000000
(.stop 95 t18161 t18195)
(.right false 128625000000000000000000000
(.left true 105000000000000000000000000
(.stop 95 t18171 t18196)
(.right true 193437500000000000000000000
(.stop 95 t18170 t18220)
(.stop 95 t18170 t18221)))
(.left true 105000000000000000000000000
(.stop 95 t18171 t18197)
(.right true 193437500000000000000000000
(.stop 95 t18170 t18222)
(.stop 159 t18170 t18223)))))))
(.right false 257250000000000000000000000
(.left false 375000000000000000000000000
(.left true 105000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18168 t18198)
(.right false 214375000000000000000000000
(.stop 127 t18168 t18201)
(.left true 61250000000000000000000000
(.stop 95 t18229 t18202)
(.stop 127 t18228 t18202))))
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18166 t18224)
(.left false 312500000000000000000000000
(.stop 127 t18216 t18201)
(.stop 159 t18217 t18201)))
(.right true 163750000000000000000000000
(.stop 95 t18166 t18225)
(.left false 312500000000000000000000000
(.stop 159 t18216 t18202)
(.right true 193437500000000000000000000
(.stop 95 t18217 t18226)
(.stop 127 t18217 t18227))))))
(.left true 105000000000000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18171 t18224)
(.stop 159 t18171 t18201))
(.right true 163750000000000000000000000
(.stop 95 t18171 t18225)
(.left true 61250000000000000000000000
(.stop 95 t18235 t18202)
(.stop 127 t18234 t18202))))
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18170 t18224)
(.right true 193437500000000000000000000
(.stop 95 t18170 t18230)
(.left false 437500000000000000000000000
(.stop 127 t18231 t18232)
(.stop 127 t18233 t18232))))
(.right true 163750000000000000000000000
(.stop 95 t18170 t18225)
(.right true 193437500000000000000000000
(.stop 95 t18170 t18226)
(.left false 437500000000000000000000000
(.stop 127 t18231 t18227)
(.stop 159 t18233 t18227)))))))
(.left false 375000000000000000000000000
(.left true 105000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18168 t18204)
(.left true 61250000000000000000000000
(.stop 127 t18229 t18206)
(.right false 300125000000000000000000000
(.stop 159 t18228 t18208)
(.stop 191 t18228 t18209))))
(.right true 163750000000000000000000000
(.stop 95 t18166 t18204)
(.left false 312500000000000000000000000
(.right false 300125000000000000000000000
(.stop 191 t18216 t18208)
(.right true 193437500000000000000000000
(.stop 95 t18216 t18236)
(.stop 127 t18216 t18237)))
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18217 t18238)
(.stop 127 t18217 t18239))
(.right true 193437500000000000000000000
(.stop 95 t18217 t18236)
(.stop 159 t18217 t18237))))))
(.left true 105000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18171 t18204)
(.left true 61250000000000000000000000
(.stop 127 t18235 t18206)
(.right false 300125000000000000000000000
(.stop 159 t18234 t18208)
(.stop 159 t18234 t18209))))
(.right true 163750000000000000000000000
(.stop 95 t18170 t18204)
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18170 t18238)
(.left false 437500000000000000000000000
(.stop 159 t18231 t18239)
(.stop 255 t18233 t18239)))
(.right true 193437500000000000000000000
(.stop 95 t18170 t18236)
(.left false 437500000000000000000000000
(.stop 191 t18231 t18237)
(.stop 255 t18233 t18237))))))))))
(.right false 514500000000000000000000000
(.left false 250000000000000000000000000
(.left false 125000000000000000000000000
(.right false 428750000000000000000000000
(.left false 62500000000000000000000000
(.stop 127 t18205 t18240)
(.right true 163750000000000000000000000
(.stop 95 t18207 t18241)
(.stop 127 t18207 t18242)))
(.left false 62500000000000000000000000
(.stop 127 t18205 t18243)
(.right true 163750000000000000000000000
(.stop 95 t18207 t18244)
(.stop 127 t18207 t18245))))
(.right false 428750000000000000000000000
(.left false 187500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18200 t18241)
(.left true 105000000000000000000000000
(.stop 127 t18247 t18242)
(.stop 159 t18246 t18242)))
(.left true 105000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18211 t18241)
(.right false 385875000000000000000000000
(.stop 127 t18211 t18248)
(.stop 127 t18211 t18249)))
(.right true 163750000000000000000000000
(.stop 95 t18210 t18241)
(.right false 385875000000000000000000000
(.stop 159 t18210 t18248)
(.stop 159 t18210 t18249)))))
(.left false 187500000000000000000000000
(.left true 105000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18247 t18244)
(.stop 127 t18247 t18245))
(.right true 163750000000000000000000000
(.stop 95 t18246 t18244)
(.stop 159 t18246 t18245)))
(.left true 105000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18211 t18244)
(.stop 159 t18211 t18245))
(.right true 163750000000000000000000000
(.stop 95 t18210 t18244)
(.right true 193437500000000000000000000
(.stop 95 t18210 t18250)
(.stop 127 t18210 t18251)))))))
(.left false 375000000000000000000000000
(.right false 428750000000000000000000000
(.left true 105000000000000000000000000
(.left true 61250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18229 t18241)
(.stop 127 t18229 t18242))
(.right true 163750000000000000000000000
(.stop 95 t18228 t18241)
(.left false 312500000000000000000000000
(.stop 159 t18255 t18242)
(.stop 191 t18256 t18242))))
(.left false 312500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18216 t18241)
(.right true 193437500000000000000000000
(.stop 95 t18216 t18252)
(.right false 385875000000000000000000000
(.stop 127 t18216 t18253)
(.stop 127 t18216 t18254))))
(.right true 163750000000000000000000000
(.stop 95 t18217 t18241)
(.right true 193437500000000000000000000
(.stop 95 t18217 t18252)
(.right false 385875000000000000000000000
(.stop 159 t18217 t18253)
(.stop 159 t18217 t18254))))))
(.left true 105000000000000000000000000
(.left true 61250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18229 t18244)
(.stop 127 t18229 t18245))
(.right true 163750000000000000000000000
(.stop 95 t18228 t18244)
(.left false 312500000000000000000000000
(.stop 159 t18255 t18245)
(.stop 159 t18256 t18245))))
(.left false 312500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18216 t18244)
(.right true 193437500000000000000000000
(.stop 95 t18216 t18250)
(.stop 159 t18216 t18251)))
(.right true 163750000000000000000000000
(.stop 95 t18217 t18244)
(.right true 193437500000000000000000000
(.stop 95 t18217 t18250)
(.stop 191 t18217 t18251))))))
(.right false 428750000000000000000000000
(.left true 105000000000000000000000000
(.left true 61250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18235 t18241)
(.stop 127 t18235 t18242))
(.right true 163750000000000000000000000
(.stop 95 t18234 t18241)
(.right false 385875000000000000000000000
(.stop 191 t18234 t18248)
(.stop 159 t18234 t18249))))
(.right true 163750000000000000000000000
(.stop 95 t18170 t18241)
(.right true 193437500000000000000000000
(.stop 127 t18170 t18252)
(.right false 385875000000000000000000000
(.left false 437500000000000000000000000
(.stop 191 t18231 t18253)
(.stop 191 t18233 t18253))
(.left false 437500000000000000000000000
(.stop 159 t18231 t18254)
(.stop 191 t18233 t18254))))))
(.left true 105000000000000000000000000
(.left true 61250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18235 t18244)
(.stop 127 t18235 t18245))
(.right true 163750000000000000000000000
(.stop 95 t18234 t18244)
(.right true 193437500000000000000000000
(.stop 95 t18234 t18250)
(.stop 159 t18234 t18251))))
(.right true 163750000000000000000000000
(.stop 95 t18170 t18244)
(.left true 131250000000000000000000000
(.left false 437500000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18260 t18250)
(.stop 159 t18260 t18251))
(.right true 193437500000000000000000000
(.stop 95 t18261 t18250)
(.stop 159 t18261 t18251)))
(.right true 193437500000000000000000000
(.stop 127 t18257 t18250)
(.left false 437500000000000000000000000
(.stop 191 t18258 t18251)
(.stop 191 t18259 t18251)))))))))
(.left false 250000000000000000000000000
(.left false 125000000000000000000000000
(.right false 600250000000000000000000000
(.left false 62500000000000000000000000
(.stop 127 t18205 t18262)
(.stop 127 t18207 t18262))
(.left false 62500000000000000000000000
(.stop 95 t18205 t18263)
(.stop 127 t18207 t18263)))
(.left false 187500000000000000000000000
(.right false 600250000000000000000000000
(.left true 105000000000000000000000000
(.stop 127 t18247 t18262)
(.stop 159 t18246 t18262))
(.left true 105000000000000000000000000
(.stop 127 t18247 t18263)
(.stop 127 t18246 t18263)))
(.right false 600250000000000000000000000
(.left true 105000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18211 t18264)
(.stop 127 t18211 t18265))
(.right true 163750000000000000000000000
(.stop 95 t18210 t18264)
(.stop 159 t18210 t18265)))
(.left true 105000000000000000000000000
(.stop 127 t18211 t18263)
(.stop 159 t18210 t18263)))))
(.left false 375000000000000000000000000
(.left true 105000000000000000000000000
(.right false 600250000000000000000000000
(.left true 61250000000000000000000000
(.stop 159 t18229 t18262)
(.left false 312500000000000000000000000
(.stop 159 t18255 t18262)
(.stop 159 t18256 t18262)))
(.left true 61250000000000000000000000
(.stop 127 t18229 t18263)
(.stop 255 t18228 t18263)))
(.left false 312500000000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18216 t18264)
(.stop 191 t18216 t18265))
(.stop 159 t18216 t18263))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18217 t18264)
(.left true 131250000000000000000000000
(.stop 159 t18267 t18265)
(.stop 159 t18266 t18265)))
(.right true 163750000000000000000000000
(.stop 95 t18217 t18268)
(.stop 159 t18217 t18269)))))
(.left true 105000000000000000000000000
(.left true 61250000000000000000000000
(.right false 600250000000000000000000000
(.stop 127 t18235 t18262)
(.stop 127 t18235 t18263))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18234 t18264)
(.stop 159 t18234 t18265))
(.stop 159 t18234 t18263)))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18170 t18264)
(.left true 131250000000000000000000000
(.left false 437500000000000000000000000
(.stop 159 t18260 t18265)
(.stop 191 t18261 t18265))
(.left false 437500000000000000000000000
(.stop 191 t18258 t18265)
(.stop 191 t18259 t18265))))
(.left true 131250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18270 t18268)
(.stop 191 t18270 t18269))
(.right true 163750000000000000000000000
(.stop 95 t18257 t18268)
(.stop 191 t18257 t18269)))))))))
(.right false 343000000000000000000000000
(.left false 750000000000000000000000000
(.right false 171500000000000000000000000
(.right false 85750000000000000000000000
(.left false 625000000000000000000000000
(.left true 105000000000000000000000000
(.stop 127 t18271 t18193)
(.right true 163750000000000000000000000
(.stop 95 t18186 t18212)
(.right false 42875000000000000000000000
(.stop 95 t18186 t18218)
(.stop 127 t18186 t18219))))
(.left true 105000000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t18274 t18212)
(.stop 95 t18274 t18214))
(.right true 163750000000000000000000000
(.stop 95 t18188 t18212)
(.right false 42875000000000000000000000
(.stop 95 t18188 t18218)
(.right true 193437500000000000000000000
(.stop 95 t18188 t18272)
(.stop 95 t18188 t18273))))))
(.left false 625000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18174 t18195)
(.left true 105000000000000000000000000
(.right false 128625000000000000000000000
(.stop 95 t18271 t18196)
(.stop 127 t18271 t18197))
(.right false 128625000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18186 t18220)
(.stop 127 t18186 t18221))
(.right true 193437500000000000000000000
(.stop 95 t18186 t18222)
(.left false 562500000000000000000000000
(.stop 127 t18275 t18223)
(.stop 127 t18276 t18223))))))
(.left true 105000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18274 t18195)
(.right false 128625000000000000000000000
(.stop 95 t18274 t18196)
(.stop 127 t18274 t18197)))
(.right true 163750000000000000000000000
(.stop 95 t18188 t18195)
(.right false 128625000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18188 t18220)
(.stop 127 t18188 t18221))
(.right true 193437500000000000000000000
(.stop 95 t18188 t18222)
(.left false 687500000000000000000000000
(.stop 127 t18277 t18223)
(.stop 127 t18278 t18223))))))))
(.right false 257250000000000000000000000
(.left true 105000000000000000000000000
(.left false 625000000000000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18271 t18224)
(.left true 61250000000000000000000000
(.stop 95 t18282 t18201)
(.stop 127 t18281 t18201)))
(.right true 163750000000000000000000000
(.stop 95 t18271 t18225)
(.left true 61250000000000000000000000
(.stop 95 t18282 t18202)
(.stop 127 t18281 t18202))))
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18274 t18224)
(.left true 61250000000000000000000000
(.stop 95 t18284 t18201)
(.stop 127 t18283 t18201)))
(.right true 163750000000000000000000000
(.stop 95 t18274 t18225)
(.left true 61250000000000000000000000
(.stop 95 t18284 t18202)
(.stop 127 t18283 t18202)))))
(.left false 625000000000000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18186 t18224)
(.right true 193437500000000000000000000
(.stop 95 t18186 t18230)
(.left false 562500000000000000000000000
(.stop 159 t18275 t18232)
(.stop 159 t18276 t18232))))
(.right true 163750000000000000000000000
(.stop 95 t18186 t18225)
(.right true 193437500000000000000000000
(.stop 95 t18186 t18226)
(.left false 562500000000000000000000000
(.stop 191 t18275 t18227)
(.right true 212734375000000000000000000
(.stop 95 t18276 t18279)
(.stop 159 t18276 t18280))))))
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18188 t18224)
(.right true 193437500000000000000000000
(.stop 95 t18188 t18230)
(.left false 687500000000000000000000000
(.stop 159 t18277 t18232)
(.stop 159 t18278 t18232))))
(.right true 163750000000000000000000000
(.stop 95 t18188 t18225)
(.right true 193437500000000000000000000
(.stop 95 t18188 t18226)
(.left false 687500000000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t18277 t18279)
(.stop 159 t18277 t18280))
(.right true 212734375000000000000000000
(.stop 95 t18278 t18279)
(.stop 159 t18278 t18280))))))))
(.left true 105000000000000000000000000
(.left false 625000000000000000000000000
(.left true 61250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18282 t18204)
(.stop 127 t18282 t18206))
(.right true 163750000000000000000000000
(.stop 95 t18281 t18204)
(.right false 300125000000000000000000000
(.stop 159 t18281 t18208)
(.stop 191 t18281 t18209))))
(.left true 61250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18284 t18204)
(.stop 127 t18284 t18206))
(.right true 163750000000000000000000000
(.stop 95 t18283 t18204)
(.right false 300125000000000000000000000
(.stop 159 t18283 t18208)
(.stop 159 t18283 t18209)))))
(.left false 625000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18186 t18204)
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18186 t18238)
(.left false 562500000000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t18275 t18285)
(.stop 159 t18275 t18286))
(.right true 212734375000000000000000000
(.stop 95 t18276 t18285)
(.stop 159 t18276 t18286))))
(.right true 193437500000000000000000000
(.stop 95 t18186 t18236)
(.left false 562500000000000000000000000
(.left true 131250000000000000000000000
(.stop 159 t18288 t18237)
(.stop 191 t18287 t18237))
(.left true 131250000000000000000000000
(.stop 159 t18290 t18237)
(.stop 191 t18289 t18237))))))
(.right true 163750000000000000000000000
(.stop 95 t18188 t18204)
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18188 t18238)
(.left false 687500000000000000000000000
(.left true 131250000000000000000000000
(.stop 159 t18292 t18239)
(.stop 255 t18291 t18239))
(.left true 131250000000000000000000000
(.stop 159 t18294 t18239)
(.stop 191 t18293 t18239))))
(.right true 193437500000000000000000000
(.stop 95 t18188 t18236)
(.left true 131250000000000000000000000
(.stop 255 t18295 t18237)
(.left false 687500000000000000000000000
(.stop 191 t18291 t18237)
(.stop 191 t18293 t18237))))))))))
(.right false 171500000000000000000000000
(.right false 85750000000000000000000000
(.left false 875000000000000000000000000
(.left true 105000000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t18297 t18212)
(.stop 95 t18297 t18214))
(.right true 163750000000000000000000000
(.stop 95 t18296 t18212)
(.right false 42875000000000000000000000
(.stop 127 t18296 t18218)
(.right true 193437500000000000000000000
(.stop 95 t18296 t18272)
(.stop 95 t18296 t18273)))))
(.left true 105000000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t18299 t18212)
(.stop 95 t18299 t18214))
(.right true 163750000000000000000000000
(.stop 95 t18298 t18212)
(.right false 42875000000000000000000000
(.stop 127 t18298 t18218)
(.right true 193437500000000000000000000
(.stop 95 t18298 t18272)
(.stop 95 t18298 t18273))))))
(.left true 105000000000000000000000000
(.left false 875000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18297 t18195)
(.right false 128625000000000000000000000
(.stop 95 t18297 t18196)
(.stop 127 t18297 t18197)))
(.right true 163750000000000000000000000
(.stop 95 t18299 t18195)
(.right false 128625000000000000000000000
(.stop 95 t18299 t18196)
(.stop 127 t18299 t18197))))
(.left false 875000000000000000000000000
(.right false 128625000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18296 t18300)
(.right true 193437500000000000000000000
(.stop 95 t18296 t18220)
(.stop 127 t18296 t18221)))
(.right true 163750000000000000000000000
(.stop 95 t18296 t18301)
(.right true 193437500000000000000000000
(.stop 95 t18296 t18222)
(.left false 812500000000000000000000000
(.stop 127 t18302 t18223)
(.stop 127 t18303 t18223)))))
(.right false 128625000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18298 t18300)
(.right true 193437500000000000000000000
(.stop 95 t18298 t18220)
(.stop 127 t18298 t18221)))
(.right true 163750000000000000000000000
(.stop 95 t18298 t18301)
(.right true 193437500000000000000000000
(.stop 95 t18298 t18222)
(.stop 319 t18298 t18223)))))))
(.right false 257250000000000000000000000
(.left true 105000000000000000000000000
(.left false 875000000000000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18297 t18224)
(.left true 61250000000000000000000000
(.stop 95 t18307 t18201)
(.stop 127 t18306 t18201)))
(.left true 61250000000000000000000000
(.stop 95 t18307 t18308)
(.right true 163750000000000000000000000
(.stop 95 t18306 t18225)
(.stop 127 t18306 t18202))))
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18299 t18224)
(.left true 61250000000000000000000000
(.stop 95 t18310 t18201)
(.stop 127 t18309 t18201)))
(.left true 61250000000000000000000000
(.stop 95 t18310 t18308)
(.right true 163750000000000000000000000
(.stop 95 t18309 t18225)
(.stop 127 t18309 t18202)))))
(.right false 214375000000000000000000000
(.left false 875000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18296 t18224)
(.right true 193437500000000000000000000
(.stop 95 t18296 t18230)
(.left false 812500000000000000000000000
(.stop 159 t18302 t18232)
(.stop 159 t18303 t18232))))
(.right true 163750000000000000000000000
(.stop 95 t18298 t18224)
(.right true 193437500000000000000000000
(.stop 95 t18298 t18230)
(.left false 937500000000000000000000000
(.stop 159 t18304 t18232)
(.stop 127 t18305 t18232)))))
(.left false 875000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18296 t18225)
(.right true 193437500000000000000000000
(.stop 95 t18296 t18226)
(.left false 812500000000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t18302 t18279)
(.stop 159 t18302 t18280))
(.stop 191 t18303 t18227))))
(.right true 163750000000000000000000000
(.stop 95 t18298 t18225)
(.right true 193437500000000000000000000
(.stop 95 t18298 t18226)
(.left false 937500000000000000000000000
(.stop 191 t18304 t18227)
(.stop 159 t18305 t18227)))))))
(.left true 105000000000000000000000000
(.left true 61250000000000000000000000
(.left false 875000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18307 t18204)
(.stop 127 t18307 t18206))
(.right true 163750000000000000000000000
(.stop 95 t18310 t18204)
(.stop 127 t18310 t18206)))
(.left false 875000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18306 t18204)
(.right false 300125000000000000000000000
(.stop 159 t18306 t18208)
(.stop 159 t18306 t18209)))
(.right true 163750000000000000000000000
(.stop 95 t18309 t18204)
(.right false 300125000000000000000000000
(.stop 159 t18309 t18208)
(.stop 159 t18309 t18209)))))
(.right true 163750000000000000000000000
(.stop 127 t18183 t18204)
(.left false 875000000000000000000000000
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18296 t18238)
(.left true 131250000000000000000000000
(.stop 191 t18313 t18239)
(.left false 812500000000000000000000000
(.stop 191 t18311 t18239)
(.stop 191 t18312 t18239))))
(.right true 193437500000000000000000000
(.stop 95 t18296 t18236)
(.left true 131250000000000000000000000
(.stop 191 t18313 t18237)
(.stop 255 t18314 t18237))))
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18298 t18238)
(.left true 131250000000000000000000000
(.stop 159 t18316 t18239)
(.stop 255 t18315 t18239)))
(.right true 193437500000000000000000000
(.stop 95 t18298 t18236)
(.left true 131250000000000000000000000
(.stop 159 t18316 t18237)
(.stop 255 t18315 t18237))))))))))
(.right false 514500000000000000000000000
(.left false 750000000000000000000000000
(.left true 105000000000000000000000000
(.right false 428750000000000000000000000
(.left true 61250000000000000000000000
(.left false 625000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18282 t18241)
(.stop 127 t18282 t18242))
(.right true 163750000000000000000000000
(.stop 95 t18284 t18241)
(.stop 127 t18284 t18242)))
(.left false 625000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18281 t18241)
(.right false 385875000000000000000000000
(.stop 191 t18281 t18248)
(.stop 159 t18281 t18249)))
(.right true 163750000000000000000000000
(.stop 95 t18283 t18241)
(.right true 193437500000000000000000000
(.stop 95 t18283 t18252)
(.stop 159 t18283 t18322)))))
(.left true 61250000000000000000000000
(.left false 625000000000000000000000000
(.stop 159 t18282 t18243)
(.stop 159 t18284 t18243))
(.left false 625000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18281 t18244)
(.stop 255 t18281 t18245))
(.right true 163750000000000000000000000
(.stop 95 t18283 t18244)
(.stop 191 t18283 t18245)))))
(.right false 428750000000000000000000000
(.left false 625000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18186 t18241)
(.right true 193437500000000000000000000
(.stop 127 t18186 t18252)
(.right false 385875000000000000000000000
(.left true 131250000000000000000000000
(.stop 191 t18317 t18253)
(.left false 562500000000000000000000000
(.stop 191 t18287 t18253)
(.stop 191 t18289 t18253)))
(.left true 131250000000000000000000000
(.stop 191 t18317 t18254)
(.stop 255 t18318 t18254)))))
(.right true 163750000000000000000000000
(.stop 95 t18188 t18241)
(.right true 193437500000000000000000000
(.stop 127 t18188 t18252)
(.right false 385875000000000000000000000
(.left true 131250000000000000000000000
(.stop 191 t18295 t18253)
(.stop 255 t18319 t18253))
(.left true 131250000000000000000000000
(.stop 159 t18295 t18254)
(.stop 191 t18319 t18254))))))
(.left false 625000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18186 t18244)
(.left true 131250000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t18317 t18250)
(.stop 255 t18317 t18251))
(.right true 193437500000000000000000000
(.stop 127 t18318 t18250)
(.right false 471625000000000000000000000
(.stop 191 t18318 t18320)
(.stop 159 t18318 t18321)))))
(.right true 163750000000000000000000000
(.stop 95 t18188 t18244)
(.left true 131250000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t18295 t18250)
(.stop 255 t18295 t18251))
(.right true 193437500000000000000000000
(.stop 127 t18319 t18250)
(.right false 471625000000000000000000000
(.stop 191 t18319 t18320)
(.stop 159 t18319 t18321))))))))
(.right false 428750000000000000000000000
(.left true 105000000000000000000000000
(.left true 61250000000000000000000000
(.left false 875000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18307 t18241)
(.stop 127 t18307 t18242))
(.right true 163750000000000000000000000
(.stop 95 t18310 t18241)
(.stop 127 t18310 t18242)))
(.left false 875000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18306 t18241)
(.right true 193437500000000000000000000
(.stop 95 t18306 t18252)
(.stop 159 t18306 t18322)))
(.right true 163750000000000000000000000
(.stop 95 t18309 t18241)
(.right true 193437500000000000000000000
(.stop 95 t18309 t18252)
(.stop 159 t18309 t18322)))))
(.right true 163750000000000000000000000
(.stop 127 t18183 t18241)
(.left false 875000000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t18296 t18252)
(.right false 385875000000000000000000000
(.left true 131250000000000000000000000
(.stop 159 t18313 t18253)
(.stop 255 t18314 t18253))
(.left true 131250000000000000000000000
(.stop 159 t18313 t18254)
(.stop 191 t18314 t18254))))
(.right true 193437500000000000000000000
(.stop 127 t18298 t18252)
(.right false 385875000000000000000000000
(.left true 131250000000000000000000000
(.stop 159 t18316 t18253)
(.stop 191 t18315 t18253))
(.left true 131250000000000000000000000
(.stop 159 t18316 t18254)
(.stop 191 t18315 t18254)))))))
(.left true 105000000000000000000000000
(.left true 61250000000000000000000000
(.left false 875000000000000000000000000
(.stop 159 t18307 t18243)
(.stop 159 t18310 t18243))
(.left false 875000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18306 t18244)
(.stop 191 t18306 t18245))
(.right true 163750000000000000000000000
(.stop 95 t18309 t18244)
(.stop 191 t18309 t18245))))
(.right true 163750000000000000000000000
(.stop 127 t18183 t18244)
(.left false 875000000000000000000000000
(.left true 131250000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t18313 t18250)
(.stop 191 t18313 t18251))
(.right true 193437500000000000000000000
(.stop 127 t18314 t18250)
(.stop 255 t18314 t18251)))
(.left true 131250000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t18316 t18250)
(.stop 191 t18316 t18251))
(.right true 193437500000000000000000000
(.stop 127 t18315 t18250)
(.stop 255 t18315 t18251))))))))
(.left false 750000000000000000000000000
(.left true 105000000000000000000000000
(.left true 61250000000000000000000000
(.right false 600250000000000000000000000
(.left false 625000000000000000000000000
(.stop 127 t18282 t18262)
(.stop 159 t18284 t18262))
(.left false 625000000000000000000000000
(.stop 127 t18282 t18263)
(.stop 127 t18284 t18263)))
(.left false 625000000000000000000000000
(.right false 600250000000000000000000000
(.stop 319 t18281 t18262)
(.stop 159 t18281 t18263))
(.right false 600250000000000000000000000
(.stop 255 t18283 t18262)
(.stop 159 t18283 t18263))))
(.left false 625000000000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18186 t18264)
(.left true 131250000000000000000000000
(.stop 255 t18317 t18265)
(.right true 193437500000000000000000000
(.stop 127 t18318 t18323)
(.stop 191 t18318 t18324))))
(.left true 131250000000000000000000000
(.stop 255 t18317 t18263)
(.right true 163750000000000000000000000
(.stop 95 t18318 t18268)
(.stop 191 t18318 t18269))))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18188 t18264)
(.left true 131250000000000000000000000
(.stop 255 t18295 t18265)
(.right true 193437500000000000000000000
(.stop 127 t18319 t18323)
(.stop 159 t18319 t18324))))
(.left true 131250000000000000000000000
(.stop 255 t18295 t18263)
(.right true 163750000000000000000000000
(.stop 95 t18319 t18268)
(.stop 159 t18319 t18269))))))
(.left true 105000000000000000000000000
(.left true 61250000000000000000000000
(.right false 600250000000000000000000000
(.left false 875000000000000000000000000
(.stop 159 t18307 t18262)
(.stop 159 t18310 t18262))
(.left false 875000000000000000000000000
(.stop 127 t18307 t18263)
(.stop 127 t18310 t18263)))
(.right false 600250000000000000000000000
(.left false 875000000000000000000000000
(.stop 191 t18306 t18262)
(.stop 191 t18309 t18262))
(.left false 875000000000000000000000000
(.stop 159 t18306 t18263)
(.stop 159 t18309 t18263))))
(.right false 600250000000000000000000000
(.left true 131250000000000000000000000
(.left false 875000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18313 t18264)
(.stop 255 t18313 t18265))
(.right true 163750000000000000000000000
(.stop 95 t18316 t18264)
(.stop 191 t18316 t18265)))
(.right true 163750000000000000000000000
(.stop 127 t18325 t18264)
(.left false 875000000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t18314 t18323)
(.stop 159 t18314 t18324))
(.right true 193437500000000000000000000
(.stop 127 t18315 t18323)
(.stop 159 t18315 t18324)))))
(.left true 131250000000000000000000000
(.left false 875000000000000000000000000
(.stop 191 t18313 t18263)
(.stop 191 t18316 t18263))
(.left false 875000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18314 t18268)
(.stop 159 t18314 t18269))
(.right true 163750000000000000000000000
(.stop 95 t18315 t18268)
(.stop 159 t18315 t18269))))))))))

theorem tree10_ok : Route.test 92 359 62520131546532 tree10 x1 y0 = true := by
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
(.stop 63 t18326 t18156)
(.stop 63 t18327 t18156))
(.left true 215937500000000000000000000
(.stop 95 t18326 t18158)
(.stop 95 t18327 t18158)))
(.left true 215937500000000000000000000
(.right false 171500000000000000000000000
(.stop 95 t18328 t18156)
(.right false 257250000000000000000000000
(.stop 95 t18328 t18162)
(.stop 95 t18328 t18163)))
(.right false 171500000000000000000000000
(.left true 310859375000000000000000000
(.stop 63 t18329 t18156)
(.stop 63 t18330 t18156))
(.left true 310859375000000000000000000
(.right false 257250000000000000000000000
(.stop 95 t18329 t18162)
(.stop 95 t18329 t18163))
(.stop 95 t18330 t18158)))))
(.left false 125000000000000000000000000
(.right false 514500000000000000000000000
(.left true 215937500000000000000000000
(.stop 95 t18326 t18164)
(.left true 310859375000000000000000000
(.stop 95 t18331 t18164)
(.stop 63 t18332 t18164)))
(.left true 215937500000000000000000000
(.stop 95 t18326 t18165)
(.left true 310859375000000000000000000
(.stop 95 t18331 t18165)
(.stop 63 t18332 t18165))))
(.right false 514500000000000000000000000
(.left true 215937500000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t18333 t18164)
(.right true 105000000000000000000000000
(.stop 95 t18334 t18169)
(.stop 95 t18334 t18167)))
(.left true 310859375000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t18335 t18164)
(.right true 105000000000000000000000000
(.stop 95 t18336 t18169)
(.stop 95 t18336 t18167)))
(.left false 187500000000000000000000000
(.stop 63 t18337 t18164)
(.stop 95 t18338 t18164))))
(.left true 215937500000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t18333 t18165)
(.right true 105000000000000000000000000
(.stop 95 t18334 t18173)
(.stop 95 t18334 t18172)))
(.left true 310859375000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t18335 t18165)
(.right true 105000000000000000000000000
(.stop 95 t18336 t18173)
(.stop 95 t18336 t18172)))
(.left false 187500000000000000000000000
(.stop 95 t18337 t18165)
(.stop 95 t18338 t18165)))))))
(.left true 823437500000000000000000000
(.right false 343000000000000000000000000
(.left false 125000000000000000000000000
(.left true 614609375000000000000000000
(.stop 63 t18339 t18340)
(.stop 47 t18341 t18340))
(.left true 614609375000000000000000000
(.right false 171500000000000000000000000
(.stop 63 t18342 t18156)
(.stop 63 t18342 t18158))
(.stop 47 t18343 t18340)))
(.left false 125000000000000000000000000
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.stop 63 t18339 t18164)
(.stop 47 t18341 t18164))
(.left true 614609375000000000000000000
(.stop 63 t18339 t18165)
(.stop 47 t18341 t18165)))
(.left true 614609375000000000000000000
(.right false 514500000000000000000000000
(.left false 187500000000000000000000000
(.stop 63 t18344 t18164)
(.stop 63 t18345 t18164))
(.left false 187500000000000000000000000
(.stop 63 t18344 t18165)
(.stop 63 t18345 t18165)))
(.right false 514500000000000000000000000
(.stop 47 t18343 t18164)
(.stop 63 t18343 t18165)))))
(.right false 343000000000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t18346 t18340)
(.stop 47 t18347 t18340))
(.left false 125000000000000000000000000
(.stop 63 t18346 t18348)
(.left true 1070234375000000000000000000
(.stop 47 t18349 t18348)
(.stop 31 t18350 t18348))))))
(.left true 443750000000000000000000000
(.right false 343000000000000000000000000
(.left false 375000000000000000000000000
(.right false 171500000000000000000000000
(.left true 215937500000000000000000000
(.stop 95 t18351 t18156)
(.left true 310859375000000000000000000
(.stop 127 t18352 t18156)
(.left false 312500000000000000000000000
(.stop 63 t18353 t18156)
(.stop 63 t18354 t18156))))
(.left true 215937500000000000000000000
(.right false 257250000000000000000000000
(.stop 95 t18351 t18162)
(.right true 105000000000000000000000000
(.stop 95 t18351 t18179)
(.stop 95 t18351 t18178)))
(.left true 310859375000000000000000000
(.right false 257250000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t18355 t18162)
(.stop 95 t18356 t18162))
(.left false 312500000000000000000000000
(.stop 95 t18355 t18163)
(.stop 95 t18356 t18163)))
(.left false 312500000000000000000000000
(.stop 95 t18353 t18158)
(.right false 257250000000000000000000000
(.stop 95 t18354 t18162)
(.stop 95 t18354 t18163))))))
(.right false 171500000000000000000000000
(.left true 215937500000000000000000000
(.stop 95 t18357 t18156)
(.left true 310859375000000000000000000
(.right false 85750000000000000000000000
(.stop 95 t18358 t18181)
(.stop 95 t18358 t18182))
(.left false 437500000000000000000000000
(.stop 95 t18359 t18156)
(.right false 85750000000000000000000000
(.stop 95 t18360 t18181)
(.stop 95 t18360 t18182)))))
(.left true 215937500000000000000000000
(.right false 257250000000000000000000000
(.stop 95 t18357 t18162)
(.right true 105000000000000000000000000
(.stop 95 t18357 t18179)
(.stop 95 t18357 t18178)))
(.left true 310859375000000000000000000
(.right false 257250000000000000000000000
(.right true 105000000000000000000000000
(.stop 127 t18358 t18362)
(.stop 127 t18358 t18361))
(.right true 105000000000000000000000000
(.stop 127 t18358 t18179)
(.left false 437500000000000000000000000
(.stop 95 t18363 t18178)
(.stop 127 t18364 t18178))))
(.right false 257250000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t18359 t18162)
(.left true 372558593750000000000000000
(.stop 95 t18365 t18162)
(.stop 95 t18366 t18162)))
(.left false 437500000000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t18359 t18179)
(.stop 127 t18359 t18178))
(.right true 105000000000000000000000000
(.stop 127 t18360 t18179)
(.left true 372558593750000000000000000
(.stop 95 t18365 t18178)
(.stop 95 t18366 t18178)))))))))
(.left false 375000000000000000000000000
(.right false 514500000000000000000000000
(.left true 215937500000000000000000000
(.right true 105000000000000000000000000
(.stop 159 t18351 t18169)
(.left false 312500000000000000000000000
(.stop 127 t18367 t18167)
(.stop 127 t18368 t18167)))
(.left true 310859375000000000000000000
(.left false 312500000000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t18355 t18169)
(.stop 127 t18355 t18167))
(.right true 105000000000000000000000000
(.stop 95 t18356 t18169)
(.right false 428750000000000000000000000
(.stop 95 t18356 t18185)
(.stop 95 t18356 t18187))))
(.left false 312500000000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t18353 t18169)
(.stop 95 t18353 t18167))
(.right true 105000000000000000000000000
(.stop 95 t18354 t18169)
(.right false 428750000000000000000000000
(.stop 95 t18354 t18185)
(.stop 127 t18354 t18187))))))
(.left true 215937500000000000000000000
(.right true 105000000000000000000000000
(.stop 127 t18351 t18173)
(.left false 312500000000000000000000000
(.stop 95 t18367 t18172)
(.stop 127 t18368 t18172)))
(.left true 310859375000000000000000000
(.left false 312500000000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t18355 t18173)
(.stop 127 t18355 t18172))
(.right true 105000000000000000000000000
(.stop 95 t18356 t18173)
(.stop 127 t18356 t18172)))
(.left false 312500000000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t18353 t18173)
(.stop 127 t18353 t18172))
(.right true 105000000000000000000000000
(.stop 127 t18354 t18173)
(.left true 372558593750000000000000000
(.stop 95 t18369 t18172)
(.stop 95 t18370 t18172)))))))
(.right false 514500000000000000000000000
(.left true 215937500000000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t18357 t18372)
(.stop 127 t18357 t18371))
(.right false 428750000000000000000000000
(.stop 127 t18357 t18185)
(.stop 127 t18357 t18187)))
(.left true 310859375000000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t18358 t18372)
(.left false 437500000000000000000000000
(.stop 95 t18363 t18371)
(.stop 127 t18364 t18371)))
(.right false 428750000000000000000000000
(.left false 437500000000000000000000000
(.stop 127 t18363 t18185)
(.stop 127 t18364 t18185))
(.left false 437500000000000000000000000
(.stop 127 t18363 t18187)
(.stop 127 t18364 t18187))))
(.right true 105000000000000000000000000
(.left false 437500000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t18373 t18169)
(.stop 95 t18374 t18169))
(.right true 61250000000000000000000000
(.stop 95 t18360 t18372)
(.right false 428750000000000000000000000
(.stop 127 t18360 t18375)
(.stop 127 t18360 t18376))))
(.left false 437500000000000000000000000
(.right false 428750000000000000000000000
(.stop 159 t18359 t18185)
(.left true 372558593750000000000000000
(.stop 95 t18373 t18187)
(.stop 95 t18374 t18187)))
(.right false 428750000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t18365 t18185)
(.stop 127 t18366 t18185))
(.left true 372558593750000000000000000
(.stop 127 t18365 t18187)
(.stop 127 t18366 t18187)))))))
(.left true 215937500000000000000000000
(.right true 105000000000000000000000000
(.stop 191 t18357 t18173)
(.left false 437500000000000000000000000
(.stop 127 t18377 t18172)
(.stop 127 t18378 t18172)))
(.left true 310859375000000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t18358 t18190)
(.stop 191 t18358 t18189))
(.left false 437500000000000000000000000
(.left true 258652343750000000000000000
(.stop 95 t18379 t18172)
(.stop 127 t18380 t18172))
(.left true 258652343750000000000000000
(.stop 127 t18381 t18172)
(.stop 127 t18382 t18172))))
(.right true 105000000000000000000000000
(.left false 437500000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t18373 t18173)
(.stop 95 t18374 t18173))
(.right true 61250000000000000000000000
(.stop 95 t18360 t18190)
(.left true 372558593750000000000000000
(.stop 95 t18365 t18189)
(.stop 127 t18366 t18189))))
(.left false 437500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t18373 t18172)
(.stop 191 t18374 t18172))
(.left true 372558593750000000000000000
(.right false 600250000000000000000000000
(.stop 127 t18365 t18383)
(.stop 127 t18365 t18384))
(.right false 600250000000000000000000000
(.stop 127 t18366 t18383)
(.stop 159 t18366 t18384))))))))))
(.left true 823437500000000000000000000
(.right false 343000000000000000000000000
(.left false 375000000000000000000000000
(.left true 614609375000000000000000000
(.right false 171500000000000000000000000
(.stop 95 t18385 t18156)
(.left false 312500000000000000000000000
(.stop 63 t18386 t18158)
(.stop 95 t18387 t18158)))
(.right false 171500000000000000000000000
(.stop 47 t18388 t18156)
(.stop 63 t18388 t18158)))
(.left true 614609375000000000000000000
(.right false 171500000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t18389 t18156)
(.left true 524433593750000000000000000
(.stop 95 t18390 t18156)
(.stop 63 t18391 t18156)))
(.left false 437500000000000000000000000
(.right false 257250000000000000000000000
(.stop 95 t18389 t18162)
(.stop 95 t18389 t18163))
(.right false 257250000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t18390 t18162)
(.stop 63 t18391 t18162))
(.left true 524433593750000000000000000
(.stop 95 t18390 t18163)
(.stop 95 t18391 t18163)))))
(.right false 171500000000000000000000000
(.left false 437500000000000000000000000
(.stop 47 t18392 t18156)
(.stop 63 t18393 t18156))
(.left false 437500000000000000000000000
(.stop 63 t18392 t18158)
(.stop 95 t18393 t18158)))))
(.left false 375000000000000000000000000
(.left true 614609375000000000000000000
(.right false 514500000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t18386 t18164)
(.left true 524433593750000000000000000
(.stop 95 t18394 t18164)
(.stop 63 t18395 t18164)))
(.left false 312500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t18396 t18165)
(.stop 63 t18397 t18165))
(.left true 524433593750000000000000000
(.right true 105000000000000000000000000
(.stop 63 t18394 t18173)
(.stop 95 t18394 t18172))
(.stop 95 t18395 t18165))))
(.right false 514500000000000000000000000
(.left false 312500000000000000000000000
(.stop 47 t18398 t18164)
(.stop 63 t18399 t18164))
(.left false 312500000000000000000000000
(.stop 63 t18398 t18165)
(.stop 63 t18399 t18165))))
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.left false 437500000000000000000000000
(.left true 524433593750000000000000000
(.right true 105000000000000000000000000
(.stop 95 t18400 t18169)
(.stop 127 t18400 t18167))
(.stop 127 t18401 t18164))
(.right true 105000000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t18390 t18169)
(.stop 95 t18391 t18169))
(.left true 524433593750000000000000000
(.right false 428750000000000000000000000
(.stop 95 t18390 t18185)
(.stop 95 t18390 t18187))
(.right false 428750000000000000000000000
(.stop 95 t18391 t18185)
(.stop 95 t18391 t18187)))))
(.left false 437500000000000000000000000
(.stop 95 t18392 t18164)
(.left true 714277343750000000000000000
(.stop 95 t18402 t18164)
(.stop 63 t18403 t18164))))
(.left true 614609375000000000000000000
(.left false 437500000000000000000000000
(.left true 524433593750000000000000000
(.right true 105000000000000000000000000
(.stop 95 t18400 t18173)
(.stop 127 t18400 t18172))
(.right true 105000000000000000000000000
(.stop 95 t18401 t18173)
(.stop 95 t18401 t18172)))
(.right true 105000000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t18390 t18173)
(.stop 95 t18391 t18173))
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.stop 127 t18390 t18383)
(.stop 127 t18390 t18384))
(.right false 600250000000000000000000000
(.stop 95 t18391 t18383)
(.stop 127 t18391 t18384)))))
(.left false 437500000000000000000000000
(.left true 714277343750000000000000000
(.stop 63 t18404 t18165)
(.stop 47 t18405 t18165))
(.left true 714277343750000000000000000
(.stop 127 t18402 t18165)
(.stop 63 t18403 t18165)))))))
(.left false 375000000000000000000000000
(.right false 343000000000000000000000000
(.left true 1070234375000000000000000000
(.stop 47 t18406 t18340)
(.stop 31 t18407 t18340))
(.left true 1070234375000000000000000000
(.stop 63 t18406 t18348)
(.stop 31 t18407 t18348)))
(.right false 343000000000000000000000000
(.left true 1070234375000000000000000000
(.stop 47 t18408 t18340)
(.stop 31 t18409 t18340))
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.stop 47 t18408 t18164)
(.stop 63 t18408 t18165))
(.stop 47 t18409 t18348)))))))
(.left true 2873750000000000000000000000
(.left false 250000000000000000000000000
(.left true 2038437500000000000000000000
(.right false 343000000000000000000000000
(.stop 31 t18410 t18340)
(.stop 31 t18410 t18348))
(.stop 23 t18411 t18412))
(.left true 2038437500000000000000000000
(.left false 375000000000000000000000000
(.stop 31 t18413 t18412)
(.stop 31 t18414 t18412))
(.stop 23 t18415 t18412)))
(.left false 250000000000000000000000000
(.left true 3860937500000000000000000000
(.stop 23 t18416 t18412)
(.stop 15 t18417 t18412))
(.left true 3860937500000000000000000000
(.stop 23 t18418 t18412)
(.stop 15 t18419 t18412)))))
(.left true 1355000000000000000000000000
(.left false 750000000000000000000000000
(.left true 443750000000000000000000000
(.right false 343000000000000000000000000
(.right false 171500000000000000000000000
(.left false 625000000000000000000000000
(.left true 215937500000000000000000000
(.stop 95 t18420 t18156)
(.left true 310859375000000000000000000
(.right false 85750000000000000000000000
(.stop 95 t18421 t18181)
(.stop 127 t18421 t18182))
(.right false 85750000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t18422 t18181)
(.stop 159 t18423 t18181))
(.left false 562500000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t18424 t18182)
(.stop 95 t18425 t18182))
(.left true 372558593750000000000000000
(.stop 95 t18426 t18182)
(.stop 127 t18427 t18182))))))
(.left true 215937500000000000000000000
(.stop 95 t18428 t18156)
(.left true 310859375000000000000000000
(.right false 85750000000000000000000000
(.stop 95 t18429 t18181)
(.stop 191 t18429 t18182))
(.right false 85750000000000000000000000
(.left false 687500000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t18430 t18181)
(.stop 95 t18431 t18181))
(.left true 372558593750000000000000000
(.stop 95 t18432 t18181)
(.stop 127 t18433 t18181)))
(.left false 687500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t18430 t18182)
(.right true 105000000000000000000000000
(.stop 127 t18431 t18435)
(.stop 127 t18431 t18434)))
(.left true 372558593750000000000000000
(.stop 127 t18432 t18182)
(.right true 105000000000000000000000000
(.right false 128625000000000000000000000
(.stop 127 t18433 t18438)
(.stop 127 t18433 t18439))
(.right false 128625000000000000000000000
(.stop 127 t18433 t18436)
(.stop 127 t18433 t18437)))))))))
(.left false 625000000000000000000000000
(.left true 215937500000000000000000000
(.right false 257250000000000000000000000
(.stop 127 t18420 t18162)
(.right true 105000000000000000000000000
(.stop 95 t18420 t18179)
(.stop 95 t18420 t18178)))
(.right false 257250000000000000000000000
(.left true 310859375000000000000000000
(.right true 105000000000000000000000000
(.stop 127 t18421 t18362)
(.stop 159 t18421 t18361))
(.left false 562500000000000000000000000
(.right true 105000000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t18424 t18362)
(.stop 95 t18425 t18362))
(.left true 372558593750000000000000000
(.stop 95 t18424 t18361)
(.stop 95 t18425 t18361)))
(.right true 105000000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t18426 t18362)
(.stop 127 t18427 t18362))
(.left true 372558593750000000000000000
(.stop 127 t18426 t18361)
(.stop 127 t18427 t18361)))))
(.left true 310859375000000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t18421 t18443)
(.stop 127 t18421 t18442))
(.left false 562500000000000000000000000
(.stop 127 t18440 t18178)
(.stop 127 t18441 t18178)))
(.right true 105000000000000000000000000
(.left false 562500000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t18424 t18179)
(.stop 95 t18425 t18179))
(.left true 372558593750000000000000000
(.stop 127 t18426 t18179)
(.stop 159 t18427 t18179)))
(.left false 562500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t18424 t18178)
(.stop 127 t18425 t18178))
(.left true 372558593750000000000000000
(.stop 127 t18426 t18178)
(.stop 159 t18427 t18178)))))))
(.right false 257250000000000000000000000
(.left true 215937500000000000000000000
(.stop 127 t18428 t18162)
(.left true 310859375000000000000000000
(.right true 105000000000000000000000000
(.stop 159 t18429 t18362)
(.stop 191 t18429 t18361))
(.right true 105000000000000000000000000
(.left false 687500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t18430 t18362)
(.right true 61250000000000000000000000
(.stop 127 t18431 t18447)
(.stop 127 t18431 t18446)))
(.left true 372558593750000000000000000
(.stop 127 t18432 t18362)
(.right true 61250000000000000000000000
(.stop 127 t18433 t18447)
(.stop 159 t18433 t18446))))
(.left false 687500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t18430 t18361)
(.right false 214375000000000000000000000
(.stop 127 t18431 t18444)
(.stop 127 t18431 t18445)))
(.right false 214375000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t18432 t18444)
(.stop 127 t18433 t18444))
(.left true 372558593750000000000000000
(.stop 127 t18432 t18445)
(.stop 127 t18433 t18445)))))))
(.left true 215937500000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t18428 t18179)
(.stop 127 t18428 t18178))
(.left true 310859375000000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t18429 t18443)
(.stop 127 t18429 t18442))
(.left false 687500000000000000000000000
(.stop 127 t18448 t18178)
(.stop 127 t18449 t18178)))
(.right true 105000000000000000000000000
(.left false 687500000000000000000000000
(.right true 61250000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t18430 t18443)
(.stop 127 t18431 t18443))
(.left true 372558593750000000000000000
(.stop 127 t18430 t18442)
(.stop 127 t18431 t18442)))
(.right true 61250000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t18432 t18443)
(.stop 127 t18433 t18443))
(.left true 372558593750000000000000000
(.stop 127 t18432 t18442)
(.stop 159 t18433 t18442))))
(.left false 687500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t18430 t18178)
(.right false 300125000000000000000000000
(.stop 127 t18431 t18450)
(.stop 159 t18431 t18451)))
(.left true 372558593750000000000000000
(.stop 159 t18432 t18178)
(.right false 300125000000000000000000000
(.stop 159 t18433 t18450)
(.stop 159 t18433 t18451))))))))))
(.right false 514500000000000000000000000
(.left false 625000000000000000000000000
(.left true 215937500000000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t18420 t18372)
(.stop 127 t18420 t18371))
(.right false 428750000000000000000000000
(.stop 127 t18420 t18185)
(.stop 127 t18420 t18187)))
(.right true 105000000000000000000000000
(.left true 310859375000000000000000000
(.right true 61250000000000000000000000
(.stop 127 t18421 t18372)
(.right false 428750000000000000000000000
(.stop 127 t18421 t18375)
(.stop 127 t18421 t18376)))
(.right true 61250000000000000000000000
(.left false 562500000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t18424 t18372)
(.stop 95 t18425 t18372))
(.left true 372558593750000000000000000
(.stop 95 t18426 t18372)
(.stop 127 t18427 t18372)))
(.left false 562500000000000000000000000
(.right false 428750000000000000000000000
(.stop 159 t18422 t18375)
(.stop 191 t18422 t18376))
(.right false 428750000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t18426 t18375)
(.stop 127 t18427 t18375))
(.left true 372558593750000000000000000
(.stop 127 t18426 t18376)
(.stop 127 t18427 t18376))))))
(.left true 310859375000000000000000000
(.right false 428750000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t18440 t18185)
(.stop 127 t18441 t18185))
(.left false 562500000000000000000000000
(.stop 159 t18440 t18187)
(.stop 159 t18441 t18187)))
(.right false 428750000000000000000000000
(.left false 562500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t18424 t18185)
(.stop 127 t18425 t18185))
(.left true 372558593750000000000000000
(.stop 127 t18426 t18185)
(.stop 191 t18427 t18185)))
(.left false 562500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t18424 t18187)
(.stop 159 t18425 t18187))
(.left true 372558593750000000000000000
(.stop 159 t18426 t18187)
(.right true 131250000000000000000000000
(.stop 159 t18427 t18453)
(.stop 191 t18427 t18452))))))))
(.left true 215937500000000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t18428 t18372)
(.stop 127 t18428 t18371))
(.right false 428750000000000000000000000
(.stop 127 t18428 t18185)
(.stop 127 t18428 t18187)))
(.right true 105000000000000000000000000
(.left true 310859375000000000000000000
(.right true 61250000000000000000000000
(.stop 127 t18429 t18372)
(.right false 428750000000000000000000000
(.stop 127 t18429 t18375)
(.stop 127 t18429 t18376)))
(.right true 61250000000000000000000000
(.left false 687500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t18430 t18372)
(.right false 428750000000000000000000000
(.stop 127 t18431 t18456)
(.stop 127 t18431 t18457)))
(.left true 372558593750000000000000000
(.stop 127 t18432 t18372)
(.right false 428750000000000000000000000
(.stop 127 t18433 t18456)
(.stop 159 t18433 t18457))))
(.right false 428750000000000000000000000
(.left false 687500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t18430 t18375)
(.stop 127 t18431 t18375))
(.left true 372558593750000000000000000
(.stop 127 t18432 t18375)
(.stop 159 t18433 t18375)))
(.left false 687500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t18430 t18376)
(.stop 159 t18431 t18376))
(.left true 372558593750000000000000000
(.stop 127 t18432 t18376)
(.stop 159 t18433 t18376))))))
(.left true 310859375000000000000000000
(.right false 428750000000000000000000000
(.right true 131250000000000000000000000
(.stop 159 t18429 t18455)
(.stop 159 t18429 t18454))
(.right true 131250000000000000000000000
(.stop 159 t18429 t18453)
(.stop 191 t18429 t18452)))
(.right false 428750000000000000000000000
(.left true 372558593750000000000000000
(.left false 687500000000000000000000000
(.stop 159 t18430 t18185)
(.stop 159 t18432 t18185))
(.left false 687500000000000000000000000
(.right true 131250000000000000000000000
(.stop 159 t18431 t18455)
(.stop 191 t18431 t18454))
(.right true 131250000000000000000000000
(.stop 191 t18433 t18455)
(.stop 191 t18433 t18454))))
(.left true 372558593750000000000000000
(.left false 687500000000000000000000000
(.stop 159 t18430 t18187)
(.stop 191 t18432 t18187))
(.left false 687500000000000000000000000
(.right true 131250000000000000000000000
(.stop 159 t18431 t18453)
(.stop 255 t18431 t18452))
(.right true 131250000000000000000000000
(.stop 191 t18433 t18453)
(.stop 255 t18433 t18452)))))))))
(.left false 625000000000000000000000000
(.left true 215937500000000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t18420 t18190)
(.stop 127 t18420 t18189))
(.right true 131250000000000000000000000
(.stop 127 t18420 t18192)
(.stop 159 t18420 t18191)))
(.right true 105000000000000000000000000
(.left true 310859375000000000000000000
(.right true 61250000000000000000000000
(.stop 127 t18421 t18190)
(.stop 159 t18421 t18189))
(.right true 61250000000000000000000000
(.left false 562500000000000000000000000
(.stop 159 t18422 t18190)
(.left true 372558593750000000000000000
(.stop 95 t18426 t18190)
(.stop 127 t18427 t18190)))
(.left false 562500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t18424 t18189)
(.stop 127 t18425 t18189))
(.left true 372558593750000000000000000
(.stop 127 t18426 t18189)
(.stop 191 t18427 t18189)))))
(.left true 310859375000000000000000000
(.right true 131250000000000000000000000
(.left false 562500000000000000000000000
(.stop 159 t18440 t18192)
(.stop 191 t18441 t18192))
(.left false 562500000000000000000000000
(.left true 258652343750000000000000000
(.stop 127 t18458 t18191)
(.stop 127 t18459 t18191))
(.right false 600250000000000000000000000
(.stop 159 t18441 t18460)
(.stop 159 t18441 t18461))))
(.left false 562500000000000000000000000
(.left true 372558593750000000000000000
(.right false 600250000000000000000000000
(.stop 127 t18424 t18383)
(.stop 159 t18424 t18384))
(.right false 600250000000000000000000000
(.right true 131250000000000000000000000
(.stop 159 t18425 t18462)
(.stop 159 t18425 t18460))
(.right true 131250000000000000000000000
(.stop 159 t18425 t18463)
(.stop 191 t18425 t18461))))
(.left true 372558593750000000000000000
(.right true 131250000000000000000000000
(.stop 191 t18426 t18192)
(.stop 255 t18426 t18191))
(.right false 600250000000000000000000000
(.right true 131250000000000000000000000
(.stop 159 t18427 t18462)
(.stop 191 t18427 t18460))
(.right true 131250000000000000000000000
(.stop 159 t18427 t18463)
(.stop 255 t18427 t18461))))))))
(.left true 215937500000000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t18428 t18190)
(.stop 127 t18428 t18189))
(.right true 131250000000000000000000000
(.stop 127 t18428 t18192)
(.stop 127 t18428 t18191)))
(.right true 105000000000000000000000000
(.left true 310859375000000000000000000
(.right true 61250000000000000000000000
(.stop 127 t18429 t18190)
(.stop 159 t18429 t18189))
(.right true 61250000000000000000000000
(.left false 687500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t18430 t18190)
(.stop 159 t18431 t18190))
(.left true 372558593750000000000000000
(.stop 127 t18432 t18190)
(.right true 32812500000000000000000000
(.stop 127 t18433 t18467)
(.stop 127 t18433 t18466))))
(.left false 687500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t18430 t18189)
(.right false 600250000000000000000000000
(.stop 159 t18431 t18464)
(.stop 159 t18431 t18465)))
(.left true 372558593750000000000000000
(.stop 159 t18432 t18189)
(.right false 600250000000000000000000000
(.stop 159 t18433 t18464)
(.stop 159 t18433 t18465))))))
(.left true 310859375000000000000000000
(.right true 131250000000000000000000000
(.right false 600250000000000000000000000
(.stop 159 t18429 t18462)
(.stop 159 t18429 t18463))
(.right false 600250000000000000000000000
(.stop 191 t18429 t18460)
(.stop 191 t18429 t18461)))
(.left true 372558593750000000000000000
(.right true 131250000000000000000000000
(.left false 687500000000000000000000000
(.stop 191 t18430 t18192)
(.stop 191 t18432 t18192))
(.left false 687500000000000000000000000
(.stop 255 t18430 t18191)
(.stop 255 t18432 t18191)))
(.left false 687500000000000000000000000
(.right true 131250000000000000000000000
(.right false 600250000000000000000000000
(.stop 191 t18431 t18462)
(.stop 191 t18431 t18463))
(.right false 600250000000000000000000000
(.stop 255 t18431 t18460)
(.stop 255 t18431 t18461)))
(.right true 131250000000000000000000000
(.right false 600250000000000000000000000
(.stop 191 t18433 t18462)
(.stop 191 t18433 t18463))
(.right false 600250000000000000000000000
(.stop 255 t18433 t18460)
(.stop 255 t18433 t18461)))))))))))
(.left true 823437500000000000000000000
(.right false 343000000000000000000000000
(.left false 625000000000000000000000000
(.left true 614609375000000000000000000
(.right false 171500000000000000000000000
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t18468 t18156)
(.stop 95 t18469 t18156))
(.right false 85750000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t18470 t18181)
(.stop 95 t18471 t18181))
(.left true 524433593750000000000000000
(.stop 127 t18470 t18182)
(.stop 95 t18471 t18182))))
(.right false 257250000000000000000000000
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t18468 t18162)
(.stop 95 t18469 t18162))
(.left true 524433593750000000000000000
(.right true 105000000000000000000000000
(.stop 127 t18470 t18362)
(.stop 127 t18470 t18361))
(.right true 105000000000000000000000000
(.stop 95 t18471 t18362)
(.stop 127 t18471 t18361))))
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.right true 105000000000000000000000000
(.stop 95 t18468 t18179)
(.stop 127 t18468 t18178))
(.stop 255 t18469 t18163))
(.left true 524433593750000000000000000
(.right true 105000000000000000000000000
(.stop 159 t18470 t18179)
(.stop 191 t18470 t18178))
(.right true 105000000000000000000000000
(.stop 127 t18471 t18179)
(.stop 127 t18471 t18178))))))
(.right false 171500000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t18472 t18156)
(.left true 714277343750000000000000000
(.stop 95 t18473 t18156)
(.stop 63 t18474 t18156)))
(.left false 562500000000000000000000000
(.left true 714277343750000000000000000
(.stop 127 t18475 t18158)
(.stop 63 t18476 t18158))
(.left true 714277343750000000000000000
(.right false 257250000000000000000000000
(.stop 95 t18473 t18162)
(.stop 95 t18473 t18163))
(.stop 63 t18474 t18158)))))
(.right false 171500000000000000000000000
(.left true 614609375000000000000000000
(.left false 687500000000000000000000000
(.right false 85750000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t18477 t18181)
(.stop 95 t18478 t18181))
(.left true 524433593750000000000000000
(.right false 128625000000000000000000000
(.stop 127 t18477 t18479)
(.stop 159 t18477 t18480))
(.right false 128625000000000000000000000
(.stop 127 t18478 t18479)
(.stop 127 t18478 t18480))))
(.right false 85750000000000000000000000
(.left true 524433593750000000000000000
(.right false 42875000000000000000000000
(.stop 127 t18481 t18482)
(.left true 482905273437500000000000000
(.stop 127 t18483 t18484)
(.stop 127 t18485 t18484)))
(.left true 568334960937500000000000000
(.left false 718750000000000000000000000
(.stop 95 t18486 t18181)
(.stop 95 t18487 t18181))
(.stop 127 t18488 t18181)))
(.left true 524433593750000000000000000
(.right true 105000000000000000000000000
(.right false 128625000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t18483 t18438)
(.stop 127 t18485 t18438))
(.left true 482905273437500000000000000
(.stop 127 t18483 t18439)
(.stop 127 t18485 t18439)))
(.right false 128625000000000000000000000
(.stop 191 t18481 t18436)
(.left true 482905273437500000000000000
(.stop 127 t18483 t18437)
(.stop 127 t18485 t18437))))
(.right false 128625000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t18489 t18479)
(.stop 127 t18488 t18479))
(.right true 105000000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t18489 t18439)
(.stop 127 t18488 t18439))
(.left true 568334960937500000000000000
(.stop 127 t18489 t18437)
(.stop 127 t18488 t18437)))))))
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.right false 85750000000000000000000000
(.stop 95 t18490 t18181)
(.stop 95 t18490 t18182))
(.stop 63 t18491 t18156))
(.left true 714277343750000000000000000
(.right false 85750000000000000000000000
(.stop 95 t18492 t18181)
(.left true 663256835937500000000000000
(.stop 127 t18493 t18182)
(.stop 95 t18494 t18182)))
(.stop 95 t18495 t18156))))
(.left true 614609375000000000000000000
(.right false 257250000000000000000000000
(.left false 687500000000000000000000000
(.left true 524433593750000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 127 t18477 t18447)
(.stop 127 t18477 t18446))
(.right false 214375000000000000000000000
(.stop 127 t18477 t18444)
(.stop 159 t18477 t18445)))
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t18478 t18447)
(.stop 127 t18478 t18446))
(.right false 214375000000000000000000000
(.stop 127 t18478 t18444)
(.stop 127 t18478 t18445))))
(.left true 524433593750000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t18483 t18447)
(.stop 127 t18485 t18447))
(.right false 214375000000000000000000000
(.stop 159 t18481 t18496)
(.stop 191 t18481 t18497)))
(.right false 214375000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t18483 t18444)
(.stop 127 t18485 t18444))
(.left true 482905273437500000000000000
(.stop 127 t18483 t18445)
(.stop 159 t18485 t18445))))
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t18489 t18447)
(.stop 127 t18488 t18447))
(.left true 568334960937500000000000000
(.left false 718750000000000000000000000
(.stop 127 t18486 t18446)
(.stop 127 t18487 t18446))
(.stop 127 t18488 t18446)))
(.right false 214375000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t18489 t18444)
(.stop 127 t18488 t18444))
(.left true 568334960937500000000000000
(.stop 159 t18489 t18445)
(.stop 127 t18488 t18445))))))
(.right true 105000000000000000000000000
(.left false 687500000000000000000000000
(.left true 524433593750000000000000000
(.right true 61250000000000000000000000
(.stop 127 t18477 t18443)
(.stop 159 t18477 t18442))
(.right true 61250000000000000000000000
(.stop 127 t18478 t18443)
(.stop 159 t18478 t18442)))
(.left true 524433593750000000000000000
(.right true 61250000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t18483 t18443)
(.stop 127 t18485 t18443))
(.left true 482905273437500000000000000
(.stop 159 t18483 t18442)
(.stop 191 t18485 t18442)))
(.right true 61250000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t18489 t18443)
(.stop 127 t18488 t18443))
(.left true 568334960937500000000000000
(.stop 159 t18489 t18442)
(.stop 127 t18488 t18442)))))
(.left false 687500000000000000000000000
(.left true 524433593750000000000000000
(.right false 300125000000000000000000000
(.stop 159 t18477 t18450)
(.stop 255 t18477 t18451))
(.left true 568334960937500000000000000
(.stop 159 t18498 t18178)
(.stop 127 t18499 t18178)))
(.left true 524433593750000000000000000
(.right false 300125000000000000000000000
(.left true 482905273437500000000000000
(.stop 159 t18483 t18450)
(.stop 159 t18485 t18450))
(.left true 482905273437500000000000000
(.stop 159 t18483 t18451)
(.stop 191 t18485 t18451)))
(.right false 300125000000000000000000000
(.left true 568334960937500000000000000
(.stop 159 t18489 t18450)
(.stop 159 t18488 t18450))
(.left true 568334960937500000000000000
(.stop 159 t18489 t18451)
(.stop 159 t18488 t18451)))))))
(.right false 257250000000000000000000000
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.stop 95 t18490 t18362)
(.stop 95 t18490 t18361))
(.stop 63 t18491 t18162))
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t18493 t18362)
(.stop 95 t18494 t18362))
(.right false 214375000000000000000000000
(.stop 127 t18492 t18444)
(.stop 127 t18492 t18445)))
(.stop 95 t18495 t18162)))
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.stop 95 t18490 t18179)
(.stop 127 t18490 t18178))
(.stop 63 t18491 t18163))
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 127 t18492 t18443)
(.stop 127 t18492 t18442))
(.left true 663256835937500000000000000
(.stop 127 t18493 t18178)
(.stop 95 t18494 t18178)))
(.stop 95 t18495 t18163)))))))
(.left false 625000000000000000000000000
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.right true 105000000000000000000000000
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.right false 428750000000000000000000000
(.stop 95 t18468 t18504)
(.stop 127 t18468 t18505))
(.right false 428750000000000000000000000
(.stop 95 t18469 t18504)
(.stop 95 t18469 t18505)))
(.left true 524433593750000000000000000
(.right true 61250000000000000000000000
(.stop 127 t18470 t18372)
(.right false 428750000000000000000000000
(.stop 127 t18470 t18375)
(.stop 127 t18470 t18376)))
(.right false 428750000000000000000000000
(.stop 159 t18471 t18504)
(.right true 61250000000000000000000000
(.stop 95 t18471 t18457)
(.stop 127 t18471 t18376)))))
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.right false 428750000000000000000000000
(.stop 127 t18468 t18185)
(.stop 159 t18468 t18187))
(.right false 428750000000000000000000000
(.stop 127 t18469 t18185)
(.stop 127 t18469 t18187)))
(.left true 524433593750000000000000000
(.right false 428750000000000000000000000
(.left true 482905273437500000000000000
(.stop 159 t18500 t18185)
(.stop 159 t18501 t18185))
(.right true 131250000000000000000000000
(.stop 191 t18470 t18453)
(.stop 255 t18470 t18452)))
(.right false 428750000000000000000000000
(.stop 255 t18471 t18185)
(.left true 568334960937500000000000000
(.stop 159 t18502 t18187)
(.stop 127 t18503 t18187))))))
(.left false 562500000000000000000000000
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.stop 95 t18475 t18169)
(.stop 127 t18475 t18167))
(.stop 63 t18476 t18164))
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.stop 159 t18473 t18169)
(.right false 428750000000000000000000000
(.stop 95 t18473 t18185)
(.stop 127 t18473 t18187)))
(.stop 95 t18474 t18164))))
(.left true 614609375000000000000000000
(.right true 105000000000000000000000000
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.right true 61250000000000000000000000
(.stop 95 t18468 t18190)
(.stop 127 t18468 t18189))
(.right true 61250000000000000000000000
(.stop 95 t18469 t18190)
(.stop 127 t18469 t18189)))
(.left true 524433593750000000000000000
(.right true 61250000000000000000000000
(.stop 127 t18470 t18190)
(.right false 600250000000000000000000000
(.stop 127 t18470 t18464)
(.stop 127 t18470 t18465)))
(.right true 61250000000000000000000000
(.stop 95 t18471 t18190)
(.right false 600250000000000000000000000
(.stop 127 t18471 t18464)
(.stop 127 t18471 t18465)))))
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.left true 482905273437500000000000000
(.stop 159 t18506 t18383)
(.stop 127 t18507 t18383))
(.left true 482905273437500000000000000
(.stop 159 t18506 t18384)
(.stop 159 t18507 t18384)))
(.right false 600250000000000000000000000
(.stop 159 t18469 t18383)
(.stop 191 t18469 t18384)))
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.right true 131250000000000000000000000
(.stop 191 t18470 t18462)
(.left true 482905273437500000000000000
(.stop 159 t18500 t18460)
(.stop 159 t18501 t18460)))
(.right true 131250000000000000000000000
(.stop 255 t18470 t18463)
(.left true 482905273437500000000000000
(.stop 191 t18500 t18461)
(.stop 191 t18501 t18461))))
(.right false 600250000000000000000000000
(.left true 568334960937500000000000000
(.stop 191 t18502 t18383)
(.stop 159 t18503 t18383))
(.left true 568334960937500000000000000
(.stop 191 t18502 t18384)
(.stop 159 t18503 t18384))))))
(.left false 562500000000000000000000000
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.stop 95 t18475 t18173)
(.stop 127 t18475 t18172))
(.stop 63 t18476 t18165))
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t18473 t18190)
(.stop 95 t18473 t18189))
(.right false 600250000000000000000000000
(.stop 127 t18473 t18383)
(.stop 127 t18473 t18384)))
(.stop 95 t18474 t18165)))))
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.right true 105000000000000000000000000
(.left false 687500000000000000000000000
(.left true 524433593750000000000000000
(.right true 61250000000000000000000000
(.right false 428750000000000000000000000
(.stop 127 t18477 t18456)
(.stop 127 t18477 t18457))
(.right false 428750000000000000000000000
(.stop 159 t18477 t18375)
(.stop 159 t18477 t18376)))
(.right true 61250000000000000000000000
(.right false 428750000000000000000000000
(.stop 127 t18478 t18456)
(.stop 127 t18478 t18457))
(.right false 428750000000000000000000000
(.stop 159 t18478 t18375)
(.stop 159 t18478 t18376))))
(.right true 61250000000000000000000000
(.left true 524433593750000000000000000
(.right false 428750000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t18483 t18456)
(.stop 159 t18485 t18456))
(.left true 482905273437500000000000000
(.stop 159 t18483 t18457)
(.stop 159 t18485 t18457)))
(.right false 428750000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t18489 t18456)
(.stop 127 t18488 t18456))
(.left true 568334960937500000000000000
(.stop 159 t18489 t18457)
(.stop 127 t18488 t18457))))
(.left true 524433593750000000000000000
(.right false 428750000000000000000000000
(.left true 482905273437500000000000000
(.stop 159 t18483 t18375)
(.stop 159 t18485 t18375))
(.left true 482905273437500000000000000
(.stop 159 t18483 t18376)
(.stop 159 t18485 t18376)))
(.right false 428750000000000000000000000
(.left true 568334960937500000000000000
(.stop 159 t18489 t18375)
(.stop 159 t18488 t18375))
(.left true 568334960937500000000000000
(.stop 159 t18489 t18376)
(.stop 159 t18488 t18376))))))
(.right false 428750000000000000000000000
(.left false 687500000000000000000000000
(.left true 524433593750000000000000000
(.right true 131250000000000000000000000
(.left true 482905273437500000000000000
(.stop 159 t18508 t18455)
(.stop 159 t18509 t18455))
(.left true 482905273437500000000000000
(.stop 159 t18508 t18454)
(.stop 191 t18509 t18454)))
(.left true 568334960937500000000000000
(.stop 191 t18498 t18185)
(.stop 159 t18499 t18185)))
(.left true 524433593750000000000000000
(.right true 131250000000000000000000000
(.left true 482905273437500000000000000
(.stop 191 t18483 t18455)
(.stop 255 t18485 t18455))
(.left true 482905273437500000000000000
(.stop 191 t18483 t18454)
(.stop 255 t18485 t18454)))
(.left true 568334960937500000000000000
(.right true 131250000000000000000000000
(.stop 191 t18489 t18455)
(.stop 191 t18489 t18454))
(.left false 718750000000000000000000000
(.stop 159 t18510 t18185)
(.stop 191 t18511 t18185)))))
(.left true 524433593750000000000000000
(.left false 687500000000000000000000000
(.right true 131250000000000000000000000
(.left true 482905273437500000000000000
(.stop 159 t18508 t18453)
(.stop 159 t18509 t18453))
(.left true 482905273437500000000000000
(.stop 191 t18508 t18452)
(.stop 191 t18509 t18452)))
(.right true 131250000000000000000000000
(.left true 482905273437500000000000000
(.stop 191 t18483 t18453)
(.stop 191 t18485 t18453))
(.left true 482905273437500000000000000
(.stop 191 t18483 t18452)
(.stop 255 t18485 t18452))))
(.left false 687500000000000000000000000
(.left true 568334960937500000000000000
(.right true 131250000000000000000000000
(.stop 159 t18498 t18453)
(.stop 191 t18498 t18452))
(.stop 191 t18499 t18187))
(.right true 131250000000000000000000000
(.left true 568334960937500000000000000
(.stop 191 t18489 t18453)
(.stop 191 t18488 t18453))
(.left true 568334960937500000000000000
(.stop 255 t18489 t18452)
(.stop 191 t18488 t18452)))))))
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.right false 428750000000000000000000000
(.stop 127 t18490 t18504)
(.stop 159 t18490 t18505))
(.right false 428750000000000000000000000
(.stop 159 t18490 t18185)
(.stop 159 t18490 t18187)))
(.right true 105000000000000000000000000
(.stop 95 t18491 t18169)
(.stop 95 t18491 t18167)))
(.right true 105000000000000000000000000
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.right false 428750000000000000000000000
(.stop 127 t18492 t18456)
(.stop 127 t18492 t18457))
(.right false 428750000000000000000000000
(.stop 127 t18492 t18375)
(.stop 127 t18492 t18376)))
(.stop 127 t18495 t18169))
(.left true 714277343750000000000000000
(.right false 428750000000000000000000000
(.left true 663256835937500000000000000
(.stop 159 t18493 t18185)
(.stop 127 t18494 t18185))
(.left true 663256835937500000000000000
(.stop 159 t18493 t18187)
(.stop 127 t18494 t18187)))
(.stop 159 t18495 t18167)))))
(.left true 614609375000000000000000000
(.right true 105000000000000000000000000
(.left false 687500000000000000000000000
(.left true 524433593750000000000000000
(.right true 61250000000000000000000000
(.right false 600250000000000000000000000
(.stop 127 t18477 t18512)
(.stop 127 t18477 t18513))
(.right false 600250000000000000000000000
(.stop 159 t18477 t18464)
(.stop 159 t18477 t18465)))
(.right true 61250000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t18498 t18190)
(.stop 127 t18499 t18190))
(.right false 600250000000000000000000000
(.stop 159 t18478 t18464)
(.stop 159 t18478 t18465))))
(.right true 61250000000000000000000000
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.left true 482905273437500000000000000
(.stop 159 t18483 t18512)
(.stop 159 t18485 t18512))
(.right true 32812500000000000000000000
(.stop 159 t18481 t18515)
(.stop 159 t18481 t18514)))
(.left true 568334960937500000000000000
(.right false 600250000000000000000000000
(.stop 159 t18489 t18512)
(.stop 159 t18489 t18513))
(.right false 600250000000000000000000000
(.stop 127 t18488 t18512)
(.stop 127 t18488 t18513))))
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.left true 482905273437500000000000000
(.stop 159 t18483 t18464)
(.stop 159 t18485 t18464))
(.left true 482905273437500000000000000
(.stop 159 t18483 t18465)
(.stop 159 t18485 t18465)))
(.right false 600250000000000000000000000
(.left true 568334960937500000000000000
(.stop 159 t18489 t18464)
(.stop 159 t18488 t18464))
(.left true 568334960937500000000000000
(.stop 159 t18489 t18465)
(.stop 159 t18488 t18465))))))
(.left true 524433593750000000000000000
(.left false 687500000000000000000000000
(.right false 600250000000000000000000000
(.right true 131250000000000000000000000
(.left true 482905273437500000000000000
(.stop 159 t18508 t18462)
(.stop 159 t18509 t18462))
(.left true 482905273437500000000000000
(.stop 191 t18508 t18460)
(.stop 191 t18509 t18460)))
(.right true 131250000000000000000000000
(.left true 482905273437500000000000000
(.stop 159 t18508 t18463)
(.stop 191 t18509 t18463))
(.left true 482905273437500000000000000
(.stop 191 t18508 t18461)
(.stop 191 t18509 t18461))))
(.right true 131250000000000000000000000
(.right false 600250000000000000000000000
(.left true 482905273437500000000000000
(.stop 191 t18483 t18462)
(.stop 191 t18485 t18462))
(.left true 482905273437500000000000000
(.stop 191 t18483 t18463)
(.stop 191 t18485 t18463)))
(.right false 600250000000000000000000000
(.left true 482905273437500000000000000
(.stop 255 t18483 t18460)
(.stop 255 t18485 t18460))
(.left true 482905273437500000000000000
(.stop 255 t18483 t18461)
(.stop 255 t18485 t18461)))))
(.left false 687500000000000000000000000
(.right false 600250000000000000000000000
(.right true 131250000000000000000000000
(.stop 319 t18478 t18462)
(.left true 568334960937500000000000000
(.stop 191 t18498 t18460)
(.stop 159 t18499 t18460)))
(.right true 131250000000000000000000000
(.stop 319 t18478 t18463)
(.left true 568334960937500000000000000
(.stop 191 t18498 t18461)
(.stop 191 t18499 t18461))))
(.right false 600250000000000000000000000
(.right true 131250000000000000000000000
(.left true 568334960937500000000000000
(.stop 191 t18489 t18462)
(.stop 191 t18488 t18462))
(.left true 568334960937500000000000000
(.stop 255 t18489 t18460)
(.stop 191 t18488 t18460)))
(.right true 131250000000000000000000000
(.left true 568334960937500000000000000
(.stop 191 t18489 t18463)
(.stop 191 t18488 t18463))
(.left true 568334960937500000000000000
(.stop 255 t18489 t18461)
(.stop 191 t18488 t18461)))))))
(.right true 105000000000000000000000000
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.stop 95 t18490 t18190)
(.stop 159 t18490 t18189))
(.stop 95 t18491 t18173))
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t18493 t18190)
(.stop 95 t18494 t18190))
(.right false 600250000000000000000000000
(.stop 159 t18492 t18464)
(.stop 159 t18492 t18465)))
(.stop 127 t18495 t18173)))
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t18516 t18383)
(.stop 95 t18517 t18383))
(.left true 663256835937500000000000000
(.stop 159 t18516 t18384)
(.stop 95 t18517 t18384)))
(.stop 95 t18491 t18172))
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.left true 663256835937500000000000000
(.stop 191 t18493 t18383)
(.stop 127 t18494 t18383))
(.left true 663256835937500000000000000
(.stop 255 t18493 t18384)
(.stop 127 t18494 t18384)))
(.stop 127 t18495 t18172))))))))
(.left false 625000000000000000000000000
(.right false 343000000000000000000000000
(.left true 1070234375000000000000000000
(.right false 171500000000000000000000000
(.stop 63 t18518 t18156)
(.stop 63 t18518 t18158))
(.stop 47 t18519 t18340))
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.left false 562500000000000000000000000
(.stop 47 t18520 t18164)
(.stop 63 t18521 t18164))
(.left false 562500000000000000000000000
(.stop 47 t18520 t18165)
(.stop 63 t18521 t18165)))
(.stop 47 t18519 t18348)))
(.right false 343000000000000000000000000
(.left true 1070234375000000000000000000
(.right false 171500000000000000000000000
(.left false 687500000000000000000000000
(.stop 63 t18522 t18156)
(.stop 63 t18523 t18156))
(.left false 687500000000000000000000000
(.stop 63 t18522 t18158)
(.stop 95 t18523 t18158)))
(.stop 47 t18524 t18340))
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.left false 687500000000000000000000000
(.stop 63 t18522 t18164)
(.stop 127 t18523 t18164))
(.left false 687500000000000000000000000
(.stop 63 t18522 t18165)
(.left true 942089843750000000000000000
(.stop 63 t18525 t18165)
(.stop 47 t18526 t18165))))
(.stop 63 t18524 t18348))))))
(.left true 443750000000000000000000000
(.right false 343000000000000000000000000
(.right false 171500000000000000000000000
(.left false 875000000000000000000000000
(.left true 215937500000000000000000000
(.stop 127 t18527 t18156)
(.right false 85750000000000000000000000
(.left true 310859375000000000000000000
(.stop 95 t18528 t18181)
(.left false 812500000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t18529 t18181)
(.right false 42875000000000000000000000
(.stop 127 t18530 t18482)
(.stop 127 t18530 t18484)))
(.left true 372558593750000000000000000
(.stop 95 t18531 t18181)
(.right false 42875000000000000000000000
(.stop 127 t18532 t18482)
(.stop 127 t18532 t18484)))))
(.left true 310859375000000000000000000
(.right true 105000000000000000000000000
(.stop 127 t18528 t18435)
(.stop 127 t18528 t18434))
(.left false 812500000000000000000000000
(.left true 372558593750000000000000000
(.stop 159 t18529 t18182)
(.right true 105000000000000000000000000
(.right false 128625000000000000000000000
(.stop 127 t18530 t18438)
(.right true 61250000000000000000000000
(.stop 127 t18530 t18534)
(.stop 127 t18530 t18533)))
(.right false 128625000000000000000000000
(.stop 127 t18530 t18436)
(.stop 127 t18530 t18437))))
(.right true 105000000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t18531 t18435)
(.right false 128625000000000000000000000
(.stop 127 t18532 t18438)
(.right true 61250000000000000000000000
(.stop 127 t18532 t18534)
(.stop 127 t18532 t18533))))
(.right false 128625000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t18531 t18436)
(.stop 127 t18532 t18436))
(.left true 372558593750000000000000000
(.stop 95 t18531 t18437)
(.stop 127 t18532 t18437))))))))
(.left true 215937500000000000000000000
(.stop 95 t18535 t18156)
(.right false 85750000000000000000000000
(.left true 310859375000000000000000000
(.stop 95 t18536 t18181)
(.left false 937500000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t18537 t18181)
(.right false 42875000000000000000000000
(.stop 127 t18538 t18482)
(.stop 127 t18538 t18484)))
(.left true 372558593750000000000000000
(.stop 95 t18539 t18181)
(.right false 42875000000000000000000000
(.stop 127 t18540 t18482)
(.stop 127 t18540 t18484)))))
(.left true 310859375000000000000000000
(.right true 105000000000000000000000000
(.stop 127 t18536 t18435)
(.stop 127 t18536 t18434))
(.left false 937500000000000000000000000
(.right true 105000000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t18537 t18435)
(.right false 128625000000000000000000000
(.stop 159 t18538 t18438)
(.right true 61250000000000000000000000
(.stop 127 t18538 t18534)
(.stop 127 t18538 t18533))))
(.right false 128625000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t18537 t18436)
(.stop 127 t18538 t18436))
(.left true 372558593750000000000000000
(.stop 95 t18537 t18437)
(.stop 127 t18538 t18437))))
(.right true 105000000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t18539 t18435)
(.right false 128625000000000000000000000
(.stop 127 t18540 t18438)
(.stop 191 t18540 t18439)))
(.right false 128625000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t18539 t18436)
(.stop 127 t18540 t18436))
(.stop 159 t18541 t18437))))))))
(.left false 875000000000000000000000000
(.right false 257250000000000000000000000
(.left true 215937500000000000000000000
(.stop 127 t18527 t18162)
(.left true 310859375000000000000000000
(.right true 105000000000000000000000000
(.stop 191 t18528 t18362)
(.stop 159 t18528 t18361))
(.right true 105000000000000000000000000
(.left false 812500000000000000000000000
(.left true 372558593750000000000000000
(.stop 159 t18529 t18362)
(.right true 61250000000000000000000000
(.left false 781250000000000000000000000
(.stop 127 t18542 t18447)
(.stop 127 t18543 t18447))
(.right false 214375000000000000000000000
(.stop 127 t18530 t18496)
(.stop 127 t18530 t18497))))
(.right true 61250000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t18531 t18447)
(.left false 843750000000000000000000000
(.stop 127 t18544 t18447)
(.stop 127 t18545 t18447)))
(.left true 372558593750000000000000000
(.stop 127 t18531 t18446)
(.right false 214375000000000000000000000
(.stop 127 t18532 t18496)
(.stop 127 t18532 t18497)))))
(.left false 812500000000000000000000000
(.right false 214375000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t18529 t18444)
(.stop 127 t18530 t18444))
(.left true 372558593750000000000000000
(.stop 127 t18529 t18445)
(.stop 159 t18530 t18445)))
(.right false 214375000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t18531 t18444)
(.stop 127 t18532 t18444))
(.left true 372558593750000000000000000
(.stop 127 t18531 t18445)
(.stop 159 t18532 t18445)))))))
(.left true 215937500000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t18527 t18179)
(.stop 95 t18527 t18178))
(.right true 105000000000000000000000000
(.left true 310859375000000000000000000
(.right true 61250000000000000000000000
(.stop 127 t18528 t18443)
(.stop 127 t18528 t18442))
(.right true 61250000000000000000000000
(.left false 812500000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t18529 t18443)
(.left true 406967773437500000000000000
(.stop 127 t18546 t18443)
(.stop 127 t18547 t18443)))
(.left true 372558593750000000000000000
(.stop 127 t18531 t18443)
(.right true 32812500000000000000000000
(.stop 127 t18532 t18549)
(.stop 127 t18532 t18548))))
(.left false 812500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t18529 t18442)
(.stop 159 t18530 t18442))
(.left true 372558593750000000000000000
(.stop 127 t18531 t18442)
(.stop 191 t18532 t18442)))))
(.left true 310859375000000000000000000
(.stop 159 t18528 t18178)
(.left false 812500000000000000000000000
(.left true 372558593750000000000000000
(.stop 159 t18529 t18178)
(.right false 300125000000000000000000000
(.stop 159 t18530 t18450)
(.stop 191 t18530 t18451)))
(.left true 372558593750000000000000000
(.stop 159 t18531 t18178)
(.right false 300125000000000000000000000
(.stop 159 t18532 t18450)
(.stop 159 t18532 t18451))))))))
(.right false 257250000000000000000000000
(.left true 215937500000000000000000000
(.stop 127 t18535 t18162)
(.right true 105000000000000000000000000
(.left true 310859375000000000000000000
(.stop 159 t18536 t18362)
(.left false 937500000000000000000000000
(.right true 61250000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t18537 t18447)
(.left false 906250000000000000000000000
(.stop 127 t18550 t18447)
(.stop 127 t18551 t18447)))
(.left true 372558593750000000000000000
(.stop 127 t18537 t18446)
(.right false 214375000000000000000000000
(.stop 127 t18538 t18496)
(.stop 127 t18538 t18497))))
(.right true 61250000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t18539 t18447)
(.stop 159 t18540 t18447))
(.left true 372558593750000000000000000
(.stop 127 t18539 t18446)
(.stop 159 t18540 t18446)))))
(.left true 310859375000000000000000000
(.stop 127 t18536 t18361)
(.left false 937500000000000000000000000
(.right false 214375000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t18537 t18444)
(.stop 127 t18538 t18444))
(.left true 372558593750000000000000000
(.stop 127 t18537 t18445)
(.stop 127 t18538 t18445)))
(.right false 214375000000000000000000000
(.stop 159 t18541 t18444)
(.stop 191 t18541 t18445))))))
(.left true 215937500000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t18535 t18179)
(.stop 95 t18535 t18178))
(.right true 105000000000000000000000000
(.left true 310859375000000000000000000
(.right true 61250000000000000000000000
(.stop 127 t18536 t18443)
(.stop 127 t18536 t18442))
(.right true 61250000000000000000000000
(.left false 937500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t18537 t18443)
(.right true 32812500000000000000000000
(.stop 127 t18538 t18549)
(.stop 127 t18538 t18548)))
(.left true 372558593750000000000000000
(.stop 95 t18539 t18443)
(.right true 32812500000000000000000000
(.stop 127 t18540 t18549)
(.stop 127 t18540 t18548))))
(.left false 937500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t18537 t18442)
(.stop 159 t18538 t18442))
(.left true 372558593750000000000000000
(.stop 127 t18539 t18442)
(.stop 159 t18540 t18442)))))
(.left true 310859375000000000000000000
(.stop 159 t18536 t18178)
(.left false 937500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t18537 t18178)
(.right false 300125000000000000000000000
(.stop 159 t18538 t18450)
(.stop 159 t18538 t18451)))
(.left true 372558593750000000000000000
(.stop 127 t18539 t18178)
(.right false 300125000000000000000000000
(.stop 127 t18540 t18450)
(.stop 127 t18540 t18451))))))))))
(.right false 514500000000000000000000000
(.right true 105000000000000000000000000
(.left false 875000000000000000000000000
(.left true 215937500000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t18527 t18372)
(.stop 127 t18527 t18371))
(.left true 310859375000000000000000000
(.right true 61250000000000000000000000
(.stop 127 t18528 t18372)
(.right false 428750000000000000000000000
(.stop 127 t18528 t18375)
(.stop 127 t18528 t18376)))
(.right true 61250000000000000000000000
(.left false 812500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t18529 t18372)
(.right false 428750000000000000000000000
(.right true 32812500000000000000000000
(.stop 127 t18530 t18555)
(.stop 127 t18530 t18554))
(.right true 32812500000000000000000000
(.stop 127 t18530 t18557)
(.stop 127 t18530 t18556))))
(.left true 372558593750000000000000000
(.stop 127 t18531 t18372)
(.right false 428750000000000000000000000
(.right true 32812500000000000000000000
(.stop 127 t18532 t18555)
(.stop 127 t18532 t18554))
(.right true 32812500000000000000000000
(.stop 127 t18532 t18557)
(.stop 127 t18532 t18556)))))
(.right false 428750000000000000000000000
(.left false 812500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t18529 t18375)
(.stop 159 t18530 t18375))
(.left true 372558593750000000000000000
(.stop 127 t18531 t18375)
(.stop 159 t18532 t18375)))
(.left false 812500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t18529 t18376)
(.stop 159 t18530 t18376))
(.left true 372558593750000000000000000
(.stop 127 t18531 t18376)
(.stop 159 t18532 t18376)))))))
(.left true 215937500000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t18535 t18372)
(.stop 127 t18535 t18371))
(.right true 61250000000000000000000000
(.left true 310859375000000000000000000
(.stop 127 t18536 t18372)
(.left false 937500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t18537 t18372)
(.right false 428750000000000000000000000
(.right true 32812500000000000000000000
(.stop 127 t18538 t18555)
(.stop 127 t18538 t18554))
(.right true 32812500000000000000000000
(.stop 127 t18538 t18557)
(.stop 127 t18538 t18556))))
(.left true 372558593750000000000000000
(.stop 127 t18539 t18372)
(.right false 428750000000000000000000000
(.right true 32812500000000000000000000
(.stop 127 t18540 t18555)
(.stop 127 t18540 t18554))
(.right true 32812500000000000000000000
(.stop 127 t18540 t18557)
(.stop 127 t18540 t18556))))))
(.left true 310859375000000000000000000
(.stop 191 t18536 t18371)
(.right false 428750000000000000000000000
(.left false 937500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t18537 t18375)
(.stop 159 t18538 t18375))
(.left true 372558593750000000000000000
(.stop 127 t18539 t18375)
(.stop 159 t18540 t18375)))
(.left false 937500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t18537 t18376)
(.stop 159 t18538 t18376))
(.stop 255 t18541 t18376)))))))
(.left true 215937500000000000000000000
(.right false 428750000000000000000000000
(.left false 875000000000000000000000000
(.stop 127 t18527 t18185)
(.stop 127 t18535 t18185))
(.left false 875000000000000000000000000
(.stop 127 t18527 t18187)
(.stop 127 t18535 t18187)))
(.left false 875000000000000000000000000
(.left true 310859375000000000000000000
(.right false 428750000000000000000000000
(.right true 131250000000000000000000000
(.stop 127 t18528 t18455)
(.stop 159 t18528 t18454))
(.right true 131250000000000000000000000
(.stop 159 t18528 t18453)
(.stop 159 t18528 t18452)))
(.right false 428750000000000000000000000
(.left true 372558593750000000000000000
(.right true 131250000000000000000000000
(.stop 191 t18552 t18455)
(.stop 159 t18552 t18454))
(.left false 812500000000000000000000000
(.right true 131250000000000000000000000
(.stop 191 t18530 t18455)
(.stop 191 t18530 t18454))
(.right true 131250000000000000000000000
(.stop 191 t18532 t18455)
(.stop 159 t18532 t18454))))
(.left true 372558593750000000000000000
(.right true 131250000000000000000000000
(.stop 191 t18552 t18453)
(.stop 159 t18552 t18452))
(.left false 812500000000000000000000000
(.right true 131250000000000000000000000
(.stop 191 t18530 t18453)
(.stop 191 t18530 t18452))
(.right true 131250000000000000000000000
(.stop 191 t18532 t18453)
(.stop 159 t18532 t18452))))))
(.left true 310859375000000000000000000
(.right false 428750000000000000000000000
(.stop 159 t18536 t18185)
(.right true 131250000000000000000000000
(.stop 127 t18536 t18453)
(.stop 127 t18536 t18452)))
(.right false 428750000000000000000000000
(.right true 131250000000000000000000000
(.left false 937500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t18537 t18455)
(.stop 159 t18538 t18455))
(.stop 255 t18541 t18455))
(.left false 937500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t18537 t18454)
(.stop 159 t18538 t18454))
(.stop 191 t18541 t18454)))
(.right true 131250000000000000000000000
(.left false 937500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t18537 t18453)
(.stop 159 t18538 t18453))
(.stop 191 t18541 t18453))
(.left true 372558593750000000000000000
(.stop 159 t18553 t18452)
(.left false 937500000000000000000000000
(.stop 159 t18538 t18452)
(.stop 127 t18540 t18452)))))))))
(.right true 105000000000000000000000000
(.left false 875000000000000000000000000
(.left true 215937500000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t18527 t18190)
(.stop 127 t18527 t18189))
(.left true 310859375000000000000000000
(.right true 61250000000000000000000000
(.stop 127 t18528 t18190)
(.stop 159 t18528 t18189))
(.right true 61250000000000000000000000
(.left false 812500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t18529 t18190)
(.right true 32812500000000000000000000
(.stop 159 t18530 t18467)
(.stop 127 t18530 t18466)))
(.left true 372558593750000000000000000
(.stop 127 t18531 t18190)
(.right true 32812500000000000000000000
(.stop 191 t18532 t18467)
(.stop 159 t18532 t18466))))
(.left false 812500000000000000000000000
(.left true 372558593750000000000000000
(.stop 159 t18529 t18189)
(.right false 600250000000000000000000000
(.stop 159 t18530 t18464)
(.stop 159 t18530 t18465)))
(.left true 372558593750000000000000000
(.stop 159 t18531 t18189)
(.right false 600250000000000000000000000
(.stop 159 t18532 t18464)
(.stop 159 t18532 t18465)))))))
(.left true 215937500000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t18535 t18190)
(.stop 95 t18535 t18189))
(.right true 61250000000000000000000000
(.left true 310859375000000000000000000
(.stop 127 t18536 t18190)
(.left false 937500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t18537 t18190)
(.right true 32812500000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t18550 t18467)
(.stop 127 t18551 t18467))
(.stop 127 t18538 t18466)))
(.left true 372558593750000000000000000
(.stop 127 t18539 t18190)
(.right true 32812500000000000000000000
(.stop 127 t18540 t18467)
(.stop 127 t18540 t18466)))))
(.left true 310859375000000000000000000
(.stop 127 t18536 t18189)
(.left false 937500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t18537 t18189)
(.right false 600250000000000000000000000
(.stop 159 t18538 t18464)
(.stop 159 t18538 t18465)))
(.left true 372558593750000000000000000
(.stop 127 t18539 t18189)
(.stop 191 t18540 t18189)))))))
(.left true 215937500000000000000000000
(.left false 875000000000000000000000000
(.right true 131250000000000000000000000
(.stop 127 t18527 t18192)
(.stop 127 t18527 t18191))
(.right true 131250000000000000000000000
(.stop 127 t18535 t18192)
(.stop 127 t18535 t18191)))
(.left false 875000000000000000000000000
(.left true 310859375000000000000000000
(.right true 131250000000000000000000000
(.stop 255 t18528 t18192)
(.right false 600250000000000000000000000
(.stop 159 t18528 t18460)
(.stop 159 t18528 t18461)))
(.right true 131250000000000000000000000
(.left true 372558593750000000000000000
(.right false 600250000000000000000000000
(.stop 191 t18552 t18462)
(.stop 191 t18552 t18463))
(.left false 812500000000000000000000000
(.right false 600250000000000000000000000
(.stop 191 t18530 t18462)
(.stop 191 t18530 t18463))
(.right false 600250000000000000000000000
(.stop 191 t18532 t18462)
(.stop 191 t18532 t18463))))
(.left true 372558593750000000000000000
(.right false 600250000000000000000000000
(.stop 191 t18552 t18460)
(.stop 191 t18552 t18461))
(.left false 812500000000000000000000000
(.right false 600250000000000000000000000
(.stop 191 t18530 t18460)
(.stop 255 t18530 t18461))
(.right false 600250000000000000000000000
(.stop 191 t18532 t18460)
(.stop 191 t18532 t18461))))))
(.left true 310859375000000000000000000
(.right true 131250000000000000000000000
(.stop 159 t18536 t18192)
(.stop 159 t18536 t18191))
(.right true 131250000000000000000000000
(.left false 937500000000000000000000000
(.left true 372558593750000000000000000
(.stop 159 t18537 t18192)
(.stop 319 t18538 t18192))
(.right false 600250000000000000000000000
(.stop 191 t18541 t18462)
(.stop 191 t18541 t18463)))
(.left true 372558593750000000000000000
(.stop 255 t18553 t18191)
(.right false 600250000000000000000000000
(.stop 319 t18558 t18460)
(.stop 319 t18558 t18461))))))))))
(.left true 823437500000000000000000000
(.right false 343000000000000000000000000
(.left false 875000000000000000000000000
(.right false 171500000000000000000000000
(.left true 614609375000000000000000000
(.right false 85750000000000000000000000
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.right false 42875000000000000000000000
(.left false 781250000000000000000000000
(.stop 127 t18559 t18482)
(.left true 482905273437500000000000000
(.stop 127 t18560 t18482)
(.stop 127 t18561 t18482)))
(.left false 781250000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t18562 t18484)
(.stop 127 t18563 t18484))
(.left true 482905273437500000000000000
(.stop 127 t18560 t18484)
(.stop 127 t18561 t18484))))
(.left true 568334960937500000000000000
(.left false 781250000000000000000000000
(.stop 127 t18564 t18181)
(.right false 42875000000000000000000000
(.stop 127 t18565 t18482)
(.stop 127 t18565 t18484)))
(.left false 781250000000000000000000000
(.stop 127 t18566 t18181)
(.right false 42875000000000000000000000
(.stop 127 t18567 t18482)
(.stop 127 t18567 t18484)))))
(.left true 524433593750000000000000000
(.right false 42875000000000000000000000
(.left false 843750000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t18568 t18482)
(.stop 127 t18569 t18482))
(.left true 482905273437500000000000000
(.stop 127 t18570 t18482)
(.right false 21437500000000000000000000
(.stop 127 t18571 t18572)
(.stop 127 t18571 t18573))))
(.left false 843750000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t18568 t18484)
(.right true 105000000000000000000000000
(.stop 159 t18569 t18575)
(.stop 127 t18569 t18574)))
(.left true 482905273437500000000000000
(.stop 127 t18570 t18484)
(.right true 105000000000000000000000000
(.left true 503372802734375000000000000
(.stop 127 t18576 t18575)
(.stop 159 t18577 t18575))
(.stop 159 t18571 t18574)))))
(.left false 843750000000000000000000000
(.left true 568334960937500000000000000
(.right false 42875000000000000000000000
(.stop 127 t18578 t18482)
(.right true 105000000000000000000000000
(.stop 159 t18578 t18575)
(.stop 127 t18578 t18574)))
(.right false 42875000000000000000000000
(.stop 127 t18579 t18482)
(.left true 591175537109375000000000000
(.stop 127 t18580 t18484)
(.stop 127 t18581 t18484))))
(.left true 568334960937500000000000000
(.right false 42875000000000000000000000
(.left true 546087646484375000000000000
(.left false 859375000000000000000000000
(.stop 127 t18582 t18482)
(.stop 127 t18583 t18482))
(.left false 859375000000000000000000000
(.stop 127 t18584 t18482)
(.stop 127 t18585 t18482)))
(.right true 105000000000000000000000000
(.left true 546087646484375000000000000
(.left false 859375000000000000000000000
(.stop 127 t18582 t18575)
(.stop 159 t18583 t18575))
(.left false 859375000000000000000000000
(.stop 127 t18584 t18575)
(.stop 127 t18585 t18575)))
(.stop 159 t18586 t18574)))
(.right false 42875000000000000000000000
(.left true 591175537109375000000000000
(.stop 159 t18587 t18482)
(.stop 127 t18588 t18482))
(.left true 591175537109375000000000000
(.right true 105000000000000000000000000
(.stop 191 t18587 t18575)
(.stop 127 t18587 t18574))
(.stop 127 t18588 t18484)))))))
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.right true 105000000000000000000000000
(.right false 128625000000000000000000000
(.left true 482905273437500000000000000
(.left false 781250000000000000000000000
(.stop 127 t18562 t18438)
(.stop 127 t18560 t18438))
(.left false 781250000000000000000000000
(.stop 127 t18563 t18438)
(.stop 127 t18561 t18438)))
(.left true 482905273437500000000000000
(.left false 781250000000000000000000000
(.stop 127 t18562 t18439)
(.stop 159 t18560 t18439))
(.left false 781250000000000000000000000
(.stop 127 t18563 t18439)
(.right true 61250000000000000000000000
(.stop 127 t18561 t18534)
(.stop 127 t18561 t18533)))))
(.right false 128625000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t18589 t18436)
(.left false 781250000000000000000000000
(.stop 127 t18563 t18436)
(.stop 127 t18561 t18436)))
(.left true 482905273437500000000000000
(.stop 127 t18589 t18437)
(.stop 191 t18590 t18437))))
(.right true 105000000000000000000000000
(.left true 568334960937500000000000000
(.left false 781250000000000000000000000
(.right false 128625000000000000000000000
(.stop 127 t18564 t18438)
(.stop 127 t18564 t18439))
(.right false 128625000000000000000000000
(.stop 127 t18565 t18438)
(.right true 61250000000000000000000000
(.stop 127 t18565 t18534)
(.stop 127 t18565 t18533))))
(.left false 781250000000000000000000000
(.stop 127 t18566 t18435)
(.right false 128625000000000000000000000
(.stop 127 t18567 t18438)
(.stop 127 t18567 t18439))))
(.right false 128625000000000000000000000
(.left true 568334960937500000000000000
(.left false 781250000000000000000000000
(.stop 127 t18564 t18436)
(.stop 127 t18565 t18436))
(.left false 781250000000000000000000000
(.stop 95 t18566 t18436)
(.stop 127 t18567 t18436)))
(.left true 568334960937500000000000000
(.stop 255 t18591 t18437)
(.stop 191 t18592 t18437)))))
(.left true 524433593750000000000000000
(.right true 105000000000000000000000000
(.right false 128625000000000000000000000
(.left false 843750000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t18568 t18438)
(.right true 61250000000000000000000000
(.stop 127 t18569 t18594)
(.stop 127 t18569 t18593)))
(.left true 482905273437500000000000000
(.stop 127 t18570 t18438)
(.right true 61250000000000000000000000
(.left true 503372802734375000000000000
(.stop 127 t18576 t18594)
(.stop 127 t18577 t18594))
(.stop 127 t18571 t18593))))
(.left false 843750000000000000000000000
(.left true 482905273437500000000000000
(.right true 61250000000000000000000000
(.stop 127 t18568 t18534)
(.stop 127 t18568 t18533))
(.right true 61250000000000000000000000
(.stop 159 t18569 t18534)
(.stop 127 t18569 t18533)))
(.left true 482905273437500000000000000
(.right true 61250000000000000000000000
(.stop 127 t18570 t18534)
(.stop 127 t18570 t18533))
(.right true 61250000000000000000000000
(.left true 503372802734375000000000000
(.stop 127 t18576 t18534)
(.stop 159 t18577 t18534))
(.stop 127 t18571 t18533)))))
(.right false 128625000000000000000000000
(.left false 843750000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t18568 t18436)
(.stop 127 t18569 t18436))
(.left true 482905273437500000000000000
(.stop 127 t18570 t18436)
(.stop 127 t18571 t18436)))
(.left false 843750000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t18568 t18437)
(.stop 127 t18569 t18437))
(.left true 482905273437500000000000000
(.stop 127 t18570 t18437)
(.stop 127 t18571 t18437)))))
(.right true 105000000000000000000000000
(.left false 843750000000000000000000000
(.left true 568334960937500000000000000
(.right false 128625000000000000000000000
(.right true 61250000000000000000000000
(.stop 127 t18578 t18594)
(.stop 127 t18578 t18593))
(.right true 61250000000000000000000000
(.stop 159 t18578 t18534)
(.stop 127 t18578 t18533)))
(.right false 128625000000000000000000000
(.right true 61250000000000000000000000
(.stop 127 t18579 t18594)
(.stop 127 t18579 t18593))
(.right true 61250000000000000000000000
(.stop 127 t18579 t18534)
(.stop 127 t18579 t18533))))
(.left true 568334960937500000000000000
(.right false 128625000000000000000000000
(.right true 61250000000000000000000000
(.left true 546087646484375000000000000
(.stop 159 t18596 t18594)
(.stop 159 t18597 t18594))
(.stop 159 t18586 t18593))
(.right true 61250000000000000000000000
(.left true 546087646484375000000000000
(.left false 859375000000000000000000000
(.stop 127 t18582 t18534)
(.stop 159 t18583 t18534))
(.left false 859375000000000000000000000
(.stop 127 t18584 t18534)
(.stop 127 t18585 t18534)))
(.stop 159 t18586 t18533)))
(.right false 128625000000000000000000000
(.right true 61250000000000000000000000
(.left true 591175537109375000000000000
(.stop 127 t18587 t18594)
(.stop 127 t18588 t18594))
(.stop 159 t18595 t18593))
(.right true 61250000000000000000000000
(.left true 591175537109375000000000000
(.stop 159 t18587 t18534)
(.stop 127 t18588 t18534))
(.stop 159 t18595 t18533)))))
(.right false 128625000000000000000000000
(.left false 843750000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t18578 t18436)
(.stop 127 t18579 t18436))
(.left true 568334960937500000000000000
(.stop 159 t18586 t18436)
(.stop 127 t18595 t18436)))
(.left false 843750000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t18578 t18437)
(.stop 127 t18579 t18437))
(.left true 568334960937500000000000000
(.stop 127 t18586 t18437)
(.stop 127 t18595 t18437))))))))
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.right false 85750000000000000000000000
(.left false 781250000000000000000000000
(.stop 95 t18598 t18181)
(.stop 127 t18599 t18181))
(.left true 663256835937500000000000000
(.right false 128625000000000000000000000
(.stop 127 t18600 t18479)
(.left false 781250000000000000000000000
(.stop 95 t18601 t18480)
(.stop 127 t18602 t18480)))
(.stop 127 t18603 t18182)))
(.stop 127 t18604 t18156))
(.left true 714277343750000000000000000
(.right false 85750000000000000000000000
(.left false 843750000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t18605 t18181)
(.stop 95 t18606 t18181))
(.left true 663256835937500000000000000
(.right false 42875000000000000000000000
(.stop 127 t18607 t18482)
(.stop 127 t18607 t18484))
(.stop 95 t18608 t18181)))
(.right false 128625000000000000000000000
(.left false 843750000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t18605 t18479)
(.stop 95 t18606 t18479))
(.left true 663256835937500000000000000
(.right true 105000000000000000000000000
(.stop 127 t18607 t18438)
(.stop 127 t18607 t18436))
(.stop 95 t18608 t18479)))
(.left false 843750000000000000000000000
(.left true 663256835937500000000000000
(.right true 105000000000000000000000000
(.stop 127 t18605 t18439)
(.stop 127 t18605 t18437))
(.stop 95 t18606 t18480))
(.left true 663256835937500000000000000
(.right true 105000000000000000000000000
(.stop 159 t18607 t18439)
(.stop 127 t18607 t18437))
(.stop 127 t18608 t18480)))))
(.right false 85750000000000000000000000
(.stop 95 t18609 t18181)
(.stop 127 t18609 t18182)))))
(.left true 614609375000000000000000000
(.right false 257250000000000000000000000
(.left false 812500000000000000000000000
(.right true 105000000000000000000000000
(.left true 524433593750000000000000000
(.right true 61250000000000000000000000
(.left true 482905273437500000000000000
(.left false 781250000000000000000000000
(.stop 127 t18562 t18447)
(.stop 159 t18560 t18447))
(.left false 781250000000000000000000000
(.stop 127 t18563 t18447)
(.right false 214375000000000000000000000
(.stop 127 t18561 t18610)
(.stop 127 t18561 t18611))))
(.right false 214375000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t18589 t18496)
(.stop 191 t18590 t18496))
(.left true 482905273437500000000000000
(.stop 127 t18589 t18497)
(.stop 191 t18590 t18497))))
(.right true 61250000000000000000000000
(.left true 568334960937500000000000000
(.left false 781250000000000000000000000
(.stop 127 t18564 t18447)
(.right false 214375000000000000000000000
(.stop 127 t18565 t18610)
(.stop 127 t18565 t18611)))
(.left false 781250000000000000000000000
(.stop 127 t18566 t18447)
(.stop 127 t18567 t18447)))
(.left true 568334960937500000000000000
(.right false 214375000000000000000000000
(.left false 781250000000000000000000000
(.stop 127 t18564 t18496)
(.stop 127 t18565 t18496))
(.stop 191 t18591 t18497))
(.left false 781250000000000000000000000
(.stop 127 t18566 t18446)
(.stop 255 t18567 t18446)))))
(.left true 524433593750000000000000000
(.right false 214375000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t18589 t18444)
(.stop 191 t18590 t18444))
(.left true 482905273437500000000000000
(.stop 159 t18589 t18445)
(.stop 191 t18590 t18445)))
(.right false 214375000000000000000000000
(.left true 568334960937500000000000000
(.stop 191 t18591 t18444)
(.stop 191 t18592 t18444))
(.left true 568334960937500000000000000
(.stop 191 t18591 t18445)
(.stop 191 t18592 t18445)))))
(.right true 105000000000000000000000000
(.left true 524433593750000000000000000
(.right true 61250000000000000000000000
(.left false 843750000000000000000000000
(.left true 482905273437500000000000000
(.right true 32812500000000000000000000
(.stop 127 t18568 t18617)
(.stop 127 t18568 t18616))
(.right false 214375000000000000000000000
(.stop 191 t18569 t18610)
(.right true 32812500000000000000000000
(.stop 127 t18569 t18619)
(.stop 127 t18569 t18618))))
(.left true 482905273437500000000000000
(.right true 32812500000000000000000000
(.stop 127 t18570 t18617)
(.stop 127 t18570 t18616))
(.right false 214375000000000000000000000
(.right true 32812500000000000000000000
(.stop 159 t18571 t18621)
(.stop 127 t18571 t18620))
(.right true 32812500000000000000000000
(.stop 159 t18571 t18619)
(.stop 127 t18571 t18618)))))
(.right false 214375000000000000000000000
(.left false 843750000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t18568 t18496)
(.stop 127 t18569 t18496))
(.left true 482905273437500000000000000
(.stop 127 t18570 t18496)
(.stop 127 t18571 t18496)))
(.left false 843750000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t18568 t18497)
(.stop 127 t18569 t18497))
(.left true 482905273437500000000000000
(.stop 127 t18570 t18497)
(.stop 159 t18571 t18497)))))
(.right true 61250000000000000000000000
(.left false 843750000000000000000000000
(.left true 568334960937500000000000000
(.right false 214375000000000000000000000
(.stop 191 t18578 t18610)
(.right true 32812500000000000000000000
(.stop 127 t18578 t18619)
(.stop 127 t18578 t18618)))
(.right false 214375000000000000000000000
(.stop 159 t18579 t18610)
(.stop 159 t18579 t18611)))
(.left true 568334960937500000000000000
(.right false 214375000000000000000000000
(.right true 32812500000000000000000000
(.stop 159 t18586 t18621)
(.stop 127 t18586 t18620))
(.right true 32812500000000000000000000
(.left true 546087646484375000000000000
(.stop 127 t18596 t18619)
(.stop 127 t18597 t18619))
(.stop 127 t18586 t18618)))
(.right false 214375000000000000000000000
(.left true 591175537109375000000000000
(.right true 32812500000000000000000000
(.stop 127 t18587 t18621)
(.stop 127 t18587 t18620))
(.stop 127 t18588 t18610))
(.right true 32812500000000000000000000
(.left true 591175537109375000000000000
(.stop 127 t18587 t18619)
(.stop 127 t18588 t18619))
(.stop 127 t18595 t18618)))))
(.left false 843750000000000000000000000
(.left true 568334960937500000000000000
(.right false 214375000000000000000000000
(.stop 127 t18578 t18496)
(.stop 127 t18578 t18497))
(.right false 214375000000000000000000000
(.stop 127 t18579 t18496)
(.stop 127 t18579 t18497)))
(.right false 214375000000000000000000000
(.left true 568334960937500000000000000
(.stop 159 t18586 t18496)
(.stop 159 t18595 t18496))
(.left true 568334960937500000000000000
(.stop 159 t18586 t18497)
(.stop 159 t18595 t18497))))))
(.left true 524433593750000000000000000
(.right false 214375000000000000000000000
(.left true 482905273437500000000000000
(.stop 159 t18612 t18444)
(.stop 255 t18613 t18444))
(.left true 482905273437500000000000000
(.stop 159 t18612 t18445)
(.stop 255 t18613 t18445)))
(.right false 214375000000000000000000000
(.left true 568334960937500000000000000
(.left false 843750000000000000000000000
(.stop 127 t18578 t18444)
(.stop 159 t18586 t18444))
(.left false 843750000000000000000000000
(.stop 127 t18579 t18444)
(.stop 127 t18595 t18444)))
(.left true 568334960937500000000000000
(.stop 319 t18614 t18445)
(.stop 255 t18615 t18445))))))
(.right true 105000000000000000000000000
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.right true 61250000000000000000000000
(.left true 482905273437500000000000000
(.left false 781250000000000000000000000
(.stop 127 t18562 t18443)
(.stop 159 t18560 t18443))
(.left false 781250000000000000000000000
(.stop 127 t18563 t18443)
(.right true 32812500000000000000000000
(.stop 127 t18561 t18549)
(.stop 127 t18561 t18548))))
(.left true 482905273437500000000000000
(.stop 255 t18589 t18442)
(.left false 781250000000000000000000000
(.stop 159 t18563 t18442)
(.stop 191 t18561 t18442))))
(.right true 61250000000000000000000000
(.left true 568334960937500000000000000
(.left false 781250000000000000000000000
(.stop 127 t18564 t18443)
(.right true 32812500000000000000000000
(.stop 127 t18565 t18549)
(.stop 127 t18565 t18548)))
(.left false 781250000000000000000000000
(.stop 127 t18566 t18443)
(.stop 159 t18567 t18443)))
(.left true 568334960937500000000000000
(.left false 781250000000000000000000000
(.stop 159 t18564 t18442)
(.stop 159 t18565 t18442))
(.left false 781250000000000000000000000
(.stop 127 t18566 t18442)
(.stop 159 t18567 t18442)))))
(.left true 524433593750000000000000000
(.right true 61250000000000000000000000
(.left false 843750000000000000000000000
(.left true 482905273437500000000000000
(.right true 32812500000000000000000000
(.stop 127 t18568 t18549)
(.stop 127 t18568 t18548))
(.right true 32812500000000000000000000
(.stop 159 t18569 t18549)
(.stop 127 t18569 t18548)))
(.left true 482905273437500000000000000
(.right true 32812500000000000000000000
(.stop 127 t18570 t18549)
(.stop 127 t18570 t18548))
(.right true 32812500000000000000000000
(.left true 503372802734375000000000000
(.stop 127 t18576 t18549)
(.stop 159 t18577 t18549))
(.stop 159 t18571 t18548))))
(.left true 482905273437500000000000000
(.right false 300125000000000000000000000
(.stop 159 t18612 t18626)
(.stop 159 t18612 t18627))
(.left false 843750000000000000000000000
(.right false 300125000000000000000000000
(.stop 159 t18569 t18626)
(.stop 159 t18569 t18627))
(.right false 300125000000000000000000000
(.stop 159 t18571 t18626)
(.stop 159 t18571 t18627)))))
(.right true 61250000000000000000000000
(.left false 843750000000000000000000000
(.left true 568334960937500000000000000
(.right true 32812500000000000000000000
(.stop 159 t18578 t18549)
(.stop 127 t18578 t18548))
(.right true 32812500000000000000000000
(.stop 127 t18579 t18549)
(.stop 127 t18579 t18548)))
(.left true 568334960937500000000000000
(.right true 32812500000000000000000000
(.left true 546087646484375000000000000
(.left false 859375000000000000000000000
(.stop 127 t18582 t18549)
(.stop 159 t18583 t18549))
(.left false 859375000000000000000000000
(.stop 127 t18584 t18549)
(.stop 159 t18585 t18549)))
(.stop 159 t18586 t18548))
(.right true 32812500000000000000000000
(.left true 591175537109375000000000000
(.stop 159 t18587 t18549)
(.stop 127 t18588 t18549))
(.stop 159 t18595 t18548))))
(.left true 568334960937500000000000000
(.left false 843750000000000000000000000
(.right false 300125000000000000000000000
(.stop 159 t18578 t18626)
(.stop 159 t18578 t18627))
(.right false 300125000000000000000000000
(.stop 159 t18586 t18626)
(.stop 159 t18586 t18627)))
(.left false 843750000000000000000000000
(.stop 191 t18579 t18442)
(.right false 300125000000000000000000000
(.stop 159 t18595 t18626)
(.stop 159 t18595 t18627)))))))
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.right false 300125000000000000000000000
(.left true 482905273437500000000000000
(.stop 159 t18589 t18450)
(.stop 191 t18590 t18450))
(.right true 131250000000000000000000000
(.stop 255 t18622 t18624)
(.stop 255 t18622 t18623)))
(.right false 300125000000000000000000000
(.left true 568334960937500000000000000
(.stop 255 t18591 t18450)
(.stop 191 t18592 t18450))
(.left true 568334960937500000000000000
(.left false 781250000000000000000000000
(.stop 159 t18564 t18451)
(.stop 159 t18565 t18451))
(.stop 255 t18592 t18451))))
(.left true 524433593750000000000000000
(.right false 300125000000000000000000000
(.left true 482905273437500000000000000
(.stop 159 t18612 t18450)
(.left false 843750000000000000000000000
(.stop 159 t18569 t18450)
(.stop 159 t18571 t18450)))
(.right true 131250000000000000000000000
(.stop 359 t18625 t18624)
(.stop 255 t18625 t18623)))
(.right false 300125000000000000000000000
(.left true 568334960937500000000000000
(.left false 843750000000000000000000000
(.stop 159 t18578 t18450)
(.stop 159 t18586 t18450))
(.left false 843750000000000000000000000
(.stop 159 t18579 t18450)
(.stop 159 t18595 t18450)))
(.left true 568334960937500000000000000
(.right true 131250000000000000000000000
(.stop 191 t18614 t18624)
(.stop 159 t18614 t18623))
(.left false 843750000000000000000000000
(.stop 159 t18579 t18451)
(.stop 159 t18595 t18451))))))))
(.right false 257250000000000000000000000
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.left true 663256835937500000000000000
(.right true 61250000000000000000000000
(.stop 127 t18600 t18447)
(.stop 159 t18600 t18446))
(.stop 127 t18603 t18362))
(.right false 214375000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t18600 t18444)
(.stop 95 t18603 t18444))
(.left true 663256835937500000000000000
(.stop 127 t18600 t18445)
(.stop 95 t18603 t18445))))
(.stop 127 t18604 t18162))
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left false 843750000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t18605 t18447)
(.stop 95 t18606 t18447))
(.left true 663256835937500000000000000
(.stop 159 t18607 t18447)
(.stop 95 t18608 t18447)))
(.left false 843750000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t18605 t18446)
(.stop 95 t18606 t18446))
(.left true 663256835937500000000000000
(.stop 159 t18607 t18446)
(.stop 127 t18608 t18446))))
(.right false 214375000000000000000000000
(.left false 843750000000000000000000000
(.stop 159 t18628 t18444)
(.stop 159 t18629 t18444))
(.left true 663256835937500000000000000
(.stop 159 t18630 t18445)
(.stop 127 t18631 t18445))))
(.right true 105000000000000000000000000
(.stop 127 t18609 t18362)
(.stop 127 t18609 t18361))))
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t18600 t18443)
(.stop 95 t18603 t18443))
(.left true 663256835937500000000000000
(.stop 159 t18600 t18442)
(.stop 127 t18603 t18442)))
(.left true 663256835937500000000000000
(.right false 300125000000000000000000000
(.stop 159 t18600 t18450)
(.stop 159 t18600 t18451))
(.stop 127 t18603 t18178)))
(.right true 105000000000000000000000000
(.stop 95 t18604 t18179)
(.stop 95 t18604 t18178)))
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left false 843750000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t18605 t18443)
(.stop 95 t18606 t18443))
(.left true 663256835937500000000000000
(.right true 32812500000000000000000000
(.stop 127 t18607 t18549)
(.stop 127 t18607 t18548))
(.stop 95 t18608 t18443)))
(.left false 843750000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t18605 t18442)
(.stop 95 t18606 t18442))
(.left true 663256835937500000000000000
(.stop 159 t18607 t18442)
(.stop 127 t18608 t18442))))
(.left true 663256835937500000000000000
(.right false 300125000000000000000000000
(.stop 159 t18630 t18450)
(.stop 191 t18630 t18451))
(.stop 159 t18631 t18178)))
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t18609 t18443)
(.stop 127 t18609 t18442))
(.stop 127 t18609 t18178)))))))
(.right false 171500000000000000000000000
(.left true 614609375000000000000000000
(.right false 85750000000000000000000000
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.right false 42875000000000000000000000
(.left false 906250000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t18632 t18482)
(.right false 21437500000000000000000000
(.stop 127 t18633 t18572)
(.stop 159 t18633 t18573)))
(.left true 482905273437500000000000000
(.stop 127 t18634 t18482)
(.right false 21437500000000000000000000
(.stop 159 t18635 t18572)
(.left true 503372802734375000000000000
(.stop 127 t18636 t18573)
(.stop 127 t18637 t18573)))))
(.left false 906250000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t18632 t18484)
(.right true 105000000000000000000000000
(.left true 503372802734375000000000000
(.stop 127 t18638 t18575)
(.left false 890625000000000000000000000
(.stop 127 t18639 t18575)
(.stop 127 t18640 t18575)))
(.stop 159 t18633 t18574)))
(.left true 482905273437500000000000000
(.stop 127 t18634 t18484)
(.right true 105000000000000000000000000
(.left true 503372802734375000000000000
(.stop 127 t18636 t18575)
(.left false 921875000000000000000000000
(.stop 127 t18641 t18575)
(.stop 127 t18642 t18575)))
(.stop 159 t18635 t18574)))))
(.left false 906250000000000000000000000
(.left true 568334960937500000000000000
(.right false 42875000000000000000000000
(.left true 546087646484375000000000000
(.left false 890625000000000000000000000
(.stop 159 t18643 t18482)
(.stop 159 t18644 t18482))
(.left false 890625000000000000000000000
(.stop 127 t18645 t18482)
(.stop 159 t18646 t18482)))
(.right true 105000000000000000000000000
(.left true 546087646484375000000000000
(.left false 890625000000000000000000000
(.stop 191 t18643 t18575)
(.right false 64312500000000000000000000
(.stop 127 t18644 t18650)
(.stop 127 t18644 t18651)))
(.left false 890625000000000000000000000
(.stop 159 t18645 t18575)
(.right false 64312500000000000000000000
(.stop 127 t18646 t18650)
(.stop 127 t18646 t18651))))
(.right false 64312500000000000000000000
(.stop 127 t18647 t18648)
(.stop 127 t18647 t18649))))
(.right false 42875000000000000000000000
(.left true 591175537109375000000000000
(.left false 890625000000000000000000000
(.stop 127 t18652 t18482)
(.stop 159 t18653 t18482))
(.stop 159 t18654 t18482))
(.right true 105000000000000000000000000
(.left true 591175537109375000000000000
(.left false 890625000000000000000000000
(.stop 159 t18652 t18575)
(.right false 64312500000000000000000000
(.stop 127 t18653 t18650)
(.stop 127 t18653 t18651)))
(.left false 890625000000000000000000000
(.stop 127 t18656 t18575)
(.stop 127 t18657 t18575)))
(.left true 591175537109375000000000000
(.stop 127 t18655 t18574)
(.stop 127 t18654 t18574)))))
(.right false 42875000000000000000000000
(.left true 568334960937500000000000000
(.left true 546087646484375000000000000
(.left false 921875000000000000000000000
(.stop 191 t18658 t18482)
(.right false 21437500000000000000000000
(.stop 127 t18659 t18572)
(.stop 127 t18659 t18573)))
(.left false 921875000000000000000000000
(.right false 21437500000000000000000000
(.stop 127 t18660 t18572)
(.stop 127 t18660 t18573))
(.right false 21437500000000000000000000
(.stop 127 t18661 t18572)
(.stop 127 t18661 t18573))))
(.left true 591175537109375000000000000
(.left false 921875000000000000000000000
(.right false 21437500000000000000000000
(.stop 127 t18662 t18572)
(.stop 127 t18662 t18573))
(.right false 21437500000000000000000000
(.stop 127 t18663 t18572)
(.stop 127 t18663 t18573)))
(.left false 921875000000000000000000000
(.stop 127 t18664 t18482)
(.stop 127 t18665 t18482))))
(.left true 568334960937500000000000000
(.right true 105000000000000000000000000
(.left true 546087646484375000000000000
(.left false 921875000000000000000000000
(.right false 64312500000000000000000000
(.stop 127 t18658 t18650)
(.stop 159 t18658 t18651))
(.right false 64312500000000000000000000
(.stop 127 t18659 t18650)
(.stop 159 t18659 t18651)))
(.left false 921875000000000000000000000
(.right false 64312500000000000000000000
(.stop 127 t18660 t18650)
(.stop 159 t18660 t18651))
(.right false 64312500000000000000000000
(.stop 127 t18661 t18650)
(.stop 159 t18661 t18651))))
(.right false 64312500000000000000000000
(.stop 127 t18666 t18648)
(.stop 127 t18666 t18649)))
(.right true 105000000000000000000000000
(.left true 591175537109375000000000000
(.left false 921875000000000000000000000
(.right false 64312500000000000000000000
(.stop 127 t18662 t18650)
(.stop 159 t18662 t18651))
(.right false 64312500000000000000000000
(.stop 127 t18663 t18650)
(.stop 159 t18663 t18651)))
(.left false 921875000000000000000000000
(.stop 127 t18664 t18575)
(.stop 159 t18665 t18575)))
(.left true 591175537109375000000000000
(.stop 159 t18667 t18574)
(.stop 127 t18668 t18574)))))))
(.left true 524433593750000000000000000
(.right false 42875000000000000000000000
(.left false 968750000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t18669 t18482)
(.right false 21437500000000000000000000
(.stop 127 t18670 t18572)
(.stop 159 t18670 t18573)))
(.left true 482905273437500000000000000
(.stop 127 t18671 t18482)
(.stop 127 t18672 t18482)))
(.left false 968750000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t18669 t18484)
(.right true 105000000000000000000000000
(.left false 953125000000000000000000000
(.stop 159 t18673 t18575)
(.stop 159 t18674 t18575))
(.stop 127 t18670 t18574)))
(.left true 482905273437500000000000000
(.stop 127 t18671 t18484)
(.right true 105000000000000000000000000
(.stop 159 t18672 t18575)
(.stop 127 t18672 t18574)))))
(.left false 968750000000000000000000000
(.right false 42875000000000000000000000
(.left true 568334960937500000000000000
(.left false 953125000000000000000000000
(.left true 546087646484375000000000000
(.stop 159 t18675 t18482)
(.right false 21437500000000000000000000
(.stop 127 t18676 t18572)
(.stop 127 t18676 t18573)))
(.left true 546087646484375000000000000
(.stop 127 t18677 t18482)
(.right false 21437500000000000000000000
(.stop 127 t18678 t18572)
(.stop 127 t18678 t18573))))
(.left false 953125000000000000000000000
(.left true 591175537109375000000000000
(.right false 21437500000000000000000000
(.stop 127 t18679 t18572)
(.stop 127 t18679 t18573))
(.stop 127 t18680 t18482))
(.left true 591175537109375000000000000
(.right false 21437500000000000000000000
(.stop 127 t18681 t18572)
(.stop 127 t18681 t18573))
(.stop 127 t18682 t18482))))
(.left true 568334960937500000000000000
(.right true 105000000000000000000000000
(.left false 953125000000000000000000000
(.left true 546087646484375000000000000
(.right false 64312500000000000000000000
(.stop 127 t18675 t18650)
(.stop 127 t18675 t18651))
(.right false 64312500000000000000000000
(.stop 127 t18676 t18650)
(.stop 159 t18676 t18651)))
(.left true 546087646484375000000000000
(.stop 159 t18677 t18575)
(.right false 64312500000000000000000000
(.stop 127 t18678 t18650)
(.stop 159 t18678 t18651))))
(.right false 64312500000000000000000000
(.stop 127 t18683 t18648)
(.stop 127 t18683 t18649)))
(.right true 105000000000000000000000000
(.left false 953125000000000000000000000
(.left true 591175537109375000000000000
(.right false 64312500000000000000000000
(.stop 127 t18679 t18650)
(.stop 159 t18679 t18651))
(.stop 159 t18680 t18575))
(.left true 591175537109375000000000000
(.right false 64312500000000000000000000
(.stop 127 t18681 t18650)
(.stop 159 t18681 t18651))
(.stop 159 t18682 t18575)))
(.left false 953125000000000000000000000
(.stop 159 t18684 t18574)
(.stop 127 t18685 t18574)))))
(.right false 42875000000000000000000000
(.left true 568334960937500000000000000
(.left false 984375000000000000000000000
(.left true 546087646484375000000000000
(.stop 127 t18686 t18482)
(.stop 159 t18687 t18482))
(.left true 546087646484375000000000000
(.stop 127 t18688 t18482)
(.stop 127 t18689 t18482)))
(.left false 984375000000000000000000000
(.left true 591175537109375000000000000
(.stop 159 t18690 t18482)
(.stop 127 t18691 t18482))
(.left true 591175537109375000000000000
(.stop 127 t18692 t18482)
(.stop 127 t18693 t18482))))
(.left true 568334960937500000000000000
(.right true 105000000000000000000000000
(.left false 984375000000000000000000000
(.left true 546087646484375000000000000
(.stop 159 t18686 t18575)
(.right false 64312500000000000000000000
(.stop 127 t18687 t18650)
(.stop 127 t18687 t18651)))
(.left true 546087646484375000000000000
(.stop 127 t18688 t18575)
(.stop 159 t18689 t18575)))
(.stop 159 t18694 t18574))
(.right true 105000000000000000000000000
(.left false 984375000000000000000000000
(.left true 591175537109375000000000000
(.stop 191 t18690 t18575)
(.stop 159 t18691 t18575))
(.left true 591175537109375000000000000
(.stop 159 t18692 t18575)
(.stop 127 t18693 t18575)))
(.stop 159 t18695 t18574)))))))
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.right true 105000000000000000000000000
(.right false 128625000000000000000000000
(.left false 906250000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t18632 t18438)
(.right true 61250000000000000000000000
(.left true 503372802734375000000000000
(.stop 127 t18638 t18594)
(.stop 159 t18697 t18594))
(.stop 159 t18633 t18593)))
(.left true 482905273437500000000000000
(.stop 127 t18634 t18438)
(.right true 61250000000000000000000000
(.left true 503372802734375000000000000
(.stop 127 t18636 t18594)
(.stop 159 t18637 t18594))
(.stop 127 t18635 t18593))))
(.left false 906250000000000000000000000
(.right true 61250000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t18632 t18534)
(.left true 503372802734375000000000000
(.stop 127 t18638 t18534)
(.stop 191 t18697 t18534)))
(.left true 482905273437500000000000000
(.stop 127 t18632 t18533)
(.stop 159 t18633 t18533)))
(.right true 61250000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t18634 t18534)
(.right true 32812500000000000000000000
(.stop 159 t18635 t18699)
(.stop 127 t18635 t18698)))
(.left true 482905273437500000000000000
(.stop 127 t18634 t18533)
(.stop 127 t18635 t18533)))))
(.right false 128625000000000000000000000
(.left false 906250000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t18632 t18436)
(.stop 127 t18633 t18436))
(.left true 482905273437500000000000000
(.stop 127 t18634 t18436)
(.stop 127 t18635 t18436)))
(.left false 906250000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t18632 t18437)
(.stop 127 t18633 t18437))
(.stop 191 t18696 t18437))))
(.right true 105000000000000000000000000
(.left false 906250000000000000000000000
(.left true 568334960937500000000000000
(.right false 128625000000000000000000000
(.right true 61250000000000000000000000
(.left true 546087646484375000000000000
(.left false 890625000000000000000000000
(.stop 127 t18643 t18594)
(.stop 159 t18644 t18594))
(.left false 890625000000000000000000000
(.stop 127 t18645 t18594)
(.stop 159 t18646 t18594)))
(.stop 191 t18647 t18593))
(.right true 61250000000000000000000000
(.left true 546087646484375000000000000
(.left false 890625000000000000000000000
(.stop 159 t18643 t18534)
(.stop 191 t18644 t18534))
(.left false 890625000000000000000000000
(.stop 159 t18645 t18534)
(.stop 159 t18646 t18534)))
(.stop 159 t18647 t18533)))
(.right false 128625000000000000000000000
(.right true 61250000000000000000000000
(.left true 591175537109375000000000000
(.left false 890625000000000000000000000
(.stop 127 t18652 t18594)
(.stop 159 t18653 t18594))
(.stop 127 t18654 t18594))
(.left true 591175537109375000000000000
(.stop 127 t18655 t18593)
(.stop 127 t18654 t18593)))
(.right true 61250000000000000000000000
(.left true 591175537109375000000000000
(.left false 890625000000000000000000000
(.stop 159 t18652 t18534)
(.stop 159 t18653 t18534))
(.stop 159 t18654 t18534))
(.stop 159 t18700 t18533))))
(.right false 128625000000000000000000000
(.left true 568334960937500000000000000
(.right true 61250000000000000000000000
(.left true 546087646484375000000000000
(.left false 921875000000000000000000000
(.stop 159 t18658 t18594)
(.stop 159 t18659 t18594))
(.left false 921875000000000000000000000
(.stop 159 t18660 t18594)
(.stop 159 t18661 t18594)))
(.left true 546087646484375000000000000
(.stop 127 t18703 t18593)
(.stop 159 t18704 t18593)))
(.right true 61250000000000000000000000
(.left true 591175537109375000000000000
(.left false 921875000000000000000000000
(.stop 159 t18662 t18594)
(.stop 159 t18663 t18594))
(.left false 921875000000000000000000000
(.stop 127 t18664 t18594)
(.stop 127 t18665 t18594)))
(.left true 591175537109375000000000000
(.stop 127 t18667 t18593)
(.stop 127 t18668 t18593))))
(.left true 568334960937500000000000000
(.right true 61250000000000000000000000
(.left true 546087646484375000000000000
(.left false 921875000000000000000000000
(.right true 32812500000000000000000000
(.stop 127 t18658 t18699)
(.stop 127 t18658 t18698))
(.right true 32812500000000000000000000
(.stop 127 t18659 t18699)
(.stop 127 t18659 t18698)))
(.left false 921875000000000000000000000
(.right true 32812500000000000000000000
(.stop 127 t18660 t18699)
(.stop 127 t18660 t18698))
(.right true 32812500000000000000000000
(.stop 127 t18661 t18699)
(.stop 127 t18661 t18698))))
(.stop 159 t18666 t18533))
(.right true 61250000000000000000000000
(.left true 591175537109375000000000000
(.left false 921875000000000000000000000
(.right true 32812500000000000000000000
(.stop 127 t18662 t18699)
(.stop 127 t18662 t18698))
(.right true 32812500000000000000000000
(.stop 127 t18663 t18699)
(.stop 127 t18663 t18698)))
(.left false 921875000000000000000000000
(.stop 127 t18664 t18534)
(.stop 159 t18665 t18534)))
(.stop 159 t18701 t18533)))))
(.right false 128625000000000000000000000
(.left false 906250000000000000000000000
(.left true 568334960937500000000000000
(.stop 159 t18647 t18436)
(.stop 159 t18700 t18436))
(.left true 568334960937500000000000000
(.stop 159 t18666 t18436)
(.stop 159 t18701 t18436)))
(.left false 906250000000000000000000000
(.left true 568334960937500000000000000
(.stop 159 t18647 t18437)
(.stop 127 t18700 t18437))
(.stop 319 t18702 t18437)))))
(.left true 524433593750000000000000000
(.right true 105000000000000000000000000
(.right false 128625000000000000000000000
(.left false 968750000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t18669 t18438)
(.right true 61250000000000000000000000
(.left false 953125000000000000000000000
(.stop 127 t18673 t18594)
(.stop 127 t18674 t18594))
(.stop 127 t18670 t18593)))
(.left true 482905273437500000000000000
(.stop 127 t18671 t18438)
(.right true 61250000000000000000000000
(.stop 127 t18672 t18594)
(.stop 127 t18672 t18593))))
(.left false 968750000000000000000000000
(.right true 61250000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t18669 t18534)
(.right true 32812500000000000000000000
(.stop 159 t18670 t18699)
(.stop 127 t18670 t18698)))
(.left true 482905273437500000000000000
(.stop 127 t18669 t18533)
(.stop 127 t18670 t18533)))
(.right true 61250000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t18671 t18534)
(.stop 159 t18672 t18534))
(.stop 159 t18705 t18533))))
(.right false 128625000000000000000000000
(.left false 968750000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t18669 t18436)
(.stop 127 t18670 t18436))
(.stop 159 t18705 t18436))
(.left false 968750000000000000000000000
(.stop 159 t18706 t18437)
(.stop 127 t18705 t18437))))
(.right true 105000000000000000000000000
(.left false 968750000000000000000000000
(.right false 128625000000000000000000000
(.left true 568334960937500000000000000
(.right true 61250000000000000000000000
(.left false 953125000000000000000000000
(.left true 546087646484375000000000000
(.stop 159 t18675 t18594)
(.stop 159 t18676 t18594))
(.left true 546087646484375000000000000
(.stop 127 t18677 t18594)
(.stop 159 t18678 t18594)))
(.stop 191 t18683 t18593))
(.right true 61250000000000000000000000
(.left false 953125000000000000000000000
(.left true 591175537109375000000000000
(.stop 159 t18679 t18594)
(.stop 127 t18680 t18594))
(.left true 591175537109375000000000000
(.stop 159 t18681 t18594)
(.stop 127 t18682 t18594)))
(.left false 953125000000000000000000000
(.stop 127 t18684 t18593)
(.stop 127 t18685 t18593))))
(.left true 568334960937500000000000000
(.right true 61250000000000000000000000
(.left false 953125000000000000000000000
(.left true 546087646484375000000000000
(.stop 191 t18675 t18534)
(.right true 32812500000000000000000000
(.stop 127 t18676 t18699)
(.stop 127 t18676 t18698)))
(.left true 546087646484375000000000000
(.stop 159 t18677 t18534)
(.right true 32812500000000000000000000
(.stop 127 t18678 t18699)
(.stop 127 t18678 t18698))))
(.stop 159 t18683 t18533))
(.right true 61250000000000000000000000
(.left false 953125000000000000000000000
(.left true 591175537109375000000000000
(.right true 32812500000000000000000000
(.stop 127 t18679 t18699)
(.stop 127 t18679 t18698))
(.stop 159 t18680 t18534))
(.left true 591175537109375000000000000
(.right true 32812500000000000000000000
(.stop 127 t18681 t18699)
(.stop 127 t18681 t18698))
(.stop 159 t18682 t18534)))
(.stop 159 t18707 t18533))))
(.right false 128625000000000000000000000
(.left true 568334960937500000000000000
(.right true 61250000000000000000000000
(.left false 984375000000000000000000000
(.left true 546087646484375000000000000
(.stop 127 t18686 t18594)
(.stop 127 t18687 t18594))
(.stop 159 t18710 t18594))
(.stop 159 t18694 t18593))
(.right true 61250000000000000000000000
(.left false 984375000000000000000000000
(.left true 591175537109375000000000000
(.stop 127 t18690 t18594)
(.stop 127 t18691 t18594))
(.stop 159 t18711 t18594))
(.stop 159 t18695 t18593)))
(.left true 568334960937500000000000000
(.right true 61250000000000000000000000
(.left false 984375000000000000000000000
(.left true 546087646484375000000000000
(.stop 159 t18686 t18534)
(.stop 159 t18687 t18534))
(.left true 546087646484375000000000000
(.stop 127 t18688 t18534)
(.stop 159 t18689 t18534)))
(.stop 127 t18694 t18533))
(.right true 61250000000000000000000000
(.left false 984375000000000000000000000
(.left true 591175537109375000000000000
(.stop 159 t18690 t18534)
(.stop 159 t18691 t18534))
(.left true 591175537109375000000000000
(.stop 159 t18692 t18534)
(.stop 127 t18693 t18534)))
(.stop 127 t18695 t18533)))))
(.right false 128625000000000000000000000
(.left false 968750000000000000000000000
(.left true 568334960937500000000000000
(.stop 159 t18683 t18436)
(.stop 159 t18707 t18436))
(.left true 568334960937500000000000000
(.stop 127 t18694 t18436)
(.stop 127 t18695 t18436)))
(.left false 968750000000000000000000000
(.stop 255 t18708 t18437)
(.stop 159 t18709 t18437)))))))
(.left false 937500000000000000000000000
(.left true 714277343750000000000000000
(.right false 85750000000000000000000000
(.left false 906250000000000000000000000
(.left true 663256835937500000000000000
(.right false 42875000000000000000000000
(.stop 127 t18712 t18482)
(.left true 638636474609375000000000000
(.stop 127 t18713 t18484)
(.stop 127 t18714 t18484)))
(.stop 127 t18715 t18181))
(.left true 663256835937500000000000000
(.right false 42875000000000000000000000
(.left true 638636474609375000000000000
(.stop 127 t18716 t18482)
(.stop 127 t18717 t18482))
(.left true 638636474609375000000000000
(.left false 921875000000000000000000000
(.stop 127 t18718 t18484)
(.stop 127 t18719 t18484))
(.stop 127 t18717 t18484)))
(.stop 127 t18720 t18181)))
(.right true 105000000000000000000000000
(.left false 906250000000000000000000000
(.left true 663256835937500000000000000
(.right false 128625000000000000000000000
(.right true 61250000000000000000000000
(.stop 127 t18712 t18594)
(.stop 127 t18712 t18593))
(.right true 61250000000000000000000000
(.stop 127 t18712 t18534)
(.stop 127 t18712 t18533)))
(.stop 127 t18715 t18435))
(.left true 663256835937500000000000000
(.right false 128625000000000000000000000
(.right true 61250000000000000000000000
(.stop 159 t18721 t18594)
(.stop 127 t18721 t18593))
(.right true 61250000000000000000000000
(.left true 638636474609375000000000000
(.stop 127 t18716 t18534)
(.stop 127 t18717 t18534))
(.stop 127 t18721 t18533)))
(.right false 128625000000000000000000000
(.stop 127 t18720 t18438)
(.stop 127 t18720 t18439))))
(.right false 128625000000000000000000000
(.left false 906250000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t18712 t18436)
(.stop 95 t18715 t18436))
(.left true 663256835937500000000000000
(.stop 127 t18721 t18436)
(.stop 95 t18720 t18436)))
(.left false 906250000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t18712 t18437)
(.stop 95 t18715 t18437))
(.left true 663256835937500000000000000
(.stop 127 t18721 t18437)
(.stop 95 t18720 t18437))))))
(.right false 85750000000000000000000000
(.stop 127 t18722 t18181)
(.left false 906250000000000000000000000
(.stop 127 t18723 t18182)
(.stop 159 t18724 t18182))))
(.left true 714277343750000000000000000
(.right false 85750000000000000000000000
(.left false 968750000000000000000000000
(.left true 663256835937500000000000000
(.right false 42875000000000000000000000
(.left false 953125000000000000000000000
(.stop 127 t18725 t18482)
(.stop 127 t18726 t18482))
(.left false 953125000000000000000000000
(.left true 638636474609375000000000000
(.stop 127 t18727 t18484)
(.stop 127 t18728 t18484))
(.left true 638636474609375000000000000
(.stop 127 t18729 t18484)
(.stop 127 t18730 t18484))))
(.stop 127 t18731 t18181))
(.left true 663256835937500000000000000
(.right false 42875000000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t18732 t18482)
(.stop 127 t18733 t18482))
(.left false 984375000000000000000000000
(.right true 105000000000000000000000000
(.stop 127 t18732 t18575)
(.stop 127 t18732 t18574))
(.right true 105000000000000000000000000
(.stop 127 t18733 t18575)
(.stop 127 t18733 t18574))))
(.stop 159 t18734 t18181)))
(.right true 105000000000000000000000000
(.left false 968750000000000000000000000
(.left true 663256835937500000000000000
(.right false 128625000000000000000000000
(.right true 61250000000000000000000000
(.stop 191 t18735 t18594)
(.stop 127 t18735 t18593))
(.right true 61250000000000000000000000
(.left false 953125000000000000000000000
(.stop 127 t18725 t18534)
(.stop 127 t18726 t18534))
(.stop 127 t18735 t18533)))
(.right false 128625000000000000000000000
(.stop 127 t18731 t18438)
(.stop 127 t18731 t18439)))
(.left true 663256835937500000000000000
(.right false 128625000000000000000000000
(.right true 61250000000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t18732 t18594)
(.stop 127 t18733 t18594))
(.stop 127 t18736 t18593))
(.right true 61250000000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t18732 t18534)
(.stop 127 t18733 t18534))
(.stop 127 t18736 t18533)))
(.right false 128625000000000000000000000
(.stop 127 t18734 t18438)
(.stop 127 t18734 t18439))))
(.right false 128625000000000000000000000
(.left false 968750000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t18735 t18436)
(.stop 95 t18731 t18436))
(.left true 663256835937500000000000000
(.stop 127 t18736 t18436)
(.stop 95 t18734 t18436)))
(.left false 968750000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t18735 t18437)
(.stop 95 t18731 t18437))
(.stop 191 t18737 t18437)))))
(.right false 85750000000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t18738 t18181)
(.stop 127 t18739 t18181))
(.left false 968750000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t18740 t18182)
(.stop 95 t18741 t18182))
(.right true 105000000000000000000000000
(.stop 127 t18739 t18435)
(.stop 127 t18739 t18434)))))))
(.left true 614609375000000000000000000
(.right false 257250000000000000000000000
(.left false 937500000000000000000000000
(.right true 105000000000000000000000000
(.left true 524433593750000000000000000
(.right true 61250000000000000000000000
(.left false 906250000000000000000000000
(.left true 482905273437500000000000000
(.right true 32812500000000000000000000
(.stop 127 t18632 t18617)
(.stop 127 t18632 t18616))
(.right true 32812500000000000000000000
(.right false 214375000000000000000000000
(.stop 159 t18633 t18621)
(.stop 191 t18633 t18619))
(.right false 214375000000000000000000000
(.stop 127 t18633 t18620)
(.stop 127 t18633 t18618))))
(.left true 482905273437500000000000000
(.right true 32812500000000000000000000
(.stop 127 t18634 t18617)
(.stop 127 t18634 t18616))
(.right true 32812500000000000000000000
(.right false 214375000000000000000000000
(.stop 191 t18635 t18621)
(.left true 503372802734375000000000000
(.stop 127 t18636 t18619)
(.stop 127 t18637 t18619)))
(.right false 214375000000000000000000000
(.stop 127 t18635 t18620)
(.stop 127 t18635 t18618)))))
(.right false 214375000000000000000000000
(.left false 906250000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t18632 t18496)
(.stop 159 t18633 t18496))
(.left true 482905273437500000000000000
(.stop 127 t18634 t18496)
(.stop 127 t18635 t18496)))
(.left false 906250000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t18632 t18497)
(.stop 159 t18633 t18497))
(.stop 191 t18696 t18497))))
(.right true 61250000000000000000000000
(.left false 906250000000000000000000000
(.left true 568334960937500000000000000
(.right false 214375000000000000000000000
(.right true 32812500000000000000000000
(.left true 546087646484375000000000000
(.stop 159 t18746 t18621)
(.stop 159 t18747 t18621))
(.stop 159 t18647 t18620))
(.right true 32812500000000000000000000
(.left true 546087646484375000000000000
(.left false 890625000000000000000000000
(.stop 127 t18643 t18619)
(.stop 127 t18644 t18619))
(.left false 890625000000000000000000000
(.stop 127 t18645 t18619)
(.stop 127 t18646 t18619)))
(.stop 127 t18647 t18618)))
(.right false 214375000000000000000000000
(.left true 591175537109375000000000000
(.right true 32812500000000000000000000
(.stop 191 t18655 t18621)
(.stop 127 t18655 t18620))
(.right true 32812500000000000000000000
(.stop 127 t18654 t18621)
(.stop 127 t18654 t18620)))
(.right true 32812500000000000000000000
(.left true 591175537109375000000000000
(.left false 890625000000000000000000000
(.stop 127 t18652 t18619)
(.stop 127 t18653 t18619))
(.stop 127 t18654 t18619))
(.stop 127 t18700 t18618))))
(.left true 568334960937500000000000000
(.right true 32812500000000000000000000
(.left true 546087646484375000000000000
(.left false 921875000000000000000000000
(.right false 214375000000000000000000000
(.stop 127 t18658 t18621)
(.stop 127 t18658 t18619))
(.right false 214375000000000000000000000
(.stop 127 t18659 t18621)
(.stop 127 t18659 t18619)))
(.left false 921875000000000000000000000
(.right false 214375000000000000000000000
(.stop 127 t18660 t18621)
(.stop 127 t18660 t18619))
(.right false 214375000000000000000000000
(.stop 127 t18661 t18621)
(.stop 159 t18661 t18619))))
(.right false 214375000000000000000000000
(.stop 159 t18666 t18620)
(.stop 127 t18666 t18618)))
(.right false 214375000000000000000000000
(.right true 32812500000000000000000000
(.left true 591175537109375000000000000
(.left false 921875000000000000000000000
(.stop 127 t18662 t18621)
(.stop 127 t18663 t18621))
(.stop 159 t18668 t18621))
(.stop 159 t18701 t18620))
(.right true 32812500000000000000000000
(.left true 591175537109375000000000000
(.left false 921875000000000000000000000
(.stop 127 t18662 t18619)
(.stop 127 t18663 t18619))
(.stop 159 t18668 t18619))
(.stop 127 t18701 t18618)))))
(.left false 906250000000000000000000000
(.right false 214375000000000000000000000
(.left true 568334960937500000000000000
(.stop 159 t18647 t18496)
(.stop 159 t18700 t18496))
(.left true 568334960937500000000000000
(.stop 159 t18647 t18497)
(.stop 159 t18700 t18497)))
(.right false 214375000000000000000000000
(.left true 568334960937500000000000000
(.stop 159 t18666 t18496)
(.stop 159 t18701 t18496))
(.left true 568334960937500000000000000
(.stop 159 t18666 t18497)
(.stop 159 t18701 t18497))))))
(.left true 524433593750000000000000000
(.right false 214375000000000000000000000
(.left false 906250000000000000000000000
(.stop 191 t18742 t18444)
(.stop 159 t18696 t18444))
(.left true 482905273437500000000000000
(.stop 159 t18743 t18445)
(.stop 191 t18744 t18445)))
(.right false 214375000000000000000000000
(.left false 906250000000000000000000000
(.stop 191 t18745 t18444)
(.stop 191 t18702 t18444))
(.left false 906250000000000000000000000
(.stop 191 t18745 t18445)
(.stop 191 t18702 t18445)))))
(.right true 105000000000000000000000000
(.left true 524433593750000000000000000
(.right true 61250000000000000000000000
(.left false 968750000000000000000000000
(.left true 482905273437500000000000000
(.stop 191 t18669 t18447)
(.right true 32812500000000000000000000
(.right false 214375000000000000000000000
(.stop 159 t18670 t18621)
(.stop 159 t18670 t18619))
(.stop 159 t18670 t18616)))
(.left true 482905273437500000000000000
(.stop 159 t18671 t18447)
(.right true 32812500000000000000000000
(.stop 159 t18672 t18617)
(.stop 127 t18672 t18616))))
(.right false 214375000000000000000000000
(.left false 968750000000000000000000000
(.stop 159 t18706 t18496)
(.stop 159 t18705 t18496))
(.left false 968750000000000000000000000
(.stop 159 t18706 t18497)
(.stop 159 t18705 t18497))))
(.right true 61250000000000000000000000
(.left false 968750000000000000000000000
(.left true 568334960937500000000000000
(.right true 32812500000000000000000000
(.left false 953125000000000000000000000
(.left true 546087646484375000000000000
(.right false 214375000000000000000000000
(.stop 127 t18675 t18621)
(.stop 127 t18675 t18619))
(.right false 214375000000000000000000000
(.stop 127 t18676 t18621)
(.stop 159 t18676 t18619)))
(.left true 546087646484375000000000000
(.stop 159 t18677 t18617)
(.right false 214375000000000000000000000
(.stop 127 t18678 t18621)
(.stop 127 t18678 t18619))))
(.right false 214375000000000000000000000
(.stop 159 t18683 t18620)
(.stop 127 t18683 t18618)))
(.right false 214375000000000000000000000
(.right true 32812500000000000000000000
(.left false 953125000000000000000000000
(.left true 591175537109375000000000000
(.stop 127 t18679 t18621)
(.stop 127 t18680 t18621))
(.left true 591175537109375000000000000
(.stop 127 t18681 t18621)
(.stop 127 t18682 t18621)))
(.stop 159 t18707 t18620))
(.right true 32812500000000000000000000
(.left false 953125000000000000000000000
(.left true 591175537109375000000000000
(.stop 127 t18679 t18619)
(.stop 127 t18680 t18619))
(.left true 591175537109375000000000000
(.stop 127 t18681 t18619)
(.stop 127 t18682 t18619)))
(.stop 127 t18707 t18618))))
(.left true 568334960937500000000000000
(.right true 32812500000000000000000000
(.left false 984375000000000000000000000
(.left true 546087646484375000000000000
(.stop 159 t18686 t18617)
(.stop 159 t18687 t18617))
(.left true 546087646484375000000000000
(.stop 127 t18688 t18617)
(.stop 159 t18689 t18617)))
(.right false 214375000000000000000000000
(.stop 127 t18694 t18620)
(.stop 127 t18694 t18618)))
(.right true 32812500000000000000000000
(.left false 984375000000000000000000000
(.left true 591175537109375000000000000
(.stop 159 t18690 t18617)
(.stop 159 t18691 t18617))
(.left true 591175537109375000000000000
(.stop 159 t18692 t18617)
(.stop 127 t18693 t18617)))
(.right false 214375000000000000000000000
(.stop 127 t18695 t18620)
(.stop 127 t18695 t18618)))))
(.left false 968750000000000000000000000
(.right false 214375000000000000000000000
(.left true 568334960937500000000000000
(.stop 159 t18683 t18496)
(.stop 159 t18707 t18496))
(.left true 568334960937500000000000000
(.stop 159 t18683 t18497)
(.stop 159 t18707 t18497)))
(.right false 214375000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t18694 t18496)
(.stop 127 t18695 t18496))
(.stop 191 t18709 t18497)))))
(.left true 524433593750000000000000000
(.right false 214375000000000000000000000
(.left false 968750000000000000000000000
(.stop 159 t18706 t18444)
(.stop 159 t18705 t18444))
(.left false 968750000000000000000000000
(.stop 159 t18706 t18445)
(.stop 159 t18705 t18445)))
(.right false 214375000000000000000000000
(.left false 968750000000000000000000000
(.stop 191 t18708 t18444)
(.stop 159 t18709 t18444))
(.left false 968750000000000000000000000
(.stop 191 t18708 t18445)
(.stop 159 t18709 t18445))))))
(.right true 105000000000000000000000000
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.right true 61250000000000000000000000
(.left false 906250000000000000000000000
(.left true 482905273437500000000000000
(.right true 32812500000000000000000000
(.stop 127 t18632 t18549)
(.stop 127 t18632 t18548))
(.right true 32812500000000000000000000
(.left true 503372802734375000000000000
(.stop 127 t18638 t18549)
(.left false 890625000000000000000000000
(.stop 127 t18639 t18549)
(.stop 159 t18640 t18549)))
(.stop 159 t18633 t18548)))
(.left true 482905273437500000000000000
(.right true 32812500000000000000000000
(.stop 127 t18634 t18549)
(.stop 127 t18634 t18548))
(.right true 32812500000000000000000000
(.left true 503372802734375000000000000
(.stop 127 t18636 t18549)
(.left false 921875000000000000000000000
(.stop 159 t18641 t18549)
(.stop 159 t18642 t18549)))
(.stop 159 t18635 t18548))))
(.left false 906250000000000000000000000
(.left true 482905273437500000000000000
(.stop 159 t18632 t18442)
(.right false 300125000000000000000000000
(.stop 159 t18633 t18626)
(.stop 159 t18633 t18627)))
(.right false 300125000000000000000000000
(.stop 191 t18696 t18626)
(.stop 159 t18696 t18627))))
(.right true 61250000000000000000000000
(.left false 906250000000000000000000000
(.left true 568334960937500000000000000
(.right true 32812500000000000000000000
(.left true 546087646484375000000000000
(.left false 890625000000000000000000000
(.stop 159 t18643 t18549)
(.right false 300125000000000000000000000
(.stop 127 t18644 t18756)
(.stop 159 t18644 t18757)))
(.left false 890625000000000000000000000
(.stop 159 t18645 t18549)
(.right false 300125000000000000000000000
(.stop 127 t18646 t18756)
(.stop 127 t18646 t18757))))
(.stop 159 t18647 t18548))
(.right true 32812500000000000000000000
(.left true 591175537109375000000000000
(.left false 890625000000000000000000000
(.stop 159 t18652 t18549)
(.right false 300125000000000000000000000
(.stop 127 t18653 t18756)
(.stop 127 t18653 t18757)))
(.left false 890625000000000000000000000
(.stop 127 t18656 t18549)
(.stop 127 t18657 t18549)))
(.stop 159 t18700 t18548)))
(.left true 568334960937500000000000000
(.right true 32812500000000000000000000
(.left true 546087646484375000000000000
(.left false 921875000000000000000000000
(.right false 300125000000000000000000000
(.stop 127 t18658 t18756)
(.stop 159 t18658 t18757))
(.right false 300125000000000000000000000
(.stop 159 t18659 t18756)
(.stop 159 t18659 t18757)))
(.left false 921875000000000000000000000
(.right false 300125000000000000000000000
(.stop 159 t18660 t18756)
(.stop 159 t18660 t18757))
(.right false 300125000000000000000000000
(.stop 159 t18661 t18756)
(.stop 159 t18661 t18757))))
(.stop 159 t18666 t18548))
(.right true 32812500000000000000000000
(.left true 591175537109375000000000000
(.left false 921875000000000000000000000
(.right false 300125000000000000000000000
(.stop 159 t18662 t18756)
(.stop 159 t18662 t18757))
(.right false 300125000000000000000000000
(.stop 159 t18663 t18756)
(.stop 159 t18663 t18757)))
(.left false 921875000000000000000000000
(.stop 159 t18664 t18549)
(.stop 159 t18665 t18549)))
(.stop 159 t18701 t18548))))
(.left false 906250000000000000000000000
(.left true 568334960937500000000000000
(.right false 300125000000000000000000000
(.stop 159 t18647 t18626)
(.stop 159 t18647 t18627))
(.right false 300125000000000000000000000
(.stop 159 t18700 t18626)
(.stop 159 t18700 t18627)))
(.left true 568334960937500000000000000
(.right false 300125000000000000000000000
(.stop 159 t18666 t18626)
(.stop 159 t18666 t18627))
(.right false 300125000000000000000000000
(.stop 159 t18701 t18626)
(.stop 159 t18701 t18627))))))
(.left true 524433593750000000000000000
(.right true 61250000000000000000000000
(.left false 968750000000000000000000000
(.left true 482905273437500000000000000
(.right true 32812500000000000000000000
(.stop 127 t18669 t18549)
(.stop 127 t18669 t18548))
(.right true 32812500000000000000000000
(.left false 953125000000000000000000000
(.stop 159 t18673 t18549)
(.stop 159 t18674 t18549))
(.stop 127 t18670 t18548)))
(.left true 482905273437500000000000000
(.stop 159 t18671 t18443)
(.right true 32812500000000000000000000
(.stop 159 t18672 t18549)
(.stop 127 t18672 t18548))))
(.left false 968750000000000000000000000
(.right false 300125000000000000000000000
(.stop 159 t18706 t18626)
(.stop 159 t18706 t18627))
(.right false 300125000000000000000000000
(.stop 159 t18705 t18626)
(.stop 159 t18705 t18627))))
(.right true 61250000000000000000000000
(.left false 968750000000000000000000000
(.left true 568334960937500000000000000
(.right true 32812500000000000000000000
(.left false 953125000000000000000000000
(.left true 546087646484375000000000000
(.right false 300125000000000000000000000
(.stop 127 t18675 t18756)
(.stop 159 t18675 t18757))
(.right false 300125000000000000000000000
(.stop 159 t18676 t18756)
(.stop 159 t18676 t18757)))
(.left true 546087646484375000000000000
(.stop 159 t18677 t18549)
(.right false 300125000000000000000000000
(.stop 159 t18678 t18756)
(.stop 159 t18678 t18757))))
(.stop 159 t18683 t18548))
(.right true 32812500000000000000000000
(.left false 953125000000000000000000000
(.left true 591175537109375000000000000
(.right false 300125000000000000000000000
(.stop 159 t18679 t18756)
(.stop 159 t18679 t18757))
(.stop 159 t18680 t18549))
(.left true 591175537109375000000000000
(.right false 300125000000000000000000000
(.stop 127 t18681 t18756)
(.stop 159 t18681 t18757))
(.stop 159 t18682 t18549)))
(.stop 159 t18707 t18548)))
(.left true 568334960937500000000000000
(.right true 32812500000000000000000000
(.left false 984375000000000000000000000
(.left true 546087646484375000000000000
(.stop 159 t18686 t18549)
(.stop 159 t18687 t18549))
(.left true 546087646484375000000000000
(.stop 127 t18688 t18549)
(.stop 159 t18689 t18549)))
(.stop 159 t18694 t18548))
(.right true 32812500000000000000000000
(.left false 984375000000000000000000000
(.left true 591175537109375000000000000
(.stop 159 t18690 t18549)
(.stop 159 t18691 t18549))
(.left true 591175537109375000000000000
(.stop 159 t18692 t18549)
(.stop 127 t18693 t18549)))
(.stop 159 t18695 t18548))))
(.left false 968750000000000000000000000
(.left true 568334960937500000000000000
(.right false 300125000000000000000000000
(.stop 159 t18683 t18626)
(.stop 159 t18683 t18627))
(.right false 300125000000000000000000000
(.stop 159 t18707 t18626)
(.stop 159 t18707 t18627)))
(.left true 568334960937500000000000000
(.stop 191 t18694 t18442)
(.stop 159 t18695 t18442))))))
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.right false 300125000000000000000000000
(.right true 131250000000000000000000000
(.stop 255 t18748 t18750)
(.stop 159 t18748 t18749))
(.right true 131250000000000000000000000
(.stop 191 t18748 t18624)
(.stop 191 t18748 t18623)))
(.right false 300125000000000000000000000
(.left true 568334960937500000000000000
(.left false 906250000000000000000000000
(.stop 159 t18647 t18450)
(.stop 159 t18666 t18450))
(.left false 906250000000000000000000000
(.stop 159 t18700 t18450)
(.stop 159 t18701 t18450)))
(.right true 131250000000000000000000000
(.left true 568334960937500000000000000
(.stop 191 t18752 t18624)
(.stop 191 t18753 t18624))
(.stop 255 t18751 t18623))))
(.left true 524433593750000000000000000
(.right false 300125000000000000000000000
(.right true 131250000000000000000000000
(.stop 159 t18754 t18750)
(.stop 159 t18754 t18749))
(.right true 131250000000000000000000000
(.stop 159 t18754 t18624)
(.stop 159 t18754 t18623)))
(.right false 300125000000000000000000000
(.left false 968750000000000000000000000
(.stop 191 t18708 t18450)
(.stop 191 t18709 t18450))
(.right true 131250000000000000000000000
(.stop 255 t18755 t18624)
(.stop 191 t18755 t18623)))))))
(.right false 257250000000000000000000000
(.left false 937500000000000000000000000
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left false 906250000000000000000000000
(.left true 663256835937500000000000000
(.right false 214375000000000000000000000
(.stop 159 t18712 t18610)
(.stop 159 t18712 t18611))
(.stop 127 t18715 t18447))
(.left true 663256835937500000000000000
(.right false 214375000000000000000000000
(.left true 638636474609375000000000000
(.stop 159 t18716 t18610)
(.stop 127 t18717 t18610))
(.right true 32812500000000000000000000
(.stop 127 t18721 t18619)
(.stop 127 t18721 t18618)))
(.stop 127 t18720 t18447)))
(.left false 906250000000000000000000000
(.left true 663256835937500000000000000
(.right false 214375000000000000000000000
(.stop 127 t18712 t18496)
(.stop 127 t18712 t18497))
(.stop 127 t18715 t18446))
(.left true 663256835937500000000000000
(.right false 214375000000000000000000000
(.stop 127 t18721 t18496)
(.stop 127 t18721 t18497))
(.stop 127 t18720 t18446))))
(.right false 214375000000000000000000000
(.left false 906250000000000000000000000
(.stop 159 t18758 t18444)
(.stop 191 t18759 t18444))
(.left false 906250000000000000000000000
(.stop 191 t18758 t18445)
(.stop 191 t18759 t18445))))
(.right true 105000000000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t18723 t18362)
(.stop 159 t18724 t18362))
(.stop 255 t18722 t18361)))
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left false 968750000000000000000000000
(.left true 663256835937500000000000000
(.right false 214375000000000000000000000
(.left false 953125000000000000000000000
(.stop 159 t18725 t18610)
(.stop 159 t18726 t18610))
(.right true 32812500000000000000000000
(.stop 159 t18735 t18619)
(.stop 127 t18735 t18618)))
(.stop 127 t18731 t18447))
(.left true 663256835937500000000000000
(.right false 214375000000000000000000000
(.left false 984375000000000000000000000
(.stop 159 t18732 t18610)
(.stop 159 t18733 t18610))
(.right true 32812500000000000000000000
(.stop 159 t18736 t18619)
(.stop 127 t18736 t18618)))
(.stop 127 t18734 t18447)))
(.left false 968750000000000000000000000
(.left true 663256835937500000000000000
(.right false 214375000000000000000000000
(.stop 127 t18735 t18496)
(.stop 127 t18735 t18497))
(.stop 127 t18731 t18446))
(.left true 663256835937500000000000000
(.right false 214375000000000000000000000
(.stop 127 t18736 t18496)
(.stop 127 t18736 t18497))
(.stop 127 t18734 t18446))))
(.right false 214375000000000000000000000
(.left false 968750000000000000000000000
(.stop 191 t18760 t18444)
(.stop 159 t18737 t18444))
(.left false 968750000000000000000000000
(.stop 159 t18760 t18445)
(.stop 159 t18737 t18445))))
(.right true 105000000000000000000000000
(.left false 968750000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t18740 t18362)
(.stop 95 t18741 t18362))
(.right true 61250000000000000000000000
(.stop 127 t18739 t18447)
(.stop 127 t18739 t18446)))
(.right false 214375000000000000000000000
(.stop 127 t18761 t18444)
(.stop 127 t18761 t18445)))))
(.left false 937500000000000000000000000
(.right true 105000000000000000000000000
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.left false 906250000000000000000000000
(.left true 663256835937500000000000000
(.right true 32812500000000000000000000
(.stop 127 t18712 t18549)
(.stop 127 t18712 t18548))
(.stop 127 t18715 t18443))
(.left true 663256835937500000000000000
(.right true 32812500000000000000000000
(.left true 638636474609375000000000000
(.stop 127 t18716 t18549)
(.stop 127 t18717 t18549))
(.stop 127 t18721 t18548))
(.stop 127 t18720 t18443)))
(.left false 906250000000000000000000000
(.left true 663256835937500000000000000
(.stop 159 t18712 t18442)
(.stop 127 t18715 t18442))
(.left true 663256835937500000000000000
(.stop 159 t18721 t18442)
(.stop 127 t18720 t18442))))
(.right true 61250000000000000000000000
(.stop 127 t18722 t18443)
(.stop 127 t18722 t18442)))
(.left true 714277343750000000000000000
(.right false 300125000000000000000000000
(.left false 906250000000000000000000000
(.stop 191 t18758 t18450)
(.stop 191 t18759 t18450))
(.left true 663256835937500000000000000
(.stop 319 t18762 t18451)
(.stop 159 t18763 t18451)))
(.stop 159 t18722 t18178)))
(.right true 105000000000000000000000000
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.left false 968750000000000000000000000
(.left true 663256835937500000000000000
(.right true 32812500000000000000000000
(.left false 953125000000000000000000000
(.stop 127 t18725 t18549)
(.stop 127 t18726 t18549))
(.stop 127 t18735 t18548))
(.stop 127 t18731 t18443))
(.left true 663256835937500000000000000
(.right true 32812500000000000000000000
(.left false 984375000000000000000000000
(.stop 159 t18732 t18549)
(.stop 127 t18733 t18549))
(.stop 127 t18736 t18548))
(.stop 127 t18734 t18443)))
(.left false 968750000000000000000000000
(.left true 663256835937500000000000000
(.stop 159 t18735 t18442)
(.stop 127 t18731 t18442))
(.left true 663256835937500000000000000
(.stop 159 t18736 t18442)
(.stop 127 t18734 t18442))))
(.right true 61250000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t18738 t18443)
(.stop 127 t18739 t18443))
(.stop 159 t18761 t18442)))
(.left true 714277343750000000000000000
(.right false 300125000000000000000000000
(.left false 968750000000000000000000000
(.stop 191 t18760 t18450)
(.stop 159 t18737 t18450))
(.left false 968750000000000000000000000
(.stop 191 t18760 t18451)
(.stop 159 t18737 t18451)))
(.left false 968750000000000000000000000
(.stop 127 t18738 t18178)
(.stop 127 t18739 t18178)))))))))
(.left false 875000000000000000000000000
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.right false 428750000000000000000000000
(.left true 482905273437500000000000000
(.left false 781250000000000000000000000
(.stop 127 t18562 t18456)
(.stop 159 t18560 t18456))
(.left false 781250000000000000000000000
(.stop 159 t18563 t18456)
(.right true 32812500000000000000000000
(.stop 127 t18561 t18555)
(.stop 127 t18561 t18554))))
(.left true 482905273437500000000000000
(.right true 32812500000000000000000000
(.stop 127 t18589 t18557)
(.stop 127 t18589 t18556))
(.left false 781250000000000000000000000
(.stop 159 t18563 t18457)
(.right true 32812500000000000000000000
(.stop 127 t18561 t18557)
(.stop 127 t18561 t18556)))))
(.right false 428750000000000000000000000
(.left true 568334960937500000000000000
(.left false 781250000000000000000000000
(.stop 127 t18564 t18456)
(.right true 32812500000000000000000000
(.stop 127 t18565 t18555)
(.stop 127 t18565 t18554)))
(.left false 781250000000000000000000000
(.stop 127 t18566 t18456)
(.stop 159 t18567 t18456)))
(.left true 568334960937500000000000000
(.left false 781250000000000000000000000
(.stop 159 t18564 t18457)
(.right true 32812500000000000000000000
(.stop 127 t18565 t18557)
(.stop 127 t18565 t18556)))
(.left false 781250000000000000000000000
(.stop 127 t18566 t18457)
(.right true 32812500000000000000000000
(.stop 127 t18567 t18557)
(.stop 127 t18567 t18556))))))
(.left true 524433593750000000000000000
(.right false 428750000000000000000000000
(.left false 843750000000000000000000000
(.left true 482905273437500000000000000
(.right true 32812500000000000000000000
(.stop 127 t18568 t18555)
(.stop 127 t18568 t18554))
(.right true 32812500000000000000000000
(.stop 159 t18569 t18555)
(.stop 127 t18569 t18554)))
(.left true 482905273437500000000000000
(.right true 32812500000000000000000000
(.stop 127 t18570 t18555)
(.stop 127 t18570 t18554))
(.right true 32812500000000000000000000
(.left true 503372802734375000000000000
(.stop 127 t18576 t18555)
(.stop 159 t18577 t18555))
(.stop 127 t18571 t18554))))
(.right true 32812500000000000000000000
(.left false 843750000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t18568 t18557)
(.stop 159 t18569 t18557))
(.left true 482905273437500000000000000
(.stop 127 t18570 t18557)
(.left true 503372802734375000000000000
(.stop 127 t18576 t18557)
(.stop 159 t18577 t18557))))
(.left true 482905273437500000000000000
(.stop 127 t18612 t18556)
(.stop 159 t18613 t18556))))
(.right false 428750000000000000000000000
(.left false 843750000000000000000000000
(.left true 568334960937500000000000000
(.right true 32812500000000000000000000
(.stop 159 t18578 t18555)
(.stop 127 t18578 t18554))
(.right true 32812500000000000000000000
(.stop 127 t18579 t18555)
(.stop 127 t18579 t18554)))
(.left true 568334960937500000000000000
(.right true 32812500000000000000000000
(.left true 546087646484375000000000000
(.left false 859375000000000000000000000
(.stop 127 t18582 t18555)
(.stop 159 t18583 t18555))
(.left false 859375000000000000000000000
(.stop 127 t18584 t18555)
(.stop 159 t18585 t18555)))
(.stop 127 t18586 t18554))
(.right true 32812500000000000000000000
(.left true 591175537109375000000000000
(.stop 159 t18587 t18555)
(.stop 127 t18588 t18555))
(.stop 127 t18595 t18554))))
(.left false 843750000000000000000000000
(.left true 568334960937500000000000000
(.right true 32812500000000000000000000
(.stop 159 t18578 t18557)
(.stop 127 t18578 t18556))
(.right true 32812500000000000000000000
(.stop 127 t18579 t18557)
(.stop 127 t18579 t18556)))
(.left true 568334960937500000000000000
(.right true 32812500000000000000000000
(.left true 546087646484375000000000000
(.left false 859375000000000000000000000
(.stop 127 t18582 t18557)
(.stop 159 t18583 t18557))
(.left false 859375000000000000000000000
(.stop 127 t18584 t18557)
(.stop 159 t18585 t18557)))
(.stop 127 t18586 t18556))
(.right true 32812500000000000000000000
(.left true 591175537109375000000000000
(.stop 191 t18587 t18557)
(.stop 127 t18588 t18557))
(.stop 127 t18595 t18556)))))))
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.right false 428750000000000000000000000
(.left true 482905273437500000000000000
(.stop 159 t18589 t18375)
(.left false 781250000000000000000000000
(.stop 159 t18563 t18375)
(.stop 159 t18561 t18375)))
(.left true 482905273437500000000000000
(.stop 159 t18589 t18376)
(.left false 781250000000000000000000000
(.stop 159 t18563 t18376)
(.stop 159 t18561 t18376))))
(.right false 428750000000000000000000000
(.left true 568334960937500000000000000
(.left false 781250000000000000000000000
(.stop 159 t18564 t18375)
(.stop 159 t18565 t18375))
(.left false 781250000000000000000000000
(.stop 127 t18566 t18375)
(.stop 159 t18567 t18375)))
(.left true 568334960937500000000000000
(.left false 781250000000000000000000000
(.stop 159 t18564 t18376)
(.stop 159 t18565 t18376))
(.left false 781250000000000000000000000
(.stop 127 t18566 t18376)
(.stop 159 t18567 t18376)))))
(.left true 524433593750000000000000000
(.right false 428750000000000000000000000
(.left true 482905273437500000000000000
(.stop 191 t18612 t18375)
(.left false 843750000000000000000000000
(.stop 159 t18569 t18375)
(.stop 191 t18571 t18375)))
(.left true 482905273437500000000000000
(.stop 159 t18612 t18376)
(.left false 843750000000000000000000000
(.stop 159 t18569 t18376)
(.stop 159 t18571 t18376))))
(.right false 428750000000000000000000000
(.left true 568334960937500000000000000
(.left false 843750000000000000000000000
(.stop 191 t18578 t18375)
(.stop 191 t18586 t18375))
(.left false 843750000000000000000000000
(.stop 159 t18579 t18375)
(.stop 159 t18595 t18375)))
(.left true 568334960937500000000000000
(.left false 843750000000000000000000000
(.stop 159 t18578 t18376)
(.stop 159 t18586 t18376))
(.left false 843750000000000000000000000
(.stop 159 t18579 t18376)
(.stop 159 t18595 t18376)))))))
(.right false 428750000000000000000000000
(.left true 524433593750000000000000000
(.left false 812500000000000000000000000
(.right true 131250000000000000000000000
(.left true 482905273437500000000000000
(.stop 191 t18589 t18455)
(.stop 255 t18590 t18455))
(.left true 482905273437500000000000000
(.stop 191 t18589 t18454)
(.stop 255 t18590 t18454)))
(.right true 131250000000000000000000000
(.left true 482905273437500000000000000
(.stop 191 t18612 t18455)
(.stop 319 t18613 t18455))
(.right false 385875000000000000000000000
(.stop 255 t18625 t18764)
(.stop 255 t18625 t18765))))
(.left false 812500000000000000000000000
(.right true 131250000000000000000000000
(.left true 568334960937500000000000000
(.stop 255 t18591 t18455)
(.stop 255 t18592 t18455))
(.left true 568334960937500000000000000
(.stop 255 t18591 t18454)
(.stop 255 t18592 t18454)))
(.right true 131250000000000000000000000
(.left true 568334960937500000000000000
(.left false 843750000000000000000000000
(.stop 191 t18578 t18455)
(.stop 191 t18586 t18455))
(.left false 843750000000000000000000000
(.stop 159 t18579 t18455)
(.stop 191 t18595 t18455)))
(.left true 568334960937500000000000000
(.stop 319 t18614 t18454)
(.stop 255 t18615 t18454)))))
(.left true 524433593750000000000000000
(.left false 812500000000000000000000000
(.right true 131250000000000000000000000
(.left true 482905273437500000000000000
(.stop 191 t18589 t18453)
(.stop 255 t18590 t18453))
(.left true 482905273437500000000000000
(.stop 191 t18589 t18452)
(.stop 255 t18590 t18452)))
(.right true 131250000000000000000000000
(.left true 482905273437500000000000000
(.stop 191 t18612 t18453)
(.stop 255 t18613 t18453))
(.left true 482905273437500000000000000
(.stop 191 t18612 t18452)
(.stop 255 t18613 t18452))))
(.left false 812500000000000000000000000
(.right true 131250000000000000000000000
(.left true 568334960937500000000000000
(.stop 255 t18591 t18453)
(.stop 191 t18592 t18453))
(.left true 568334960937500000000000000
(.stop 255 t18591 t18452)
(.stop 255 t18592 t18452)))
(.right true 131250000000000000000000000
(.left true 568334960937500000000000000
(.stop 255 t18614 t18453)
(.stop 255 t18615 t18453))
(.left true 568334960937500000000000000
(.stop 255 t18614 t18452)
(.stop 255 t18615 t18452)))))))
(.right true 105000000000000000000000000
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.right false 428750000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t18600 t18456)
(.stop 95 t18603 t18456))
(.left true 663256835937500000000000000
(.stop 159 t18600 t18457)
(.stop 95 t18603 t18457)))
(.right false 428750000000000000000000000
(.left true 663256835937500000000000000
(.stop 159 t18600 t18375)
(.stop 127 t18603 t18375))
(.left true 663256835937500000000000000
(.stop 159 t18600 t18376)
(.stop 127 t18603 t18376))))
(.right true 61250000000000000000000000
(.stop 95 t18604 t18372)
(.stop 127 t18604 t18371)))
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.right false 428750000000000000000000000
(.left false 843750000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t18605 t18456)
(.stop 95 t18606 t18456))
(.left true 663256835937500000000000000
(.right true 32812500000000000000000000
(.stop 127 t18607 t18555)
(.stop 127 t18607 t18554))
(.stop 127 t18608 t18456)))
(.left false 843750000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t18605 t18457)
(.stop 95 t18606 t18457))
(.left true 663256835937500000000000000
(.right true 32812500000000000000000000
(.stop 127 t18607 t18557)
(.stop 127 t18607 t18556))
(.stop 127 t18608 t18457))))
(.right false 428750000000000000000000000
(.left true 663256835937500000000000000
(.left false 843750000000000000000000000
(.stop 127 t18605 t18375)
(.stop 159 t18607 t18375))
(.stop 127 t18631 t18375))
(.left true 663256835937500000000000000
(.stop 191 t18630 t18376)
(.stop 127 t18631 t18376))))
(.right true 61250000000000000000000000
(.stop 159 t18609 t18372)
(.right false 428750000000000000000000000
(.stop 127 t18609 t18375)
(.stop 127 t18609 t18376)))))
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.right false 428750000000000000000000000
(.left true 663256835937500000000000000
(.left false 781250000000000000000000000
(.stop 159 t18601 t18185)
(.stop 159 t18602 t18185))
(.stop 127 t18603 t18185))
(.left true 663256835937500000000000000
(.right true 131250000000000000000000000
(.stop 159 t18600 t18453)
(.stop 191 t18600 t18452))
(.stop 159 t18603 t18187)))
(.right false 428750000000000000000000000
(.stop 127 t18604 t18185)
(.stop 127 t18604 t18187)))
(.left true 714277343750000000000000000
(.right false 428750000000000000000000000
(.left true 663256835937500000000000000
(.right true 131250000000000000000000000
(.stop 191 t18630 t18455)
(.stop 191 t18630 t18454))
(.stop 191 t18631 t18185))
(.right true 131250000000000000000000000
(.left true 663256835937500000000000000
(.stop 191 t18630 t18453)
(.stop 159 t18631 t18453))
(.left true 663256835937500000000000000
(.stop 191 t18630 t18452)
(.stop 159 t18631 t18452))))
(.right false 428750000000000000000000000
(.stop 127 t18609 t18185)
(.stop 159 t18609 t18187))))))
(.left true 614609375000000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.right true 32812500000000000000000000
(.left true 482905273437500000000000000
(.left false 781250000000000000000000000
(.stop 127 t18562 t18467)
(.stop 127 t18560 t18467))
(.left false 781250000000000000000000000
(.stop 127 t18563 t18467)
(.right false 600250000000000000000000000
(.stop 127 t18561 t18775)
(.stop 127 t18561 t18515))))
(.right false 600250000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t18589 t18774)
(.stop 159 t18590 t18774))
(.left true 482905273437500000000000000
(.stop 127 t18589 t18514)
(.stop 127 t18590 t18514))))
(.right false 600250000000000000000000000
(.left true 568334960937500000000000000
(.left false 781250000000000000000000000
(.stop 159 t18564 t18512)
(.right true 32812500000000000000000000
(.stop 127 t18565 t18775)
(.stop 127 t18565 t18774)))
(.left false 781250000000000000000000000
(.stop 127 t18566 t18512)
(.right true 32812500000000000000000000
(.stop 127 t18567 t18775)
(.stop 127 t18567 t18774))))
(.left true 568334960937500000000000000
(.left false 781250000000000000000000000
(.stop 159 t18564 t18513)
(.right true 32812500000000000000000000
(.stop 127 t18565 t18515)
(.stop 127 t18565 t18514)))
(.left false 781250000000000000000000000
(.stop 127 t18566 t18513)
(.right true 32812500000000000000000000
(.stop 127 t18567 t18515)
(.stop 127 t18567 t18514))))))
(.left true 524433593750000000000000000
(.right true 32812500000000000000000000
(.left false 843750000000000000000000000
(.left true 482905273437500000000000000
(.stop 159 t18568 t18467)
(.right false 600250000000000000000000000
(.stop 159 t18569 t18775)
(.stop 159 t18569 t18515)))
(.left true 482905273437500000000000000
(.right false 600250000000000000000000000
(.stop 127 t18570 t18775)
(.stop 127 t18570 t18515))
(.right false 600250000000000000000000000
(.right true 16953125000000000000000000
(.stop 159 t18571 t18777)
(.stop 127 t18571 t18776))
(.right true 16953125000000000000000000
(.stop 159 t18571 t18779)
(.stop 127 t18571 t18778)))))
(.right false 600250000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t18612 t18774)
(.stop 159 t18613 t18774))
(.left true 482905273437500000000000000
(.stop 127 t18612 t18514)
(.stop 159 t18613 t18514))))
(.right false 600250000000000000000000000
(.left true 568334960937500000000000000
(.left false 843750000000000000000000000
(.right true 32812500000000000000000000
(.stop 159 t18578 t18775)
(.stop 127 t18578 t18774))
(.right true 32812500000000000000000000
(.left true 546087646484375000000000000
(.left false 859375000000000000000000000
(.stop 127 t18582 t18775)
(.stop 159 t18583 t18775))
(.left false 859375000000000000000000000
(.stop 127 t18584 t18775)
(.stop 159 t18585 t18775)))
(.stop 127 t18586 t18774)))
(.left false 843750000000000000000000000
(.right true 32812500000000000000000000
(.stop 127 t18579 t18775)
(.stop 127 t18579 t18774))
(.right true 32812500000000000000000000
(.left true 591175537109375000000000000
(.left false 859375000000000000000000000
(.stop 127 t18780 t18775)
(.stop 127 t18781 t18775))
(.stop 127 t18588 t18775))
(.stop 127 t18595 t18774))))
(.left true 568334960937500000000000000
(.right true 32812500000000000000000000
(.left false 843750000000000000000000000
(.stop 159 t18578 t18515)
(.left true 546087646484375000000000000
(.right true 16953125000000000000000000
(.stop 127 t18596 t18779)
(.stop 127 t18596 t18778))
(.left false 859375000000000000000000000
(.stop 127 t18584 t18515)
(.stop 159 t18585 t18515))))
(.stop 159 t18614 t18514))
(.left false 843750000000000000000000000
(.right true 32812500000000000000000000
(.stop 159 t18579 t18515)
(.stop 127 t18579 t18514))
(.right true 32812500000000000000000000
(.left true 591175537109375000000000000
(.left false 859375000000000000000000000
(.stop 127 t18780 t18515)
(.stop 127 t18781 t18515))
(.stop 127 t18588 t18515))
(.stop 127 t18595 t18514)))))))
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.left true 482905273437500000000000000
(.stop 159 t18589 t18464)
(.stop 191 t18590 t18464))
(.right true 85312500000000000000000000
(.stop 159 t18622 t18771)
(.stop 159 t18622 t18770)))
(.right false 600250000000000000000000000
(.left true 568334960937500000000000000
(.stop 255 t18591 t18464)
(.stop 191 t18592 t18464))
(.left true 568334960937500000000000000
(.stop 191 t18591 t18465)
(.stop 191 t18592 t18465))))
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.right true 85312500000000000000000000
(.stop 191 t18625 t18773)
(.stop 159 t18625 t18772))
(.right true 85312500000000000000000000
(.stop 159 t18625 t18771)
(.stop 159 t18625 t18770)))
(.right false 600250000000000000000000000
(.left true 568334960937500000000000000
(.left false 843750000000000000000000000
(.stop 159 t18578 t18464)
(.stop 159 t18586 t18464))
(.left false 843750000000000000000000000
(.stop 159 t18579 t18464)
(.stop 159 t18595 t18464)))
(.left true 568334960937500000000000000
(.right true 85312500000000000000000000
(.stop 159 t18614 t18771)
(.stop 159 t18614 t18770))
(.stop 255 t18615 t18465))))))
(.left true 524433593750000000000000000
(.left false 812500000000000000000000000
(.right true 131250000000000000000000000
(.right false 600250000000000000000000000
(.left true 482905273437500000000000000
(.stop 191 t18589 t18462)
(.stop 255 t18590 t18462))
(.left true 482905273437500000000000000
(.stop 191 t18589 t18463)
(.stop 255 t18590 t18463)))
(.right false 600250000000000000000000000
(.left true 482905273437500000000000000
(.stop 191 t18589 t18460)
(.stop 255 t18590 t18460))
(.left true 482905273437500000000000000
(.stop 255 t18589 t18461)
(.stop 255 t18590 t18461))))
(.right true 131250000000000000000000000
(.right false 600250000000000000000000000
(.right true 120312500000000000000000000
(.stop 191 t18625 t18767)
(.stop 255 t18625 t18766))
(.right true 120312500000000000000000000
(.stop 191 t18625 t18769)
(.stop 191 t18625 t18768)))
(.right false 600250000000000000000000000
(.left true 482905273437500000000000000
(.stop 191 t18612 t18460)
(.stop 255 t18613 t18460))
(.left true 482905273437500000000000000
(.stop 191 t18612 t18461)
(.stop 255 t18613 t18461)))))
(.left false 812500000000000000000000000
(.right false 600250000000000000000000000
(.right true 131250000000000000000000000
(.left true 568334960937500000000000000
(.stop 255 t18591 t18462)
(.stop 191 t18592 t18462))
(.left true 568334960937500000000000000
(.stop 255 t18591 t18460)
(.stop 255 t18592 t18460)))
(.right true 131250000000000000000000000
(.left true 568334960937500000000000000
(.stop 255 t18591 t18463)
(.stop 191 t18592 t18463))
(.left true 568334960937500000000000000
(.stop 255 t18591 t18461)
(.stop 255 t18592 t18461))))
(.right true 131250000000000000000000000
(.right false 600250000000000000000000000
(.left true 568334960937500000000000000
(.stop 255 t18614 t18462)
(.stop 255 t18615 t18462))
(.left true 568334960937500000000000000
(.stop 255 t18614 t18463)
(.stop 255 t18615 t18463)))
(.right false 600250000000000000000000000
(.left true 568334960937500000000000000
(.stop 255 t18614 t18460)
(.stop 255 t18615 t18460))
(.left true 568334960937500000000000000
(.stop 255 t18614 t18461)
(.stop 255 t18615 t18461)))))))
(.right true 105000000000000000000000000
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.left true 663256835937500000000000000
(.left false 781250000000000000000000000
(.stop 127 t18601 t18190)
(.right false 600250000000000000000000000
(.stop 127 t18602 t18512)
(.stop 127 t18602 t18513)))
(.stop 127 t18603 t18190))
(.right false 600250000000000000000000000
(.left true 663256835937500000000000000
(.stop 159 t18600 t18464)
(.stop 127 t18603 t18464))
(.left true 663256835937500000000000000
(.stop 159 t18600 t18465)
(.stop 127 t18603 t18465))))
(.right true 61250000000000000000000000
(.stop 95 t18604 t18190)
(.stop 127 t18604 t18189)))
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.left false 843750000000000000000000000
(.left true 663256835937500000000000000
(.right false 600250000000000000000000000
(.stop 127 t18605 t18512)
(.stop 159 t18605 t18513))
(.stop 127 t18606 t18190))
(.left true 663256835937500000000000000
(.right false 600250000000000000000000000
(.right true 32812500000000000000000000
(.stop 127 t18607 t18775)
(.stop 127 t18607 t18774))
(.right true 32812500000000000000000000
(.stop 127 t18607 t18515)
(.stop 127 t18607 t18514)))
(.stop 127 t18608 t18190)))
(.right false 600250000000000000000000000
(.left true 663256835937500000000000000
(.stop 159 t18630 t18464)
(.stop 127 t18631 t18464))
(.left true 663256835937500000000000000
(.stop 159 t18630 t18465)
(.stop 127 t18631 t18465))))
(.right true 61250000000000000000000000
(.stop 127 t18609 t18190)
(.stop 159 t18609 t18189))))
(.left true 714277343750000000000000000
(.left false 812500000000000000000000000
(.right false 600250000000000000000000000
(.right true 131250000000000000000000000
(.left true 663256835937500000000000000
(.stop 159 t18600 t18462)
(.stop 127 t18603 t18462))
(.left true 663256835937500000000000000
(.stop 191 t18600 t18460)
(.stop 127 t18603 t18460)))
(.right true 131250000000000000000000000
(.stop 255 t18782 t18463)
(.left true 663256835937500000000000000
(.stop 191 t18600 t18461)
(.stop 159 t18603 t18461))))
(.right false 600250000000000000000000000
(.right true 131250000000000000000000000
(.left true 663256835937500000000000000
(.stop 191 t18630 t18462)
(.stop 159 t18631 t18462))
(.left true 663256835937500000000000000
(.stop 191 t18630 t18460)
(.stop 159 t18631 t18460)))
(.right true 131250000000000000000000000
(.left true 663256835937500000000000000
(.stop 191 t18630 t18463)
(.stop 159 t18631 t18463))
(.left true 663256835937500000000000000
(.stop 191 t18630 t18461)
(.stop 159 t18631 t18461)))))
(.left false 812500000000000000000000000
(.right false 600250000000000000000000000
(.stop 127 t18604 t18383)
(.stop 127 t18604 t18384))
(.right false 600250000000000000000000000
(.stop 159 t18609 t18383)
(.stop 159 t18609 t18384)))))))
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.right false 428750000000000000000000000
(.left false 906250000000000000000000000
(.right true 32812500000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t18632 t18555)
(.left true 503372802734375000000000000
(.stop 127 t18638 t18555)
(.left false 890625000000000000000000000
(.stop 159 t18639 t18555)
(.stop 159 t18640 t18555))))
(.left true 482905273437500000000000000
(.stop 127 t18632 t18554)
(.stop 127 t18633 t18554)))
(.right true 32812500000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t18634 t18555)
(.left true 503372802734375000000000000
(.stop 127 t18636 t18555)
(.left false 921875000000000000000000000
(.stop 159 t18641 t18555)
(.stop 159 t18642 t18555))))
(.left true 482905273437500000000000000
(.stop 127 t18634 t18554)
(.stop 127 t18635 t18554))))
(.right true 32812500000000000000000000
(.left false 906250000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t18632 t18557)
(.left true 503372802734375000000000000
(.stop 127 t18638 t18557)
(.left false 890625000000000000000000000
(.stop 159 t18639 t18557)
(.stop 159 t18640 t18557))))
(.left true 482905273437500000000000000
(.stop 127 t18634 t18557)
(.left true 503372802734375000000000000
(.stop 127 t18636 t18557)
(.left false 921875000000000000000000000
(.stop 159 t18641 t18557)
(.stop 159 t18642 t18557)))))
(.left false 906250000000000000000000000
(.stop 191 t18742 t18556)
(.stop 159 t18696 t18556))))
(.right false 428750000000000000000000000
(.left false 906250000000000000000000000
(.left true 568334960937500000000000000
(.right true 32812500000000000000000000
(.left true 546087646484375000000000000
(.left false 890625000000000000000000000
(.stop 159 t18643 t18555)
(.right true 16953125000000000000000000
(.stop 127 t18644 t18788)
(.stop 127 t18644 t18787)))
(.left false 890625000000000000000000000
(.stop 159 t18645 t18555)
(.right true 16953125000000000000000000
(.stop 127 t18646 t18788)
(.stop 127 t18646 t18787))))
(.stop 159 t18647 t18554))
(.right true 32812500000000000000000000
(.left true 591175537109375000000000000
(.left false 890625000000000000000000000
(.stop 159 t18652 t18555)
(.right true 16953125000000000000000000
(.stop 127 t18653 t18788)
(.stop 127 t18653 t18787)))
(.left false 890625000000000000000000000
(.stop 127 t18656 t18555)
(.stop 127 t18657 t18555)))
(.stop 127 t18700 t18554)))
(.left true 568334960937500000000000000
(.right true 32812500000000000000000000
(.left true 546087646484375000000000000
(.left false 921875000000000000000000000
(.right true 16953125000000000000000000
(.stop 127 t18658 t18788)
(.stop 127 t18658 t18787))
(.right true 16953125000000000000000000
(.stop 127 t18659 t18788)
(.stop 127 t18659 t18787)))
(.left false 921875000000000000000000000
(.right true 16953125000000000000000000
(.stop 127 t18660 t18788)
(.stop 127 t18660 t18787))
(.right true 16953125000000000000000000
(.stop 127 t18661 t18788)
(.stop 127 t18661 t18787))))
(.stop 159 t18666 t18554))
(.right true 32812500000000000000000000
(.left true 591175537109375000000000000
(.left false 921875000000000000000000000
(.right true 16953125000000000000000000
(.stop 127 t18662 t18788)
(.stop 127 t18662 t18787))
(.right true 16953125000000000000000000
(.stop 127 t18663 t18788)
(.stop 127 t18663 t18787)))
(.left false 921875000000000000000000000
(.stop 159 t18664 t18555)
(.stop 159 t18665 t18555)))
(.stop 159 t18701 t18554))))
(.left false 906250000000000000000000000
(.left true 568334960937500000000000000
(.right true 32812500000000000000000000
(.left true 546087646484375000000000000
(.left false 890625000000000000000000000
(.stop 159 t18643 t18557)
(.right true 16953125000000000000000000
(.stop 127 t18644 t18790)
(.stop 127 t18644 t18789)))
(.left false 890625000000000000000000000
(.stop 159 t18645 t18557)
(.right true 16953125000000000000000000
(.stop 127 t18646 t18790)
(.stop 127 t18646 t18789))))
(.stop 127 t18647 t18556))
(.right true 32812500000000000000000000
(.left true 591175537109375000000000000
(.left false 890625000000000000000000000
(.stop 159 t18652 t18557)
(.right true 16953125000000000000000000
(.stop 127 t18653 t18790)
(.stop 127 t18653 t18789)))
(.left false 890625000000000000000000000
(.stop 127 t18656 t18557)
(.stop 127 t18657 t18557)))
(.stop 127 t18700 t18556)))
(.left true 568334960937500000000000000
(.right true 32812500000000000000000000
(.left true 546087646484375000000000000
(.left false 921875000000000000000000000
(.right true 16953125000000000000000000
(.stop 127 t18658 t18790)
(.stop 127 t18658 t18789))
(.right true 16953125000000000000000000
(.stop 127 t18659 t18790)
(.stop 127 t18659 t18789)))
(.left false 921875000000000000000000000
(.right true 16953125000000000000000000
(.stop 127 t18660 t18790)
(.stop 127 t18660 t18789))
(.right true 16953125000000000000000000
(.stop 127 t18661 t18790)
(.stop 127 t18661 t18789))))
(.stop 127 t18666 t18556))
(.right true 32812500000000000000000000
(.left true 591175537109375000000000000
(.left false 921875000000000000000000000
(.right true 16953125000000000000000000
(.stop 127 t18662 t18790)
(.stop 127 t18662 t18789))
(.right true 16953125000000000000000000
(.stop 127 t18663 t18790)
(.stop 127 t18663 t18789)))
(.left false 921875000000000000000000000
(.stop 159 t18664 t18557)
(.stop 159 t18665 t18557)))
(.stop 127 t18701 t18556))))))
(.left true 524433593750000000000000000
(.right false 428750000000000000000000000
(.left false 968750000000000000000000000
(.right true 32812500000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t18669 t18555)
(.left true 503372802734375000000000000
(.stop 127 t18791 t18555)
(.stop 159 t18792 t18555)))
(.stop 159 t18706 t18554))
(.right true 32812500000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t18671 t18555)
(.stop 159 t18672 t18555))
(.stop 159 t18705 t18554)))
(.right true 32812500000000000000000000
(.left false 968750000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t18669 t18557)
(.right true 16953125000000000000000000
(.stop 159 t18670 t18790)
(.stop 127 t18670 t18789)))
(.left true 482905273437500000000000000
(.stop 127 t18671 t18557)
(.stop 159 t18672 t18557)))
(.left false 968750000000000000000000000
(.stop 159 t18706 t18556)
(.stop 127 t18705 t18556))))
(.right false 428750000000000000000000000
(.left false 968750000000000000000000000
(.left true 568334960937500000000000000
(.right true 32812500000000000000000000
(.left true 546087646484375000000000000
(.left false 953125000000000000000000000
(.right true 16953125000000000000000000
(.stop 127 t18675 t18788)
(.stop 127 t18675 t18787))
(.stop 159 t18677 t18555))
(.left false 953125000000000000000000000
(.right true 16953125000000000000000000
(.stop 127 t18676 t18788)
(.stop 127 t18676 t18787))
(.right true 16953125000000000000000000
(.stop 127 t18678 t18788)
(.stop 127 t18678 t18787))))
(.stop 159 t18683 t18554))
(.right true 32812500000000000000000000
(.left false 953125000000000000000000000
(.left true 591175537109375000000000000
(.right true 16953125000000000000000000
(.stop 127 t18679 t18788)
(.stop 127 t18679 t18787))
(.stop 159 t18680 t18555))
(.left true 591175537109375000000000000
(.right true 16953125000000000000000000
(.stop 127 t18681 t18788)
(.stop 127 t18681 t18787))
(.stop 159 t18682 t18555)))
(.stop 127 t18707 t18554)))
(.left true 568334960937500000000000000
(.right true 32812500000000000000000000
(.left false 984375000000000000000000000
(.left true 546087646484375000000000000
(.stop 159 t18686 t18555)
(.stop 159 t18687 t18555))
(.left true 546087646484375000000000000
(.stop 127 t18688 t18555)
(.stop 159 t18689 t18555)))
(.stop 127 t18694 t18554))
(.right true 32812500000000000000000000
(.left false 984375000000000000000000000
(.left true 591175537109375000000000000
(.stop 159 t18690 t18555)
(.stop 159 t18691 t18555))
(.left true 591175537109375000000000000
(.stop 159 t18692 t18555)
(.stop 159 t18693 t18555)))
(.stop 127 t18695 t18554))))
(.left false 968750000000000000000000000
(.left true 568334960937500000000000000
(.right true 32812500000000000000000000
(.left true 546087646484375000000000000
(.left false 953125000000000000000000000
(.right true 16953125000000000000000000
(.stop 127 t18675 t18790)
(.stop 127 t18675 t18789))
(.stop 159 t18677 t18557))
(.left false 953125000000000000000000000
(.right true 16953125000000000000000000
(.stop 127 t18676 t18790)
(.stop 127 t18676 t18789))
(.right true 16953125000000000000000000
(.stop 127 t18678 t18790)
(.stop 127 t18678 t18789))))
(.stop 127 t18683 t18556))
(.right true 32812500000000000000000000
(.left false 953125000000000000000000000
(.left true 591175537109375000000000000
(.right true 16953125000000000000000000
(.stop 127 t18679 t18790)
(.stop 127 t18679 t18789))
(.stop 159 t18680 t18557))
(.left true 591175537109375000000000000
(.right true 16953125000000000000000000
(.stop 127 t18681 t18790)
(.stop 127 t18681 t18789))
(.stop 159 t18682 t18557)))
(.stop 127 t18707 t18556)))
(.left true 568334960937500000000000000
(.right true 32812500000000000000000000
(.left false 984375000000000000000000000
(.left true 546087646484375000000000000
(.stop 159 t18686 t18557)
(.stop 159 t18687 t18557))
(.left true 546087646484375000000000000
(.stop 127 t18688 t18557)
(.stop 159 t18689 t18557)))
(.stop 127 t18694 t18556))
(.right true 32812500000000000000000000
(.left false 984375000000000000000000000
(.left true 591175537109375000000000000
(.stop 159 t18690 t18557)
(.stop 159 t18691 t18557))
(.left true 591175537109375000000000000
(.stop 159 t18692 t18557)
(.stop 159 t18693 t18557)))
(.stop 127 t18695 t18556)))))))
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.right false 428750000000000000000000000
(.left true 482905273437500000000000000
(.stop 159 t18743 t18375)
(.left false 906250000000000000000000000
(.stop 191 t18633 t18375)
(.stop 159 t18635 t18375)))
(.right true 85312500000000000000000000
(.stop 191 t18748 t18786)
(.stop 159 t18748 t18785)))
(.right false 428750000000000000000000000
(.left false 906250000000000000000000000
(.left true 568334960937500000000000000
(.stop 191 t18647 t18375)
(.stop 191 t18700 t18375))
(.left true 568334960937500000000000000
(.stop 191 t18666 t18375)
(.stop 191 t18701 t18375)))
(.left true 568334960937500000000000000
(.left false 906250000000000000000000000
(.stop 159 t18647 t18376)
(.stop 159 t18666 t18376))
(.left false 906250000000000000000000000
(.stop 159 t18700 t18376)
(.stop 159 t18701 t18376)))))
(.right false 428750000000000000000000000
(.left true 524433593750000000000000000
(.left false 968750000000000000000000000
(.stop 255 t18706 t18375)
(.stop 159 t18705 t18375))
(.left false 968750000000000000000000000
(.left true 568334960937500000000000000
(.stop 159 t18683 t18375)
(.stop 159 t18707 t18375))
(.left true 568334960937500000000000000
(.stop 159 t18694 t18375)
(.stop 159 t18695 t18375))))
(.left true 524433593750000000000000000
(.right true 85312500000000000000000000
(.stop 159 t18754 t18786)
(.stop 159 t18754 t18785))
(.left false 968750000000000000000000000
(.left true 568334960937500000000000000
(.stop 159 t18683 t18376)
(.stop 159 t18707 t18376))
(.stop 191 t18709 t18376))))))
(.right false 428750000000000000000000000
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.right true 131250000000000000000000000
(.left true 482905273437500000000000000
(.stop 159 t18743 t18455)
(.stop 255 t18744 t18455))
(.right false 385875000000000000000000000
(.stop 191 t18748 t18764)
(.stop 191 t18748 t18765)))
(.right true 131250000000000000000000000
(.left true 568334960937500000000000000
(.left false 906250000000000000000000000
(.stop 191 t18647 t18455)
(.stop 191 t18666 t18455))
(.stop 319 t18753 t18455))
(.left true 568334960937500000000000000
(.stop 255 t18752 t18454)
(.stop 255 t18753 t18454))))
(.left true 524433593750000000000000000
(.right true 131250000000000000000000000
(.stop 255 t18754 t18455)
(.stop 191 t18754 t18454))
(.right true 131250000000000000000000000
(.left true 568334960937500000000000000
(.stop 255 t18783 t18455)
(.stop 255 t18784 t18455))
(.left true 568334960937500000000000000
(.stop 191 t18783 t18454)
(.stop 191 t18784 t18454)))))
(.left true 524433593750000000000000000
(.left false 937500000000000000000000000
(.right true 131250000000000000000000000
(.stop 359 t18748 t18453)
(.stop 255 t18748 t18452))
(.right true 131250000000000000000000000
(.stop 191 t18754 t18453)
(.stop 191 t18754 t18452)))
(.left false 937500000000000000000000000
(.right true 131250000000000000000000000
(.left true 568334960937500000000000000
(.stop 255 t18752 t18453)
(.stop 255 t18753 t18453))
(.left true 568334960937500000000000000
(.stop 255 t18752 t18452)
(.stop 255 t18753 t18452)))
(.right true 131250000000000000000000000
(.left true 568334960937500000000000000
(.stop 191 t18783 t18453)
(.stop 191 t18784 t18453))
(.stop 319 t18755 t18452))))))
(.right true 105000000000000000000000000
(.left false 937500000000000000000000000
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.right false 428750000000000000000000000
(.left false 906250000000000000000000000
(.left true 663256835937500000000000000
(.right true 32812500000000000000000000
(.stop 127 t18712 t18555)
(.stop 127 t18712 t18554))
(.stop 127 t18715 t18456))
(.left true 663256835937500000000000000
(.right true 32812500000000000000000000
(.left true 638636474609375000000000000
(.stop 127 t18716 t18555)
(.stop 127 t18717 t18555))
(.stop 127 t18721 t18554))
(.stop 127 t18720 t18456)))
(.left false 906250000000000000000000000
(.left true 663256835937500000000000000
(.right true 32812500000000000000000000
(.stop 127 t18712 t18557)
(.stop 127 t18712 t18556))
(.stop 127 t18715 t18457))
(.left true 663256835937500000000000000
(.right true 32812500000000000000000000
(.left true 638636474609375000000000000
(.stop 127 t18716 t18557)
(.stop 127 t18717 t18557))
(.stop 127 t18721 t18556))
(.stop 127 t18720 t18457))))
(.right false 428750000000000000000000000
(.left false 906250000000000000000000000
(.left true 663256835937500000000000000
(.stop 159 t18712 t18375)
(.stop 127 t18715 t18375))
(.left true 663256835937500000000000000
(.stop 159 t18721 t18375)
(.stop 127 t18720 t18375)))
(.left false 906250000000000000000000000
(.left true 663256835937500000000000000
(.stop 159 t18712 t18376)
(.stop 127 t18715 t18376))
(.left true 663256835937500000000000000
(.stop 159 t18721 t18376)
(.stop 127 t18720 t18376)))))
(.right true 61250000000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t18723 t18372)
(.stop 159 t18724 t18372))
(.right false 428750000000000000000000000
(.stop 127 t18722 t18375)
(.stop 127 t18722 t18376))))
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.right false 428750000000000000000000000
(.left false 968750000000000000000000000
(.left true 663256835937500000000000000
(.right true 32812500000000000000000000
(.left false 953125000000000000000000000
(.stop 127 t18725 t18555)
(.stop 159 t18726 t18555))
(.stop 127 t18735 t18554))
(.stop 127 t18731 t18456))
(.left true 663256835937500000000000000
(.right true 32812500000000000000000000
(.left false 984375000000000000000000000
(.stop 159 t18732 t18555)
(.stop 127 t18733 t18555))
(.stop 127 t18736 t18554))
(.stop 159 t18734 t18456)))
(.left false 968750000000000000000000000
(.left true 663256835937500000000000000
(.right true 32812500000000000000000000
(.left false 953125000000000000000000000
(.stop 159 t18725 t18557)
(.stop 159 t18726 t18557))
(.stop 127 t18735 t18556))
(.stop 159 t18731 t18457))
(.left true 663256835937500000000000000
(.right true 32812500000000000000000000
(.left false 984375000000000000000000000
(.stop 159 t18732 t18557)
(.stop 159 t18733 t18557))
(.stop 127 t18736 t18556))
(.stop 159 t18734 t18457))))
(.right false 428750000000000000000000000
(.left false 968750000000000000000000000
(.left true 663256835937500000000000000
(.stop 159 t18735 t18375)
(.stop 127 t18731 t18375))
(.left true 663256835937500000000000000
(.stop 159 t18736 t18375)
(.stop 127 t18734 t18375)))
(.left false 968750000000000000000000000
(.stop 255 t18760 t18376)
(.stop 191 t18737 t18376))))
(.right true 61250000000000000000000000
(.left false 968750000000000000000000000
(.right false 428750000000000000000000000
(.stop 127 t18738 t18456)
(.stop 127 t18738 t18457))
(.right false 428750000000000000000000000
(.stop 127 t18739 t18456)
(.stop 127 t18739 t18457)))
(.right false 428750000000000000000000000
(.stop 159 t18761 t18375)
(.stop 159 t18761 t18376)))))
(.left false 937500000000000000000000000
(.left true 714277343750000000000000000
(.right false 428750000000000000000000000
(.right true 131250000000000000000000000
(.left true 663256835937500000000000000
(.stop 255 t18762 t18455)
(.stop 159 t18763 t18455))
(.left true 663256835937500000000000000
(.stop 255 t18762 t18454)
(.stop 159 t18763 t18454)))
(.right true 131250000000000000000000000
(.left true 663256835937500000000000000
(.stop 191 t18762 t18453)
(.stop 159 t18763 t18453))
(.left true 663256835937500000000000000
(.stop 191 t18762 t18452)
(.stop 159 t18763 t18452))))
(.right false 428750000000000000000000000
(.stop 159 t18722 t18185)
(.stop 191 t18722 t18187)))
(.right false 428750000000000000000000000
(.left true 714277343750000000000000000
(.right true 131250000000000000000000000
(.left false 968750000000000000000000000
(.stop 191 t18760 t18455)
(.stop 191 t18737 t18455))
(.left true 663256835937500000000000000
(.stop 191 t18793 t18454)
(.stop 159 t18794 t18454)))
(.left false 968750000000000000000000000
(.stop 127 t18738 t18185)
(.stop 159 t18739 t18185)))
(.left true 714277343750000000000000000
(.right true 131250000000000000000000000
(.left true 663256835937500000000000000
(.stop 191 t18793 t18453)
(.stop 159 t18794 t18453))
(.stop 255 t18795 t18452))
(.right true 131250000000000000000000000
(.stop 159 t18761 t18453)
(.stop 159 t18761 t18452)))))))
(.left true 614609375000000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.right true 32812500000000000000000000
(.left false 906250000000000000000000000
(.left true 482905273437500000000000000
(.right false 600250000000000000000000000
(.stop 127 t18632 t18775)
(.stop 127 t18632 t18515))
(.right false 600250000000000000000000000
(.right true 16953125000000000000000000
(.stop 159 t18633 t18777)
(.stop 127 t18633 t18776))
(.right true 16953125000000000000000000
(.stop 159 t18633 t18779)
(.stop 127 t18633 t18778))))
(.left true 482905273437500000000000000
(.stop 159 t18634 t18467)
(.right false 600250000000000000000000000
(.right true 16953125000000000000000000
(.stop 159 t18635 t18777)
(.stop 127 t18635 t18776))
(.right true 16953125000000000000000000
(.stop 159 t18635 t18779)
(.stop 127 t18635 t18778)))))
(.right false 600250000000000000000000000
(.left false 906250000000000000000000000
(.stop 159 t18742 t18774)
(.stop 159 t18696 t18774))
(.left false 906250000000000000000000000
(.stop 159 t18742 t18514)
(.stop 159 t18696 t18514))))
(.right true 32812500000000000000000000
(.left false 906250000000000000000000000
(.left true 568334960937500000000000000
(.right false 600250000000000000000000000
(.left true 546087646484375000000000000
(.right true 16953125000000000000000000
(.stop 159 t18746 t18777)
(.stop 127 t18746 t18776))
(.left false 890625000000000000000000000
(.stop 159 t18645 t18775)
(.right true 16953125000000000000000000
(.stop 127 t18646 t18777)
(.stop 127 t18646 t18776))))
(.left true 546087646484375000000000000
(.right true 16953125000000000000000000
(.stop 159 t18746 t18779)
(.stop 127 t18746 t18778))
(.right true 16953125000000000000000000
(.stop 159 t18747 t18779)
(.stop 127 t18747 t18778))))
(.right false 600250000000000000000000000
(.left true 591175537109375000000000000
(.left false 890625000000000000000000000
(.stop 159 t18652 t18775)
(.right true 16953125000000000000000000
(.stop 127 t18653 t18777)
(.stop 127 t18653 t18776)))
(.left false 890625000000000000000000000
(.stop 127 t18656 t18775)
(.stop 127 t18657 t18775)))
(.left true 591175537109375000000000000
(.left false 890625000000000000000000000
(.stop 159 t18652 t18515)
(.right true 16953125000000000000000000
(.stop 127 t18653 t18779)
(.stop 127 t18653 t18778)))
(.left false 890625000000000000000000000
(.stop 127 t18656 t18515)
(.stop 127 t18657 t18515)))))
(.left true 568334960937500000000000000
(.right false 600250000000000000000000000
(.left true 546087646484375000000000000
(.right true 16953125000000000000000000
(.stop 159 t18703 t18777)
(.stop 127 t18703 t18776))
(.left false 921875000000000000000000000
(.right true 16953125000000000000000000
(.stop 127 t18660 t18777)
(.stop 127 t18660 t18776))
(.right true 16953125000000000000000000
(.stop 127 t18661 t18777)
(.stop 127 t18661 t18776))))
(.left true 546087646484375000000000000
(.right true 16953125000000000000000000
(.stop 159 t18703 t18779)
(.stop 127 t18703 t18778))
(.right true 16953125000000000000000000
(.left false 921875000000000000000000000
(.stop 127 t18660 t18779)
(.stop 127 t18661 t18779))
(.stop 127 t18704 t18778))))
(.right false 600250000000000000000000000
(.left true 591175537109375000000000000
(.left false 921875000000000000000000000
(.right true 16953125000000000000000000
(.stop 127 t18662 t18777)
(.stop 127 t18662 t18776))
(.right true 16953125000000000000000000
(.stop 127 t18663 t18777)
(.stop 127 t18663 t18776)))
(.left false 921875000000000000000000000
(.stop 159 t18664 t18775)
(.stop 159 t18665 t18775)))
(.left true 591175537109375000000000000
(.left false 921875000000000000000000000
(.right true 16953125000000000000000000
(.stop 127 t18662 t18779)
(.stop 127 t18662 t18778))
(.right true 16953125000000000000000000
(.stop 127 t18663 t18779)
(.stop 127 t18663 t18778)))
(.left false 921875000000000000000000000
(.stop 159 t18664 t18515)
(.stop 159 t18665 t18515))))))
(.left false 906250000000000000000000000
(.right false 600250000000000000000000000
(.stop 159 t18745 t18774)
(.stop 159 t18745 t18514))
(.right false 600250000000000000000000000
(.stop 159 t18702 t18774)
(.stop 159 t18702 t18514)))))
(.left true 524433593750000000000000000
(.right true 32812500000000000000000000
(.left false 968750000000000000000000000
(.left true 482905273437500000000000000
(.stop 159 t18669 t18467)
(.right false 600250000000000000000000000
(.right true 16953125000000000000000000
(.stop 159 t18670 t18777)
(.stop 127 t18670 t18776))
(.right true 16953125000000000000000000
(.stop 159 t18670 t18779)
(.stop 127 t18670 t18778))))
(.left true 482905273437500000000000000
(.stop 127 t18671 t18467)
(.right false 600250000000000000000000000
(.stop 159 t18672 t18775)
(.stop 159 t18672 t18515))))
(.right false 600250000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t18706 t18774)
(.stop 127 t18705 t18774))
(.stop 191 t18754 t18514)))
(.right true 32812500000000000000000000
(.left false 968750000000000000000000000
(.left true 568334960937500000000000000
(.right false 600250000000000000000000000
(.left true 546087646484375000000000000
(.right true 16953125000000000000000000
(.stop 159 t18796 t18777)
(.stop 127 t18796 t18776))
(.left false 953125000000000000000000000
(.right true 16953125000000000000000000
(.stop 127 t18676 t18777)
(.stop 127 t18676 t18776))
(.right true 16953125000000000000000000
(.stop 127 t18678 t18777)
(.stop 127 t18678 t18776))))
(.right true 16953125000000000000000000
(.left false 953125000000000000000000000
(.left true 546087646484375000000000000
(.stop 127 t18675 t18779)
(.stop 127 t18676 t18779))
(.left true 546087646484375000000000000
(.stop 127 t18677 t18779)
(.stop 127 t18678 t18779)))
(.stop 127 t18683 t18778)))
(.right false 600250000000000000000000000
(.left true 591175537109375000000000000
(.left false 953125000000000000000000000
(.right true 16953125000000000000000000
(.stop 127 t18679 t18777)
(.stop 127 t18679 t18776))
(.right true 16953125000000000000000000
(.stop 127 t18681 t18777)
(.stop 127 t18681 t18776)))
(.left false 953125000000000000000000000
(.stop 159 t18680 t18775)
(.stop 159 t18682 t18775)))
(.left true 591175537109375000000000000
(.left false 953125000000000000000000000
(.right true 16953125000000000000000000
(.stop 127 t18679 t18779)
(.stop 127 t18679 t18778))
(.right true 16953125000000000000000000
(.stop 127 t18681 t18779)
(.stop 127 t18681 t18778)))
(.left false 953125000000000000000000000
(.stop 159 t18680 t18515)
(.stop 159 t18682 t18515)))))
(.left true 568334960937500000000000000
(.right false 600250000000000000000000000
(.left false 984375000000000000000000000
(.left true 546087646484375000000000000
(.stop 159 t18686 t18775)
(.stop 191 t18687 t18775))
(.left true 546087646484375000000000000
(.stop 127 t18688 t18775)
(.stop 159 t18689 t18775)))
(.right true 16953125000000000000000000
(.left false 984375000000000000000000000
(.stop 159 t18797 t18779)
(.stop 127 t18710 t18779))
(.stop 127 t18694 t18778)))
(.right false 600250000000000000000000000
(.left false 984375000000000000000000000
(.left true 591175537109375000000000000
(.stop 159 t18690 t18775)
(.stop 159 t18691 t18775))
(.left true 591175537109375000000000000
(.stop 159 t18692 t18775)
(.stop 159 t18693 t18775)))
(.left false 984375000000000000000000000
(.left true 591175537109375000000000000
(.stop 191 t18690 t18515)
(.stop 159 t18691 t18515))
(.left true 591175537109375000000000000
(.stop 159 t18692 t18515)
(.stop 159 t18693 t18515))))))
(.left false 968750000000000000000000000
(.right false 600250000000000000000000000
(.stop 159 t18708 t18774)
(.stop 159 t18708 t18514))
(.right false 600250000000000000000000000
(.stop 159 t18709 t18774)
(.stop 127 t18709 t18514))))))
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.right true 85312500000000000000000000
(.stop 159 t18748 t18773)
(.stop 159 t18748 t18772))
(.right true 85312500000000000000000000
(.stop 159 t18748 t18771)
(.stop 159 t18748 t18770)))
(.right false 600250000000000000000000000
(.left true 568334960937500000000000000
(.right true 85312500000000000000000000
(.stop 159 t18752 t18773)
(.stop 159 t18752 t18772))
(.left false 906250000000000000000000000
(.stop 159 t18700 t18464)
(.stop 159 t18701 t18464)))
(.left true 568334960937500000000000000
(.right true 85312500000000000000000000
(.stop 159 t18752 t18771)
(.stop 159 t18752 t18770))
(.stop 255 t18753 t18465))))
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.right true 85312500000000000000000000
(.stop 159 t18754 t18773)
(.stop 159 t18754 t18772))
(.stop 255 t18754 t18465))
(.right false 600250000000000000000000000
(.left false 968750000000000000000000000
(.stop 191 t18708 t18464)
(.stop 191 t18709 t18464))
(.right true 85312500000000000000000000
(.stop 159 t18755 t18771)
(.stop 159 t18755 t18770))))))
(.left true 524433593750000000000000000
(.right true 131250000000000000000000000
(.left false 937500000000000000000000000
(.right false 600250000000000000000000000
(.stop 255 t18748 t18462)
(.stop 255 t18748 t18463))
(.right false 600250000000000000000000000
(.stop 191 t18754 t18462)
(.stop 191 t18754 t18463)))
(.left false 937500000000000000000000000
(.right false 600250000000000000000000000
(.stop 255 t18748 t18460)
(.stop 255 t18748 t18461))
(.right false 600250000000000000000000000
(.stop 191 t18754 t18460)
(.stop 191 t18754 t18461))))
(.left false 937500000000000000000000000
(.right true 131250000000000000000000000
(.right false 600250000000000000000000000
(.left true 568334960937500000000000000
(.stop 255 t18752 t18462)
(.stop 191 t18753 t18462))
(.left true 568334960937500000000000000
(.stop 191 t18752 t18463)
(.stop 191 t18753 t18463)))
(.right false 600250000000000000000000000
(.left true 568334960937500000000000000
(.stop 255 t18752 t18460)
(.stop 255 t18753 t18460))
(.left true 568334960937500000000000000
(.stop 255 t18752 t18461)
(.stop 255 t18753 t18461))))
(.right true 131250000000000000000000000
(.right false 600250000000000000000000000
(.stop 319 t18755 t18462)
(.stop 255 t18755 t18463))
(.right false 600250000000000000000000000
(.stop 255 t18755 t18460)
(.stop 255 t18755 t18461))))))
(.right true 105000000000000000000000000
(.left false 937500000000000000000000000
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.left false 906250000000000000000000000
(.left true 663256835937500000000000000
(.right false 600250000000000000000000000
(.right true 32812500000000000000000000
(.stop 127 t18712 t18775)
(.stop 127 t18712 t18774))
(.right true 32812500000000000000000000
(.stop 159 t18712 t18515)
(.stop 127 t18712 t18514)))
(.right false 600250000000000000000000000
(.stop 127 t18715 t18512)
(.stop 127 t18715 t18513)))
(.left true 663256835937500000000000000
(.right false 600250000000000000000000000
(.right true 32812500000000000000000000
(.left true 638636474609375000000000000
(.stop 127 t18716 t18775)
(.stop 127 t18717 t18775))
(.stop 127 t18721 t18774))
(.right true 32812500000000000000000000
(.left true 638636474609375000000000000
(.stop 127 t18716 t18515)
(.stop 127 t18717 t18515))
(.stop 127 t18721 t18514)))
(.right false 600250000000000000000000000
(.stop 127 t18720 t18512)
(.stop 127 t18720 t18513))))
(.right false 600250000000000000000000000
(.left false 906250000000000000000000000
(.stop 191 t18758 t18464)
(.stop 191 t18759 t18464))
(.left true 663256835937500000000000000
(.stop 191 t18762 t18465)
(.stop 159 t18763 t18465))))
(.right true 61250000000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t18723 t18190)
(.stop 127 t18724 t18190))
(.right false 600250000000000000000000000
(.stop 127 t18722 t18464)
(.stop 127 t18722 t18465))))
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.left false 968750000000000000000000000
(.left true 663256835937500000000000000
(.right false 600250000000000000000000000
(.right true 32812500000000000000000000
(.left false 953125000000000000000000000
(.stop 159 t18725 t18775)
(.stop 159 t18726 t18775))
(.stop 127 t18735 t18774))
(.right true 32812500000000000000000000
(.left false 953125000000000000000000000
(.stop 159 t18725 t18515)
(.stop 159 t18726 t18515))
(.stop 127 t18735 t18514)))
(.right false 600250000000000000000000000
(.stop 159 t18731 t18512)
(.stop 159 t18731 t18513)))
(.left true 663256835937500000000000000
(.right true 32812500000000000000000000
(.right false 600250000000000000000000000
(.left false 984375000000000000000000000
(.stop 159 t18732 t18775)
(.stop 159 t18733 t18775))
(.left false 984375000000000000000000000
(.stop 159 t18732 t18515)
(.stop 159 t18733 t18515)))
(.stop 159 t18736 t18466))
(.right false 600250000000000000000000000
(.stop 159 t18734 t18512)
(.stop 159 t18734 t18513))))
(.right false 600250000000000000000000000
(.left false 968750000000000000000000000
(.stop 191 t18760 t18464)
(.stop 159 t18737 t18464))
(.left false 968750000000000000000000000
(.stop 159 t18760 t18465)
(.stop 159 t18737 t18465))))
(.right true 61250000000000000000000000
(.left false 968750000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t18740 t18190)
(.stop 95 t18741 t18190))
(.left true 767670898437500000000000000
(.stop 127 t18799 t18190)
(.stop 95 t18800 t18190)))
(.right false 600250000000000000000000000
(.stop 159 t18761 t18464)
(.stop 127 t18761 t18465)))))
(.left false 937500000000000000000000000
(.left true 714277343750000000000000000
(.right true 131250000000000000000000000
(.right false 600250000000000000000000000
(.left true 663256835937500000000000000
(.stop 191 t18762 t18462)
(.stop 159 t18763 t18462))
(.left true 663256835937500000000000000
(.stop 191 t18762 t18463)
(.stop 159 t18763 t18463)))
(.right false 600250000000000000000000000
(.left true 663256835937500000000000000
(.stop 191 t18762 t18460)
(.stop 159 t18763 t18460))
(.stop 319 t18798 t18461)))
(.right false 600250000000000000000000000
(.right true 131250000000000000000000000
(.stop 159 t18722 t18462)
(.stop 159 t18722 t18460))
(.right true 131250000000000000000000000
(.stop 159 t18722 t18463)
(.stop 159 t18722 t18461))))
(.left true 714277343750000000000000000
(.right true 131250000000000000000000000
(.right false 600250000000000000000000000
(.stop 255 t18795 t18462)
(.stop 255 t18795 t18463))
(.right false 600250000000000000000000000
(.stop 255 t18795 t18460)
(.stop 255 t18795 t18461)))
(.right true 131250000000000000000000000
(.right false 600250000000000000000000000
(.stop 159 t18761 t18462)
(.stop 159 t18761 t18463))
(.right false 600250000000000000000000000
(.stop 159 t18761 t18460)
(.stop 159 t18761 t18461))))))))))
(.left false 875000000000000000000000000
(.right false 343000000000000000000000000
(.left true 1070234375000000000000000000
(.right false 171500000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t18801 t18156)
(.stop 159 t18802 t18156))
(.left false 812500000000000000000000000
(.left true 942089843750000000000000000
(.stop 63 t18803 t18158)
(.stop 47 t18804 t18158))
(.left true 942089843750000000000000000
(.right false 257250000000000000000000000
(.stop 63 t18805 t18162)
(.stop 95 t18805 t18163))
(.stop 47 t18806 t18158))))
(.stop 63 t18807 t18340))
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.left false 812500000000000000000000000
(.left true 942089843750000000000000000
(.stop 95 t18803 t18164)
(.stop 47 t18804 t18164))
(.left true 942089843750000000000000000
(.right true 105000000000000000000000000
(.stop 95 t18805 t18169)
(.stop 95 t18805 t18167))
(.stop 63 t18806 t18164)))
(.left false 812500000000000000000000000
(.left true 942089843750000000000000000
(.stop 95 t18803 t18165)
(.stop 47 t18804 t18165))
(.left true 942089843750000000000000000
(.right true 105000000000000000000000000
(.stop 95 t18805 t18173)
(.stop 95 t18805 t18172))
(.stop 63 t18806 t18165))))
(.right false 514500000000000000000000000
(.stop 63 t18807 t18164)
(.stop 63 t18807 t18165))))
(.right false 343000000000000000000000000
(.left true 1070234375000000000000000000
(.right false 171500000000000000000000000
(.left false 937500000000000000000000000
(.left true 942089843750000000000000000
(.stop 95 t18808 t18156)
(.stop 63 t18809 t18156))
(.left true 942089843750000000000000000
(.stop 95 t18810 t18156)
(.stop 63 t18811 t18156)))
(.left false 937500000000000000000000000
(.right false 257250000000000000000000000
(.left true 942089843750000000000000000
(.stop 95 t18808 t18162)
(.stop 63 t18809 t18162))
(.left true 942089843750000000000000000
(.stop 95 t18808 t18163)
(.stop 63 t18809 t18163)))
(.right false 257250000000000000000000000
(.left true 942089843750000000000000000
(.stop 95 t18810 t18162)
(.stop 63 t18811 t18162))
(.left true 942089843750000000000000000
(.right true 105000000000000000000000000
(.stop 95 t18810 t18179)
(.stop 95 t18810 t18178))
(.stop 63 t18811 t18163)))))
(.left false 937500000000000000000000000
(.stop 47 t18812 t18340)
(.stop 63 t18813 t18340)))
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.left false 937500000000000000000000000
(.left true 942089843750000000000000000
(.right true 105000000000000000000000000
(.stop 127 t18808 t18169)
(.stop 127 t18808 t18167))
(.stop 63 t18809 t18164))
(.right true 105000000000000000000000000
(.left true 942089843750000000000000000
(.right true 61250000000000000000000000
(.stop 95 t18810 t18372)
(.stop 95 t18810 t18371))
(.stop 63 t18811 t18169))
(.left true 942089843750000000000000000
(.stop 159 t18810 t18167)
(.stop 63 t18811 t18167))))
(.left false 937500000000000000000000000
(.right true 105000000000000000000000000
(.left true 942089843750000000000000000
(.stop 127 t18808 t18173)
(.stop 63 t18809 t18173))
(.left true 942089843750000000000000000
(.stop 95 t18808 t18172)
(.stop 63 t18809 t18172)))
(.right true 105000000000000000000000000
(.left true 942089843750000000000000000
(.right true 61250000000000000000000000
(.stop 95 t18810 t18190)
(.stop 95 t18810 t18189))
(.stop 63 t18811 t18173))
(.left true 942089843750000000000000000
(.stop 127 t18810 t18172)
(.stop 63 t18811 t18172)))))
(.right false 514500000000000000000000000
(.left false 937500000000000000000000000
(.stop 47 t18812 t18164)
(.stop 63 t18813 t18164))
(.left false 937500000000000000000000000
(.stop 47 t18812 t18165)
(.stop 63 t18813 t18165)))))))))
(.left false 750000000000000000000000000
(.left true 2873750000000000000000000000
(.left true 2038437500000000000000000000
(.left false 625000000000000000000000000
(.right false 343000000000000000000000000
(.stop 31 t18814 t18340)
(.stop 31 t18814 t18348))
(.right false 343000000000000000000000000
(.stop 47 t18815 t18340)
(.stop 47 t18815 t18348)))
(.left false 625000000000000000000000000
(.stop 23 t18816 t18412)
(.stop 23 t18817 t18412)))
(.left true 3860937500000000000000000000
(.left false 625000000000000000000000000
(.stop 15 t18818 t18412)
(.stop 15 t18819 t18412))
(.left false 625000000000000000000000000
(.stop 15 t18820 t18412)
(.stop 15 t18821 t18412))))
(.left true 2873750000000000000000000000
(.left false 875000000000000000000000000
(.left true 2038437500000000000000000000
(.right false 343000000000000000000000000
(.left true 1677734375000000000000000000
(.stop 31 t18822 t18340)
(.stop 23 t18823 t18340))
(.left true 1677734375000000000000000000
(.stop 31 t18822 t18348)
(.stop 23 t18823 t18348)))
(.stop 23 t18824 t18412))
(.left true 2038437500000000000000000000
(.right false 343000000000000000000000000
(.left true 1677734375000000000000000000
(.stop 47 t18825 t18340)
(.stop 23 t18826 t18340))
(.left true 1677734375000000000000000000
(.stop 47 t18825 t18348)
(.stop 31 t18826 t18348)))
(.left true 2437109375000000000000000000
(.stop 23 t18827 t18412)
(.stop 23 t18828 t18412))))
(.left false 875000000000000000000000000
(.left true 3860937500000000000000000000
(.stop 15 t18829 t18412)
(.stop 15 t18830 t18412))
(.left true 3860937500000000000000000000
(.stop 23 t18831 t18412)
(.left true 4411484375000000000000000000
(.stop 11 t18832 t18412)
(.stop 11 t18833 t18412))))))))

theorem tree01_ok : Route.test 92 359 62520131546532 tree01 x0 y1 = true := by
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
(.stop 95 t18326 t18193)
(.stop 95 t18326 t18194))
(.left true 310859375000000000000000000
(.stop 95 t18331 t18834)
(.stop 63 t18332 t18834)))
(.left true 215937500000000000000000000
(.right false 85750000000000000000000000
(.stop 95 t18328 t18193)
(.left false 187500000000000000000000000
(.stop 95 t18333 t18194)
(.right true 163750000000000000000000000
(.stop 63 t18334 t18195)
(.stop 95 t18334 t18835))))
(.left true 310859375000000000000000000
(.right false 85750000000000000000000000
(.stop 95 t18329 t18193)
(.left false 187500000000000000000000000
(.stop 95 t18335 t18194)
(.stop 95 t18336 t18194)))
(.stop 95 t18330 t18834))))
(.left false 125000000000000000000000000
(.left true 215937500000000000000000000
(.right false 257250000000000000000000000
(.left false 62500000000000000000000000
(.stop 95 t18836 t18837)
(.right true 163750000000000000000000000
(.stop 63 t18838 t18198)
(.stop 95 t18838 t18199)))
(.left false 62500000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t18836 t18204)
(.stop 95 t18836 t18206))
(.right true 163750000000000000000000000
(.stop 95 t18838 t18204)
(.right false 300125000000000000000000000
(.stop 95 t18838 t18208)
(.stop 127 t18838 t18209)))))
(.left true 310859375000000000000000000
(.right false 257250000000000000000000000
(.stop 95 t18331 t18837)
(.left false 62500000000000000000000000
(.stop 95 t18839 t18840)
(.stop 95 t18841 t18840)))
(.right false 257250000000000000000000000
(.stop 63 t18332 t18837)
(.stop 63 t18332 t18840))))
(.left true 215937500000000000000000000
(.right false 257250000000000000000000000
(.left false 187500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18333 t18198)
(.right false 214375000000000000000000000
(.stop 95 t18333 t18201)
(.stop 95 t18333 t18202)))
(.right true 163750000000000000000000000
(.stop 95 t18334 t18198)
(.right false 214375000000000000000000000
(.stop 127 t18334 t18201)
(.stop 255 t18334 t18202))))
(.left false 187500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18333 t18204)
(.right false 300125000000000000000000000
(.stop 127 t18333 t18208)
(.left true 158984375000000000000000000
(.stop 127 t18842 t18209)
(.stop 127 t18843 t18209))))
(.right true 163750000000000000000000000
(.stop 95 t18334 t18204)
(.right false 300125000000000000000000000
(.left true 158984375000000000000000000
(.stop 127 t18844 t18208)
(.stop 159 t18845 t18208))
(.left true 158984375000000000000000000
(.stop 159 t18844 t18209)
(.right true 193437500000000000000000000
(.stop 95 t18845 t18236)
(.stop 127 t18845 t18237)))))))
(.left true 310859375000000000000000000
(.right false 257250000000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t18335 t18837)
(.right true 163750000000000000000000000
(.stop 63 t18336 t18198)
(.stop 127 t18336 t18199)))
(.left false 187500000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t18335 t18204)
(.stop 127 t18335 t18206))
(.right true 163750000000000000000000000
(.stop 95 t18336 t18204)
(.left true 258652343750000000000000000
(.stop 159 t18846 t18206)
(.stop 95 t18847 t18206)))))
(.right false 257250000000000000000000000
(.left false 187500000000000000000000000
(.stop 63 t18337 t18837)
(.stop 95 t18338 t18837))
(.left false 187500000000000000000000000
(.stop 95 t18337 t18840)
(.stop 95 t18338 t18840)))))))
(.right false 514500000000000000000000000
(.left false 125000000000000000000000000
(.left true 215937500000000000000000000
(.right false 428750000000000000000000000
(.left false 62500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18836 t18241)
(.stop 127 t18836 t18242))
(.right true 163750000000000000000000000
(.stop 95 t18838 t18241)
(.left true 158984375000000000000000000
(.stop 127 t18848 t18242)
(.stop 127 t18849 t18242))))
(.left false 62500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18836 t18244)
(.stop 127 t18836 t18245))
(.right true 163750000000000000000000000
(.stop 95 t18838 t18244)
(.left true 158984375000000000000000000
(.stop 127 t18848 t18245)
(.stop 127 t18849 t18245)))))
(.left true 310859375000000000000000000
(.right false 428750000000000000000000000
(.left false 62500000000000000000000000
(.stop 95 t18839 t18240)
(.left true 258652343750000000000000000
(.stop 95 t18850 t18240)
(.stop 95 t18851 t18240)))
(.left false 62500000000000000000000000
(.stop 95 t18839 t18243)
(.left true 258652343750000000000000000
(.stop 95 t18850 t18243)
(.stop 95 t18851 t18243))))
(.right false 428750000000000000000000000
(.stop 95 t18332 t18240)
(.left false 62500000000000000000000000
(.stop 63 t18852 t18243)
(.stop 95 t18853 t18243)))))
(.left true 215937500000000000000000000
(.right false 428750000000000000000000000
(.left false 187500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18333 t18241)
(.left true 158984375000000000000000000
(.right false 385875000000000000000000000
(.stop 127 t18842 t18248)
(.stop 127 t18842 t18249))
(.right false 385875000000000000000000000
(.stop 127 t18843 t18248)
(.stop 127 t18843 t18249))))
(.right true 163750000000000000000000000
(.stop 95 t18334 t18241)
(.left true 158984375000000000000000000
(.right false 385875000000000000000000000
(.stop 159 t18844 t18248)
(.stop 159 t18844 t18249))
(.right false 385875000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18845 t18854)
(.stop 127 t18845 t18253))
(.right true 193437500000000000000000000
(.stop 95 t18845 t18855)
(.stop 159 t18845 t18254))))))
(.left false 187500000000000000000000000
(.left true 158984375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18842 t18244)
(.stop 191 t18842 t18245))
(.right true 163750000000000000000000000
(.stop 95 t18843 t18244)
(.left false 156250000000000000000000000
(.stop 127 t18856 t18245)
(.stop 159 t18857 t18245))))
(.left true 158984375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18844 t18244)
(.right true 193437500000000000000000000
(.stop 95 t18844 t18250)
(.stop 159 t18844 t18251)))
(.right true 163750000000000000000000000
(.stop 95 t18845 t18244)
(.left false 218750000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18858 t18250)
(.stop 127 t18858 t18251))
(.right true 193437500000000000000000000
(.stop 95 t18859 t18250)
(.stop 159 t18859 t18251)))))))
(.left true 310859375000000000000000000
(.right false 428750000000000000000000000
(.left false 187500000000000000000000000
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 63 t18860 t18241)
(.stop 127 t18860 t18242))
(.stop 95 t18861 t18240))
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18846 t18241)
(.right false 385875000000000000000000000
(.stop 127 t18846 t18248)
(.stop 127 t18846 t18249)))
(.right true 163750000000000000000000000
(.stop 95 t18847 t18241)
(.stop 127 t18847 t18242))))
(.left false 187500000000000000000000000
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18860 t18244)
(.stop 127 t18860 t18245))
(.stop 127 t18861 t18243))
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18846 t18244)
(.left false 218750000000000000000000000
(.stop 127 t18862 t18245)
(.stop 127 t18863 t18245)))
(.right true 163750000000000000000000000
(.stop 95 t18847 t18244)
(.stop 159 t18847 t18245)))))
(.left false 187500000000000000000000000
(.right false 428750000000000000000000000
(.stop 95 t18337 t18240)
(.stop 127 t18337 t18243))
(.right false 428750000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t18864 t18240)
(.stop 63 t18865 t18240))
(.left true 372558593750000000000000000
(.stop 95 t18864 t18243)
(.stop 95 t18865 t18243)))))))
(.left false 125000000000000000000000000
(.left true 215937500000000000000000000
(.left false 62500000000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18836 t18264)
(.stop 127 t18836 t18265))
(.stop 159 t18836 t18263))
(.right false 600250000000000000000000000
(.left true 158984375000000000000000000
(.stop 127 t18848 t18262)
(.right true 163750000000000000000000000
(.stop 95 t18849 t18264)
(.stop 127 t18849 t18265)))
(.left true 158984375000000000000000000
(.stop 127 t18848 t18263)
(.right true 163750000000000000000000000
(.stop 95 t18849 t18268)
(.stop 127 t18849 t18269)))))
(.left true 310859375000000000000000000
(.left false 62500000000000000000000000
(.right false 600250000000000000000000000
(.stop 95 t18839 t18262)
(.stop 95 t18839 t18263))
(.right false 600250000000000000000000000
(.left true 258652343750000000000000000
(.stop 95 t18850 t18262)
(.stop 95 t18851 t18262))
(.left true 258652343750000000000000000
(.stop 95 t18850 t18263)
(.stop 95 t18851 t18263))))
(.left false 62500000000000000000000000
(.right false 600250000000000000000000000
(.stop 95 t18852 t18262)
(.stop 95 t18852 t18263))
(.right false 600250000000000000000000000
(.stop 95 t18853 t18262)
(.stop 95 t18853 t18263)))))
(.left true 215937500000000000000000000
(.left false 187500000000000000000000000
(.right false 600250000000000000000000000
(.left true 158984375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18842 t18264)
(.stop 159 t18842 t18265))
(.right true 163750000000000000000000000
(.stop 95 t18843 t18264)
(.left false 156250000000000000000000000
(.stop 127 t18856 t18265)
(.stop 159 t18857 t18265))))
(.left true 158984375000000000000000000
(.stop 159 t18842 t18263)
(.left false 156250000000000000000000000
(.stop 159 t18856 t18263)
(.right true 163750000000000000000000000
(.stop 95 t18857 t18268)
(.stop 159 t18857 t18269)))))
(.right false 600250000000000000000000000
(.left true 158984375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18844 t18264)
(.stop 191 t18844 t18265))
(.right true 163750000000000000000000000
(.stop 95 t18845 t18264)
(.left false 218750000000000000000000000
(.left true 182714843750000000000000000
(.stop 127 t18866 t18265)
(.stop 127 t18867 t18265))
(.left true 182714843750000000000000000
(.stop 159 t18868 t18265)
(.stop 159 t18869 t18265)))))
(.left true 158984375000000000000000000
(.stop 191 t18844 t18263)
(.right true 163750000000000000000000000
(.stop 95 t18845 t18268)
(.left false 218750000000000000000000000
(.stop 159 t18858 t18269)
(.stop 191 t18859 t18269))))))
(.left true 310859375000000000000000000
(.left false 187500000000000000000000000
(.right false 600250000000000000000000000
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18860 t18264)
(.stop 127 t18860 t18265))
(.stop 127 t18861 t18262))
(.left true 258652343750000000000000000
(.stop 191 t18860 t18263)
(.stop 127 t18861 t18263)))
(.right false 600250000000000000000000000
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18846 t18264)
(.left false 218750000000000000000000000
(.stop 127 t18862 t18265)
(.stop 127 t18863 t18265)))
(.right true 163750000000000000000000000
(.stop 95 t18847 t18264)
(.stop 159 t18847 t18265)))
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18846 t18268)
(.left false 218750000000000000000000000
(.stop 127 t18862 t18269)
(.stop 127 t18863 t18269)))
(.right true 163750000000000000000000000
(.stop 95 t18847 t18268)
(.stop 159 t18847 t18269)))))
(.left false 187500000000000000000000000
(.right false 600250000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t18870 t18262)
(.stop 63 t18871 t18262))
(.left true 372558593750000000000000000
(.stop 95 t18870 t18263)
(.stop 95 t18871 t18263)))
(.right false 600250000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t18864 t18262)
(.stop 95 t18865 t18262))
(.left true 372558593750000000000000000
(.stop 127 t18864 t18263)
(.stop 95 t18865 t18263)))))))))
(.right false 343000000000000000000000000
(.left true 823437500000000000000000000
(.left false 125000000000000000000000000
(.right false 171500000000000000000000000
(.stop 63 t18872 t18834)
(.left true 614609375000000000000000000
(.stop 63 t18339 t18873)
(.stop 47 t18341 t18873)))
(.left true 614609375000000000000000000
(.right false 171500000000000000000000000
(.stop 63 t18342 t18834)
(.stop 63 t18342 t18873))
(.stop 63 t18343 t18874)))
(.left false 125000000000000000000000000
(.stop 47 t18346 t18874)
(.stop 47 t18347 t18874)))
(.left true 823437500000000000000000000
(.right false 514500000000000000000000000
(.left false 125000000000000000000000000
(.left true 614609375000000000000000000
(.stop 63 t18339 t18875)
(.stop 47 t18341 t18875))
(.left true 614609375000000000000000000
(.left false 187500000000000000000000000
(.stop 63 t18344 t18875)
(.stop 63 t18345 t18875))
(.stop 47 t18343 t18875)))
(.left false 125000000000000000000000000
(.left true 614609375000000000000000000
(.stop 63 t18339 t18876)
(.stop 47 t18341 t18876))
(.left true 614609375000000000000000000
(.left false 187500000000000000000000000
(.stop 63 t18344 t18876)
(.stop 95 t18345 t18876))
(.stop 63 t18343 t18876))))
(.left false 125000000000000000000000000
(.right false 514500000000000000000000000
(.stop 47 t18346 t18875)
(.stop 47 t18346 t18876))
(.left true 1070234375000000000000000000
(.stop 47 t18349 t18877)
(.stop 31 t18350 t18877))))))
(.left true 443750000000000000000000000
(.right false 343000000000000000000000000
(.left false 375000000000000000000000000
(.right false 171500000000000000000000000
(.left true 215937500000000000000000000
(.right false 85750000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t18367 t18193)
(.right true 163750000000000000000000000
(.stop 95 t18368 t18212)
(.stop 95 t18368 t18214)))
(.left false 312500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18367 t18195)
(.right false 128625000000000000000000000
(.stop 95 t18367 t18196)
(.stop 95 t18367 t18197)))
(.right true 163750000000000000000000000
(.stop 95 t18368 t18195)
(.right false 128625000000000000000000000
(.stop 95 t18368 t18196)
(.stop 159 t18368 t18197)))))
(.left true 310859375000000000000000000
(.right false 85750000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t18355 t18193)
(.stop 95 t18356 t18193))
(.left false 312500000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t18355 t18195)
(.stop 95 t18355 t18835))
(.right true 163750000000000000000000000
(.stop 95 t18356 t18195)
(.right false 128625000000000000000000000
(.stop 95 t18356 t18196)
(.stop 127 t18356 t18197)))))
(.left false 312500000000000000000000000
(.stop 95 t18353 t18834)
(.right false 85750000000000000000000000
(.stop 95 t18354 t18193)
(.stop 95 t18354 t18194)))))
(.left true 215937500000000000000000000
(.right false 257250000000000000000000000
(.left false 312500000000000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18367 t18224)
(.right true 193437500000000000000000000
(.stop 95 t18367 t18230)
(.stop 95 t18367 t18232)))
(.right true 163750000000000000000000000
(.stop 95 t18367 t18225)
(.right true 193437500000000000000000000
(.stop 95 t18367 t18226)
(.stop 127 t18367 t18227))))
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18368 t18224)
(.right true 193437500000000000000000000
(.stop 95 t18368 t18230)
(.stop 127 t18368 t18232)))
(.right true 163750000000000000000000000
(.stop 95 t18368 t18225)
(.right true 193437500000000000000000000
(.stop 95 t18368 t18226)
(.stop 255 t18368 t18227)))))
(.left false 312500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18367 t18204)
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18367 t18238)
(.stop 191 t18367 t18239))
(.left true 158984375000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18878 t18236)
(.stop 127 t18878 t18237))
(.right true 193437500000000000000000000
(.stop 95 t18879 t18236)
(.stop 159 t18879 t18237)))))
(.right true 163750000000000000000000000
(.stop 95 t18368 t18204)
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18368 t18238)
(.left true 158984375000000000000000000
(.stop 159 t18880 t18239)
(.stop 159 t18881 t18239)))
(.right true 193437500000000000000000000
(.stop 95 t18368 t18236)
(.left true 158984375000000000000000000
(.stop 159 t18880 t18237)
(.stop 255 t18881 t18237)))))))
(.right false 257250000000000000000000000
(.left true 310859375000000000000000000
(.left false 312500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18355 t18198)
(.right false 214375000000000000000000000
(.stop 95 t18355 t18201)
(.stop 159 t18355 t18202)))
(.right true 163750000000000000000000000
(.stop 95 t18356 t18198)
(.right false 214375000000000000000000000
(.left true 258652343750000000000000000
(.stop 127 t18882 t18201)
(.stop 95 t18883 t18201))
(.left true 258652343750000000000000000
(.stop 159 t18882 t18202)
(.stop 127 t18883 t18202)))))
(.left false 312500000000000000000000000
(.stop 95 t18353 t18837)
(.left true 372558593750000000000000000
(.stop 127 t18369 t18837)
(.stop 95 t18370 t18837))))
(.left true 310859375000000000000000000
(.left false 312500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18355 t18204)
(.left true 258652343750000000000000000
(.right false 300125000000000000000000000
(.stop 127 t18884 t18208)
(.stop 159 t18884 t18209))
(.right false 300125000000000000000000000
(.stop 95 t18885 t18208)
(.stop 127 t18885 t18209))))
(.right true 163750000000000000000000000
(.stop 95 t18356 t18204)
(.right false 300125000000000000000000000
(.left true 258652343750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18882 t18238)
(.stop 127 t18882 t18239))
(.stop 127 t18883 t18208))
(.left true 258652343750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18882 t18236)
(.stop 127 t18882 t18237))
(.stop 191 t18883 t18209)))))
(.left false 312500000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t18886 t18840)
(.stop 63 t18887 t18840))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18369 t18204)
(.stop 127 t18369 t18206))
(.stop 95 t18370 t18840)))))))
(.right false 171500000000000000000000000
(.left true 215937500000000000000000000
(.right false 85750000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18357 t18212)
(.left false 437500000000000000000000000
(.stop 127 t18377 t18214)
(.right false 42875000000000000000000000
(.stop 95 t18378 t18218)
(.stop 127 t18378 t18219))))
(.right true 163750000000000000000000000
(.stop 95 t18357 t18195)
(.right false 128625000000000000000000000
(.left false 437500000000000000000000000
(.stop 127 t18377 t18196)
(.right true 193437500000000000000000000
(.stop 95 t18378 t18220)
(.stop 127 t18378 t18221)))
(.left false 437500000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18377 t18222)
(.stop 127 t18377 t18223))
(.right true 193437500000000000000000000
(.stop 95 t18378 t18222)
(.left true 158984375000000000000000000
(.stop 127 t18888 t18223)
(.stop 127 t18889 t18223)))))))
(.left true 310859375000000000000000000
(.right false 85750000000000000000000000
(.left false 437500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18363 t18212)
(.stop 95 t18363 t18214))
(.right true 163750000000000000000000000
(.stop 95 t18364 t18212)
(.right false 42875000000000000000000000
(.stop 95 t18364 t18218)
(.stop 127 t18364 t18219))))
(.left false 437500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18363 t18195)
(.right false 128625000000000000000000000
(.stop 127 t18363 t18196)
(.left true 258652343750000000000000000
(.stop 127 t18379 t18197)
(.stop 95 t18380 t18197))))
(.right true 163750000000000000000000000
(.stop 95 t18364 t18195)
(.right false 128625000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18364 t18220)
(.stop 127 t18364 t18221))
(.right true 193437500000000000000000000
(.stop 95 t18364 t18222)
(.left true 258652343750000000000000000
(.stop 127 t18381 t18223)
(.stop 95 t18382 t18223)))))))
(.right false 85750000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t18359 t18193)
(.left true 372558593750000000000000000
(.stop 95 t18365 t18193)
(.stop 95 t18366 t18193)))
(.left false 437500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t18373 t18194)
(.stop 95 t18374 t18194))
(.right true 163750000000000000000000000
(.stop 95 t18360 t18195)
(.left true 372558593750000000000000000
(.stop 159 t18365 t18835)
(.stop 95 t18366 t18835)))))))
(.left true 215937500000000000000000000
(.right false 257250000000000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18357 t18224)
(.left false 437500000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18377 t18230)
(.left true 158984375000000000000000000
(.stop 127 t18890 t18232)
(.stop 127 t18891 t18232)))
(.right true 193437500000000000000000000
(.stop 95 t18378 t18230)
(.left true 158984375000000000000000000
(.stop 159 t18888 t18232)
(.left true 182714843750000000000000000
(.stop 159 t18892 t18232)
(.stop 191 t18893 t18232))))))
(.right true 163750000000000000000000000
(.stop 95 t18357 t18225)
(.left false 437500000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18377 t18226)
(.left true 158984375000000000000000000
(.stop 159 t18890 t18227)
(.left true 182714843750000000000000000
(.stop 159 t18894 t18227)
(.stop 159 t18895 t18227))))
(.right true 193437500000000000000000000
(.stop 95 t18378 t18226)
(.left true 158984375000000000000000000
(.stop 191 t18888 t18227)
(.left true 182714843750000000000000000
(.right true 212734375000000000000000000
(.stop 95 t18892 t18279)
(.stop 159 t18892 t18280))
(.right true 212734375000000000000000000
(.stop 95 t18893 t18279)
(.stop 159 t18893 t18280))))))))
(.right true 163750000000000000000000000
(.stop 127 t18357 t18204)
(.right false 300125000000000000000000000
(.left false 437500000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t18377 t18238)
(.left true 158984375000000000000000000
(.stop 191 t18890 t18239)
(.left true 182714843750000000000000000
(.stop 191 t18894 t18239)
(.stop 191 t18895 t18239))))
(.right true 193437500000000000000000000
(.stop 127 t18378 t18238)
(.left true 158984375000000000000000000
(.stop 255 t18888 t18239)
(.left true 182714843750000000000000000
(.right true 212734375000000000000000000
(.stop 95 t18892 t18285)
(.stop 159 t18892 t18286))
(.right true 212734375000000000000000000
(.stop 127 t18893 t18285)
(.stop 191 t18893 t18286))))))
(.left false 437500000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t18377 t18236)
(.left true 158984375000000000000000000
(.stop 191 t18890 t18237)
(.left true 182714843750000000000000000
(.stop 191 t18894 t18237)
(.stop 255 t18895 t18237))))
(.right true 193437500000000000000000000
(.stop 127 t18378 t18236)
(.left true 158984375000000000000000000
(.stop 255 t18888 t18237)
(.left true 182714843750000000000000000
(.stop 319 t18892 t18237)
(.right true 212734375000000000000000000
(.stop 127 t18893 t18896)
(.stop 191 t18893 t18897)))))))))
(.right false 257250000000000000000000000
(.left true 310859375000000000000000000
(.right false 214375000000000000000000000
(.left false 437500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18363 t18224)
(.left true 258652343750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18379 t18230)
(.stop 127 t18379 t18232))
(.stop 127 t18380 t18201)))
(.right true 163750000000000000000000000
(.stop 95 t18364 t18224)
(.right true 193437500000000000000000000
(.stop 95 t18364 t18230)
(.left true 258652343750000000000000000
(.stop 191 t18381 t18232)
(.stop 127 t18382 t18232)))))
(.left false 437500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18363 t18225)
(.left true 258652343750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18379 t18226)
(.stop 159 t18379 t18227))
(.right true 193437500000000000000000000
(.stop 95 t18380 t18226)
(.stop 127 t18380 t18227))))
(.right true 163750000000000000000000000
(.stop 95 t18364 t18225)
(.right true 193437500000000000000000000
(.stop 127 t18364 t18226)
(.left true 258652343750000000000000000
(.right true 212734375000000000000000000
(.stop 95 t18381 t18279)
(.stop 159 t18381 t18280))
(.stop 191 t18382 t18227))))))
(.left false 437500000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18373 t18198)
(.right false 214375000000000000000000000
(.stop 95 t18373 t18201)
(.stop 95 t18373 t18202)))
(.stop 95 t18374 t18837))
(.right true 163750000000000000000000000
(.stop 127 t18360 t18198)
(.left true 372558593750000000000000000
(.right false 214375000000000000000000000
(.stop 127 t18365 t18201)
(.stop 159 t18365 t18202))
(.stop 95 t18366 t18199)))))
(.left true 310859375000000000000000000
(.left false 437500000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t18363 t18204)
(.right false 300125000000000000000000000
(.left true 258652343750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18379 t18238)
(.stop 159 t18379 t18239))
(.right true 193437500000000000000000000
(.stop 95 t18380 t18238)
(.stop 127 t18380 t18239)))
(.left true 258652343750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18379 t18236)
(.stop 191 t18379 t18237))
(.right true 193437500000000000000000000
(.stop 95 t18380 t18236)
(.stop 159 t18380 t18237)))))
(.right true 163750000000000000000000000
(.stop 127 t18364 t18204)
(.right false 300125000000000000000000000
(.left true 258652343750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18381 t18238)
(.right true 212734375000000000000000000
(.stop 127 t18381 t18285)
(.stop 191 t18381 t18286)))
(.right true 193437500000000000000000000
(.stop 95 t18382 t18238)
(.stop 255 t18382 t18239)))
(.left true 258652343750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18381 t18236)
(.right true 212734375000000000000000000
(.stop 127 t18381 t18896)
(.stop 191 t18381 t18897)))
(.right true 193437500000000000000000000
(.stop 127 t18382 t18236)
(.stop 359 t18382 t18237))))))
(.left false 437500000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18373 t18204)
(.right false 300125000000000000000000000
(.stop 127 t18373 t18208)
(.stop 127 t18373 t18209)))
(.stop 127 t18374 t18840))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18365 t18204)
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18365 t18238)
(.stop 127 t18365 t18239))
(.right true 193437500000000000000000000
(.stop 95 t18365 t18236)
(.stop 127 t18365 t18237))))
(.right true 163750000000000000000000000
(.stop 95 t18366 t18204)
(.stop 127 t18366 t18206)))))))))
(.left false 375000000000000000000000000
(.right false 514500000000000000000000000
(.left true 215937500000000000000000000
(.right false 428750000000000000000000000
(.left false 312500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18367 t18241)
(.left true 158984375000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18878 t18252)
(.right false 385875000000000000000000000
(.stop 159 t18878 t18253)
(.stop 159 t18878 t18254)))
(.right true 193437500000000000000000000
(.stop 95 t18879 t18252)
(.right false 385875000000000000000000000
(.stop 159 t18879 t18253)
(.stop 255 t18879 t18254)))))
(.right true 163750000000000000000000000
(.stop 95 t18368 t18241)
(.right true 193437500000000000000000000
(.stop 127 t18368 t18252)
(.left true 158984375000000000000000000
(.right false 385875000000000000000000000
(.stop 159 t18880 t18253)
(.stop 159 t18880 t18254))
(.right false 385875000000000000000000000
(.left true 182714843750000000000000000
(.stop 159 t18898 t18253)
(.stop 159 t18899 t18253))
(.left true 182714843750000000000000000
(.stop 159 t18898 t18254)
(.stop 159 t18899 t18254)))))))
(.left false 312500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18367 t18244)
(.left true 158984375000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18878 t18250)
(.stop 191 t18878 t18251))
(.right true 193437500000000000000000000
(.stop 127 t18879 t18250)
(.left true 182714843750000000000000000
(.stop 191 t18900 t18251)
(.stop 255 t18901 t18251)))))
(.right true 163750000000000000000000000
(.stop 127 t18368 t18244)
(.left true 158984375000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18880 t18250)
(.stop 191 t18880 t18251))
(.right true 193437500000000000000000000
(.stop 127 t18881 t18250)
(.right false 471625000000000000000000000
(.left true 182714843750000000000000000
(.stop 159 t18898 t18320)
(.stop 159 t18899 t18320))
(.stop 319 t18881 t18321)))))))
(.left true 310859375000000000000000000
(.right false 428750000000000000000000000
(.left false 312500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18355 t18241)
(.left true 258652343750000000000000000
(.right false 385875000000000000000000000
(.stop 191 t18884 t18248)
(.stop 191 t18884 t18249))
(.right false 385875000000000000000000000
(.stop 127 t18885 t18248)
(.stop 127 t18885 t18249))))
(.right true 163750000000000000000000000
(.stop 127 t18356 t18241)
(.left true 258652343750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18882 t18252)
(.right false 385875000000000000000000000
(.stop 159 t18882 t18253)
(.stop 159 t18882 t18254)))
(.right false 385875000000000000000000000
(.stop 255 t18883 t18248)
(.right true 193437500000000000000000000
(.stop 95 t18883 t18855)
(.stop 127 t18883 t18254))))))
(.left false 312500000000000000000000000
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18884 t18244)
(.right true 193437500000000000000000000
(.stop 95 t18884 t18250)
(.stop 191 t18884 t18251)))
(.right true 163750000000000000000000000
(.stop 95 t18885 t18244)
(.left false 281250000000000000000000000
(.stop 127 t18902 t18245)
(.stop 159 t18903 t18245))))
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18882 t18244)
(.right true 193437500000000000000000000
(.stop 127 t18882 t18250)
(.right false 471625000000000000000000000
(.stop 159 t18882 t18320)
(.stop 159 t18882 t18321))))
(.right true 163750000000000000000000000
(.stop 95 t18883 t18244)
(.right true 193437500000000000000000000
(.stop 95 t18883 t18250)
(.stop 255 t18883 t18251))))))
(.left false 312500000000000000000000000
(.right false 428750000000000000000000000
(.left true 372558593750000000000000000
(.stop 159 t18886 t18240)
(.stop 95 t18887 t18240))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18886 t18244)
(.stop 127 t18886 t18245))
(.stop 95 t18887 t18243)))
(.right false 428750000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18369 t18241)
(.right false 385875000000000000000000000
(.stop 127 t18369 t18248)
(.stop 127 t18369 t18249)))
(.stop 95 t18370 t18240))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18369 t18244)
(.left false 343750000000000000000000000
(.stop 127 t18904 t18245)
(.stop 159 t18905 t18245)))
(.stop 127 t18370 t18243))))))
(.left true 215937500000000000000000000
(.left false 312500000000000000000000000
(.right false 600250000000000000000000000
(.left true 158984375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18878 t18264)
(.stop 191 t18878 t18265))
(.right true 163750000000000000000000000
(.stop 95 t18879 t18264)
(.left true 182714843750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18900 t18323)
(.stop 159 t18900 t18324))
(.right true 193437500000000000000000000
(.stop 95 t18901 t18323)
(.stop 191 t18901 t18324)))))
(.left true 158984375000000000000000000
(.stop 191 t18878 t18263)
(.right true 163750000000000000000000000
(.stop 95 t18879 t18268)
(.left true 182714843750000000000000000
(.stop 159 t18900 t18269)
(.stop 255 t18901 t18269)))))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t18368 t18264)
(.left true 158984375000000000000000000
(.stop 255 t18880 t18265)
(.right true 193437500000000000000000000
(.stop 127 t18881 t18323)
(.left true 182714843750000000000000000
(.stop 159 t18898 t18324)
(.stop 191 t18899 t18324)))))
(.left true 158984375000000000000000000
(.stop 191 t18880 t18263)
(.right true 163750000000000000000000000
(.stop 95 t18881 t18268)
(.left true 182714843750000000000000000
(.stop 159 t18898 t18269)
(.stop 255 t18899 t18269))))))
(.left true 310859375000000000000000000
(.left false 312500000000000000000000000
(.right false 600250000000000000000000000
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18884 t18264)
(.left false 281250000000000000000000000
(.stop 159 t18906 t18265)
(.stop 191 t18907 t18265)))
(.right true 163750000000000000000000000
(.stop 95 t18885 t18264)
(.left false 281250000000000000000000000
(.stop 127 t18902 t18265)
(.stop 159 t18903 t18265))))
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18884 t18268)
(.left false 281250000000000000000000000
(.stop 159 t18906 t18269)
(.stop 159 t18907 t18269)))
(.right true 163750000000000000000000000
(.stop 95 t18885 t18268)
(.left false 281250000000000000000000000
(.stop 127 t18902 t18269)
(.stop 159 t18903 t18269)))))
(.right false 600250000000000000000000000
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18882 t18264)
(.right true 193437500000000000000000000
(.stop 127 t18882 t18323)
(.stop 319 t18882 t18324)))
(.right true 163750000000000000000000000
(.stop 95 t18883 t18264)
(.right true 193437500000000000000000000
(.stop 127 t18883 t18323)
(.stop 191 t18883 t18324))))
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18882 t18268)
(.right true 193437500000000000000000000
(.stop 127 t18882 t18908)
(.stop 255 t18882 t18909)))
(.right true 163750000000000000000000000
(.stop 95 t18883 t18268)
(.left false 343750000000000000000000000
(.stop 159 t18910 t18269)
(.stop 191 t18911 t18269))))))
(.left false 312500000000000000000000000
(.right false 600250000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18886 t18264)
(.stop 159 t18886 t18265))
(.stop 95 t18887 t18262))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18886 t18268)
(.stop 159 t18886 t18269))
(.stop 95 t18887 t18263)))
(.right false 600250000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18369 t18264)
(.left false 343750000000000000000000000
(.stop 127 t18904 t18265)
(.stop 159 t18905 t18265)))
(.stop 127 t18370 t18262))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18369 t18268)
(.left false 343750000000000000000000000
(.stop 127 t18904 t18269)
(.stop 159 t18905 t18269)))
(.stop 159 t18370 t18263)))))))
(.right false 514500000000000000000000000
(.left true 215937500000000000000000000
(.right false 428750000000000000000000000
(.right true 163750000000000000000000000
(.stop 159 t18357 t18241)
(.left false 437500000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t18377 t18252)
(.right false 385875000000000000000000000
(.left true 158984375000000000000000000
(.stop 191 t18890 t18253)
(.left true 182714843750000000000000000
(.stop 191 t18894 t18253)
(.stop 191 t18895 t18253)))
(.left true 158984375000000000000000000
(.stop 159 t18890 t18254)
(.left true 182714843750000000000000000
(.stop 191 t18894 t18254)
(.stop 191 t18895 t18254)))))
(.right true 193437500000000000000000000
(.stop 159 t18378 t18252)
(.right false 385875000000000000000000000
(.left true 158984375000000000000000000
(.stop 191 t18888 t18253)
(.left true 182714843750000000000000000
(.stop 191 t18892 t18253)
(.stop 255 t18893 t18253)))
(.left true 158984375000000000000000000
(.stop 191 t18888 t18254)
(.left true 182714843750000000000000000
(.stop 191 t18892 t18254)
(.stop 191 t18893 t18254)))))))
(.left false 437500000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t18377 t18244)
(.left true 158984375000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t18890 t18250)
(.stop 255 t18890 t18251))
(.right true 193437500000000000000000000
(.stop 127 t18891 t18250)
(.right false 471625000000000000000000000
(.stop 319 t18891 t18320)
(.stop 255 t18891 t18321)))))
(.right true 163750000000000000000000000
(.stop 127 t18378 t18244)
(.right true 193437500000000000000000000
(.stop 159 t18378 t18250)
(.left true 158984375000000000000000000
(.stop 255 t18888 t18251)
(.right false 471625000000000000000000000
(.stop 255 t18889 t18320)
(.stop 191 t18889 t18321)))))))
(.left true 310859375000000000000000000
(.right false 428750000000000000000000000
(.left false 437500000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t18363 t18241)
(.left true 258652343750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t18379 t18252)
(.right false 385875000000000000000000000
(.stop 191 t18379 t18253)
(.stop 191 t18379 t18254)))
(.right true 193437500000000000000000000
(.stop 127 t18380 t18252)
(.right false 385875000000000000000000000
(.stop 159 t18380 t18253)
(.stop 159 t18380 t18254)))))
(.right true 163750000000000000000000000
(.stop 127 t18364 t18241)
(.left true 258652343750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t18381 t18252)
(.right false 385875000000000000000000000
(.stop 255 t18381 t18253)
(.stop 191 t18381 t18254)))
(.right true 193437500000000000000000000
(.stop 127 t18382 t18252)
(.right false 385875000000000000000000000
(.stop 191 t18382 t18253)
(.stop 191 t18382 t18254))))))
(.left false 437500000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t18363 t18244)
(.left true 258652343750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t18379 t18250)
(.right false 471625000000000000000000000
(.stop 191 t18379 t18320)
(.stop 191 t18379 t18321)))
(.right true 193437500000000000000000000
(.stop 127 t18380 t18250)
(.right false 471625000000000000000000000
(.stop 159 t18380 t18320)
(.stop 159 t18380 t18321)))))
(.right true 163750000000000000000000000
(.stop 159 t18364 t18244)
(.left true 258652343750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t18381 t18250)
(.right false 471625000000000000000000000
(.stop 191 t18381 t18320)
(.stop 191 t18381 t18321)))
(.right true 193437500000000000000000000
(.stop 127 t18382 t18250)
(.right false 471625000000000000000000000
(.stop 159 t18382 t18320)
(.stop 191 t18382 t18321)))))))
(.right false 428750000000000000000000000
(.left false 437500000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18373 t18241)
(.right true 193437500000000000000000000
(.stop 95 t18373 t18252)
(.stop 159 t18373 t18322)))
(.stop 191 t18374 t18240))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t18365 t18241)
(.right true 193437500000000000000000000
(.stop 127 t18365 t18252)
(.right false 385875000000000000000000000
(.stop 159 t18365 t18253)
(.stop 159 t18365 t18254))))
(.right true 163750000000000000000000000
(.stop 127 t18366 t18241)
(.stop 159 t18366 t18242))))
(.left false 437500000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18373 t18244)
(.right true 193437500000000000000000000
(.stop 127 t18373 t18250)
(.stop 191 t18373 t18251)))
(.right true 163750000000000000000000000
(.stop 95 t18374 t18244)
(.stop 127 t18374 t18245)))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t18365 t18244)
(.right true 193437500000000000000000000
(.stop 127 t18365 t18250)
(.stop 255 t18365 t18251)))
(.right true 163750000000000000000000000
(.stop 127 t18366 t18244)
(.stop 159 t18366 t18245)))))))
(.left true 215937500000000000000000000
(.right false 600250000000000000000000000
(.left false 437500000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t18377 t18264)
(.left true 158984375000000000000000000
(.stop 191 t18890 t18265)
(.right true 193437500000000000000000000
(.stop 127 t18891 t18323)
(.left true 182714843750000000000000000
(.stop 159 t18894 t18324)
(.stop 191 t18895 t18324)))))
(.right true 163750000000000000000000000
(.stop 127 t18378 t18264)
(.left true 158984375000000000000000000
(.stop 191 t18888 t18265)
(.right true 193437500000000000000000000
(.stop 127 t18889 t18323)
(.stop 255 t18889 t18324)))))
(.left false 437500000000000000000000000
(.left true 158984375000000000000000000
(.stop 191 t18890 t18263)
(.right true 163750000000000000000000000
(.stop 127 t18891 t18268)
(.right true 193437500000000000000000000
(.stop 127 t18891 t18908)
(.stop 255 t18891 t18909))))
(.right true 163750000000000000000000000
(.stop 127 t18378 t18268)
(.left true 158984375000000000000000000
(.stop 159 t18888 t18269)
(.stop 319 t18889 t18269)))))
(.left true 310859375000000000000000000
(.left false 437500000000000000000000000
(.right false 600250000000000000000000000
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18379 t18264)
(.right true 193437500000000000000000000
(.stop 127 t18379 t18323)
(.stop 319 t18379 t18324)))
(.right true 163750000000000000000000000
(.stop 127 t18380 t18264)
(.right true 193437500000000000000000000
(.stop 127 t18380 t18323)
(.stop 255 t18380 t18324))))
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18379 t18268)
(.right true 193437500000000000000000000
(.stop 127 t18379 t18908)
(.stop 191 t18379 t18909)))
(.right true 163750000000000000000000000
(.stop 127 t18380 t18268)
(.right true 193437500000000000000000000
(.stop 127 t18380 t18908)
(.stop 255 t18380 t18909)))))
(.right false 600250000000000000000000000
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t18381 t18264)
(.right true 193437500000000000000000000
(.stop 127 t18381 t18323)
(.stop 255 t18381 t18324)))
(.right true 163750000000000000000000000
(.stop 127 t18382 t18264)
(.right true 193437500000000000000000000
(.stop 127 t18382 t18323)
(.stop 319 t18382 t18324))))
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t18381 t18268)
(.stop 319 t18381 t18269))
(.right true 163750000000000000000000000
(.stop 127 t18382 t18268)
(.right true 193437500000000000000000000
(.stop 127 t18382 t18908)
(.stop 255 t18382 t18909))))))
(.left false 437500000000000000000000000
(.right false 600250000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t18373 t18264)
(.right true 193437500000000000000000000
(.stop 127 t18373 t18323)
(.stop 191 t18373 t18324)))
(.right true 163750000000000000000000000
(.stop 95 t18374 t18264)
(.stop 127 t18374 t18265)))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t18373 t18268)
(.left false 406250000000000000000000000
(.stop 159 t18912 t18269)
(.stop 191 t18913 t18269)))
(.right true 163750000000000000000000000
(.stop 127 t18374 t18268)
(.stop 159 t18374 t18269))))
(.right false 600250000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t18365 t18264)
(.right true 193437500000000000000000000
(.stop 127 t18365 t18323)
(.stop 255 t18365 t18324)))
(.right true 163750000000000000000000000
(.stop 127 t18366 t18264)
(.stop 191 t18366 t18265)))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t18365 t18268)
(.right true 193437500000000000000000000
(.stop 159 t18365 t18908)
(.stop 191 t18365 t18909)))
(.right true 163750000000000000000000000
(.stop 159 t18366 t18268)
(.stop 191 t18366 t18269))))))))))
(.right false 343000000000000000000000000
(.left true 823437500000000000000000000
(.left false 375000000000000000000000000
(.right false 171500000000000000000000000
(.left true 614609375000000000000000000
(.left false 312500000000000000000000000
(.stop 63 t18386 t18834)
(.stop 63 t18387 t18834))
(.stop 47 t18388 t18834))
(.left true 614609375000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t18386 t18873)
(.right false 257250000000000000000000000
(.stop 63 t18387 t18837)
(.stop 95 t18387 t18840)))
(.stop 63 t18388 t18873)))
(.right false 171500000000000000000000000
(.left true 614609375000000000000000000
(.left false 437500000000000000000000000
(.right false 85750000000000000000000000
(.stop 63 t18389 t18193)
(.stop 95 t18389 t18194))
(.right false 85750000000000000000000000
(.stop 95 t18914 t18193)
(.left true 524433593750000000000000000
(.stop 95 t18390 t18194)
(.stop 63 t18391 t18194))))
(.left false 437500000000000000000000000
(.stop 63 t18392 t18834)
(.stop 63 t18393 t18834)))
(.left true 614609375000000000000000000
(.right false 257250000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t18389 t18837)
(.left true 524433593750000000000000000
(.stop 95 t18390 t18837)
(.stop 95 t18391 t18837)))
(.left false 437500000000000000000000000
(.stop 191 t18389 t18840)
(.left true 524433593750000000000000000
(.stop 127 t18390 t18840)
(.stop 95 t18391 t18840))))
(.left false 437500000000000000000000000
(.stop 63 t18392 t18873)
(.right false 257250000000000000000000000
(.stop 63 t18393 t18837)
(.stop 95 t18393 t18840))))))
(.left false 375000000000000000000000000
(.left true 1070234375000000000000000000
(.stop 47 t18406 t18874)
(.stop 31 t18407 t18874))
(.left true 1070234375000000000000000000
(.stop 63 t18408 t18874)
(.stop 31 t18409 t18874))))
(.left true 823437500000000000000000000
(.left false 375000000000000000000000000
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.left false 312500000000000000000000000
(.right false 428750000000000000000000000
(.stop 63 t18386 t18240)
(.stop 95 t18386 t18243))
(.right false 428750000000000000000000000
(.stop 95 t18387 t18240)
(.stop 95 t18387 t18243)))
(.left false 312500000000000000000000000
(.stop 63 t18398 t18875)
(.stop 63 t18399 t18875)))
(.left true 614609375000000000000000000
(.left false 312500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t18396 t18876)
(.stop 63 t18397 t18876))
(.left true 524433593750000000000000000
(.stop 159 t18394 t18876)
(.stop 95 t18395 t18876)))
(.left false 312500000000000000000000000
(.stop 63 t18398 t18876)
(.stop 63 t18399 t18876))))
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.left false 437500000000000000000000000
(.right false 428750000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t18400 t18240)
(.stop 95 t18401 t18240))
(.left true 524433593750000000000000000
(.stop 95 t18400 t18243)
(.stop 95 t18401 t18243)))
(.right false 428750000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t18390 t18240)
(.stop 95 t18391 t18240))
(.left true 524433593750000000000000000
(.stop 159 t18390 t18243)
(.stop 127 t18391 t18243))))
(.left false 437500000000000000000000000
(.stop 127 t18392 t18875)
(.left true 714277343750000000000000000
(.stop 127 t18402 t18875)
(.stop 63 t18403 t18875))))
(.left true 614609375000000000000000000
(.left false 437500000000000000000000000
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.stop 95 t18400 t18262)
(.stop 95 t18400 t18263))
(.right false 600250000000000000000000000
(.stop 95 t18401 t18262)
(.stop 95 t18401 t18263)))
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.stop 191 t18390 t18262)
(.right true 163750000000000000000000000
(.stop 127 t18390 t18268)
(.stop 127 t18390 t18269)))
(.right false 600250000000000000000000000
(.stop 127 t18391 t18262)
(.stop 159 t18391 t18263))))
(.left false 437500000000000000000000000
(.left true 714277343750000000000000000
(.stop 95 t18404 t18876)
(.stop 47 t18405 t18876))
(.left true 714277343750000000000000000
(.stop 127 t18402 t18876)
(.stop 63 t18403 t18876))))))
(.left false 375000000000000000000000000
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.stop 47 t18406 t18875)
(.stop 47 t18406 t18876))
(.stop 31 t18407 t18877))
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.stop 47 t18408 t18875)
(.stop 63 t18408 t18876))
(.stop 47 t18409 t18877)))))))
(.left true 2873750000000000000000000000
(.left false 250000000000000000000000000
(.left true 2038437500000000000000000000
(.right false 343000000000000000000000000
(.stop 31 t18410 t18874)
(.stop 31 t18410 t18877))
(.stop 23 t18411 t18915))
(.left true 2038437500000000000000000000
(.right false 343000000000000000000000000
(.left false 375000000000000000000000000
(.stop 31 t18413 t18874)
(.stop 31 t18414 t18874))
(.left false 375000000000000000000000000
(.stop 31 t18413 t18877)
(.stop 31 t18414 t18877)))
(.stop 31 t18415 t18915)))
(.left false 250000000000000000000000000
(.left true 3860937500000000000000000000
(.stop 23 t18416 t18915)
(.stop 15 t18417 t18915))
(.left true 3860937500000000000000000000
(.stop 23 t18418 t18915)
(.stop 15 t18419 t18915)))))
(.left true 1355000000000000000000000000
(.left false 750000000000000000000000000
(.left true 443750000000000000000000000
(.right false 343000000000000000000000000
(.right false 171500000000000000000000000
(.left false 625000000000000000000000000
(.left true 215937500000000000000000000
(.right false 85750000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18420 t18212)
(.right false 42875000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t18916 t18218)
(.right true 193437500000000000000000000
(.stop 95 t18917 t18918)
(.stop 95 t18917 t18919)))
(.left false 562500000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18916 t18272)
(.stop 95 t18916 t18273))
(.right true 193437500000000000000000000
(.stop 95 t18917 t18272)
(.stop 127 t18917 t18273)))))
(.right true 163750000000000000000000000
(.stop 95 t18420 t18195)
(.right false 128625000000000000000000000
(.left false 562500000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18916 t18220)
(.left true 158984375000000000000000000
(.stop 95 t18920 t18221)
(.stop 127 t18921 t18221)))
(.right true 193437500000000000000000000
(.stop 95 t18917 t18220)
(.left true 158984375000000000000000000
(.stop 127 t18922 t18221)
(.right false 107187500000000000000000000
(.stop 127 t18923 t18924)
(.stop 159 t18923 t18925)))))
(.right true 193437500000000000000000000
(.stop 95 t18420 t18222)
(.left false 562500000000000000000000000
(.left true 158984375000000000000000000
(.stop 127 t18920 t18223)
(.right false 150062500000000000000000000
(.stop 127 t18921 t18926)
(.left true 182714843750000000000000000
(.stop 127 t18927 t18928)
(.stop 127 t18929 t18928))))
(.left true 158984375000000000000000000
(.stop 127 t18922 t18223)
(.right false 150062500000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t18923 t18930)
(.stop 127 t18923 t18931))
(.right true 212734375000000000000000000
(.stop 95 t18923 t18932)
(.left true 182714843750000000000000000
(.stop 127 t18933 t18934)
(.stop 127 t18935 t18934))))))))))
(.right false 85750000000000000000000000
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t18421 t18212)
(.left false 562500000000000000000000000
(.right false 42875000000000000000000000
(.stop 95 t18440 t18218)
(.right true 193437500000000000000000000
(.stop 95 t18440 t18272)
(.stop 95 t18440 t18273)))
(.right false 42875000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18441 t18918)
(.stop 95 t18441 t18919))
(.right true 193437500000000000000000000
(.stop 95 t18441 t18272)
(.left true 258652343750000000000000000
(.stop 95 t18936 t18273)
(.stop 95 t18937 t18273))))))
(.left false 562500000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18424 t18212)
(.stop 95 t18424 t18214))
(.stop 95 t18425 t18193))
(.right true 163750000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t18426 t18212)
(.stop 95 t18427 t18212))
(.left true 372558593750000000000000000
(.right false 42875000000000000000000000
(.stop 95 t18426 t18218)
(.stop 127 t18426 t18219))
(.stop 95 t18427 t18214)))))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t18440 t18195)
(.stop 127 t18441 t18195))
(.right false 128625000000000000000000000
(.left false 562500000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18440 t18220)
(.left true 258652343750000000000000000
(.stop 127 t18458 t18221)
(.stop 95 t18459 t18221)))
(.right true 193437500000000000000000000
(.stop 95 t18441 t18220)
(.left true 258652343750000000000000000
(.right true 212734375000000000000000000
(.stop 95 t18936 t18938)
(.stop 127 t18936 t18939))
(.left false 593750000000000000000000000
(.stop 127 t18940 t18221)
(.stop 127 t18941 t18221)))))
(.left false 562500000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18440 t18222)
(.left true 258652343750000000000000000
(.right true 212734375000000000000000000
(.stop 95 t18458 t18942)
(.stop 127 t18458 t18943))
(.stop 159 t18459 t18223)))
(.right true 193437500000000000000000000
(.stop 127 t18441 t18222)
(.left true 258652343750000000000000000
(.right false 150062500000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t18936 t18930)
(.stop 127 t18936 t18931))
(.right true 212734375000000000000000000
(.stop 95 t18936 t18932)
(.stop 159 t18936 t18934)))
(.left false 593750000000000000000000000
(.stop 255 t18940 t18223)
(.right true 212734375000000000000000000
(.stop 95 t18941 t18942)
(.stop 159 t18941 t18943))))))))
(.left false 562500000000000000000000000
(.right true 163750000000000000000000000
(.stop 159 t18422 t18195)
(.left true 372558593750000000000000000
(.right false 128625000000000000000000000
(.stop 95 t18424 t18196)
(.stop 159 t18424 t18197))
(.stop 95 t18425 t18835)))
(.right true 163750000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t18426 t18195)
(.stop 127 t18427 t18195))
(.right false 128625000000000000000000000
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18426 t18220)
(.stop 95 t18426 t18221))
(.stop 95 t18427 t18196))
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18426 t18222)
(.stop 159 t18426 t18223))
(.stop 127 t18427 t18197))))))))
(.left true 215937500000000000000000000
(.right false 85750000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18428 t18212)
(.right false 42875000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18428 t18918)
(.left false 687500000000000000000000000
(.stop 95 t18944 t18919)
(.stop 127 t18945 t18919)))
(.right true 193437500000000000000000000
(.stop 95 t18428 t18272)
(.left false 687500000000000000000000000
(.left true 158984375000000000000000000
(.stop 95 t18946 t18273)
(.stop 159 t18947 t18273))
(.left true 158984375000000000000000000
(.stop 95 t18948 t18273)
(.right true 212734375000000000000000000
(.stop 95 t18949 t18950)
(.stop 127 t18949 t18951)))))))
(.right true 163750000000000000000000000
(.stop 95 t18428 t18195)
(.right false 128625000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18428 t18220)
(.left false 687500000000000000000000000
(.left true 158984375000000000000000000
(.stop 127 t18946 t18221)
(.right false 107187500000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t18947 t18952)
(.stop 127 t18947 t18953))
(.right true 212734375000000000000000000
(.stop 95 t18947 t18954)
(.stop 127 t18947 t18955))))
(.left true 158984375000000000000000000
(.stop 127 t18948 t18221)
(.right false 107187500000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t18949 t18952)
(.stop 127 t18949 t18953))
(.right true 212734375000000000000000000
(.stop 95 t18949 t18954)
(.left true 182714843750000000000000000
(.stop 95 t18956 t18955)
(.stop 127 t18957 t18955)))))))
(.right true 193437500000000000000000000
(.stop 95 t18428 t18222)
(.left false 687500000000000000000000000
(.left true 158984375000000000000000000
(.stop 159 t18946 t18223)
(.right false 150062500000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t18947 t18930)
(.left true 182714843750000000000000000
(.stop 127 t18958 t18931)
(.stop 127 t18959 t18931)))
(.right true 212734375000000000000000000
(.stop 95 t18947 t18932)
(.left true 182714843750000000000000000
(.stop 127 t18958 t18934)
(.stop 191 t18959 t18934)))))
(.left true 158984375000000000000000000
(.stop 159 t18948 t18223)
(.right false 150062500000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t18949 t18930)
(.left true 182714843750000000000000000
(.stop 127 t18956 t18931)
(.stop 159 t18957 t18931)))
(.right true 212734375000000000000000000
(.stop 95 t18949 t18932)
(.left true 182714843750000000000000000
(.stop 127 t18956 t18934)
(.stop 255 t18957 t18934))))))))))
(.right false 85750000000000000000000000
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t18429 t18212)
(.left false 687500000000000000000000000
(.right false 42875000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18448 t18918)
(.stop 127 t18448 t18919))
(.right true 193437500000000000000000000
(.stop 95 t18448 t18272)
(.left true 258652343750000000000000000
(.stop 127 t18960 t18273)
(.left false 656250000000000000000000000
(.stop 95 t18961 t18273)
(.stop 127 t18962 t18273)))))
(.right false 42875000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18449 t18918)
(.left true 258652343750000000000000000
(.stop 127 t18963 t18919)
(.stop 127 t18964 t18919)))
(.right true 193437500000000000000000000
(.stop 95 t18449 t18272)
(.left true 258652343750000000000000000
(.right true 212734375000000000000000000
(.stop 95 t18963 t18950)
(.right false 64312500000000000000000000
(.stop 95 t18963 t18965)
(.stop 127 t18963 t18966)))
(.left false 718750000000000000000000000
(.stop 159 t18967 t18273)
(.right true 212734375000000000000000000
(.stop 95 t18968 t18950)
(.stop 127 t18968 t18951))))))))
(.left false 687500000000000000000000000
(.right true 163750000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t18430 t18212)
(.stop 127 t18431 t18212))
(.left true 372558593750000000000000000
(.right false 42875000000000000000000000
(.stop 127 t18430 t18218)
(.right true 193437500000000000000000000
(.stop 95 t18430 t18272)
(.stop 127 t18430 t18273)))
(.right false 42875000000000000000000000
(.stop 95 t18431 t18218)
(.stop 95 t18431 t18219))))
(.right true 163750000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t18432 t18212)
(.stop 159 t18433 t18212))
(.left true 372558593750000000000000000
(.right false 42875000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18432 t18918)
(.stop 127 t18432 t18919))
(.right true 193437500000000000000000000
(.stop 95 t18432 t18272)
(.left false 718750000000000000000000000
(.stop 127 t18969 t18273)
(.stop 159 t18970 t18273))))
(.right false 42875000000000000000000000
(.stop 127 t18433 t18218)
(.right true 193437500000000000000000000
(.stop 95 t18433 t18272)
(.stop 95 t18433 t18273)))))))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.right false 128625000000000000000000000
(.stop 127 t18429 t18300)
(.stop 127 t18429 t18301))
(.right false 128625000000000000000000000
(.left false 687500000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18448 t18220)
(.left true 258652343750000000000000000
(.right false 107187500000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t18960 t18952)
(.stop 127 t18960 t18953))
(.right true 212734375000000000000000000
(.stop 95 t18960 t18954)
(.stop 127 t18960 t18955)))
(.left false 656250000000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t18961 t18938)
(.stop 127 t18961 t18939))
(.right true 212734375000000000000000000
(.stop 95 t18962 t18938)
(.right false 107187500000000000000000000
(.stop 95 t18962 t18953)
(.stop 127 t18962 t18955))))))
(.right true 193437500000000000000000000
(.stop 127 t18449 t18220)
(.left true 258652343750000000000000000
(.right false 107187500000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t18963 t18952)
(.left false 718750000000000000000000000
(.stop 127 t18971 t18953)
(.stop 127 t18972 t18953)))
(.right true 212734375000000000000000000
(.stop 95 t18963 t18954)
(.left false 718750000000000000000000000
(.stop 127 t18971 t18955)
(.stop 159 t18972 t18955))))
(.right false 107187500000000000000000000
(.left false 718750000000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t18967 t18952)
(.stop 127 t18967 t18953))
(.right true 212734375000000000000000000
(.stop 95 t18968 t18952)
(.stop 127 t18968 t18953)))
(.left false 718750000000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t18967 t18954)
(.stop 127 t18967 t18955))
(.right true 212734375000000000000000000
(.stop 95 t18968 t18954)
(.left true 283569335937500000000000000
(.stop 127 t18973 t18955)
(.stop 127 t18974 t18955))))))))
(.left false 687500000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t18448 t18222)
(.left true 258652343750000000000000000
(.right false 150062500000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t18960 t18930)
(.left false 656250000000000000000000000
(.stop 127 t18975 t18931)
(.stop 127 t18976 t18931)))
(.right true 212734375000000000000000000
(.stop 95 t18960 t18932)
(.left false 656250000000000000000000000
(.stop 127 t18975 t18934)
(.stop 159 t18976 t18934))))
(.right false 150062500000000000000000000
(.left false 656250000000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t18961 t18930)
(.stop 127 t18961 t18931))
(.right true 212734375000000000000000000
(.stop 95 t18962 t18930)
(.stop 159 t18962 t18931)))
(.left false 656250000000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t18961 t18932)
(.stop 159 t18961 t18934))
(.right true 212734375000000000000000000
(.stop 95 t18962 t18932)
(.left true 283569335937500000000000000
(.stop 127 t18977 t18934)
(.stop 127 t18978 t18934)))))))
(.right true 193437500000000000000000000
(.stop 127 t18449 t18222)
(.left true 258652343750000000000000000
(.right false 150062500000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t18963 t18930)
(.left false 718750000000000000000000000
(.stop 191 t18971 t18931)
(.left true 236108398437500000000000000
(.stop 127 t18979 t18931)
(.stop 159 t18980 t18931))))
(.right true 212734375000000000000000000
(.stop 95 t18963 t18932)
(.left false 718750000000000000000000000
(.left true 236108398437500000000000000
(.stop 159 t18981 t18934)
(.stop 159 t18982 t18934))
(.left true 236108398437500000000000000
(.stop 159 t18979 t18934)
(.stop 159 t18980 t18934)))))
(.right false 150062500000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t18964 t18930)
(.left false 718750000000000000000000000
(.left true 283569335937500000000000000
(.stop 127 t18983 t18931)
(.stop 127 t18984 t18931))
(.left true 283569335937500000000000000
(.stop 159 t18973 t18931)
(.stop 127 t18974 t18931))))
(.right true 212734375000000000000000000
(.stop 95 t18964 t18932)
(.left false 718750000000000000000000000
(.left true 283569335937500000000000000
(.stop 159 t18983 t18934)
(.stop 127 t18984 t18934))
(.left true 283569335937500000000000000
(.stop 159 t18973 t18934)
(.stop 159 t18974 t18934))))))))))
(.right true 163750000000000000000000000
(.left false 687500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t18430 t18195)
(.right false 128625000000000000000000000
(.stop 95 t18431 t18300)
(.stop 127 t18431 t18301)))
(.right false 128625000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t18432 t18300)
(.stop 127 t18433 t18300))
(.left true 372558593750000000000000000
(.stop 127 t18432 t18301)
(.stop 127 t18433 t18301))))
(.left false 687500000000000000000000000
(.right false 128625000000000000000000000
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18430 t18220)
(.left false 656250000000000000000000000
(.stop 127 t18985 t18221)
(.stop 127 t18986 t18221)))
(.stop 127 t18431 t18196))
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18430 t18222)
(.left false 656250000000000000000000000
(.stop 159 t18985 t18223)
(.left true 340522460937500000000000000
(.stop 159 t18987 t18223)
(.stop 127 t18988 t18223))))
(.right true 193437500000000000000000000
(.stop 95 t18431 t18222)
(.stop 95 t18431 t18223))))
(.right false 128625000000000000000000000
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18432 t18220)
(.left false 718750000000000000000000000
(.left true 340522460937500000000000000
(.stop 127 t18989 t18221)
(.stop 95 t18990 t18221))
(.left true 340522460937500000000000000
(.right true 212734375000000000000000000
(.stop 95 t18991 t18938)
(.stop 127 t18991 t18939))
(.stop 127 t18992 t18221))))
(.right true 193437500000000000000000000
(.stop 95 t18433 t18220)
(.stop 127 t18433 t18221)))
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t18432 t18222)
(.left false 718750000000000000000000000
(.left true 340522460937500000000000000
(.right false 150062500000000000000000000
(.stop 127 t18989 t18926)
(.stop 127 t18989 t18928))
(.stop 127 t18990 t18223))
(.right false 150062500000000000000000000
(.left true 340522460937500000000000000
(.stop 159 t18991 t18926)
(.stop 127 t18992 t18926))
(.left true 340522460937500000000000000
(.stop 159 t18991 t18928)
(.stop 127 t18992 t18928)))))
(.right true 193437500000000000000000000
(.stop 127 t18433 t18222)
(.stop 127 t18433 t18223))))))))))
(.left false 625000000000000000000000000
(.right false 257250000000000000000000000
(.left true 215937500000000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18420 t18224)
(.right true 193437500000000000000000000
(.stop 127 t18420 t18230)
(.left false 562500000000000000000000000
(.left true 158984375000000000000000000
(.stop 191 t18920 t18232)
(.right true 212734375000000000000000000
(.stop 95 t18921 t18993)
(.left true 182714843750000000000000000
(.stop 159 t18927 t18994)
(.stop 319 t18929 t18994))))
(.left true 158984375000000000000000000
(.stop 319 t18922 t18232)
(.right false 192937500000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t18923 t18995)
(.left true 182714843750000000000000000
(.stop 127 t18933 t18996)
(.stop 159 t18935 t18996)))
(.right true 212734375000000000000000000
(.stop 95 t18923 t18997)
(.left true 182714843750000000000000000
(.stop 127 t18933 t18998)
(.stop 191 t18935 t18998))))))))
(.right true 163750000000000000000000000
(.stop 95 t18420 t18225)
(.right true 193437500000000000000000000
(.stop 127 t18420 t18226)
(.left false 562500000000000000000000000
(.left true 158984375000000000000000000
(.stop 319 t18920 t18227)
(.right true 212734375000000000000000000
(.stop 127 t18921 t18279)
(.left true 182714843750000000000000000
(.stop 191 t18927 t18280)
(.right false 235812500000000000000000000
(.stop 159 t18929 t18999)
(.stop 159 t18929 t19000)))))
(.left true 158984375000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t18922 t18279)
(.stop 159 t18922 t18280))
(.right true 212734375000000000000000000
(.stop 127 t18923 t18279)
(.left true 182714843750000000000000000
(.stop 255 t18933 t18280)
(.right false 235812500000000000000000000
(.stop 191 t18935 t18999)
(.stop 191 t18935 t19000)))))))))
(.left true 310859375000000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t18421 t18224)
(.left false 562500000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t18440 t18230)
(.left true 258652343750000000000000000
(.right true 212734375000000000000000000
(.stop 95 t18458 t18993)
(.right false 192937500000000000000000000
(.stop 127 t18458 t18996)
(.stop 159 t18458 t18998)))
(.left false 531250000000000000000000000
(.stop 127 t19001 t18232)
(.stop 255 t19002 t18232))))
(.right true 193437500000000000000000000
(.stop 127 t18441 t18230)
(.left true 258652343750000000000000000
(.right true 212734375000000000000000000
(.stop 95 t18936 t18993)
(.right false 192937500000000000000000000
(.stop 255 t18936 t18996)
(.left false 593750000000000000000000000
(.stop 127 t19003 t18998)
(.stop 159 t19004 t18998))))
(.right true 212734375000000000000000000
(.stop 95 t18937 t18993)
(.left false 593750000000000000000000000
(.stop 159 t18940 t18994)
(.right false 192937500000000000000000000
(.stop 127 t18941 t18996)
(.stop 159 t18941 t18998))))))))
(.right true 163750000000000000000000000
(.stop 159 t18421 t18225)
(.left false 562500000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t18440 t18226)
(.left true 258652343750000000000000000
(.right true 212734375000000000000000000
(.stop 127 t18458 t18279)
(.right false 235812500000000000000000000
(.stop 159 t18458 t18999)
(.stop 191 t18458 t19000)))
(.left false 531250000000000000000000000
(.stop 159 t19001 t18227)
(.right true 212734375000000000000000000
(.stop 95 t19002 t18279)
(.stop 159 t19002 t18280)))))
(.right true 193437500000000000000000000
(.stop 127 t18441 t18226)
(.left true 258652343750000000000000000
(.right true 212734375000000000000000000
(.stop 127 t18936 t18279)
(.right false 235812500000000000000000000
(.left false 593750000000000000000000000
(.stop 159 t19003 t18999)
(.stop 159 t19004 t18999))
(.stop 255 t18936 t19000)))
(.right true 212734375000000000000000000
(.stop 127 t18937 t18279)
(.left false 593750000000000000000000000
(.stop 191 t18940 t18280)
(.right false 235812500000000000000000000
(.stop 159 t18941 t18999)
(.stop 159 t18941 t19000)))))))))
(.left false 562500000000000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t18422 t18224)
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18424 t18230)
(.stop 127 t18424 t18232))
(.stop 95 t18425 t18201)))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18424 t18225)
(.right true 193437500000000000000000000
(.stop 95 t18424 t18226)
(.stop 159 t18424 t18227)))
(.stop 191 t18425 t18308)))
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 191 t18423 t18224)
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18426 t18230)
(.left false 593750000000000000000000000
(.stop 127 t19005 t18232)
(.stop 159 t19006 t18232)))
(.stop 127 t18427 t18201)))
(.right true 163750000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t18426 t18225)
(.stop 127 t18427 t18225))
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t18426 t18226)
(.left false 593750000000000000000000000
(.stop 127 t19005 t18227)
(.stop 159 t19006 t18227)))
(.stop 159 t18427 t18202)))))))
(.left true 215937500000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t18420 t18204)
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t18420 t18238)
(.left false 562500000000000000000000000
(.left true 158984375000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t18920 t18285)
(.stop 159 t18920 t18286))
(.right true 212734375000000000000000000
(.stop 127 t18921 t18285)
(.left true 182714843750000000000000000
(.stop 191 t18927 t18286)
(.right false 278687500000000000000000000
(.stop 159 t18929 t19007)
(.stop 159 t18929 t19008)))))
(.left true 158984375000000000000000000
(.right true 212734375000000000000000000
(.stop 127 t18922 t18285)
(.stop 191 t18922 t18286))
(.right true 212734375000000000000000000
(.stop 127 t18923 t18285)
(.left true 182714843750000000000000000
(.stop 255 t18933 t18286)
(.right false 278687500000000000000000000
(.stop 191 t18935 t19007)
(.stop 191 t18935 t19008)))))))
(.right true 193437500000000000000000000
(.stop 159 t18420 t18236)
(.left false 562500000000000000000000000
(.left true 158984375000000000000000000
(.stop 255 t18920 t18237)
(.left true 182714843750000000000000000
(.right true 212734375000000000000000000
(.stop 127 t18927 t18896)
(.stop 191 t18927 t18897))
(.right true 212734375000000000000000000
(.stop 127 t18929 t18896)
(.stop 191 t18929 t18897))))
(.left true 158984375000000000000000000
(.stop 255 t18922 t18237)
(.right true 212734375000000000000000000
(.stop 127 t18923 t18896)
(.left true 182714843750000000000000000
(.stop 191 t18933 t18897)
(.stop 255 t18935 t18897))))))))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t18440 t18204)
(.stop 159 t18441 t18204))
(.right false 300125000000000000000000000
(.left false 562500000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t18440 t18238)
(.left true 258652343750000000000000000
(.right true 212734375000000000000000000
(.stop 127 t18458 t18285)
(.left false 531250000000000000000000000
(.stop 159 t19009 t18286)
(.stop 191 t19010 t18286)))
(.left false 531250000000000000000000000
(.stop 191 t19001 t18239)
(.right true 212734375000000000000000000
(.stop 127 t19002 t18285)
(.stop 159 t19002 t18286)))))
(.right true 193437500000000000000000000
(.stop 127 t18441 t18238)
(.left true 258652343750000000000000000
(.right true 212734375000000000000000000
(.stop 127 t18936 t18285)
(.right false 278687500000000000000000000
(.stop 191 t18936 t19007)
(.stop 191 t18936 t19008)))
(.right true 212734375000000000000000000
(.stop 127 t18937 t18285)
(.left false 593750000000000000000000000
(.stop 191 t18940 t18286)
(.stop 255 t18941 t18286))))))
(.left false 562500000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t18440 t18236)
(.left true 258652343750000000000000000
(.right true 212734375000000000000000000
(.stop 127 t18458 t18896)
(.stop 191 t18458 t18897))
(.left false 531250000000000000000000000
(.stop 191 t19001 t18237)
(.stop 255 t19002 t18237))))
(.right true 193437500000000000000000000
(.stop 159 t18441 t18236)
(.left true 258652343750000000000000000
(.right true 212734375000000000000000000
(.stop 127 t18936 t18896)
(.stop 255 t18936 t18897))
(.right true 212734375000000000000000000
(.stop 127 t18937 t18896)
(.stop 255 t18937 t18897)))))))
(.left false 562500000000000000000000000
(.right true 163750000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t18424 t18204)
(.stop 127 t18425 t18204))
(.left true 372558593750000000000000000
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18424 t18238)
(.stop 159 t18424 t18239))
(.right true 193437500000000000000000000
(.stop 127 t18424 t18236)
(.stop 159 t18424 t18237)))
(.right false 300125000000000000000000000
(.stop 127 t18425 t18208)
(.stop 127 t18425 t18209))))
(.right true 163750000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t18426 t18204)
(.stop 159 t18427 t18204))
(.left true 372558593750000000000000000
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t18426 t18238)
(.left false 593750000000000000000000000
(.stop 159 t19005 t18239)
(.stop 191 t19006 t18239)))
(.right true 193437500000000000000000000
(.stop 127 t18426 t18236)
(.stop 255 t18426 t18237)))
(.right false 300125000000000000000000000
(.stop 159 t18427 t18208)
(.stop 159 t18427 t18209))))))))
(.right false 257250000000000000000000000
(.left true 215937500000000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18428 t18224)
(.right true 193437500000000000000000000
(.stop 127 t18428 t18230)
(.left false 687500000000000000000000000
(.left true 158984375000000000000000000
(.right false 192937500000000000000000000
(.stop 127 t18946 t19011)
(.stop 159 t18946 t19012))
(.right false 192937500000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t18947 t18995)
(.left true 182714843750000000000000000
(.stop 127 t18958 t18996)
(.left false 656250000000000000000000000
(.stop 159 t19013 t18996)
(.stop 159 t19014 t18996))))
(.right true 212734375000000000000000000
(.stop 95 t18947 t18997)
(.left true 182714843750000000000000000
(.stop 127 t18958 t18998)
(.left false 656250000000000000000000000
(.stop 159 t19013 t18998)
(.stop 159 t19014 t18998))))))
(.left true 158984375000000000000000000
(.right false 192937500000000000000000000
(.stop 127 t18948 t19011)
(.stop 159 t18948 t19012))
(.right false 192937500000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t18949 t18995)
(.left true 182714843750000000000000000
(.stop 127 t18956 t18996)
(.left false 718750000000000000000000000
(.stop 159 t19015 t18996)
(.stop 159 t19016 t18996))))
(.right true 212734375000000000000000000
(.stop 95 t18949 t18997)
(.left true 182714843750000000000000000
(.stop 159 t18956 t18998)
(.left false 718750000000000000000000000
(.stop 159 t19015 t18998)
(.stop 159 t19016 t18998)))))))))
(.right true 163750000000000000000000000
(.stop 95 t18428 t18225)
(.right true 193437500000000000000000000
(.stop 127 t18428 t18226)
(.left false 687500000000000000000000000
(.left true 158984375000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t18946 t18279)
(.stop 159 t18946 t18280))
(.right true 212734375000000000000000000
(.stop 127 t18947 t18279)
(.right false 235812500000000000000000000
(.left true 182714843750000000000000000
(.stop 159 t18958 t18999)
(.stop 255 t18959 t18999))
(.left true 182714843750000000000000000
(.stop 159 t18958 t19000)
(.stop 191 t18959 t19000)))))
(.left true 158984375000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t18948 t18279)
(.stop 159 t18948 t18280))
(.right true 212734375000000000000000000
(.stop 127 t18949 t18279)
(.right false 235812500000000000000000000
(.left true 182714843750000000000000000
(.stop 159 t18956 t18999)
(.stop 255 t18957 t18999))
(.left true 182714843750000000000000000
(.stop 159 t18956 t19000)
(.stop 191 t18957 t19000)))))))))
(.left true 310859375000000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t18429 t18224)
(.left false 687500000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t18448 t18230)
(.left true 258652343750000000000000000
(.right true 212734375000000000000000000
(.stop 127 t18960 t18993)
(.right false 192937500000000000000000000
(.left false 656250000000000000000000000
(.stop 159 t18975 t18996)
(.stop 191 t18976 t18996))
(.left false 656250000000000000000000000
(.stop 159 t18975 t18998)
(.stop 255 t18976 t18998))))
(.right true 212734375000000000000000000
(.stop 127 t19017 t18993)
(.left false 656250000000000000000000000
(.right false 192937500000000000000000000
(.stop 159 t18961 t18996)
(.stop 191 t18961 t18998))
(.right false 192937500000000000000000000
(.left true 283569335937500000000000000
(.stop 159 t18977 t18996)
(.stop 127 t18978 t18996))
(.left true 283569335937500000000000000
(.stop 159 t18977 t18998)
(.stop 127 t18978 t18998)))))))
(.right true 193437500000000000000000000
(.stop 127 t18449 t18230)
(.left true 258652343750000000000000000
(.right false 192937500000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t18963 t18995)
(.left false 718750000000000000000000000
(.left true 236108398437500000000000000
(.stop 159 t18981 t18996)
(.stop 159 t18982 t18996))
(.left true 236108398437500000000000000
(.stop 159 t18979 t18996)
(.stop 191 t18980 t18996))))
(.right true 212734375000000000000000000
(.stop 127 t18963 t18997)
(.left false 718750000000000000000000000
(.left true 236108398437500000000000000
(.stop 159 t18981 t18998)
(.stop 159 t18982 t18998))
(.left true 236108398437500000000000000
(.stop 159 t18979 t18998)
(.stop 159 t18980 t18998)))))
(.right true 212734375000000000000000000
(.stop 127 t18964 t18993)
(.right false 192937500000000000000000000
(.left false 718750000000000000000000000
(.left true 283569335937500000000000000
(.stop 159 t18983 t18996)
(.stop 159 t18984 t18996))
(.left true 283569335937500000000000000
(.stop 191 t18973 t18996)
(.stop 159 t18974 t18996)))
(.left false 718750000000000000000000000
(.left true 283569335937500000000000000
(.stop 159 t18983 t18998)
(.stop 159 t18984 t18998))
(.left true 283569335937500000000000000
(.stop 159 t18973 t18998)
(.stop 159 t18974 t18998)))))))))
(.right true 163750000000000000000000000
(.stop 159 t18429 t18225)
(.left false 687500000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t18448 t18226)
(.left true 258652343750000000000000000
(.right true 212734375000000000000000000
(.stop 127 t18960 t18279)
(.right false 235812500000000000000000000
(.left false 656250000000000000000000000
(.stop 191 t18975 t18999)
(.stop 191 t18976 t18999))
(.left false 656250000000000000000000000
(.stop 191 t18975 t19000)
(.stop 191 t18976 t19000))))
(.right true 212734375000000000000000000
(.stop 127 t19017 t18279)
(.left false 656250000000000000000000000
(.right false 235812500000000000000000000
(.stop 191 t18961 t18999)
(.stop 191 t18961 t19000))
(.right false 235812500000000000000000000
(.left true 283569335937500000000000000
(.stop 159 t18977 t18999)
(.stop 159 t18978 t18999))
(.stop 191 t18962 t19000))))))
(.right true 193437500000000000000000000
(.stop 127 t18449 t18226)
(.left true 258652343750000000000000000
(.right true 212734375000000000000000000
(.stop 127 t18963 t18279)
(.right false 235812500000000000000000000
(.left false 718750000000000000000000000
(.stop 255 t18971 t18999)
(.stop 255 t18972 t18999))
(.left false 718750000000000000000000000
(.stop 191 t18971 t19000)
(.stop 191 t18972 t19000))))
(.right true 212734375000000000000000000
(.stop 127 t18964 t18279)
(.right false 235812500000000000000000000
(.left false 718750000000000000000000000
(.left true 283569335937500000000000000
(.stop 159 t18983 t18999)
(.stop 159 t18984 t18999))
(.left true 283569335937500000000000000
(.stop 159 t18973 t18999)
(.stop 159 t18974 t18999)))
(.left false 718750000000000000000000000
(.stop 191 t18967 t19000)
(.stop 191 t18968 t19000)))))))))
(.right false 214375000000000000000000000
(.left false 687500000000000000000000000
(.right true 163750000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t18430 t18224)
(.stop 127 t18431 t18224))
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t18430 t18230)
(.left false 656250000000000000000000000
(.left true 340522460937500000000000000
(.stop 127 t19018 t18232)
(.stop 127 t19019 t18232))
(.left true 340522460937500000000000000
(.stop 191 t18987 t18232)
(.stop 127 t18988 t18232))))
(.right true 193437500000000000000000000
(.stop 95 t18431 t18230)
(.stop 127 t18431 t18232))))
(.right true 163750000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t18432 t18224)
(.stop 127 t18433 t18224))
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t18432 t18230)
(.left false 718750000000000000000000000
(.right true 212734375000000000000000000
(.stop 127 t18969 t18993)
(.left true 340522460937500000000000000
(.stop 159 t18989 t18994)
(.stop 127 t18990 t18994)))
(.right true 212734375000000000000000000
(.stop 127 t18970 t18993)
(.left true 340522460937500000000000000
(.stop 159 t18991 t18994)
(.stop 127 t18992 t18994)))))
(.right true 193437500000000000000000000
(.stop 127 t18433 t18230)
(.stop 159 t18433 t18232)))))
(.right true 163750000000000000000000000
(.left false 687500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t18430 t18225)
(.stop 127 t18431 t18225))
(.left true 372558593750000000000000000
(.stop 127 t18432 t18225)
(.stop 127 t18433 t18225)))
(.left false 687500000000000000000000000
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t18430 t18226)
(.left false 656250000000000000000000000
(.left true 340522460937500000000000000
(.stop 159 t19018 t18227)
(.stop 127 t19019 t18227))
(.left true 340522460937500000000000000
(.stop 255 t18987 t18227)
(.stop 127 t18988 t18227))))
(.right true 193437500000000000000000000
(.stop 127 t18431 t18226)
(.stop 127 t18431 t18227)))
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t18432 t18226)
(.left false 718750000000000000000000000
(.right true 212734375000000000000000000
(.stop 127 t18969 t18279)
(.stop 255 t18969 t18280))
(.right true 212734375000000000000000000
(.stop 127 t18970 t18279)
(.left true 340522460937500000000000000
(.stop 159 t18991 t18280)
(.stop 127 t18992 t18280)))))
(.right true 193437500000000000000000000
(.stop 127 t18433 t18226)
(.stop 159 t18433 t18227))))))))
(.left true 215937500000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t18428 t18204)
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t18428 t18238)
(.left false 687500000000000000000000000
(.left true 158984375000000000000000000
(.right true 212734375000000000000000000
(.stop 127 t18946 t18285)
(.stop 191 t18946 t18286))
(.right true 212734375000000000000000000
(.stop 127 t18947 t18285)
(.left true 182714843750000000000000000
(.stop 255 t18958 t18286)
(.right false 278687500000000000000000000
(.stop 191 t18959 t19007)
(.stop 191 t18959 t19008)))))
(.left true 158984375000000000000000000
(.stop 359 t18948 t18239)
(.right true 212734375000000000000000000
(.stop 127 t18949 t18285)
(.right false 278687500000000000000000000
(.stop 319 t18949 t19007)
(.stop 255 t18949 t19008))))))
(.right true 193437500000000000000000000
(.stop 127 t18428 t18236)
(.left false 687500000000000000000000000
(.left true 158984375000000000000000000
(.stop 255 t18946 t18237)
(.right true 212734375000000000000000000
(.stop 127 t18947 t18896)
(.left true 182714843750000000000000000
(.stop 191 t18958 t18897)
(.stop 255 t18959 t18897))))
(.left true 158984375000000000000000000
(.stop 255 t18948 t18237)
(.right true 212734375000000000000000000
(.stop 127 t18949 t18896)
(.stop 255 t18949 t18897)))))))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.right false 300125000000000000000000000
(.stop 159 t18429 t19020)
(.stop 159 t18429 t19021))
(.right false 300125000000000000000000000
(.left false 687500000000000000000000000
(.right true 193437500000000000000000000
(.stop 159 t18448 t18238)
(.left true 258652343750000000000000000
(.right true 212734375000000000000000000
(.stop 127 t18960 t18285)
(.right false 278687500000000000000000000
(.stop 255 t18960 t19007)
(.stop 191 t18960 t19008)))
(.right true 212734375000000000000000000
(.stop 127 t19017 t18285)
(.left false 656250000000000000000000000
(.stop 319 t18961 t18286)
(.stop 319 t18962 t18286)))))
(.right true 193437500000000000000000000
(.stop 159 t18449 t18238)
(.left true 258652343750000000000000000
(.right true 212734375000000000000000000
(.stop 127 t18963 t18285)
(.right false 278687500000000000000000000
(.stop 255 t18963 t19007)
(.stop 191 t18963 t19008)))
(.right true 212734375000000000000000000
(.stop 127 t18964 t18285)
(.right false 278687500000000000000000000
(.stop 255 t18964 t19007)
(.stop 191 t18964 t19008))))))
(.right true 193437500000000000000000000
(.left false 687500000000000000000000000
(.stop 159 t18448 t18236)
(.stop 159 t18449 t18236))
(.left false 687500000000000000000000000
(.left true 258652343750000000000000000
(.right true 212734375000000000000000000
(.stop 127 t18960 t18896)
(.stop 255 t18960 t18897))
(.right true 212734375000000000000000000
(.stop 127 t19017 t18896)
(.stop 255 t19017 t18897)))
(.left true 258652343750000000000000000
(.right true 212734375000000000000000000
(.stop 127 t18963 t18896)
(.stop 191 t18963 t18897))
(.right true 212734375000000000000000000
(.stop 127 t18964 t18896)
(.stop 191 t18964 t18897)))))))
(.right true 163750000000000000000000000
(.left false 687500000000000000000000000
(.left true 372558593750000000000000000
(.stop 159 t18430 t18204)
(.stop 255 t18431 t18204))
(.left true 372558593750000000000000000
(.stop 159 t18432 t18204)
(.right false 300125000000000000000000000
(.stop 127 t18433 t19020)
(.stop 159 t18433 t19021))))
(.left false 687500000000000000000000000
(.left true 372558593750000000000000000
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t18430 t18238)
(.left true 340522460937500000000000000
(.stop 255 t19022 t18239)
(.stop 159 t19023 t18239)))
(.right true 193437500000000000000000000
(.stop 127 t18430 t18236)
(.stop 255 t18430 t18237)))
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t18431 t18238)
(.stop 127 t18431 t18239))
(.stop 319 t18431 t18209)))
(.right false 300125000000000000000000000
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t18432 t18238)
(.right true 212734375000000000000000000
(.stop 127 t18432 t18285)
(.stop 319 t18432 t18286)))
(.right true 193437500000000000000000000
(.stop 127 t18433 t18238)
(.stop 159 t18433 t18239)))
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t18432 t18236)
(.stop 255 t18432 t18237))
(.right true 193437500000000000000000000
(.stop 127 t18433 t18236)
(.stop 159 t18433 t18237)))))))))))
(.right false 514500000000000000000000000
(.left false 625000000000000000000000000
(.left true 215937500000000000000000000
(.right false 428750000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t18420 t18241)
(.right true 193437500000000000000000000
(.left false 562500000000000000000000000
(.stop 159 t18916 t18252)
(.stop 159 t18917 t18252))
(.right false 385875000000000000000000000
(.left false 562500000000000000000000000
(.left true 158984375000000000000000000
(.stop 191 t18920 t18253)
(.left true 182714843750000000000000000
(.stop 255 t18927 t18253)
(.stop 255 t18929 t18253)))
(.left true 158984375000000000000000000
(.stop 191 t18922 t18253)
(.right true 212734375000000000000000000
(.stop 127 t18923 t19024)
(.stop 255 t18923 t19025))))
(.left false 562500000000000000000000000
(.left true 158984375000000000000000000
(.stop 191 t18920 t18254)
(.stop 319 t18921 t18254))
(.left true 158984375000000000000000000
(.stop 191 t18922 t18254)
(.stop 255 t18923 t18254))))))
(.right true 163750000000000000000000000
(.stop 127 t18420 t18244)
(.right true 193437500000000000000000000
(.stop 191 t18420 t18250)
(.left false 562500000000000000000000000
(.left true 158984375000000000000000000
(.stop 255 t18920 t18251)
(.right false 471625000000000000000000000
(.stop 255 t18921 t18320)
(.stop 191 t18921 t18321)))
(.left true 158984375000000000000000000
(.stop 255 t18922 t18251)
(.right false 471625000000000000000000000
(.stop 191 t18923 t18320)
(.stop 191 t18923 t18321)))))))
(.right false 428750000000000000000000000
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.left false 562500000000000000000000000
(.stop 159 t18440 t18241)
(.stop 159 t18441 t18241))
(.left false 562500000000000000000000000
(.right true 193437500000000000000000000
(.stop 255 t18440 t18252)
(.left true 258652343750000000000000000
(.right false 385875000000000000000000000
(.stop 255 t18458 t18253)
(.stop 191 t18458 t18254))
(.right false 385875000000000000000000000
(.stop 255 t18459 t18253)
(.stop 191 t18459 t18254))))
(.right true 193437500000000000000000000
(.stop 255 t18441 t18252)
(.right false 385875000000000000000000000
(.left true 258652343750000000000000000
(.stop 255 t18936 t18253)
(.stop 255 t18937 t18253))
(.left true 258652343750000000000000000
(.stop 191 t18936 t18254)
(.stop 191 t18937 t18254))))))
(.left false 562500000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t18424 t18241)
(.right true 193437500000000000000000000
(.stop 127 t18424 t18252)
(.right false 385875000000000000000000000
(.stop 159 t18424 t18253)
(.stop 159 t18424 t18254))))
(.right true 163750000000000000000000000
(.stop 127 t18425 t18241)
(.right true 193437500000000000000000000
(.stop 127 t18425 t18252)
(.stop 159 t18425 t18322))))
(.right true 163750000000000000000000000
(.left true 372558593750000000000000000
(.stop 159 t18426 t18241)
(.stop 159 t18427 t18241))
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 159 t18426 t18252)
(.right false 385875000000000000000000000
(.stop 191 t18426 t18253)
(.stop 159 t18426 t18254)))
(.right true 193437500000000000000000000
(.stop 127 t18427 t18252)
(.stop 159 t18427 t18322))))))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.left false 562500000000000000000000000
(.stop 159 t18440 t18244)
(.stop 159 t18441 t18244))
(.left false 562500000000000000000000000
(.left true 258652343750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t18458 t18250)
(.right false 471625000000000000000000000
(.stop 191 t18458 t18320)
(.stop 159 t18458 t18321)))
(.right true 193437500000000000000000000
(.stop 159 t18459 t18250)
(.right false 471625000000000000000000000
(.stop 191 t18459 t18320)
(.stop 191 t18459 t18321))))
(.left true 258652343750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t18936 t18250)
(.stop 319 t18936 t18251))
(.right true 193437500000000000000000000
(.stop 159 t18937 t18250)
(.stop 319 t18937 t18251)))))
(.left false 562500000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t18424 t18244)
(.right true 193437500000000000000000000
(.stop 159 t18424 t18250)
(.stop 319 t18424 t18251)))
(.right true 163750000000000000000000000
(.stop 159 t18425 t18244)
(.right true 193437500000000000000000000
(.stop 127 t18425 t18250)
(.stop 159 t18425 t18251))))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 159 t18426 t18244)
(.right true 193437500000000000000000000
(.stop 159 t18426 t18250)
(.stop 255 t18426 t18251)))
(.right true 163750000000000000000000000
(.stop 191 t18427 t18244)
(.right true 193437500000000000000000000
(.stop 159 t18427 t18250)
(.stop 159 t18427 t18251))))))))
(.left true 215937500000000000000000000
(.right false 428750000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t18428 t18241)
(.right true 193437500000000000000000000
(.stop 191 t18428 t18252)
(.right false 385875000000000000000000000
(.left false 687500000000000000000000000
(.left true 158984375000000000000000000
(.stop 191 t18946 t18253)
(.right true 212734375000000000000000000
(.stop 127 t18947 t19024)
(.stop 191 t18947 t19025)))
(.left true 158984375000000000000000000
(.stop 191 t18948 t18253)
(.stop 319 t18949 t18253)))
(.left false 687500000000000000000000000
(.left true 158984375000000000000000000
(.stop 159 t18946 t18254)
(.stop 255 t18947 t18254))
(.stop 255 t18945 t18254)))))
(.right true 163750000000000000000000000
(.stop 127 t18428 t18244)
(.right true 193437500000000000000000000
(.stop 159 t18428 t18250)
(.right false 471625000000000000000000000
(.left false 687500000000000000000000000
(.stop 255 t18944 t18320)
(.stop 191 t18945 t18320))
(.stop 255 t18428 t18321)))))
(.right false 428750000000000000000000000
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.left false 687500000000000000000000000
(.stop 159 t18448 t18241)
(.stop 159 t18449 t18241))
(.right true 193437500000000000000000000
(.left false 687500000000000000000000000
(.stop 255 t18448 t18252)
(.stop 191 t18449 t18252))
(.left false 687500000000000000000000000
(.right false 385875000000000000000000000
(.left true 258652343750000000000000000
(.stop 255 t18960 t18253)
(.stop 255 t19017 t18253))
(.left true 258652343750000000000000000
(.stop 191 t18960 t18254)
(.stop 191 t19017 t18254)))
(.right false 385875000000000000000000000
(.left true 258652343750000000000000000
(.stop 255 t18963 t18253)
(.stop 191 t18964 t18253))
(.stop 255 t18449 t18254)))))
(.right true 163750000000000000000000000
(.left true 372558593750000000000000000
(.left false 687500000000000000000000000
(.stop 159 t18430 t18241)
(.stop 159 t18432 t18241))
(.left false 687500000000000000000000000
(.stop 255 t18431 t18241)
(.stop 255 t18433 t18241)))
(.left false 687500000000000000000000000
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 159 t18430 t18252)
(.right false 385875000000000000000000000
(.stop 191 t18430 t18253)
(.stop 159 t18430 t18254)))
(.right true 193437500000000000000000000
(.stop 159 t18431 t18252)
(.stop 191 t18431 t18322)))
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 159 t18432 t18252)
(.right false 385875000000000000000000000
(.stop 191 t18432 t18253)
(.stop 159 t18432 t18254)))
(.right true 193437500000000000000000000
(.stop 159 t18433 t18252)
(.stop 255 t18433 t18322))))))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 255 t18429 t18244)
(.right true 193437500000000000000000000
(.left false 687500000000000000000000000
(.stop 191 t18448 t18250)
(.stop 159 t18449 t18250))
(.left false 687500000000000000000000000
(.left true 258652343750000000000000000
(.stop 255 t18960 t18251)
(.stop 255 t19017 t18251))
(.left true 258652343750000000000000000
(.stop 191 t18963 t18251)
(.stop 191 t18964 t18251)))))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.left false 687500000000000000000000000
(.stop 159 t18430 t18244)
(.stop 159 t18432 t18244))
(.left false 687500000000000000000000000
(.right true 193437500000000000000000000
(.stop 159 t18430 t18250)
(.stop 191 t18430 t18251))
(.right true 193437500000000000000000000
(.stop 159 t18432 t18250)
(.stop 191 t18432 t18251))))
(.left false 687500000000000000000000000
(.right true 163750000000000000000000000
(.stop 255 t18431 t18244)
(.right true 193437500000000000000000000
(.stop 159 t18431 t18250)
(.stop 159 t18431 t18251)))
(.right true 163750000000000000000000000
(.stop 255 t18433 t18244)
(.right true 193437500000000000000000000
(.stop 159 t18433 t18250)
(.stop 159 t18433 t18251)))))))))
(.left false 625000000000000000000000000
(.left true 215937500000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t18420 t18264)
(.left true 158984375000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t19026 t18323)
(.stop 191 t19026 t18324))
(.left false 562500000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t18921 t18323)
(.stop 255 t18921 t18324))
(.right true 193437500000000000000000000
(.stop 127 t18923 t18323)
(.stop 191 t18923 t18324)))))
(.right true 163750000000000000000000000
(.stop 127 t18420 t18268)
(.left true 158984375000000000000000000
(.stop 191 t19026 t18269)
(.left false 562500000000000000000000000
(.stop 255 t18921 t18269)
(.stop 191 t18923 t18269)))))
(.left true 310859375000000000000000000
(.right false 600250000000000000000000000
(.left false 562500000000000000000000000
(.right true 163750000000000000000000000
(.stop 159 t18440 t18264)
(.left true 258652343750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t18458 t18323)
(.stop 191 t18458 t18324))
(.right true 193437500000000000000000000
(.stop 159 t18459 t18323)
(.stop 255 t18459 t18324))))
(.right true 163750000000000000000000000
(.stop 159 t18441 t18264)
(.left true 258652343750000000000000000
(.stop 255 t18936 t18265)
(.right true 193437500000000000000000000
(.stop 127 t18937 t18323)
(.stop 191 t18937 t18324)))))
(.left false 562500000000000000000000000
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t18458 t18268)
(.stop 255 t18458 t18269))
(.right true 163750000000000000000000000
(.stop 127 t18459 t18268)
(.right true 193437500000000000000000000
(.stop 127 t18459 t18908)
(.stop 191 t18459 t18909))))
(.right true 163750000000000000000000000
(.stop 159 t18441 t18268)
(.left true 258652343750000000000000000
(.stop 191 t18936 t18269)
(.stop 255 t18937 t18269)))))
(.left false 562500000000000000000000000
(.right false 600250000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 159 t18424 t18264)
(.right true 193437500000000000000000000
(.stop 159 t18424 t18323)
(.stop 191 t18424 t18324)))
(.right true 163750000000000000000000000
(.stop 159 t18425 t18264)
(.stop 319 t18425 t18265)))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 159 t18424 t18268)
(.right true 193437500000000000000000000
(.stop 159 t18424 t18908)
(.stop 191 t18424 t18909)))
(.right true 163750000000000000000000000
(.stop 191 t18425 t18268)
(.stop 255 t18425 t18269))))
(.right false 600250000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 159 t18426 t18264)
(.right true 193437500000000000000000000
(.stop 159 t18426 t18323)
(.stop 191 t18426 t18324)))
(.right true 163750000000000000000000000
(.stop 191 t18427 t18264)
(.right true 193437500000000000000000000
(.stop 159 t18427 t18323)
(.stop 159 t18427 t18324))))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 159 t18426 t18268)
(.stop 359 t18426 t18269))
(.right true 163750000000000000000000000
(.stop 255 t18427 t18268)
(.stop 319 t18427 t18269)))))))
(.left true 215937500000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t18428 t18264)
(.right true 193437500000000000000000000
(.stop 159 t18428 t18323)
(.left true 158984375000000000000000000
(.stop 159 t19027 t18324)
(.stop 255 t19028 t18324))))
(.right true 163750000000000000000000000
(.stop 127 t18428 t18268)
(.right true 193437500000000000000000000
(.stop 127 t18428 t18908)
(.stop 191 t18428 t18909))))
(.left true 310859375000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 255 t18429 t18264)
(.left true 258652343750000000000000000
(.right true 193437500000000000000000000
(.stop 159 t19029 t18323)
(.stop 255 t19029 t18324))
(.left false 687500000000000000000000000
(.stop 255 t19017 t18265)
(.stop 191 t18964 t18265))))
(.right true 163750000000000000000000000
(.stop 255 t18429 t18268)
(.left true 258652343750000000000000000
(.stop 255 t19029 t18269)
(.left false 687500000000000000000000000
(.stop 191 t19017 t18269)
(.stop 159 t18964 t18269)))))
(.right false 600250000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.left false 687500000000000000000000000
(.stop 159 t18430 t18264)
(.stop 159 t18432 t18264))
(.left false 687500000000000000000000000
(.right true 193437500000000000000000000
(.stop 159 t18430 t18323)
(.stop 159 t18430 t18324))
(.stop 255 t18432 t18265)))
(.left false 687500000000000000000000000
(.right true 163750000000000000000000000
(.stop 255 t18431 t18264)
(.right true 193437500000000000000000000
(.stop 191 t18431 t18323)
(.stop 159 t18431 t18324)))
(.right true 163750000000000000000000000
(.stop 255 t18433 t18264)
(.right true 193437500000000000000000000
(.stop 191 t18433 t18323)
(.stop 159 t18433 t18324)))))
(.left true 372558593750000000000000000
(.left false 687500000000000000000000000
(.right true 163750000000000000000000000
(.stop 159 t18430 t18268)
(.stop 255 t18430 t18269))
(.right true 163750000000000000000000000
(.stop 159 t18432 t18268)
(.stop 191 t18432 t18269)))
(.left false 687500000000000000000000000
(.right true 163750000000000000000000000
(.stop 255 t18431 t18268)
(.right true 193437500000000000000000000
(.stop 191 t18431 t18908)
(.stop 159 t18431 t18909)))
(.right true 163750000000000000000000000
(.stop 255 t18433 t18268)
(.stop 255 t18433 t18269))))))))))
(.right false 343000000000000000000000000
(.left true 823437500000000000000000000
(.left false 625000000000000000000000000
(.right false 171500000000000000000000000
(.left true 614609375000000000000000000
(.right false 85750000000000000000000000
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t18468 t18193)
(.stop 95 t18469 t18193))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18470 t18212)
(.stop 95 t18470 t18214))
(.stop 95 t18471 t18193)))
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t18468 t18194)
(.stop 95 t18469 t18194))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18470 t18195)
(.stop 95 t18470 t18835))
(.right true 163750000000000000000000000
(.stop 95 t18471 t18195)
(.stop 95 t18471 t18835)))))
(.left false 562500000000000000000000000
(.left true 714277343750000000000000000
(.stop 63 t18475 t18834)
(.stop 47 t18476 t18834))
(.left true 714277343750000000000000000
(.right false 85750000000000000000000000
(.stop 95 t18473 t18193)
(.stop 95 t18473 t18194))
(.stop 63 t18474 t18834))))
(.left true 614609375000000000000000000
(.right false 257250000000000000000000000
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18468 t18198)
(.stop 95 t18468 t18199))
(.stop 127 t18469 t18837))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 159 t18470 t18198)
(.stop 255 t18470 t18199))
(.right true 163750000000000000000000000
(.stop 127 t18471 t18198)
(.stop 95 t18471 t18199))))
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t18468 t18204)
(.stop 127 t18468 t18206))
(.right true 163750000000000000000000000
(.stop 95 t18469 t18204)
(.stop 95 t18469 t18206)))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 191 t18470 t18204)
(.stop 159 t18470 t18206))
(.right true 163750000000000000000000000
(.stop 159 t18471 t18204)
(.stop 95 t18471 t18206)))))
(.right false 257250000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t18472 t18837)
(.left true 714277343750000000000000000
(.stop 95 t18473 t18837)
(.stop 63 t18474 t18837)))
(.left false 562500000000000000000000000
(.left true 714277343750000000000000000
(.stop 95 t18475 t18840)
(.stop 63 t18476 t18840))
(.left true 714277343750000000000000000
(.stop 127 t18473 t18840)
(.stop 63 t18474 t18840))))))
(.right false 171500000000000000000000000
(.left true 614609375000000000000000000
(.right false 85750000000000000000000000
(.left false 687500000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t18477 t18212)
(.stop 95 t18477 t18214))
(.right true 163750000000000000000000000
(.stop 127 t18478 t18212)
(.stop 95 t18478 t18214)))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.right false 42875000000000000000000000
(.left true 482905273437500000000000000
(.stop 95 t18483 t19030)
(.stop 127 t18485 t19030))
(.left true 482905273437500000000000000
(.stop 127 t18483 t19031)
(.stop 127 t18485 t19031)))
(.right false 42875000000000000000000000
(.stop 95 t18481 t18218)
(.stop 127 t18481 t18219)))
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.right false 42875000000000000000000000
(.stop 127 t18489 t19030)
(.stop 127 t18489 t19031))
(.stop 127 t18488 t18212))
(.stop 127 t19032 t18214))))
(.left false 687500000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.right false 128625000000000000000000000
(.stop 127 t18477 t18300)
(.stop 127 t18477 t18301))
(.right false 128625000000000000000000000
(.stop 95 t18477 t18196)
(.stop 95 t18477 t18197)))
(.right true 163750000000000000000000000
(.right false 128625000000000000000000000
(.stop 95 t18478 t18300)
(.stop 127 t18478 t18301))
(.stop 95 t18478 t18835)))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.right false 128625000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t18483 t18300)
(.stop 127 t18485 t18300))
(.left true 482905273437500000000000000
(.stop 127 t18483 t18301)
(.stop 127 t18485 t18301)))
(.right false 128625000000000000000000000
(.stop 127 t18481 t18196)
(.stop 127 t18481 t18197)))
(.right true 163750000000000000000000000
(.right false 128625000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t18489 t18300)
(.stop 95 t18488 t18300))
(.left true 568334960937500000000000000
(.stop 127 t18489 t18301)
(.stop 127 t18488 t18301)))
(.right false 128625000000000000000000000
(.stop 95 t19032 t18196)
(.stop 95 t19032 t18197))))))
(.left false 687500000000000000000000000
(.right false 85750000000000000000000000
(.left true 714277343750000000000000000
(.stop 95 t18490 t18193)
(.stop 63 t18491 t18193))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18490 t18195)
(.stop 63 t18490 t18835))
(.stop 63 t18491 t18194)))
(.right false 85750000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18492 t18212)
(.stop 95 t18492 t18214))
(.stop 95 t18495 t18193))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 159 t18492 t18195)
(.stop 95 t18492 t18835))
(.stop 95 t18495 t18194)))))
(.left true 614609375000000000000000000
(.right false 257250000000000000000000000
(.left false 687500000000000000000000000
(.left true 524433593750000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t18477 t18224)
(.stop 127 t18477 t18201))
(.right true 163750000000000000000000000
(.stop 159 t18477 t18225)
(.stop 127 t18477 t18202)))
(.right true 163750000000000000000000000
(.right false 214375000000000000000000000
(.stop 127 t18478 t18224)
(.stop 127 t18478 t18225))
(.stop 191 t18478 t18199)))
(.left true 524433593750000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 255 t18481 t18224)
(.stop 127 t18481 t18201))
(.right true 163750000000000000000000000
(.stop 191 t18481 t18225)
(.stop 127 t18481 t18202)))
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t18489 t18224)
(.stop 127 t18488 t18224))
(.stop 127 t19032 t18201))
(.right true 163750000000000000000000000
(.stop 191 t19032 t18225)
(.stop 127 t19032 t18202)))))
(.left false 687500000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.right false 300125000000000000000000000
(.stop 159 t18477 t19020)
(.stop 191 t18477 t19021))
(.right false 300125000000000000000000000
(.stop 127 t18477 t18208)
(.stop 127 t18477 t18209)))
(.right true 163750000000000000000000000
(.right false 300125000000000000000000000
(.stop 159 t18478 t19020)
(.stop 159 t18478 t19021))
(.stop 159 t18478 t18206)))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.right false 300125000000000000000000000
(.stop 191 t18481 t19020)
(.stop 255 t18481 t19021))
(.right false 300125000000000000000000000
(.stop 127 t18481 t18208)
(.stop 127 t18481 t18209)))
(.right true 163750000000000000000000000
(.right false 300125000000000000000000000
(.stop 191 t19032 t19020)
(.stop 191 t19032 t19021))
(.right false 300125000000000000000000000
(.stop 127 t19032 t18208)
(.stop 127 t19032 t18209))))))
(.right false 257250000000000000000000000
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18490 t18198)
(.stop 95 t18490 t18199))
(.stop 63 t18491 t18837))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.right false 214375000000000000000000000
(.stop 127 t18492 t18224)
(.stop 127 t18492 t18225))
(.stop 95 t18492 t18199))
(.stop 95 t18495 t18837)))
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t18490 t18204)
(.stop 95 t18490 t18206))
(.stop 95 t18491 t18840))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t18493 t18204)
(.stop 95 t18494 t18204))
(.stop 95 t18492 t18206))
(.stop 95 t18495 t18840)))))))
(.left false 625000000000000000000000000
(.left true 1070234375000000000000000000
(.right false 171500000000000000000000000
(.stop 63 t18518 t18834)
(.stop 127 t18518 t18873))
(.stop 47 t18519 t18874))
(.left true 1070234375000000000000000000
(.right false 171500000000000000000000000
(.left false 687500000000000000000000000
(.stop 63 t18522 t18834)
(.stop 63 t18523 t18834))
(.left false 687500000000000000000000000
(.stop 63 t18522 t18873)
(.right false 257250000000000000000000000
(.stop 63 t18523 t18837)
(.stop 63 t18523 t18840))))
(.stop 47 t18524 t18874))))
(.left true 823437500000000000000000000
(.left false 625000000000000000000000000
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.right false 428750000000000000000000000
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t18468 t18241)
(.stop 127 t18468 t18242))
(.right true 163750000000000000000000000
(.stop 127 t18469 t18241)
(.stop 95 t18469 t18242)))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 255 t18470 t18241)
(.stop 159 t18470 t18242))
(.right true 163750000000000000000000000
(.stop 191 t18471 t18241)
(.stop 127 t18471 t18242))))
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 159 t18468 t18244)
(.stop 127 t18468 t18245))
(.right true 163750000000000000000000000
(.stop 127 t18469 t18244)
(.stop 95 t18469 t18245)))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.left true 482905273437500000000000000
(.stop 159 t18500 t18244)
(.stop 159 t18501 t18244))
(.stop 159 t18470 t18245))
(.right true 163750000000000000000000000
(.stop 255 t18471 t18244)
(.stop 127 t18471 t18245)))))
(.left false 562500000000000000000000000
(.right false 428750000000000000000000000
(.left true 714277343750000000000000000
(.stop 95 t18475 t18240)
(.stop 63 t18476 t18240))
(.left true 714277343750000000000000000
(.stop 95 t18475 t18243)
(.stop 63 t18476 t18243)))
(.right false 428750000000000000000000000
(.left true 714277343750000000000000000
(.stop 159 t18473 t18240)
(.stop 63 t18474 t18240))
(.left true 714277343750000000000000000
(.stop 159 t18473 t18243)
(.stop 63 t18474 t18243)))))
(.left true 614609375000000000000000000
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 191 t18468 t18264)
(.stop 127 t18468 t18265))
(.right true 163750000000000000000000000
(.stop 191 t18468 t18268)
(.stop 159 t18468 t18269)))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 159 t18469 t18264)
(.stop 127 t18469 t18265))
(.right true 163750000000000000000000000
(.stop 159 t18469 t18268)
(.stop 127 t18469 t18269))))
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 482905273437500000000000000
(.stop 191 t18500 t18264)
(.stop 191 t18501 t18264))
(.stop 191 t18470 t18265))
(.right true 163750000000000000000000000
(.left true 482905273437500000000000000
(.stop 191 t18500 t18268)
(.stop 191 t18501 t18268))
(.stop 191 t18470 t18269)))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 255 t18471 t18264)
(.stop 159 t18471 t18265))
(.right true 163750000000000000000000000
(.stop 359 t18471 t18268)
(.stop 159 t18471 t18269)))))
(.left false 562500000000000000000000000
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.stop 95 t18475 t18262)
(.stop 127 t18475 t18263))
(.stop 95 t18476 t18876))
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.stop 191 t18473 t18262)
(.left true 663256835937500000000000000
(.stop 159 t19033 t18263)
(.stop 95 t19034 t18263)))
(.stop 95 t18474 t18876)))))
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.right false 428750000000000000000000000
(.left false 687500000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.left true 482905273437500000000000000
(.stop 191 t18508 t18241)
(.stop 191 t18509 t18241))
(.right true 193437500000000000000000000
(.stop 127 t18477 t18252)
(.stop 127 t18477 t18322)))
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 191 t18498 t18241)
(.stop 159 t18499 t18241))
(.stop 159 t18478 t18242)))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.right false 385875000000000000000000000
(.stop 255 t18481 t19035)
(.stop 255 t18481 t19036))
(.right true 193437500000000000000000000
(.stop 159 t18481 t18252)
(.stop 127 t18481 t18322)))
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 255 t18489 t18241)
(.stop 255 t18488 t18241))
(.right true 193437500000000000000000000
(.stop 127 t19032 t18252)
(.stop 95 t19032 t18322)))))
(.left true 524433593750000000000000000
(.left false 687500000000000000000000000
(.right true 163750000000000000000000000
(.left true 482905273437500000000000000
(.stop 191 t18508 t18244)
(.stop 255 t18509 t18244))
(.right true 193437500000000000000000000
(.stop 159 t18477 t18250)
(.stop 127 t18477 t18251)))
(.right true 163750000000000000000000000
(.left true 482905273437500000000000000
(.stop 255 t18483 t18244)
(.stop 255 t18485 t18244))
(.right true 193437500000000000000000000
(.stop 191 t18481 t18250)
(.stop 127 t18481 t18251))))
(.left false 687500000000000000000000000
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 191 t18498 t18244)
(.stop 159 t18499 t18244))
(.stop 159 t18478 t18245))
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 255 t18489 t18244)
(.stop 191 t18488 t18244))
(.right true 193437500000000000000000000
(.stop 159 t19032 t18250)
(.stop 95 t19032 t18251))))))
(.right false 428750000000000000000000000
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 159 t18490 t18241)
(.stop 95 t18490 t18242))
(.stop 95 t18491 t18240))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 319 t18492 t18241)
(.stop 95 t18492 t18242))
(.stop 95 t18495 t18240)))
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 159 t18490 t18244)
(.stop 95 t18490 t18245))
(.stop 95 t18491 t18243))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 255 t18492 t18244)
(.stop 127 t18492 t18245))
(.stop 127 t18495 t18243)))))
(.left true 614609375000000000000000000
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.left false 687500000000000000000000000
(.right true 163750000000000000000000000
(.left true 482905273437500000000000000
(.stop 191 t18508 t18264)
(.stop 255 t18509 t18264))
(.stop 255 t18477 t18265))
(.right true 163750000000000000000000000
(.left true 482905273437500000000000000
(.stop 255 t18483 t18264)
(.stop 255 t18485 t18264))
(.right true 193437500000000000000000000
(.stop 191 t18481 t18323)
(.stop 127 t18481 t18324))))
(.left false 687500000000000000000000000
(.right true 163750000000000000000000000
(.left true 482905273437500000000000000
(.stop 255 t18508 t18268)
(.stop 255 t18509 t18268))
(.stop 319 t18477 t18269))
(.right true 163750000000000000000000000
(.left true 482905273437500000000000000
(.stop 255 t18483 t18268)
(.stop 255 t18485 t18268))
(.right true 193437500000000000000000000
(.stop 255 t18481 t18908)
(.stop 127 t18481 t18909)))))
(.left false 687500000000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 191 t18498 t18264)
(.stop 191 t18499 t18264))
(.stop 191 t18478 t18265))
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 191 t18498 t18268)
(.stop 191 t18499 t18268))
(.stop 191 t18478 t18269)))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 255 t18489 t18264)
(.stop 191 t18488 t18264))
(.stop 255 t19032 t18265))
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 255 t18489 t18268)
(.stop 255 t18488 t18268))
(.stop 255 t19032 t18269)))))
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 159 t18490 t18264)
(.stop 95 t18490 t18265))
(.right true 163750000000000000000000000
(.stop 191 t18490 t18268)
(.stop 95 t18490 t18269)))
(.right false 600250000000000000000000000
(.stop 95 t18491 t18262)
(.stop 95 t18491 t18263)))
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 255 t18492 t18264)
(.stop 127 t18492 t18265))
(.right true 163750000000000000000000000
(.stop 255 t18492 t18268)
(.stop 127 t18492 t18269)))
(.right false 600250000000000000000000000
(.stop 127 t18495 t18262)
(.stop 127 t18495 t18263)))))))
(.left false 625000000000000000000000000
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.left false 562500000000000000000000000
(.stop 47 t18520 t18875)
(.stop 63 t18521 t18875))
(.left false 562500000000000000000000000
(.stop 63 t18520 t18876)
(.stop 63 t18521 t18876)))
(.stop 47 t18519 t18877))
(.right false 514500000000000000000000000
(.left true 1070234375000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t18522 t18875)
(.left true 942089843750000000000000000
(.stop 63 t18525 t18875)
(.stop 47 t18526 t18875)))
(.stop 47 t18524 t18875))
(.left true 1070234375000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t18522 t18876)
(.stop 127 t18523 t18876))
(.stop 47 t18524 t18876)))))))
(.left true 443750000000000000000000000
(.right false 343000000000000000000000000
(.right false 171500000000000000000000000
(.left false 875000000000000000000000000
(.right false 85750000000000000000000000
(.left true 215937500000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18527 t18212)
(.right false 42875000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18527 t18918)
(.left false 812500000000000000000000000
(.stop 127 t19037 t18919)
(.stop 127 t19038 t18919)))
(.right true 193437500000000000000000000
(.stop 95 t18527 t18272)
(.left false 812500000000000000000000000
(.left true 158984375000000000000000000
(.stop 95 t19039 t18273)
(.right true 212734375000000000000000000
(.stop 95 t19040 t18950)
(.stop 127 t19040 t18951)))
(.left true 158984375000000000000000000
(.stop 95 t19041 t18273)
(.right true 212734375000000000000000000
(.stop 95 t19042 t18950)
(.stop 127 t19042 t18951)))))))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t18528 t18212)
(.left false 812500000000000000000000000
(.right false 42875000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t19043 t18918)
(.left true 258652343750000000000000000
(.stop 127 t19044 t18919)
(.left false 781250000000000000000000000
(.stop 127 t19045 t18919)
(.stop 127 t19046 t18919))))
(.right true 193437500000000000000000000
(.stop 95 t19043 t18272)
(.left true 258652343750000000000000000
(.right true 212734375000000000000000000
(.stop 95 t19044 t18950)
(.right false 64312500000000000000000000
(.stop 127 t19044 t18965)
(.stop 127 t19044 t18966)))
(.left false 781250000000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t19045 t18950)
(.stop 127 t19045 t18951))
(.right true 212734375000000000000000000
(.stop 95 t19046 t18950)
(.right false 64312500000000000000000000
(.stop 95 t19046 t18965)
(.stop 127 t19046 t18966)))))))
(.right false 42875000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t19047 t18918)
(.left true 258652343750000000000000000
(.right true 212734375000000000000000000
(.stop 95 t19048 t19049)
(.stop 127 t19048 t19050))
(.left false 843750000000000000000000000
(.stop 127 t19051 t18919)
(.right true 212734375000000000000000000
(.stop 95 t19052 t19049)
(.stop 127 t19052 t19050)))))
(.right true 193437500000000000000000000
(.stop 95 t19047 t18272)
(.left true 258652343750000000000000000
(.right true 212734375000000000000000000
(.stop 95 t19048 t18950)
(.right false 64312500000000000000000000
(.stop 127 t19048 t18965)
(.stop 159 t19048 t18966)))
(.left false 843750000000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t19051 t18950)
(.right false 64312500000000000000000000
(.stop 95 t19051 t18965)
(.stop 127 t19051 t18966)))
(.right true 212734375000000000000000000
(.stop 95 t19052 t18950)
(.right false 64312500000000000000000000
(.stop 127 t19052 t18965)
(.stop 127 t19052 t18966)))))))))
(.left false 812500000000000000000000000
(.right true 163750000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t18529 t18212)
(.right false 42875000000000000000000000
(.stop 127 t18530 t19030)
(.stop 127 t18530 t19031)))
(.left true 372558593750000000000000000
(.right false 42875000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18529 t18918)
(.left false 781250000000000000000000000
(.stop 95 t19053 t18919)
(.stop 127 t19054 t18919)))
(.right true 193437500000000000000000000
(.stop 95 t18529 t18272)
(.left false 781250000000000000000000000
(.left true 340522460937500000000000000
(.stop 127 t19055 t18273)
(.stop 95 t19056 t18273))
(.left true 340522460937500000000000000
(.right true 212734375000000000000000000
(.stop 95 t19057 t18950)
(.stop 127 t19057 t18951))
(.stop 127 t19058 t18273)))))
(.right false 42875000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18530 t18918)
(.stop 95 t18530 t18919))
(.right true 193437500000000000000000000
(.stop 95 t18530 t18272)
(.stop 127 t18530 t18273)))))
(.right true 163750000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t18531 t18212)
(.right false 42875000000000000000000000
(.stop 127 t18532 t19030)
(.stop 127 t18532 t19031)))
(.left true 372558593750000000000000000
(.right false 42875000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18531 t18918)
(.left false 843750000000000000000000000
(.left true 340522460937500000000000000
(.stop 127 t19059 t18919)
(.stop 95 t19060 t18919))
(.left true 340522460937500000000000000
(.stop 127 t19061 t18919)
(.stop 95 t19062 t18919))))
(.right true 193437500000000000000000000
(.stop 95 t18531 t18272)
(.left false 843750000000000000000000000
(.left true 340522460937500000000000000
(.right true 212734375000000000000000000
(.stop 95 t19059 t18950)
(.stop 127 t19059 t18951))
(.stop 127 t19060 t18273))
(.left true 340522460937500000000000000
(.right true 212734375000000000000000000
(.stop 95 t19061 t18950)
(.stop 127 t19061 t18951))
(.stop 127 t19062 t18273)))))
(.right false 42875000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t18532 t18918)
(.stop 127 t18532 t18919))
(.right true 193437500000000000000000000
(.stop 127 t18532 t18272)
(.left false 843750000000000000000000000
(.stop 127 t18544 t18273)
(.stop 127 t18545 t18273)))))))))
(.left true 215937500000000000000000000
(.right false 128625000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18527 t18300)
(.right true 193437500000000000000000000
(.stop 95 t18527 t18220)
(.left false 812500000000000000000000000
(.left true 158984375000000000000000000
(.stop 127 t19039 t18221)
(.right false 107187500000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t19040 t18952)
(.stop 127 t19040 t18953))
(.right true 212734375000000000000000000
(.stop 95 t19040 t18954)
(.left true 182714843750000000000000000
(.stop 127 t19063 t18955)
(.stop 127 t19064 t18955)))))
(.left true 158984375000000000000000000
(.stop 127 t19041 t18221)
(.right false 107187500000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t19042 t18952)
(.stop 127 t19042 t18953))
(.right true 212734375000000000000000000
(.stop 95 t19042 t18954)
(.left true 182714843750000000000000000
(.stop 95 t19065 t18955)
(.stop 127 t19066 t18955))))))))
(.right true 163750000000000000000000000
(.stop 95 t18527 t18301)
(.right true 193437500000000000000000000
(.stop 95 t18527 t18222)
(.left false 812500000000000000000000000
(.left true 158984375000000000000000000
(.stop 159 t19039 t18223)
(.right false 150062500000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t19040 t18930)
(.left true 182714843750000000000000000
(.stop 127 t19063 t18931)
(.stop 159 t19064 t18931)))
(.right true 212734375000000000000000000
(.stop 95 t19040 t18932)
(.left true 182714843750000000000000000
(.stop 127 t19063 t18934)
(.stop 255 t19064 t18934)))))
(.left true 158984375000000000000000000
(.stop 127 t19041 t18223)
(.right false 150062500000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t19042 t18930)
(.left true 182714843750000000000000000
(.stop 127 t19065 t18931)
(.stop 127 t19066 t18931)))
(.right true 212734375000000000000000000
(.stop 95 t19042 t18932)
(.left true 182714843750000000000000000
(.stop 127 t19065 t18934)
(.stop 159 t19066 t18934)))))))))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.right false 128625000000000000000000000
(.stop 127 t18528 t18300)
(.stop 127 t18528 t18301))
(.right false 128625000000000000000000000
(.left false 812500000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t19043 t18220)
(.left true 258652343750000000000000000
(.right false 107187500000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t19044 t18952)
(.left false 781250000000000000000000000
(.stop 127 t19067 t18953)
(.stop 127 t19068 t18953)))
(.right true 212734375000000000000000000
(.stop 95 t19044 t18954)
(.left false 781250000000000000000000000
(.left true 236108398437500000000000000
(.stop 127 t19069 t18955)
(.stop 127 t19070 t18955))
(.left true 236108398437500000000000000
(.stop 127 t19071 t18955)
(.stop 127 t19072 t18955)))))
(.right false 107187500000000000000000000
(.left false 781250000000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t19045 t18952)
(.stop 127 t19045 t18953))
(.right true 212734375000000000000000000
(.stop 95 t19046 t18952)
(.stop 159 t19046 t18953)))
(.right true 212734375000000000000000000
(.stop 95 t19073 t18954)
(.left false 781250000000000000000000000
(.left true 283569335937500000000000000
(.stop 127 t19074 t18955)
(.stop 127 t19075 t18955))
(.left true 283569335937500000000000000
(.stop 127 t19076 t18955)
(.stop 127 t19077 t18955)))))))
(.right true 193437500000000000000000000
(.stop 127 t19047 t18220)
(.left true 258652343750000000000000000
(.right false 107187500000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t19048 t18952)
(.left false 843750000000000000000000000
(.stop 127 t19078 t18953)
(.stop 127 t19079 t18953)))
(.right true 212734375000000000000000000
(.stop 95 t19048 t18954)
(.left false 843750000000000000000000000
(.left true 236108398437500000000000000
(.stop 127 t19080 t18955)
(.stop 127 t19081 t18955))
(.stop 159 t19079 t18955))))
(.right false 107187500000000000000000000
(.left false 843750000000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t19051 t18952)
(.stop 159 t19051 t18953))
(.right true 212734375000000000000000000
(.stop 95 t19052 t18952)
(.stop 159 t19052 t18953)))
(.right true 212734375000000000000000000
(.stop 95 t19082 t18954)
(.left false 843750000000000000000000000
(.left true 283569335937500000000000000
(.stop 127 t19083 t18955)
(.stop 127 t19084 t18955))
(.left true 283569335937500000000000000
(.stop 127 t19085 t18955)
(.stop 127 t19086 t18955))))))))
(.left false 812500000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t19043 t18222)
(.left true 258652343750000000000000000
(.right false 150062500000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t19044 t18930)
(.left false 781250000000000000000000000
(.left true 236108398437500000000000000
(.stop 127 t19069 t18931)
(.stop 159 t19070 t18931))
(.left true 236108398437500000000000000
(.stop 127 t19071 t18931)
(.stop 159 t19072 t18931))))
(.right true 212734375000000000000000000
(.stop 95 t19044 t18932)
(.left false 781250000000000000000000000
(.left true 236108398437500000000000000
(.stop 159 t19069 t18934)
(.stop 159 t19070 t18934))
(.left true 236108398437500000000000000
(.stop 159 t19071 t18934)
(.stop 159 t19072 t18934)))))
(.right false 150062500000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t19073 t18930)
(.left false 781250000000000000000000000
(.left true 283569335937500000000000000
(.stop 159 t19074 t18931)
(.stop 159 t19075 t18931))
(.left true 283569335937500000000000000
(.stop 159 t19076 t18931)
(.stop 159 t19077 t18931))))
(.right true 212734375000000000000000000
(.stop 127 t19073 t18932)
(.left false 781250000000000000000000000
(.left true 283569335937500000000000000
(.stop 159 t19074 t18934)
(.stop 159 t19075 t18934))
(.left true 283569335937500000000000000
(.stop 159 t19076 t18934)
(.stop 159 t19077 t18934)))))))
(.right true 193437500000000000000000000
(.stop 127 t19047 t18222)
(.left true 258652343750000000000000000
(.right false 150062500000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t19048 t18930)
(.left false 843750000000000000000000000
(.left true 236108398437500000000000000
(.stop 127 t19080 t18931)
(.stop 159 t19081 t18931))
(.left true 236108398437500000000000000
(.stop 127 t19087 t18931)
(.stop 127 t19088 t18931))))
(.right true 212734375000000000000000000
(.stop 95 t19048 t18932)
(.left false 843750000000000000000000000
(.left true 236108398437500000000000000
(.stop 127 t19080 t18934)
(.stop 159 t19081 t18934))
(.left true 236108398437500000000000000
(.stop 127 t19087 t18934)
(.stop 159 t19088 t18934)))))
(.right false 150062500000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t19082 t18930)
(.left false 843750000000000000000000000
(.left true 283569335937500000000000000
(.stop 159 t19083 t18931)
(.stop 159 t19084 t18931))
(.left true 283569335937500000000000000
(.stop 159 t19085 t18931)
(.stop 159 t19086 t18931))))
(.right true 212734375000000000000000000
(.stop 127 t19082 t18932)
(.left false 843750000000000000000000000
(.left true 283569335937500000000000000
(.stop 159 t19083 t18934)
(.stop 159 t19084 t18934))
(.left true 283569335937500000000000000
(.stop 159 t19085 t18934)
(.stop 159 t19086 t18934))))))))))
(.right true 163750000000000000000000000
(.left false 812500000000000000000000000
(.right false 128625000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t18529 t18300)
(.stop 127 t18530 t18300))
(.left true 372558593750000000000000000
(.stop 127 t18529 t18301)
(.stop 127 t18530 t18301)))
(.right false 128625000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t18531 t18300)
(.stop 127 t18532 t18300))
(.left true 372558593750000000000000000
(.stop 127 t18531 t18301)
(.stop 127 t18532 t18301))))
(.left false 812500000000000000000000000
(.right false 128625000000000000000000000
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t18529 t18220)
(.left false 781250000000000000000000000
(.left true 340522460937500000000000000
(.right true 212734375000000000000000000
(.stop 95 t19055 t18938)
(.stop 127 t19055 t18939))
(.stop 127 t19056 t18221))
(.left true 340522460937500000000000000
(.right true 212734375000000000000000000
(.stop 95 t19057 t18938)
(.right false 107187500000000000000000000
(.stop 127 t19057 t18953)
(.stop 127 t19057 t18955)))
(.stop 159 t19058 t18221))))
(.right true 193437500000000000000000000
(.stop 127 t18530 t18220)
(.left false 781250000000000000000000000
(.stop 127 t18542 t18221)
(.stop 127 t18543 t18221))))
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t18529 t18222)
(.left false 781250000000000000000000000
(.right false 150062500000000000000000000
(.left true 340522460937500000000000000
(.right true 212734375000000000000000000
(.stop 95 t19055 t18930)
(.stop 127 t19055 t18931))
(.stop 127 t19056 t18926))
(.left true 340522460937500000000000000
(.right true 212734375000000000000000000
(.stop 95 t19055 t18932)
(.stop 127 t19055 t18934))
(.stop 127 t19056 t18928)))
(.right false 150062500000000000000000000
(.left true 340522460937500000000000000
(.right true 212734375000000000000000000
(.stop 95 t19057 t18930)
(.stop 127 t19057 t18931))
(.stop 127 t19058 t18926))
(.left true 340522460937500000000000000
(.right true 212734375000000000000000000
(.stop 95 t19057 t18932)
(.stop 127 t19057 t18934))
(.stop 127 t19058 t18928)))))
(.right true 193437500000000000000000000
(.stop 127 t18530 t18222)
(.left false 781250000000000000000000000
(.stop 127 t18542 t18223)
(.stop 127 t18543 t18223)))))
(.right false 128625000000000000000000000
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t18531 t18220)
(.left false 843750000000000000000000000
(.right false 107187500000000000000000000
(.left true 340522460937500000000000000
(.right true 212734375000000000000000000
(.stop 95 t19059 t18952)
(.stop 127 t19059 t18953))
(.stop 127 t19060 t18924))
(.left true 340522460937500000000000000
(.right true 212734375000000000000000000
(.stop 95 t19059 t18954)
(.stop 127 t19059 t18955))
(.stop 127 t19060 t18925)))
(.right false 107187500000000000000000000
(.left true 340522460937500000000000000
(.right true 212734375000000000000000000
(.stop 95 t19061 t18952)
(.stop 127 t19061 t18953))
(.stop 127 t19062 t18924))
(.left true 340522460937500000000000000
(.right true 212734375000000000000000000
(.stop 95 t19061 t18954)
(.stop 127 t19061 t18955))
(.stop 127 t19062 t18925)))))
(.right true 193437500000000000000000000
(.stop 127 t18532 t18220)
(.left false 843750000000000000000000000
(.stop 127 t18544 t18221)
(.stop 127 t18545 t18221))))
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t18531 t18222)
(.left false 843750000000000000000000000
(.right false 150062500000000000000000000
(.left true 340522460937500000000000000
(.right true 212734375000000000000000000
(.stop 95 t19059 t18930)
(.stop 127 t19059 t18931))
(.stop 127 t19060 t18926))
(.right true 212734375000000000000000000
(.stop 95 t19089 t18932)
(.left true 340522460937500000000000000
(.stop 127 t19059 t18934)
(.stop 127 t19060 t18934))))
(.right false 150062500000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t19090 t18930)
(.left true 340522460937500000000000000
(.stop 127 t19061 t18931)
(.stop 127 t19062 t18931)))
(.right true 212734375000000000000000000
(.stop 95 t19090 t18932)
(.left true 340522460937500000000000000
(.stop 127 t19061 t18934)
(.stop 127 t19062 t18934))))))
(.right true 193437500000000000000000000
(.stop 127 t18532 t18222)
(.left false 843750000000000000000000000
(.stop 159 t18544 t18223)
(.stop 159 t18545 t18223))))))))))
(.right false 85750000000000000000000000
(.left true 215937500000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18535 t18212)
(.right false 42875000000000000000000000
(.left false 937500000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t19091 t18918)
(.stop 127 t19091 t18919))
(.right true 193437500000000000000000000
(.stop 95 t19092 t18918)
(.stop 127 t19092 t18919)))
(.right true 193437500000000000000000000
(.stop 95 t18535 t18272)
(.left false 937500000000000000000000000
(.left true 158984375000000000000000000
(.stop 95 t19093 t18273)
(.right true 212734375000000000000000000
(.stop 95 t19094 t18950)
(.stop 127 t19094 t18951)))
(.left true 158984375000000000000000000
(.stop 95 t19095 t18273)
(.right true 212734375000000000000000000
(.stop 95 t19096 t18950)
(.stop 127 t19096 t18951)))))))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t18536 t18212)
(.left false 937500000000000000000000000
(.right false 42875000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t19097 t18918)
(.left true 258652343750000000000000000
(.right true 212734375000000000000000000
(.stop 95 t19098 t19049)
(.stop 127 t19098 t19050))
(.left false 906250000000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t19099 t19049)
(.stop 127 t19099 t19050))
(.right true 212734375000000000000000000
(.stop 95 t19100 t19049)
(.stop 127 t19100 t19050)))))
(.right true 193437500000000000000000000
(.stop 95 t19097 t18272)
(.left true 258652343750000000000000000
(.right true 212734375000000000000000000
(.stop 95 t19098 t18950)
(.right false 64312500000000000000000000
(.stop 127 t19098 t18965)
(.stop 127 t19098 t18966)))
(.left false 906250000000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t19099 t18950)
(.right false 64312500000000000000000000
(.stop 127 t19099 t18965)
(.stop 127 t19099 t18966)))
(.right true 212734375000000000000000000
(.stop 95 t19100 t18950)
(.right false 64312500000000000000000000
(.stop 127 t19100 t18965)
(.stop 127 t19100 t18966)))))))
(.right false 42875000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t19101 t18918)
(.left true 258652343750000000000000000
(.right true 212734375000000000000000000
(.stop 95 t19102 t19049)
(.stop 127 t19102 t19050))
(.left false 968750000000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t19103 t19049)
(.stop 127 t19103 t19050))
(.right true 212734375000000000000000000
(.stop 95 t19104 t19049)
(.stop 95 t19104 t19050)))))
(.right true 193437500000000000000000000
(.stop 95 t19101 t18272)
(.left true 258652343750000000000000000
(.right true 212734375000000000000000000
(.stop 95 t19102 t18950)
(.left false 968750000000000000000000000
(.stop 127 t19105 t18951)
(.stop 127 t19106 t18951)))
(.left false 968750000000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t19103 t18950)
(.right false 64312500000000000000000000
(.stop 127 t19103 t18965)
(.stop 127 t19103 t18966)))
(.right true 212734375000000000000000000
(.stop 95 t19104 t18950)
(.stop 127 t19104 t18951))))))))
(.left false 937500000000000000000000000
(.right true 163750000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t18537 t18212)
(.right false 42875000000000000000000000
(.stop 127 t18538 t19030)
(.stop 127 t18538 t19031)))
(.left true 372558593750000000000000000
(.right false 42875000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18537 t18918)
(.left false 906250000000000000000000000
(.left true 340522460937500000000000000
(.stop 127 t19107 t18919)
(.stop 127 t19108 t18919))
(.left true 340522460937500000000000000
(.stop 127 t19109 t18919)
(.stop 127 t19110 t18919))))
(.right true 193437500000000000000000000
(.stop 95 t18537 t18272)
(.left false 906250000000000000000000000
(.left true 340522460937500000000000000
(.right true 212734375000000000000000000
(.stop 95 t19107 t18950)
(.stop 127 t19107 t18951))
(.stop 127 t19108 t18273))
(.right true 212734375000000000000000000
(.stop 95 t19111 t18950)
(.left true 340522460937500000000000000
(.stop 127 t19109 t18951)
(.stop 127 t19110 t18951))))))
(.right false 42875000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t18538 t18918)
(.left false 906250000000000000000000000
(.stop 95 t18550 t18919)
(.stop 127 t18551 t18919)))
(.right true 193437500000000000000000000
(.stop 127 t18538 t18272)
(.left false 906250000000000000000000000
(.stop 127 t18550 t18273)
(.stop 127 t18551 t18273))))))
(.right true 163750000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t18539 t18212)
(.right false 42875000000000000000000000
(.stop 127 t18540 t19030)
(.stop 127 t18540 t19031)))
(.right false 42875000000000000000000000
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18539 t18918)
(.left false 968750000000000000000000000
(.left true 340522460937500000000000000
(.stop 127 t19112 t18919)
(.stop 127 t19113 t18919))
(.left true 340522460937500000000000000
(.stop 127 t19114 t18919)
(.stop 127 t19115 t18919))))
(.right true 193437500000000000000000000
(.stop 127 t18540 t18918)
(.left false 968750000000000000000000000
(.stop 127 t19116 t18919)
(.stop 127 t19117 t18919))))
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18539 t18272)
(.left false 968750000000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t19118 t18950)
(.left true 340522460937500000000000000
(.stop 127 t19112 t18951)
(.stop 95 t19113 t18951)))
(.right true 212734375000000000000000000
(.stop 95 t19119 t18950)
(.stop 127 t19119 t18951))))
(.right true 193437500000000000000000000
(.stop 127 t18540 t18272)
(.left false 968750000000000000000000000
(.stop 127 t19116 t18273)
(.stop 127 t19117 t18273)))))))))
(.left true 215937500000000000000000000
(.right false 128625000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18535 t18300)
(.right true 193437500000000000000000000
(.stop 95 t18535 t18220)
(.left false 937500000000000000000000000
(.left true 158984375000000000000000000
(.stop 127 t19093 t18221)
(.right false 107187500000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t19094 t18952)
(.stop 127 t19094 t18953))
(.right true 212734375000000000000000000
(.stop 95 t19094 t18954)
(.stop 127 t19094 t18955))))
(.left true 158984375000000000000000000
(.stop 127 t19095 t18221)
(.right false 107187500000000000000000000
(.stop 127 t19096 t18924)
(.stop 159 t19096 t18925))))))
(.right true 163750000000000000000000000
(.stop 95 t18535 t18301)
(.right true 193437500000000000000000000
(.stop 95 t18535 t18222)
(.left false 937500000000000000000000000
(.left true 158984375000000000000000000
(.stop 127 t19093 t18223)
(.right false 150062500000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t19094 t18930)
(.stop 159 t19094 t18931))
(.right true 212734375000000000000000000
(.stop 95 t19094 t18932)
(.stop 159 t19094 t18934))))
(.right false 150062500000000000000000000
(.left true 158984375000000000000000000
(.stop 127 t19095 t18926)
(.stop 191 t19096 t18926))
(.left true 158984375000000000000000000
(.stop 127 t19095 t18928)
(.right true 212734375000000000000000000
(.stop 95 t19096 t18932)
(.stop 127 t19096 t18934))))))))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.right false 128625000000000000000000000
(.stop 127 t18536 t18300)
(.stop 127 t18536 t18301))
(.right false 128625000000000000000000000
(.left false 937500000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t19097 t18220)
(.left true 258652343750000000000000000
(.right false 107187500000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t19098 t18952)
(.left false 906250000000000000000000000
(.stop 127 t19120 t18953)
(.stop 127 t19121 t18953)))
(.right true 212734375000000000000000000
(.stop 95 t19098 t18954)
(.left false 906250000000000000000000000
(.stop 127 t19120 t18955)
(.stop 127 t19121 t18955))))
(.right false 107187500000000000000000000
(.left false 906250000000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t19099 t18952)
(.stop 127 t19099 t18953))
(.right true 212734375000000000000000000
(.stop 95 t19100 t18952)
(.stop 127 t19100 t18953)))
(.left false 906250000000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t19099 t18954)
(.stop 159 t19099 t18955))
(.right true 212734375000000000000000000
(.stop 95 t19100 t18954)
(.stop 127 t19100 t18955))))))
(.right true 193437500000000000000000000
(.stop 127 t19101 t18220)
(.left true 258652343750000000000000000
(.right false 107187500000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t19102 t18952)
(.stop 127 t19102 t18953))
(.right true 212734375000000000000000000
(.stop 95 t19102 t18954)
(.stop 159 t19102 t18955)))
(.right false 107187500000000000000000000
(.left false 968750000000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t19103 t18952)
(.stop 127 t19103 t18953))
(.stop 159 t19104 t18924))
(.left false 968750000000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t19103 t18954)
(.stop 127 t19103 t18955))
(.stop 191 t19104 t18925))))))
(.left false 937500000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t19097 t18222)
(.left true 258652343750000000000000000
(.right false 150062500000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t19098 t18930)
(.left false 906250000000000000000000000
(.stop 159 t19120 t18931)
(.stop 127 t19121 t18931)))
(.right true 212734375000000000000000000
(.stop 95 t19098 t18932)
(.left false 906250000000000000000000000
(.stop 159 t19120 t18934)
(.stop 127 t19121 t18934))))
(.right false 150062500000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t19122 t18930)
(.left false 906250000000000000000000000
(.stop 191 t19099 t18931)
(.stop 159 t19100 t18931)))
(.right true 212734375000000000000000000
(.stop 127 t19122 t18932)
(.left false 906250000000000000000000000
(.stop 191 t19099 t18934)
(.stop 159 t19100 t18934))))))
(.right true 193437500000000000000000000
(.stop 127 t19101 t18222)
(.left true 258652343750000000000000000
(.right false 150062500000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t19102 t18930)
(.stop 159 t19102 t18931))
(.right true 212734375000000000000000000
(.stop 95 t19102 t18932)
(.stop 159 t19102 t18934)))
(.right false 150062500000000000000000000
(.left false 968750000000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t19103 t18930)
(.stop 127 t19103 t18931))
(.stop 159 t19104 t18926))
(.left false 968750000000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t19103 t18932)
(.stop 127 t19103 t18934))
(.stop 159 t19104 t18928))))))))
(.right true 163750000000000000000000000
(.left false 937500000000000000000000000
(.right false 128625000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t18537 t18300)
(.stop 127 t18538 t18300))
(.left true 372558593750000000000000000
(.stop 127 t18537 t18301)
(.stop 127 t18538 t18301)))
(.right false 128625000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t18539 t18300)
(.stop 127 t18540 t18300))
(.stop 255 t18541 t18301)))
(.left false 937500000000000000000000000
(.right false 128625000000000000000000000
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t18537 t18220)
(.left false 906250000000000000000000000
(.right false 107187500000000000000000000
(.left true 340522460937500000000000000
(.right true 212734375000000000000000000
(.stop 95 t19107 t18952)
(.stop 127 t19107 t18953))
(.stop 127 t19108 t18924))
(.right true 212734375000000000000000000
(.stop 95 t19123 t18954)
(.left true 340522460937500000000000000
(.stop 127 t19107 t18955)
(.stop 127 t19108 t18955))))
(.right false 107187500000000000000000000
(.left true 340522460937500000000000000
(.stop 191 t19109 t18924)
(.stop 127 t19110 t18924))
(.right true 212734375000000000000000000
(.stop 95 t19111 t18954)
(.stop 191 t19111 t18955)))))
(.right true 193437500000000000000000000
(.stop 127 t18538 t18220)
(.left false 906250000000000000000000000
(.stop 127 t18550 t18221)
(.stop 159 t18551 t18221))))
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t18537 t18222)
(.left false 906250000000000000000000000
(.right false 150062500000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t19123 t18930)
(.left true 340522460937500000000000000
(.stop 127 t19107 t18931)
(.stop 127 t19108 t18931)))
(.right true 212734375000000000000000000
(.stop 95 t19123 t18932)
(.stop 255 t19123 t18934)))
(.right false 150062500000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t19111 t18930)
(.stop 159 t19111 t18931))
(.right true 212734375000000000000000000
(.stop 95 t19111 t18932)
(.stop 159 t19111 t18934)))))
(.right true 193437500000000000000000000
(.stop 127 t18538 t18222)
(.left false 906250000000000000000000000
(.stop 159 t18550 t18223)
(.stop 159 t18551 t18223)))))
(.right false 128625000000000000000000000
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t18539 t18220)
(.left false 968750000000000000000000000
(.right false 107187500000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t19118 t18952)
(.stop 127 t19118 t18953))
(.right true 212734375000000000000000000
(.stop 95 t19118 t18954)
(.stop 127 t19118 t18955)))
(.right false 107187500000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t19119 t18952)
(.stop 127 t19119 t18953))
(.right true 212734375000000000000000000
(.stop 95 t19119 t18954)
(.stop 127 t19119 t18955)))))
(.right true 193437500000000000000000000
(.stop 127 t18540 t18220)
(.left false 968750000000000000000000000
(.stop 159 t19116 t18221)
(.stop 127 t19117 t18221))))
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t18539 t18222)
(.left false 968750000000000000000000000
(.right false 150062500000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t19118 t18930)
(.stop 127 t19118 t18931))
(.right true 212734375000000000000000000
(.stop 95 t19118 t18932)
(.stop 127 t19118 t18934)))
(.right false 150062500000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t19119 t18930)
(.stop 127 t19119 t18931))
(.stop 159 t19119 t18928))))
(.right true 193437500000000000000000000
(.stop 127 t18540 t18222)
(.left false 968750000000000000000000000
(.stop 159 t19116 t18223)
(.stop 159 t19117 t18223)))))))))))
(.right false 257250000000000000000000000
(.left false 875000000000000000000000000
(.left true 215937500000000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18527 t18224)
(.right true 193437500000000000000000000
(.stop 127 t18527 t18230)
(.left false 812500000000000000000000000
(.left true 158984375000000000000000000
(.stop 255 t19039 t18232)
(.right false 192937500000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t19040 t18995)
(.left true 182714843750000000000000000
(.stop 127 t19063 t18996)
(.left false 781250000000000000000000000
(.stop 159 t19124 t18996)
(.stop 159 t19125 t18996))))
(.right true 212734375000000000000000000
(.stop 95 t19040 t18997)
(.left true 182714843750000000000000000
(.stop 127 t19063 t18998)
(.stop 255 t19064 t18998)))))
(.left true 158984375000000000000000000
(.stop 191 t19041 t18232)
(.right false 192937500000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t19042 t18995)
(.left true 182714843750000000000000000
(.stop 127 t19065 t18996)
(.stop 159 t19066 t18996)))
(.right true 212734375000000000000000000
(.stop 95 t19042 t18997)
(.left true 182714843750000000000000000
(.stop 127 t19065 t18998)
(.stop 159 t19066 t18998))))))))
(.right true 163750000000000000000000000
(.stop 95 t18527 t18225)
(.right true 193437500000000000000000000
(.stop 127 t18527 t18226)
(.left false 812500000000000000000000000
(.left true 158984375000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t19039 t18279)
(.stop 159 t19039 t18280))
(.right true 212734375000000000000000000
(.stop 127 t19040 t18279)
(.right false 235812500000000000000000000
(.left true 182714843750000000000000000
(.stop 159 t19063 t18999)
(.stop 191 t19064 t18999))
(.stop 319 t19040 t19000))))
(.left true 158984375000000000000000000
(.stop 255 t19041 t18227)
(.right true 212734375000000000000000000
(.stop 127 t19042 t18279)
(.right false 235812500000000000000000000
(.stop 255 t19042 t18999)
(.stop 191 t19042 t19000))))))))
(.left true 310859375000000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t18528 t18224)
(.left false 812500000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t19043 t18230)
(.left true 258652343750000000000000000
(.right false 192937500000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t19044 t18995)
(.left false 781250000000000000000000000
(.left true 236108398437500000000000000
(.stop 159 t19069 t18996)
(.stop 191 t19070 t18996))
(.left true 236108398437500000000000000
(.stop 159 t19071 t18996)
(.stop 191 t19072 t18996))))
(.right true 212734375000000000000000000
(.stop 127 t19044 t18997)
(.left false 781250000000000000000000000
(.left true 236108398437500000000000000
(.stop 159 t19069 t18998)
(.stop 191 t19070 t18998))
(.stop 359 t19068 t18998))))
(.right false 192937500000000000000000000
(.right true 212734375000000000000000000
(.stop 127 t19073 t18995)
(.left false 781250000000000000000000000
(.left true 283569335937500000000000000
(.stop 191 t19074 t18996)
(.stop 159 t19075 t18996))
(.left true 283569335937500000000000000
(.stop 191 t19076 t18996)
(.stop 159 t19077 t18996))))
(.right true 212734375000000000000000000
(.stop 127 t19073 t18997)
(.left false 781250000000000000000000000
(.left true 283569335937500000000000000
(.stop 191 t19074 t18998)
(.stop 159 t19075 t18998))
(.left true 283569335937500000000000000
(.stop 159 t19076 t18998)
(.stop 159 t19077 t18998)))))))
(.right true 193437500000000000000000000
(.stop 127 t19047 t18230)
(.left true 258652343750000000000000000
(.right false 192937500000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t19048 t18995)
(.left false 843750000000000000000000000
(.left true 236108398437500000000000000
(.stop 159 t19080 t18996)
(.stop 159 t19081 t18996))
(.stop 191 t19079 t18996)))
(.right true 212734375000000000000000000
(.stop 127 t19048 t18997)
(.left false 843750000000000000000000000
(.stop 191 t19078 t18998)
(.stop 159 t19079 t18998))))
(.right false 192937500000000000000000000
(.right true 212734375000000000000000000
(.stop 127 t19082 t18995)
(.left false 843750000000000000000000000
(.left true 283569335937500000000000000
(.stop 159 t19083 t18996)
(.stop 159 t19084 t18996))
(.left true 283569335937500000000000000
(.stop 159 t19085 t18996)
(.stop 159 t19086 t18996))))
(.right true 212734375000000000000000000
(.stop 127 t19082 t18997)
(.left false 843750000000000000000000000
(.stop 255 t19051 t18998)
(.stop 159 t19052 t18998))))))))
(.right true 163750000000000000000000000
(.stop 127 t18528 t18225)
(.right true 193437500000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t19043 t18226)
(.stop 127 t19047 t18226))
(.left false 812500000000000000000000000
(.left true 258652343750000000000000000
(.right true 212734375000000000000000000
(.stop 127 t19044 t18279)
(.right false 235812500000000000000000000
(.left false 781250000000000000000000000
(.stop 191 t19067 t18999)
(.stop 191 t19068 t18999))
(.stop 255 t19044 t19000)))
(.right true 212734375000000000000000000
(.stop 127 t19073 t18279)
(.right false 235812500000000000000000000
(.left false 781250000000000000000000000
(.stop 255 t19045 t18999)
(.stop 191 t19046 t18999))
(.left false 781250000000000000000000000
(.stop 191 t19045 t19000)
(.stop 159 t19046 t19000)))))
(.left true 258652343750000000000000000
(.right true 212734375000000000000000000
(.stop 127 t19048 t18279)
(.right false 235812500000000000000000000
(.stop 255 t19048 t18999)
(.stop 191 t19048 t19000)))
(.right true 212734375000000000000000000
(.stop 127 t19082 t18279)
(.right false 235812500000000000000000000
(.left false 843750000000000000000000000
(.stop 159 t19051 t18999)
(.stop 159 t19052 t18999))
(.stop 191 t19082 t19000))))))))
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.left false 812500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t18529 t18224)
(.stop 127 t18530 t18224))
(.left true 372558593750000000000000000
(.stop 127 t18531 t18224)
(.stop 127 t18532 t18224)))
(.left false 812500000000000000000000000
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t18529 t18230)
(.left false 781250000000000000000000000
(.right true 212734375000000000000000000
(.stop 127 t19053 t18993)
(.left true 340522460937500000000000000
(.stop 255 t19055 t18994)
(.stop 127 t19056 t18994)))
(.right true 212734375000000000000000000
(.stop 127 t19054 t18993)
(.left true 340522460937500000000000000
(.right false 192937500000000000000000000
(.stop 127 t19057 t18996)
(.stop 127 t19057 t18998))
(.stop 127 t19058 t18994)))))
(.right true 193437500000000000000000000
(.stop 127 t18530 t18230)
(.left false 781250000000000000000000000
(.stop 127 t18542 t18232)
(.stop 127 t18543 t18232))))
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t18531 t18230)
(.left false 843750000000000000000000000
(.right true 212734375000000000000000000
(.stop 127 t19089 t18993)
(.right false 192937500000000000000000000
(.stop 319 t19089 t18996)
(.stop 159 t19089 t18998)))
(.right true 212734375000000000000000000
(.stop 127 t19090 t18993)
(.right false 192937500000000000000000000
(.stop 191 t19090 t18996)
(.stop 159 t19090 t18998)))))
(.right true 193437500000000000000000000
(.stop 127 t18532 t18230)
(.left false 843750000000000000000000000
(.stop 159 t18544 t18232)
(.stop 159 t18545 t18232))))))
(.right true 163750000000000000000000000
(.left false 812500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t18529 t18225)
(.stop 127 t18530 t18225))
(.stop 255 t19126 t18225))
(.left false 812500000000000000000000000
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t18529 t18226)
(.right true 212734375000000000000000000
(.stop 127 t18529 t18279)
(.left false 781250000000000000000000000
(.left true 340522460937500000000000000
(.stop 159 t19055 t18280)
(.stop 127 t19056 t18280))
(.left true 340522460937500000000000000
(.stop 159 t19057 t18280)
(.stop 127 t19058 t18280)))))
(.right true 193437500000000000000000000
(.stop 127 t18530 t18226)
(.stop 159 t18530 t18227)))
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t18531 t18226)
(.right true 212734375000000000000000000
(.stop 127 t18531 t18279)
(.left false 843750000000000000000000000
(.stop 255 t19089 t18280)
(.stop 191 t19090 t18280))))
(.right true 193437500000000000000000000
(.stop 127 t18532 t18226)
(.stop 191 t18532 t18227))))))))
(.left true 215937500000000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18535 t18224)
(.right true 193437500000000000000000000
(.stop 127 t18535 t18230)
(.left false 937500000000000000000000000
(.right false 192937500000000000000000000
(.left true 158984375000000000000000000
(.stop 127 t19093 t19011)
(.right true 212734375000000000000000000
(.stop 95 t19094 t18995)
(.stop 159 t19094 t18996)))
(.left true 158984375000000000000000000
(.stop 127 t19093 t19012)
(.right true 212734375000000000000000000
(.stop 95 t19094 t18997)
(.stop 159 t19094 t18998))))
(.right false 192937500000000000000000000
(.left true 158984375000000000000000000
(.stop 127 t19095 t19011)
(.stop 255 t19096 t19011))
(.left true 158984375000000000000000000
(.stop 127 t19095 t19012)
(.stop 191 t19096 t19012))))))
(.right true 163750000000000000000000000
(.stop 95 t18535 t18225)
(.right true 193437500000000000000000000
(.stop 127 t18535 t18226)
(.left false 937500000000000000000000000
(.right true 212734375000000000000000000
(.stop 127 t19091 t18279)
(.left true 158984375000000000000000000
(.stop 127 t19093 t18280)
(.right false 235812500000000000000000000
(.stop 159 t19094 t18999)
(.stop 159 t19094 t19000))))
(.right true 212734375000000000000000000
(.stop 127 t19092 t18279)
(.stop 319 t19092 t18280))))))
(.left true 310859375000000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t18536 t18224)
(.left false 937500000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t19097 t18230)
(.left true 258652343750000000000000000
(.right false 192937500000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t19098 t18995)
(.left false 906250000000000000000000000
(.stop 159 t19120 t18996)
(.stop 127 t19121 t18996)))
(.right true 212734375000000000000000000
(.stop 95 t19098 t18997)
(.stop 191 t19098 t18998)))
(.right false 192937500000000000000000000
(.right true 212734375000000000000000000
(.stop 127 t19122 t18995)
(.left false 906250000000000000000000000
(.stop 159 t19099 t18996)
(.stop 159 t19100 t18996)))
(.right true 212734375000000000000000000
(.stop 127 t19122 t18997)
(.left false 906250000000000000000000000
(.stop 159 t19099 t18998)
(.stop 127 t19100 t18998))))))
(.right true 193437500000000000000000000
(.stop 127 t19101 t18230)
(.left true 258652343750000000000000000
(.right false 192937500000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t19102 t18995)
(.stop 159 t19102 t18996))
(.stop 255 t19102 t19012))
(.right false 192937500000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t19127 t18995)
(.stop 159 t19127 t18996))
(.right true 212734375000000000000000000
(.stop 127 t19127 t18997)
(.stop 159 t19127 t18998)))))))
(.right true 163750000000000000000000000
(.stop 127 t18536 t18225)
(.right true 193437500000000000000000000
(.stop 159 t18536 t18226)
(.left false 937500000000000000000000000
(.left true 258652343750000000000000000
(.right true 212734375000000000000000000
(.stop 127 t19098 t18279)
(.right false 235812500000000000000000000
(.stop 159 t19098 t18999)
(.stop 159 t19098 t19000)))
(.right true 212734375000000000000000000
(.stop 127 t19122 t18279)
(.right false 235812500000000000000000000
(.stop 191 t19122 t18999)
(.stop 159 t19122 t19000))))
(.left true 258652343750000000000000000
(.right true 212734375000000000000000000
(.stop 127 t19102 t18279)
(.stop 191 t19102 t18280))
(.right true 212734375000000000000000000
(.stop 127 t19127 t18279)
(.stop 191 t19127 t18280)))))))
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.left false 937500000000000000000000000
(.stop 255 t19128 t18224)
(.stop 159 t18541 t18224))
(.left false 937500000000000000000000000
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t18537 t18230)
(.left false 906250000000000000000000000
(.right false 192937500000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t19123 t18995)
(.stop 159 t19123 t18996))
(.right true 212734375000000000000000000
(.stop 127 t19123 t18997)
(.stop 159 t19123 t18998)))
(.right false 192937500000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t19111 t18995)
(.stop 127 t19111 t18996))
(.stop 191 t19111 t19012))))
(.right true 193437500000000000000000000
(.stop 127 t18538 t18230)
(.left false 906250000000000000000000000
(.stop 159 t18550 t18232)
(.stop 159 t18551 t18232))))
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t18539 t18230)
(.left false 968750000000000000000000000
(.right false 192937500000000000000000000
(.stop 159 t19118 t19011)
(.stop 159 t19118 t19012))
(.right false 192937500000000000000000000
(.stop 159 t19119 t19011)
(.stop 127 t19119 t19012))))
(.right true 193437500000000000000000000
(.stop 127 t18540 t18230)
(.left false 968750000000000000000000000
(.stop 159 t19116 t18232)
(.stop 127 t19117 t18232))))))
(.right true 163750000000000000000000000
(.left false 937500000000000000000000000
(.stop 191 t19128 t18225)
(.stop 159 t18541 t18225))
(.left false 937500000000000000000000000
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t18537 t18226)
(.right true 212734375000000000000000000
(.stop 127 t18537 t18279)
(.left false 906250000000000000000000000
(.stop 159 t19123 t18280)
(.stop 159 t19111 t18280))))
(.right true 193437500000000000000000000
(.stop 127 t18538 t18226)
(.stop 191 t18538 t18227)))
(.right true 193437500000000000000000000
(.stop 159 t18541 t18226)
(.left true 372558593750000000000000000
(.right true 212734375000000000000000000
(.stop 127 t18539 t18279)
(.stop 191 t18539 t18280))
(.stop 159 t18540 t18227)))))))))
(.left false 875000000000000000000000000
(.left true 215937500000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t18527 t18204)
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t18527 t18238)
(.left false 812500000000000000000000000
(.left true 158984375000000000000000000
(.stop 255 t19039 t18239)
(.right true 212734375000000000000000000
(.stop 127 t19040 t18285)
(.right false 278687500000000000000000000
(.stop 191 t19040 t19007)
(.stop 191 t19040 t19008))))
(.left true 158984375000000000000000000
(.stop 191 t19041 t18239)
(.right true 212734375000000000000000000
(.stop 127 t19042 t18285)
(.stop 255 t19042 t18286)))))
(.right true 193437500000000000000000000
(.stop 127 t18527 t18236)
(.left false 812500000000000000000000000
(.left true 158984375000000000000000000
(.stop 191 t19039 t18237)
(.right true 212734375000000000000000000
(.stop 127 t19040 t18896)
(.stop 255 t19040 t18897)))
(.left true 158984375000000000000000000
(.stop 191 t19041 t18237)
(.stop 319 t19042 t18237))))))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.right false 300125000000000000000000000
(.stop 127 t18528 t19020)
(.stop 159 t18528 t19021))
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 191 t18528 t18238)
(.left false 812500000000000000000000000
(.left true 258652343750000000000000000
(.right true 212734375000000000000000000
(.stop 127 t19044 t18285)
(.right false 278687500000000000000000000
(.stop 191 t19044 t19007)
(.stop 159 t19044 t19008)))
(.right true 212734375000000000000000000
(.stop 127 t19073 t18285)
(.right false 278687500000000000000000000
(.stop 191 t19073 t19007)
(.stop 159 t19073 t19008))))
(.left true 258652343750000000000000000
(.right true 212734375000000000000000000
(.stop 127 t19048 t18285)
(.stop 255 t19048 t18286))
(.right true 212734375000000000000000000
(.stop 127 t19082 t18285)
(.stop 255 t19082 t18286)))))
(.right true 193437500000000000000000000
(.stop 191 t18528 t18236)
(.left false 812500000000000000000000000
(.left true 258652343750000000000000000
(.stop 359 t19044 t18237)
(.stop 319 t19073 t18237))
(.left true 258652343750000000000000000
(.stop 255 t19048 t18237)
(.stop 255 t19082 t18237))))))
(.right true 163750000000000000000000000
(.left false 812500000000000000000000000
(.left true 372558593750000000000000000
(.stop 159 t18529 t18204)
(.right false 300125000000000000000000000
(.stop 127 t18530 t19020)
(.stop 159 t18530 t19021)))
(.left true 372558593750000000000000000
(.stop 159 t18531 t18204)
(.stop 191 t18532 t18204)))
(.right false 300125000000000000000000000
(.left false 812500000000000000000000000
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t18529 t18238)
(.right true 212734375000000000000000000
(.stop 127 t18529 t18285)
(.stop 255 t18529 t18286)))
(.right true 193437500000000000000000000
(.stop 127 t18530 t18238)
(.stop 159 t18530 t18239)))
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t18531 t18238)
(.right true 212734375000000000000000000
(.stop 127 t18531 t18285)
(.stop 191 t18531 t18286)))
(.right true 193437500000000000000000000
(.stop 127 t18532 t18238)
(.stop 159 t18532 t18239))))
(.left false 812500000000000000000000000
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t18529 t18236)
(.stop 255 t18529 t18237))
(.right true 193437500000000000000000000
(.stop 127 t18530 t18236)
(.stop 159 t18530 t18237)))
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t18531 t18236)
(.stop 191 t18531 t18237))
(.right true 193437500000000000000000000
(.stop 127 t18532 t18236)
(.stop 159 t18532 t18237))))))))
(.left true 215937500000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t18535 t18204)
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t18535 t18238)
(.left false 937500000000000000000000000
(.right true 212734375000000000000000000
(.stop 127 t19091 t18285)
(.stop 255 t19091 t18286))
(.right true 212734375000000000000000000
(.stop 127 t19092 t18285)
(.stop 191 t19092 t18286))))
(.right true 193437500000000000000000000
(.stop 127 t18535 t18236)
(.left false 937500000000000000000000000
(.right true 212734375000000000000000000
(.stop 127 t19091 t18896)
(.stop 191 t19091 t18897))
(.stop 255 t19092 t18237)))))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 159 t18536 t18204)
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 159 t18536 t18238)
(.left false 937500000000000000000000000
(.left true 258652343750000000000000000
(.right true 212734375000000000000000000
(.stop 127 t19098 t18285)
(.stop 191 t19098 t18286))
(.right true 212734375000000000000000000
(.stop 127 t19122 t18285)
(.stop 191 t19122 t18286)))
(.left true 258652343750000000000000000
(.stop 191 t19102 t18239)
(.stop 191 t19127 t18239))))
(.right true 193437500000000000000000000
(.stop 159 t18536 t18236)
(.left false 937500000000000000000000000
(.left true 258652343750000000000000000
(.stop 191 t19098 t18237)
(.stop 191 t19122 t18237))
(.stop 255 t19101 t18237)))))
(.right true 163750000000000000000000000
(.left false 937500000000000000000000000
(.right false 300125000000000000000000000
(.stop 159 t19128 t19020)
(.stop 159 t19128 t19021))
(.right false 300125000000000000000000000
(.stop 159 t18541 t19020)
(.stop 159 t18541 t19021)))
(.right false 300125000000000000000000000
(.left false 937500000000000000000000000
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t18537 t18238)
(.stop 255 t18537 t18239))
(.right true 193437500000000000000000000
(.stop 127 t18538 t18238)
(.stop 159 t18538 t18239)))
(.right true 193437500000000000000000000
(.stop 159 t18541 t18238)
(.left true 372558593750000000000000000
(.stop 191 t18539 t18239)
(.stop 159 t18540 t18239))))
(.left false 937500000000000000000000000
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t18537 t18236)
(.stop 159 t18537 t18237))
(.stop 319 t18538 t18209))
(.right true 193437500000000000000000000
(.stop 159 t18541 t18236)
(.left true 372558593750000000000000000
(.stop 159 t18539 t18237)
(.stop 127 t18540 t18237)))))))))))
(.right false 514500000000000000000000000
(.left true 215937500000000000000000000
(.right false 428750000000000000000000000
(.left false 875000000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t18527 t18241)
(.right true 193437500000000000000000000
(.stop 159 t18527 t18252)
(.right false 385875000000000000000000000
(.left false 812500000000000000000000000
(.left true 158984375000000000000000000
(.stop 191 t19039 t18253)
(.stop 255 t19040 t18253))
(.stop 255 t19038 t18253))
(.left false 812500000000000000000000000
(.stop 255 t19037 t18254)
(.stop 191 t19038 t18254)))))
(.right true 163750000000000000000000000
(.stop 127 t18535 t18241)
(.right true 193437500000000000000000000
(.stop 159 t18535 t18252)
(.right false 385875000000000000000000000
(.left false 937500000000000000000000000
(.stop 255 t19091 t18253)
(.stop 191 t19092 t18253))
(.stop 255 t18535 t18254)))))
(.left false 875000000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t18527 t18244)
(.right true 193437500000000000000000000
(.stop 159 t18527 t18250)
(.right false 471625000000000000000000000
(.stop 255 t18527 t18320)
(.stop 191 t18527 t18321))))
(.right true 163750000000000000000000000
(.stop 127 t18535 t18244)
(.right true 193437500000000000000000000
(.stop 127 t18535 t18250)
(.right false 471625000000000000000000000
(.stop 191 t18535 t18320)
(.stop 159 t18535 t18321))))))
(.left false 875000000000000000000000000
(.right false 428750000000000000000000000
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 159 t18528 t18241)
(.right true 193437500000000000000000000
(.right false 385875000000000000000000000
(.stop 159 t18528 t18854)
(.stop 159 t18528 t18855))
(.right false 385875000000000000000000000
(.left false 812500000000000000000000000
(.left true 258652343750000000000000000
(.stop 191 t19044 t18253)
(.stop 191 t19073 t18253))
(.stop 255 t19047 t18253))
(.left false 812500000000000000000000000
(.stop 255 t19043 t18254)
(.stop 191 t19047 t18254)))))
(.right true 163750000000000000000000000
(.left true 372558593750000000000000000
(.stop 191 t18552 t18241)
(.left false 812500000000000000000000000
(.stop 191 t18530 t18241)
(.stop 159 t18532 t18241)))
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t18529 t18252)
(.stop 159 t18531 t18252))
(.left false 812500000000000000000000000
(.right false 385875000000000000000000000
(.stop 159 t18529 t18253)
(.stop 159 t18529 t18254))
(.right false 385875000000000000000000000
(.stop 159 t18531 t18253)
(.stop 159 t18531 t18254))))
(.left false 812500000000000000000000000
(.right true 193437500000000000000000000
(.stop 159 t18530 t18252)
(.stop 255 t18530 t18322))
(.right true 193437500000000000000000000
(.stop 159 t18532 t18252)
(.stop 191 t18532 t18322))))))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 159 t18528 t18244)
(.right true 193437500000000000000000000
(.stop 191 t18528 t18250)
(.left false 812500000000000000000000000
(.left true 258652343750000000000000000
(.stop 191 t19044 t18251)
(.stop 191 t19073 t18251))
(.stop 255 t19047 t18251))))
(.right true 163750000000000000000000000
(.left true 372558593750000000000000000
(.stop 191 t18552 t18244)
(.left false 812500000000000000000000000
(.stop 191 t18530 t18244)
(.stop 159 t18532 t18244)))
(.left true 372558593750000000000000000
(.left false 812500000000000000000000000
(.right true 193437500000000000000000000
(.stop 159 t18529 t18250)
(.stop 159 t18529 t18251))
(.stop 255 t18531 t18245))
(.left false 812500000000000000000000000
(.right true 193437500000000000000000000
(.stop 159 t18530 t18250)
(.stop 159 t18530 t18251))
(.stop 191 t18532 t18245))))))
(.right false 428750000000000000000000000
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 159 t18536 t18241)
(.right true 193437500000000000000000000
(.stop 191 t18536 t18252)
(.right false 385875000000000000000000000
(.left false 937500000000000000000000000
(.stop 191 t19097 t18253)
(.stop 191 t19101 t18253))
(.left false 937500000000000000000000000
(.stop 159 t19097 t18254)
(.stop 159 t19101 t18254)))))
(.right true 163750000000000000000000000
(.left false 937500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t18537 t18241)
(.stop 159 t18538 t18241))
(.stop 191 t18541 t18241))
(.left false 937500000000000000000000000
(.right true 193437500000000000000000000
(.stop 255 t19128 t18252)
(.left true 372558593750000000000000000
(.stop 319 t18537 t18322)
(.stop 159 t18538 t18322)))
(.right true 193437500000000000000000000
(.stop 191 t18541 t18252)
(.left true 372558593750000000000000000
(.stop 191 t18539 t18322)
(.stop 159 t18540 t18322))))))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t18536 t18244)
(.right true 193437500000000000000000000
(.stop 159 t18536 t18250)
(.left false 937500000000000000000000000
(.stop 191 t19097 t18251)
(.stop 191 t19101 t18251))))
(.right true 163750000000000000000000000
(.left true 372558593750000000000000000
(.stop 159 t18553 t18244)
(.stop 319 t18558 t18244))
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 159 t18553 t18250)
(.stop 255 t18553 t18251))
(.left false 937500000000000000000000000
(.stop 159 t18538 t18245)
(.stop 159 t18540 t18245))))))))
(.left true 215937500000000000000000000
(.left false 875000000000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t18527 t18264)
(.right true 193437500000000000000000000
(.stop 127 t18527 t18323)
(.stop 255 t18527 t18324)))
(.right true 163750000000000000000000000
(.stop 127 t18527 t18268)
(.stop 191 t18527 t18269)))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t18535 t18264)
(.right true 193437500000000000000000000
(.stop 127 t18535 t18323)
(.stop 191 t18535 t18324)))
(.right true 163750000000000000000000000
(.stop 127 t18535 t18268)
(.stop 191 t18535 t18269))))
(.left false 875000000000000000000000000
(.left true 310859375000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 159 t18528 t18264)
(.right true 193437500000000000000000000
(.stop 159 t18528 t18323)
(.stop 319 t18528 t18324)))
(.right true 163750000000000000000000000
(.stop 159 t18528 t18268)
(.left true 258652343750000000000000000
(.stop 191 t19129 t18269)
(.stop 191 t19130 t18269))))
(.right false 600250000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 191 t18552 t18264)
(.left false 812500000000000000000000000
(.stop 191 t18529 t18265)
(.stop 159 t18531 t18265)))
(.right true 163750000000000000000000000
(.left false 812500000000000000000000000
(.stop 191 t18530 t18264)
(.stop 159 t18532 t18264))
(.left false 812500000000000000000000000
(.stop 255 t18530 t18265)
(.stop 159 t18532 t18265))))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 159 t18552 t18268)
(.stop 255 t18552 t18269))
(.right true 163750000000000000000000000
(.left false 812500000000000000000000000
(.stop 191 t18530 t18268)
(.stop 159 t18532 t18268))
(.left false 812500000000000000000000000
(.stop 191 t18530 t18269)
(.stop 159 t18532 t18269))))))
(.left true 310859375000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t18536 t18264)
(.right true 193437500000000000000000000
(.stop 159 t18536 t18323)
(.stop 191 t18536 t18324)))
(.right true 163750000000000000000000000
(.stop 127 t18536 t18268)
(.stop 191 t18536 t18269)))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 372558593750000000000000000
(.stop 159 t18553 t18264)
(.stop 255 t18558 t18264))
(.left true 372558593750000000000000000
(.stop 255 t18553 t18265)
(.left false 937500000000000000000000000
(.stop 159 t18538 t18265)
(.stop 127 t18540 t18265))))
(.right true 163750000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t18553 t18268)
(.stop 255 t18558 t18268))
(.left true 372558593750000000000000000
(.stop 159 t18553 t18269)
(.left false 937500000000000000000000000
(.stop 127 t18538 t18269)
(.stop 127 t18540 t18269))))))))))
(.right false 343000000000000000000000000
(.left true 823437500000000000000000000
(.left false 875000000000000000000000000
(.right false 171500000000000000000000000
(.left true 614609375000000000000000000
(.right false 85750000000000000000000000
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.right false 42875000000000000000000000
(.left false 781250000000000000000000000
(.stop 127 t18559 t19030)
(.left true 482905273437500000000000000
(.stop 127 t18560 t19030)
(.stop 127 t18561 t19030)))
(.left false 781250000000000000000000000
(.stop 159 t18559 t19031)
(.left true 482905273437500000000000000
(.stop 127 t18560 t19031)
(.stop 127 t18561 t19031))))
(.right false 42875000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18622 t18918)
(.stop 95 t18622 t18919))
(.right true 193437500000000000000000000
(.stop 95 t18622 t18272)
(.stop 95 t18622 t18273))))
(.right true 163750000000000000000000000
(.right false 42875000000000000000000000
(.left false 781250000000000000000000000
(.stop 159 t19131 t19030)
(.left true 568334960937500000000000000
(.stop 127 t18565 t19030)
(.stop 127 t18567 t19030)))
(.left false 781250000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t18564 t19031)
(.stop 95 t18566 t19031))
(.left true 568334960937500000000000000
(.stop 127 t18565 t19031)
(.stop 127 t18567 t19031))))
(.right false 42875000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t19132 t18918)
(.stop 95 t19132 t18919))
(.right true 193437500000000000000000000
(.stop 95 t19132 t18272)
(.stop 95 t19132 t18273)))))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.right false 42875000000000000000000000
(.left false 843750000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t18568 t19030)
(.right false 21437500000000000000000000
(.stop 127 t18569 t19133)
(.stop 127 t18569 t19134)))
(.left true 482905273437500000000000000
(.stop 127 t18570 t19030)
(.right false 21437500000000000000000000
(.left true 503372802734375000000000000
(.stop 127 t18576 t19133)
(.stop 127 t18577 t19133))
(.stop 127 t18571 t19134))))
(.left false 843750000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t18568 t19031)
(.stop 159 t18569 t19031))
(.left true 482905273437500000000000000
(.stop 127 t18570 t19031)
(.right false 64312500000000000000000000
(.stop 127 t18571 t19135)
(.stop 127 t18571 t19136)))))
(.right false 42875000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t18625 t18918)
(.stop 95 t18625 t18919))
(.right true 193437500000000000000000000
(.stop 127 t18625 t18272)
(.stop 95 t18625 t18273))))
(.right true 163750000000000000000000000
(.right false 42875000000000000000000000
(.left false 843750000000000000000000000
(.left true 568334960937500000000000000
(.right false 21437500000000000000000000
(.stop 127 t18578 t19133)
(.stop 127 t18578 t19134))
(.stop 127 t18579 t19030))
(.left true 568334960937500000000000000
(.right false 21437500000000000000000000
(.left true 546087646484375000000000000
(.stop 159 t18596 t19133)
(.stop 159 t18597 t19133))
(.stop 159 t18586 t19134))
(.left true 591175537109375000000000000
(.right false 21437500000000000000000000
(.stop 127 t18587 t19133)
(.stop 127 t18587 t19134))
(.stop 127 t18588 t19030))))
(.left false 843750000000000000000000000
(.left true 568334960937500000000000000
(.stop 159 t18578 t19031)
(.stop 127 t18579 t19031))
(.left true 568334960937500000000000000
(.right false 64312500000000000000000000
(.stop 127 t18586 t19135)
(.stop 127 t18586 t19136))
(.right false 64312500000000000000000000
(.stop 127 t18595 t19135)
(.stop 127 t18595 t19136)))))
(.right false 42875000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t19137 t18918)
(.stop 95 t19137 t18919))
(.right true 193437500000000000000000000
(.stop 127 t19137 t18272)
(.stop 95 t19137 t18273))))))
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.right false 128625000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t18589 t18300)
(.left false 781250000000000000000000000
(.stop 127 t18563 t18300)
(.stop 127 t18561 t18300)))
(.left true 482905273437500000000000000
(.stop 127 t18589 t18301)
(.stop 159 t18590 t18301)))
(.right false 128625000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t18622 t18220)
(.stop 95 t18622 t18221))
(.stop 191 t18622 t18197)))
(.right true 163750000000000000000000000
(.right false 128625000000000000000000000
(.left true 568334960937500000000000000
(.left false 781250000000000000000000000
(.stop 127 t18564 t18300)
(.stop 127 t18565 t18300))
(.left false 781250000000000000000000000
(.stop 95 t18566 t18300)
(.stop 127 t18567 t18300)))
(.left true 568334960937500000000000000
(.stop 159 t18591 t18301)
(.stop 159 t18592 t18301)))
(.right false 128625000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t19132 t18220)
(.stop 95 t19132 t18221))
(.stop 159 t19132 t18197))))
(.right true 163750000000000000000000000
(.left true 524433593750000000000000000
(.right false 128625000000000000000000000
(.left false 843750000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t18568 t18300)
(.stop 127 t18569 t18300))
(.left true 482905273437500000000000000
(.stop 127 t18570 t18300)
(.stop 127 t18571 t18300)))
(.left false 843750000000000000000000000
(.stop 191 t19138 t18301)
(.stop 191 t19139 t18301)))
(.right false 128625000000000000000000000
(.left false 843750000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t18578 t18300)
(.stop 127 t18579 t18300))
(.left true 568334960937500000000000000
(.stop 127 t18586 t18300)
(.stop 127 t18595 t18300)))
(.left false 843750000000000000000000000
(.stop 191 t19140 t18301)
(.stop 191 t19141 t18301))))
(.left true 524433593750000000000000000
(.right false 128625000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t18625 t18220)
(.stop 95 t18625 t18221))
(.right true 193437500000000000000000000
(.stop 127 t18625 t18222)
(.stop 95 t18625 t18223)))
(.right false 128625000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t19137 t18220)
(.stop 95 t19137 t18221))
(.right true 193437500000000000000000000
(.stop 127 t19137 t18222)
(.stop 95 t19137 t18223)))))))
(.left false 812500000000000000000000000
(.right false 85750000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left false 781250000000000000000000000
(.stop 95 t18598 t18212)
(.left true 663256835937500000000000000
(.stop 95 t18602 t18212)
(.stop 95 t19142 t18212)))
(.stop 95 t18782 t18214))
(.stop 95 t18604 t18193))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.right false 128625000000000000000000000
(.left false 781250000000000000000000000
(.stop 95 t18598 t18300)
(.stop 127 t18599 t18300))
(.left true 663256835937500000000000000
(.stop 127 t18600 t18301)
(.stop 95 t18603 t18301)))
(.stop 95 t18782 t18835))
(.stop 127 t18604 t18194)))
(.right false 85750000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left false 843750000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t18605 t18212)
(.stop 95 t18606 t18212))
(.left true 663256835937500000000000000
(.right false 42875000000000000000000000
(.stop 127 t18607 t19030)
(.stop 127 t18607 t19031))
(.stop 95 t18608 t18212)))
(.stop 127 t19143 t18214))
(.right true 163750000000000000000000000
(.stop 95 t18609 t18212)
(.stop 63 t18609 t18214)))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.right false 128625000000000000000000000
(.left false 843750000000000000000000000
(.stop 127 t18628 t18300)
(.left true 663256835937500000000000000
(.stop 127 t18607 t18300)
(.stop 95 t18608 t18300)))
(.left false 843750000000000000000000000
(.stop 127 t18628 t18301)
(.stop 159 t18629 t18301)))
(.right false 128625000000000000000000000
(.stop 95 t19143 t18196)
(.stop 95 t19143 t18197)))
(.right true 163750000000000000000000000
(.stop 95 t18609 t18195)
(.stop 63 t18609 t18835))))))
(.left true 614609375000000000000000000
(.right false 257250000000000000000000000
(.left false 812500000000000000000000000
(.right false 214375000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t18589 t18224)
(.stop 159 t18590 t18224))
(.stop 159 t18622 t18201))
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 159 t18591 t18224)
(.stop 159 t18592 t18224))
(.stop 127 t19132 t18201)))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 255 t18622 t18225)
(.stop 159 t18622 t18202))
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 159 t18591 t18225)
(.stop 159 t18592 t18225))
(.stop 127 t19132 t18202))))
(.right false 214375000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t18612 t18224)
(.stop 159 t18613 t18224))
(.stop 191 t18625 t18201))
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 159 t18614 t18224)
(.stop 159 t18615 t18224))
(.stop 159 t19137 t18201)))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 255 t18625 t18225)
(.stop 159 t18625 t18202))
(.right true 163750000000000000000000000
(.stop 319 t19137 t18225)
(.stop 159 t19137 t18202)))))
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.right false 300125000000000000000000000
(.stop 255 t18622 t19020)
(.stop 255 t18622 t19021))
(.right false 300125000000000000000000000
(.stop 159 t18622 t18208)
(.stop 159 t18622 t18209)))
(.right true 163750000000000000000000000
(.right false 300125000000000000000000000
(.stop 255 t19132 t19020)
(.stop 255 t19132 t19021))
(.right false 300125000000000000000000000
(.stop 127 t19132 t18208)
(.stop 127 t19132 t18209))))
(.right true 163750000000000000000000000
(.left true 524433593750000000000000000
(.right false 300125000000000000000000000
(.stop 255 t18625 t19020)
(.stop 255 t18625 t19021))
(.right false 300125000000000000000000000
(.stop 255 t19137 t19020)
(.stop 255 t19137 t19021)))
(.left true 524433593750000000000000000
(.right false 300125000000000000000000000
(.stop 159 t18625 t18208)
(.stop 159 t18625 t18209))
(.right false 300125000000000000000000000
(.stop 159 t19137 t18208)
(.stop 127 t19137 t18209))))))
(.right false 257250000000000000000000000
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.right false 214375000000000000000000000
(.stop 191 t18782 t18224)
(.stop 191 t18782 t18225))
(.stop 127 t18782 t18199))
(.right true 163750000000000000000000000
(.stop 95 t18604 t18198)
(.stop 63 t18604 t18199)))
(.left true 714277343750000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.left false 843750000000000000000000000
(.stop 127 t18628 t18224)
(.stop 127 t18629 t18224))
(.stop 95 t19143 t18201))
(.right true 163750000000000000000000000
(.stop 255 t19143 t18225)
(.stop 95 t19143 t18202)))
(.right true 163750000000000000000000000
(.stop 127 t18609 t18198)
(.stop 95 t18609 t18199))))
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.right false 300125000000000000000000000
(.stop 191 t18782 t19020)
(.stop 191 t18782 t19021))
(.stop 127 t18782 t18206))
(.right true 163750000000000000000000000
(.stop 95 t18604 t18204)
(.stop 95 t18604 t18206)))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.right false 300125000000000000000000000
(.stop 255 t19143 t19020)
(.stop 255 t19143 t19021))
(.stop 159 t19143 t18206))
(.right true 163750000000000000000000000
(.stop 127 t18609 t18204)
(.stop 95 t18609 t18206)))))))
(.right false 171500000000000000000000000
(.left true 614609375000000000000000000
(.right false 85750000000000000000000000
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.right false 42875000000000000000000000
(.left false 906250000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t18632 t19030)
(.right false 21437500000000000000000000
(.left true 503372802734375000000000000
(.stop 127 t18638 t19133)
(.stop 127 t18697 t19133))
(.stop 159 t18633 t19134)))
(.left true 482905273437500000000000000
(.stop 127 t18634 t19030)
(.right false 21437500000000000000000000
(.left true 503372802734375000000000000
(.stop 127 t18636 t19133)
(.stop 127 t18637 t19133))
(.stop 159 t18635 t19134))))
(.left false 906250000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t18632 t19031)
(.right false 64312500000000000000000000
(.stop 127 t18633 t19135)
(.stop 127 t18633 t19136)))
(.left true 482905273437500000000000000
(.stop 127 t18634 t19031)
(.right false 64312500000000000000000000
(.stop 127 t18635 t19135)
(.stop 127 t18635 t19136)))))
(.right false 42875000000000000000000000
(.right true 193437500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t18742 t18918)
(.stop 127 t18696 t18918))
(.stop 95 t18748 t18919))
(.right true 193437500000000000000000000
(.stop 127 t18748 t18272)
(.stop 95 t18748 t18273))))
(.right true 163750000000000000000000000
(.right false 42875000000000000000000000
(.left false 906250000000000000000000000
(.left true 568334960937500000000000000
(.right false 21437500000000000000000000
(.left true 546087646484375000000000000
(.left false 890625000000000000000000000
(.stop 127 t18643 t19133)
(.stop 127 t18644 t19133))
(.left false 890625000000000000000000000
(.stop 127 t18645 t19133)
(.stop 127 t18646 t19133)))
(.left true 546087646484375000000000000
(.stop 127 t18746 t19134)
(.stop 159 t18747 t19134)))
(.left true 591175537109375000000000000
(.right false 21437500000000000000000000
(.left false 890625000000000000000000000
(.stop 127 t18652 t19133)
(.stop 127 t18653 t19133))
(.stop 159 t18655 t19134))
(.left false 890625000000000000000000000
(.stop 127 t18656 t19030)
(.stop 127 t18657 t19030))))
(.left true 568334960937500000000000000
(.right false 21437500000000000000000000
(.left true 546087646484375000000000000
(.left false 921875000000000000000000000
(.stop 127 t18658 t19133)
(.stop 127 t18659 t19133))
(.left false 921875000000000000000000000
(.stop 159 t18660 t19133)
(.stop 159 t18661 t19133)))
(.left true 546087646484375000000000000
(.stop 159 t18703 t19134)
(.stop 159 t18704 t19134)))
(.left true 591175537109375000000000000
(.right false 21437500000000000000000000
(.left false 921875000000000000000000000
(.stop 127 t18662 t19133)
(.stop 159 t18663 t19133))
(.stop 159 t18667 t19134))
(.left false 921875000000000000000000000
(.stop 159 t18664 t19030)
(.right false 21437500000000000000000000
(.stop 127 t18665 t19133)
(.stop 127 t18665 t19134))))))
(.left false 906250000000000000000000000
(.left true 568334960937500000000000000
(.right false 64312500000000000000000000
(.stop 159 t18647 t19135)
(.stop 127 t18647 t19136))
(.right false 64312500000000000000000000
(.stop 159 t18700 t19135)
(.stop 127 t18700 t19136)))
(.left true 568334960937500000000000000
(.right false 64312500000000000000000000
(.stop 159 t18666 t19135)
(.stop 127 t18666 t19136))
(.right false 64312500000000000000000000
(.stop 191 t18701 t19135)
(.stop 127 t18701 t19136)))))
(.right false 42875000000000000000000000
(.right true 193437500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t18745 t18918)
(.stop 95 t18702 t18918))
(.stop 95 t18751 t18919))
(.right true 193437500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t18745 t18272)
(.stop 95 t18702 t18272))
(.stop 95 t18751 t18273)))))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.right false 42875000000000000000000000
(.left false 968750000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t18669 t19030)
(.right false 21437500000000000000000000
(.left false 953125000000000000000000000
(.stop 127 t18673 t19133)
(.stop 127 t18674 t19133))
(.stop 127 t18670 t19134)))
(.left true 482905273437500000000000000
(.stop 127 t18671 t19030)
(.right false 21437500000000000000000000
(.stop 127 t18672 t19133)
(.stop 127 t18672 t19134))))
(.left false 968750000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t18669 t19031)
(.stop 127 t18670 t19031))
(.left true 482905273437500000000000000
(.stop 127 t18671 t19031)
(.stop 127 t18672 t19031))))
(.right false 42875000000000000000000000
(.right true 193437500000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t18706 t18918)
(.stop 127 t18705 t18918))
(.stop 95 t18754 t18919))
(.right true 193437500000000000000000000
(.stop 159 t18754 t18272)
(.stop 95 t18754 t18273))))
(.right true 163750000000000000000000000
(.right false 42875000000000000000000000
(.left false 968750000000000000000000000
(.left true 568334960937500000000000000
(.right false 21437500000000000000000000
(.left false 953125000000000000000000000
(.left true 546087646484375000000000000
(.stop 127 t18675 t19133)
(.stop 159 t18676 t19133))
(.left true 546087646484375000000000000
(.stop 127 t18677 t19133)
(.stop 127 t18678 t19133)))
(.left false 953125000000000000000000000
(.stop 159 t19144 t19134)
(.stop 127 t19145 t19134)))
(.left false 953125000000000000000000000
(.right false 21437500000000000000000000
(.left true 591175537109375000000000000
(.stop 159 t18679 t19133)
(.stop 127 t18680 t19133))
(.stop 159 t18684 t19134))
(.right false 21437500000000000000000000
(.left true 591175537109375000000000000
(.stop 127 t18681 t19133)
(.stop 127 t18682 t19133))
(.stop 127 t18685 t19134))))
(.left true 568334960937500000000000000
(.right false 21437500000000000000000000
(.left false 984375000000000000000000000
(.left true 546087646484375000000000000
(.stop 127 t18686 t19133)
(.stop 127 t18687 t19133))
(.stop 159 t18710 t19133))
(.left false 984375000000000000000000000
(.stop 127 t18797 t19134)
(.stop 127 t18710 t19134)))
(.left false 984375000000000000000000000
(.right false 21437500000000000000000000
(.left true 591175537109375000000000000
(.stop 127 t18690 t19133)
(.stop 127 t18691 t19133))
(.stop 127 t19146 t19134))
(.right false 21437500000000000000000000
(.stop 159 t18711 t19133)
(.stop 127 t18711 t19134)))))
(.left false 968750000000000000000000000
(.left true 568334960937500000000000000
(.right false 64312500000000000000000000
(.stop 159 t18683 t19135)
(.stop 127 t18683 t19136))
(.right false 64312500000000000000000000
(.stop 159 t18707 t19135)
(.stop 127 t18707 t19136)))
(.left true 568334960937500000000000000
(.right false 64312500000000000000000000
(.stop 127 t18694 t19135)
(.stop 127 t18694 t19136))
(.right false 64312500000000000000000000
(.stop 127 t18695 t19135)
(.stop 127 t18695 t19136)))))
(.right false 42875000000000000000000000
(.left false 968750000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t18708 t18918)
(.stop 95 t18708 t18919))
(.right true 193437500000000000000000000
(.stop 127 t18709 t18918)
(.stop 95 t18709 t18919)))
(.right true 193437500000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t18708 t18272)
(.stop 95 t18709 t18272))
(.stop 95 t18755 t18273))))))
(.left false 937500000000000000000000000
(.right true 163750000000000000000000000
(.left true 524433593750000000000000000
(.right false 128625000000000000000000000
(.left false 906250000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t18632 t18300)
(.stop 127 t18633 t18300))
(.left true 482905273437500000000000000
(.stop 127 t18634 t18300)
(.stop 127 t18635 t18300)))
(.left false 906250000000000000000000000
(.stop 159 t18742 t18301)
(.stop 159 t18696 t18301)))
(.right false 128625000000000000000000000
(.left false 906250000000000000000000000
(.left true 568334960937500000000000000
(.stop 159 t18647 t18300)
(.stop 159 t18700 t18300))
(.left true 568334960937500000000000000
(.stop 159 t18666 t18300)
(.stop 159 t18701 t18300)))
(.left false 906250000000000000000000000
(.stop 159 t18745 t18301)
(.stop 159 t18702 t18301))))
(.left true 524433593750000000000000000
(.right false 128625000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t18748 t18220)
(.stop 95 t18748 t18221))
(.right true 193437500000000000000000000
(.stop 127 t18748 t18222)
(.stop 127 t18748 t18223)))
(.right false 128625000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t18751 t18220)
(.stop 95 t18751 t18221))
(.right true 193437500000000000000000000
(.stop 127 t18751 t18222)
(.stop 95 t18751 t18223)))))
(.right true 163750000000000000000000000
(.left true 524433593750000000000000000
(.right false 128625000000000000000000000
(.left false 968750000000000000000000000
(.stop 191 t18706 t18300)
(.stop 127 t18705 t18300))
(.left false 968750000000000000000000000
(.stop 127 t18706 t18301)
(.stop 127 t18705 t18301)))
(.right false 128625000000000000000000000
(.left false 968750000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t18683 t18300)
(.stop 127 t18707 t18300))
(.left true 568334960937500000000000000
(.stop 127 t18694 t18300)
(.stop 127 t18695 t18300)))
(.left false 968750000000000000000000000
(.stop 159 t18708 t18301)
(.stop 127 t18709 t18301))))
(.left true 524433593750000000000000000
(.right false 128625000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t18754 t18220)
(.stop 95 t18754 t18221))
(.right true 193437500000000000000000000
(.stop 127 t18754 t18222)
(.stop 95 t18754 t18223)))
(.right false 128625000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t18755 t18220)
(.stop 95 t18755 t18221))
(.right true 193437500000000000000000000
(.stop 127 t18755 t18222)
(.stop 95 t18755 t18223)))))))
(.left false 937500000000000000000000000
(.right false 85750000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left false 906250000000000000000000000
(.left true 663256835937500000000000000
(.right false 42875000000000000000000000
(.stop 127 t18712 t19030)
(.stop 127 t18712 t19031))
(.stop 127 t18715 t18212))
(.left true 663256835937500000000000000
(.right false 42875000000000000000000000
(.left true 638636474609375000000000000
(.stop 127 t18716 t19030)
(.stop 127 t18717 t19030))
(.stop 127 t18721 t19031))
(.stop 127 t18720 t18212)))
(.left false 906250000000000000000000000
(.stop 95 t18758 t18214)
(.stop 127 t18759 t18214)))
(.right true 163750000000000000000000000
(.stop 159 t18722 t18212)
(.stop 95 t18722 t18214)))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.right false 128625000000000000000000000
(.left false 906250000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t18712 t18300)
(.stop 95 t18715 t18300))
(.left true 663256835937500000000000000
(.stop 127 t18721 t18300)
(.stop 95 t18720 t18300)))
(.left false 906250000000000000000000000
(.stop 159 t18758 t18301)
(.stop 159 t18759 t18301)))
(.right false 128625000000000000000000000
(.stop 95 t18798 t18196)
(.stop 95 t18798 t18197)))
(.right true 163750000000000000000000000
(.stop 191 t18722 t18195)
(.stop 95 t18722 t18835))))
(.right false 85750000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left false 968750000000000000000000000
(.left true 663256835937500000000000000
(.right false 42875000000000000000000000
(.left false 953125000000000000000000000
(.stop 159 t18725 t19030)
(.stop 159 t18726 t19030))
(.stop 127 t18735 t19031))
(.stop 159 t18731 t18212))
(.left true 663256835937500000000000000
(.right false 42875000000000000000000000
(.left false 984375000000000000000000000
(.stop 159 t18732 t19030)
(.stop 127 t18733 t19030))
(.stop 127 t18736 t19031))
(.right false 42875000000000000000000000
(.stop 127 t18734 t19030)
(.stop 95 t18734 t19031))))
(.left false 968750000000000000000000000
(.stop 159 t18760 t18214)
(.right false 42875000000000000000000000
(.stop 95 t18737 t18218)
(.stop 95 t18737 t18219))))
(.right true 163750000000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t18738 t18212)
(.stop 127 t18739 t18212))
(.stop 95 t18761 t18214)))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.right false 128625000000000000000000000
(.left false 968750000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t18735 t18300)
(.stop 95 t18731 t18300))
(.left true 663256835937500000000000000
(.stop 127 t18736 t18300)
(.stop 95 t18734 t18300)))
(.left false 968750000000000000000000000
(.stop 159 t18760 t18301)
(.stop 127 t18737 t18301)))
(.right false 128625000000000000000000000
(.stop 127 t18795 t18196)
(.stop 127 t18795 t18197)))
(.right true 163750000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t18738 t18195)
(.stop 127 t18739 t18195))
(.stop 95 t18761 t18835))))))
(.right false 257250000000000000000000000
(.left true 614609375000000000000000000
(.left false 937500000000000000000000000
(.right false 214375000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 255 t18748 t18224)
(.right true 193437500000000000000000000
(.stop 127 t18748 t18230)
(.stop 127 t18748 t18232)))
(.right true 163750000000000000000000000
(.left false 906250000000000000000000000
(.stop 159 t18745 t18224)
(.stop 159 t18702 t18224))
(.stop 255 t18751 t18201)))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 191 t18748 t18225)
(.stop 159 t18748 t18202))
(.right true 163750000000000000000000000
(.stop 319 t18751 t18225)
(.stop 159 t18751 t18202))))
(.right false 214375000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 159 t18754 t18224)
(.stop 159 t18754 t18201))
(.right true 163750000000000000000000000
(.left false 968750000000000000000000000
(.stop 159 t18708 t18224)
(.stop 127 t18709 t18224))
(.stop 159 t18755 t18201)))
(.right true 163750000000000000000000000
(.left true 524433593750000000000000000
(.stop 159 t18754 t18225)
(.stop 191 t18755 t18225))
(.left true 524433593750000000000000000
(.stop 159 t18754 t18202)
(.stop 127 t18755 t18202)))))
(.left false 937500000000000000000000000
(.left true 714277343750000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t18758 t18224)
(.stop 127 t18759 t18224))
(.stop 95 t18798 t18201))
(.right true 163750000000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t18758 t18225)
(.stop 127 t18759 t18225))
(.stop 127 t18798 t18202)))
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18722 t18224)
(.stop 95 t18722 t18201))
(.right true 163750000000000000000000000
(.stop 95 t18722 t18225)
(.stop 95 t18722 t18202))))
(.left true 714277343750000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t18760 t18224)
(.stop 127 t18737 t18224))
(.stop 127 t18795 t18201))
(.right true 163750000000000000000000000
(.stop 255 t18795 t18225)
(.stop 127 t18795 t18202)))
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t18761 t18224)
(.stop 95 t18761 t18201))
(.right true 163750000000000000000000000
(.stop 127 t18761 t18225)
(.stop 95 t18761 t18202))))))
(.left true 614609375000000000000000000
(.left false 937500000000000000000000000
(.right true 163750000000000000000000000
(.left true 524433593750000000000000000
(.right false 300125000000000000000000000
(.stop 159 t18748 t19020)
(.stop 159 t18748 t19021))
(.right false 300125000000000000000000000
(.stop 255 t18751 t19020)
(.stop 255 t18751 t19021)))
(.left true 524433593750000000000000000
(.right false 300125000000000000000000000
(.stop 159 t18748 t18208)
(.stop 159 t18748 t18209))
(.right false 300125000000000000000000000
(.stop 127 t18751 t18208)
(.stop 127 t18751 t18209))))
(.right true 163750000000000000000000000
(.left true 524433593750000000000000000
(.right false 300125000000000000000000000
(.stop 159 t18754 t19020)
(.stop 159 t18754 t19021))
(.right false 300125000000000000000000000
(.stop 191 t18755 t19020)
(.stop 191 t18755 t19021)))
(.left true 524433593750000000000000000
(.right false 300125000000000000000000000
(.stop 127 t18754 t18208)
(.stop 127 t18754 t18209))
(.right false 300125000000000000000000000
(.stop 127 t18755 t18208)
(.stop 127 t18755 t18209)))))
(.left false 937500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.right false 300125000000000000000000000
(.stop 255 t18798 t19020)
(.stop 255 t18798 t19021))
(.right false 300125000000000000000000000
(.stop 127 t18798 t18208)
(.stop 127 t18798 t18209)))
(.right true 163750000000000000000000000
(.stop 127 t18722 t18204)
(.stop 95 t18722 t18206)))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.right false 300125000000000000000000000
(.stop 191 t18795 t19020)
(.stop 159 t18795 t19021))
(.right false 300125000000000000000000000
(.stop 127 t18795 t18208)
(.stop 127 t18795 t18209)))
(.right true 163750000000000000000000000
(.stop 159 t18761 t18204)
(.stop 95 t18761 t18206))))))))
(.left false 875000000000000000000000000
(.left true 1070234375000000000000000000
(.right false 171500000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t18801 t18834)
(.left true 942089843750000000000000000
(.stop 95 t18805 t18834)
(.stop 47 t18806 t18834)))
(.right false 257250000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t18801 t18837)
(.left true 942089843750000000000000000
(.stop 63 t18805 t18837)
(.stop 47 t18806 t18837)))
(.left false 812500000000000000000000000
(.stop 95 t18801 t18840)
(.left true 942089843750000000000000000
(.stop 95 t18805 t18840)
(.stop 47 t18806 t18840)))))
(.right false 171500000000000000000000000
(.stop 47 t18807 t18834)
(.stop 47 t18807 t18873)))
(.left true 1070234375000000000000000000
(.right false 171500000000000000000000000
(.left false 937500000000000000000000000
(.left true 942089843750000000000000000
(.right false 85750000000000000000000000
(.stop 95 t18808 t18193)
(.stop 95 t18808 t18194))
(.stop 63 t18809 t18834))
(.left true 942089843750000000000000000
(.right false 85750000000000000000000000
(.stop 95 t18810 t18193)
(.stop 95 t18810 t18194))
(.stop 63 t18811 t18834)))
(.right false 257250000000000000000000000
(.left false 937500000000000000000000000
(.left true 942089843750000000000000000
(.stop 95 t18808 t18837)
(.stop 63 t18809 t18837))
(.left true 942089843750000000000000000
(.stop 95 t18810 t18837)
(.stop 63 t18811 t18837)))
(.left false 937500000000000000000000000
(.left true 942089843750000000000000000
(.stop 95 t18808 t18840)
(.stop 63 t18809 t18840))
(.left true 942089843750000000000000000
(.stop 95 t18810 t18840)
(.stop 63 t18811 t18840)))))
(.right false 171500000000000000000000000
(.left false 937500000000000000000000000
(.stop 47 t18812 t18834)
(.stop 47 t18813 t18834))
(.left false 937500000000000000000000000
(.stop 47 t18812 t18873)
(.stop 47 t18813 t18873))))))
(.left true 823437500000000000000000000
(.right false 514500000000000000000000000
(.left false 875000000000000000000000000
(.left true 614609375000000000000000000
(.right false 428750000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.left false 812500000000000000000000000
(.right false 385875000000000000000000000
(.stop 319 t18622 t19035)
(.stop 319 t18622 t19036))
(.right false 385875000000000000000000000
(.stop 255 t18625 t19035)
(.stop 255 t18625 t19036)))
(.left false 812500000000000000000000000
(.right true 193437500000000000000000000
(.stop 191 t18622 t18252)
(.stop 127 t18622 t18322))
(.right true 193437500000000000000000000
(.stop 191 t18625 t18252)
(.stop 127 t18625 t18322))))
(.left false 812500000000000000000000000
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.right false 385875000000000000000000000
(.stop 191 t18591 t19035)
(.stop 191 t18591 t19036))
(.stop 319 t18592 t18241))
(.right true 193437500000000000000000000
(.stop 159 t19132 t18252)
(.stop 95 t19132 t18322)))
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.right false 385875000000000000000000000
(.stop 191 t18614 t19035)
(.stop 191 t18614 t19036))
(.stop 319 t18615 t18241))
(.right true 193437500000000000000000000
(.stop 159 t19137 t18252)
(.stop 127 t19137 t18322)))))
(.left true 524433593750000000000000000
(.left false 812500000000000000000000000
(.right true 163750000000000000000000000
(.left true 482905273437500000000000000
(.stop 191 t18589 t18244)
(.stop 255 t18590 t18244))
(.right true 193437500000000000000000000
(.stop 191 t18622 t18250)
(.stop 127 t18622 t18251)))
(.right true 163750000000000000000000000
(.left true 482905273437500000000000000
(.stop 159 t18612 t18244)
(.stop 255 t18613 t18244))
(.right true 193437500000000000000000000
(.stop 159 t18625 t18250)
(.stop 127 t18625 t18251))))
(.left false 812500000000000000000000000
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 255 t18591 t18244)
(.stop 255 t18592 t18244))
(.right true 193437500000000000000000000
(.stop 159 t19132 t18250)
(.stop 127 t19132 t18251)))
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 255 t18614 t18244)
(.stop 255 t18615 t18244))
(.stop 255 t19137 t18245)))))
(.right false 428750000000000000000000000
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.stop 191 t18600 t18241)
(.stop 127 t18603 t18241))
(.stop 127 t18782 t18242))
(.stop 159 t18604 t18240))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.stop 255 t18630 t18241)
(.stop 159 t18631 t18241))
(.stop 127 t19143 t18242))
(.right true 163750000000000000000000000
(.stop 127 t18609 t18241)
(.stop 95 t18609 t18242))))
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.stop 191 t18600 t18244)
(.stop 127 t18603 t18244))
(.stop 127 t18782 t18245))
(.stop 159 t18604 t18243))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.stop 255 t18630 t18244)
(.stop 159 t18631 t18244))
(.stop 159 t19143 t18245))
(.right true 163750000000000000000000000
(.stop 127 t18609 t18244)
(.stop 95 t18609 t18245))))))
(.left true 614609375000000000000000000
(.right false 428750000000000000000000000
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.right false 385875000000000000000000000
(.stop 159 t18748 t19035)
(.stop 191 t18748 t19036))
(.right true 193437500000000000000000000
(.stop 159 t18748 t18252)
(.stop 127 t18748 t18322)))
(.right true 163750000000000000000000000
(.right false 385875000000000000000000000
(.stop 255 t18751 t19035)
(.stop 255 t18751 t19036))
(.right true 193437500000000000000000000
(.stop 127 t18751 t18252)
(.stop 127 t18751 t18322))))
(.right true 163750000000000000000000000
(.left true 524433593750000000000000000
(.stop 191 t18754 t18241)
(.right false 385875000000000000000000000
(.stop 191 t18755 t19035)
(.stop 191 t18755 t19036)))
(.left true 524433593750000000000000000
(.stop 191 t18754 t18242)
(.stop 191 t18755 t18242))))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.left false 937500000000000000000000000
(.stop 255 t18748 t18244)
(.stop 191 t18754 t18244))
(.left false 937500000000000000000000000
(.stop 255 t18748 t18245)
(.stop 159 t18754 t18245)))
(.left false 937500000000000000000000000
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 255 t18752 t18244)
(.stop 255 t18753 t18244))
(.stop 191 t18751 t18245))
(.right true 163750000000000000000000000
(.stop 319 t18755 t18244)
(.stop 159 t18755 t18245)))))
(.right false 428750000000000000000000000
(.left false 937500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.stop 255 t18762 t18241)
(.stop 159 t18763 t18241))
(.stop 159 t18798 t18242))
(.right true 163750000000000000000000000
(.stop 159 t18722 t18241)
(.stop 95 t18722 t18242)))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.stop 191 t18793 t18241)
(.stop 159 t18794 t18241))
(.stop 159 t18795 t18242))
(.right true 163750000000000000000000000
(.stop 159 t18761 t18241)
(.stop 95 t18761 t18242))))
(.left false 937500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.stop 191 t18762 t18244)
(.stop 159 t18763 t18244))
(.stop 159 t18798 t18245))
(.right true 163750000000000000000000000
(.stop 159 t18722 t18244)
(.stop 95 t18722 t18245)))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 255 t18795 t18244)
(.stop 127 t18795 t18245))
(.right true 163750000000000000000000000
(.stop 159 t18761 t18244)
(.stop 95 t18761 t18245)))))))
(.left false 875000000000000000000000000
(.left true 614609375000000000000000000
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.left false 812500000000000000000000000
(.right true 163750000000000000000000000
(.left true 482905273437500000000000000
(.stop 191 t18589 t18264)
(.stop 255 t18590 t18264))
(.right true 193437500000000000000000000
(.stop 191 t18622 t18323)
(.stop 127 t18622 t18324)))
(.right true 163750000000000000000000000
(.stop 359 t18625 t18264)
(.stop 319 t18625 t18265)))
(.left false 812500000000000000000000000
(.right true 163750000000000000000000000
(.left true 482905273437500000000000000
(.stop 255 t18589 t18268)
(.stop 255 t18590 t18268))
(.right true 193437500000000000000000000
(.stop 191 t18622 t18908)
(.stop 127 t18622 t18909)))
(.right true 163750000000000000000000000
(.stop 319 t18625 t18268)
(.stop 255 t18625 t18269))))
(.right false 600250000000000000000000000
(.left false 812500000000000000000000000
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 255 t18591 t18264)
(.stop 255 t18592 t18264))
(.stop 255 t19132 t18265))
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 255 t18614 t18264)
(.stop 255 t18615 t18264))
(.stop 191 t19137 t18265)))
(.left false 812500000000000000000000000
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 255 t18591 t18268)
(.stop 255 t18592 t18268))
(.stop 255 t19132 t18269))
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 255 t18614 t18268)
(.stop 255 t18615 t18268))
(.stop 191 t19137 t18269)))))
(.left true 714277343750000000000000000
(.left false 812500000000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.stop 191 t18600 t18264)
(.stop 127 t18603 t18264))
(.stop 127 t18782 t18265))
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.stop 191 t18600 t18268)
(.stop 159 t18603 t18268))
(.stop 159 t18782 t18269)))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.stop 191 t18630 t18264)
(.stop 159 t18631 t18264))
(.stop 159 t19143 t18265))
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.stop 191 t18630 t18268)
(.stop 159 t18631 t18268))
(.stop 159 t19143 t18269))))
(.left false 812500000000000000000000000
(.right false 600250000000000000000000000
(.stop 159 t18604 t18262)
(.stop 159 t18604 t18263))
(.right false 600250000000000000000000000
(.stop 191 t18609 t18262)
(.stop 191 t18609 t18263)))))
(.left true 614609375000000000000000000
(.right false 600250000000000000000000000
(.left true 524433593750000000000000000
(.left false 937500000000000000000000000
(.right true 163750000000000000000000000
(.stop 255 t18748 t18264)
(.stop 191 t18748 t18265))
(.right true 163750000000000000000000000
(.stop 191 t18754 t18264)
(.stop 159 t18754 t18265)))
(.left false 937500000000000000000000000
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 255 t18752 t18264)
(.stop 255 t18753 t18264))
(.stop 191 t18751 t18265))
(.right true 163750000000000000000000000
(.stop 255 t18755 t18264)
(.stop 159 t18755 t18265))))
(.left true 524433593750000000000000000
(.left false 937500000000000000000000000
(.right true 163750000000000000000000000
(.stop 255 t18748 t18268)
(.stop 191 t18748 t18269))
(.right true 163750000000000000000000000
(.stop 191 t18754 t18268)
(.stop 159 t18754 t18269)))
(.left false 937500000000000000000000000
(.right true 163750000000000000000000000
(.stop 319 t18751 t18268)
(.stop 191 t18751 t18269))
(.right true 163750000000000000000000000
(.stop 255 t18755 t18268)
(.stop 159 t18755 t18269)))))
(.left false 937500000000000000000000000
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 319 t18798 t18264)
(.stop 159 t18798 t18265))
(.right true 163750000000000000000000000
(.stop 255 t18798 t18268)
(.stop 159 t18798 t18269)))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 159 t18722 t18264)
(.stop 95 t18722 t18265))
(.stop 255 t18722 t18263)))
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 255 t18795 t18264)
(.stop 127 t18795 t18265))
(.right true 163750000000000000000000000
(.stop 255 t18795 t18268)
(.stop 127 t18795 t18269)))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 159 t18761 t18264)
(.stop 95 t18761 t18265))
(.right true 163750000000000000000000000
(.stop 159 t18761 t18268)
(.stop 95 t18761 t18269))))))))
(.left false 875000000000000000000000000
(.right false 514500000000000000000000000
(.left true 1070234375000000000000000000
(.left false 812500000000000000000000000
(.left true 942089843750000000000000000
(.stop 95 t18803 t18875)
(.stop 47 t18804 t18875))
(.right false 428750000000000000000000000
(.stop 159 t18802 t18240)
(.stop 159 t18802 t18243)))
(.stop 63 t18807 t18875))
(.left true 1070234375000000000000000000
(.left false 812500000000000000000000000
(.left true 942089843750000000000000000
(.stop 95 t18803 t18876)
(.stop 47 t18804 t18876))
(.left true 942089843750000000000000000
(.stop 95 t18805 t18876)
(.stop 63 t18806 t18876)))
(.stop 63 t18807 t18876)))
(.right false 514500000000000000000000000
(.left true 1070234375000000000000000000
(.left false 937500000000000000000000000
(.right false 428750000000000000000000000
(.left true 942089843750000000000000000
(.stop 95 t18808 t18240)
(.stop 63 t18809 t18240))
(.left true 942089843750000000000000000
(.stop 95 t18808 t18243)
(.stop 63 t18809 t18243)))
(.right false 428750000000000000000000000
(.left true 942089843750000000000000000
(.stop 95 t18810 t18240)
(.stop 63 t18811 t18240))
(.left true 942089843750000000000000000
(.stop 95 t18810 t18243)
(.stop 63 t18811 t18243))))
(.left false 937500000000000000000000000
(.stop 47 t18812 t18875)
(.stop 47 t18813 t18875)))
(.left true 1070234375000000000000000000
(.left false 937500000000000000000000000
(.left true 942089843750000000000000000
(.stop 127 t18808 t18876)
(.stop 63 t18809 t18876))
(.left true 942089843750000000000000000
(.stop 191 t18810 t18876)
(.stop 63 t18811 t18876)))
(.stop 127 t19147 t18876))))))))
(.left false 750000000000000000000000000
(.left true 2873750000000000000000000000
(.left true 2038437500000000000000000000
(.left false 625000000000000000000000000
(.right false 343000000000000000000000000
(.stop 31 t18814 t18874)
(.stop 31 t18814 t18877))
(.right false 343000000000000000000000000
(.stop 47 t18815 t18874)
(.stop 47 t18815 t18877)))
(.left false 625000000000000000000000000
(.stop 23 t18816 t18915)
(.stop 23 t18817 t18915)))
(.left true 3860937500000000000000000000
(.left false 625000000000000000000000000
(.stop 15 t18818 t18915)
(.stop 15 t18819 t18915))
(.left false 625000000000000000000000000
(.stop 15 t18820 t18915)
(.stop 15 t18821 t18915))))
(.left true 2873750000000000000000000000
(.left false 875000000000000000000000000
(.left true 2038437500000000000000000000
(.right false 343000000000000000000000000
(.left true 1677734375000000000000000000
(.stop 31 t18822 t18874)
(.stop 23 t18823 t18874))
(.left true 1677734375000000000000000000
(.stop 31 t18822 t18877)
(.stop 23 t18823 t18877)))
(.stop 31 t18824 t18915))
(.left true 2038437500000000000000000000
(.right false 343000000000000000000000000
(.left true 1677734375000000000000000000
(.stop 47 t18825 t18874)
(.stop 31 t18826 t18874))
(.left true 1677734375000000000000000000
(.stop 47 t18825 t18877)
(.stop 31 t18826 t18877)))
(.left true 2437109375000000000000000000
(.stop 23 t18827 t18915)
(.stop 23 t18828 t18915))))
(.left false 875000000000000000000000000
(.left true 3860937500000000000000000000
(.stop 23 t18829 t18915)
(.stop 15 t18830 t18915))
(.left true 3860937500000000000000000000
(.left true 3348359375000000000000000000
(.stop 15 t19148 t18915)
(.stop 15 t19149 t18915))
(.left true 4411484375000000000000000000
(.stop 11 t18832 t18915)
(.stop 11 t18833 t18915))))))))

theorem tree00_ok : Route.test 92 359 62520131546532 tree00 x0 y0 = true := by
  decide +kernel

theorem proved (h : row ∈ pairs) : Packed.Proved (valid_wide row.band) (valid_narrow row.band)
    (pairForm row h) 92 359 row.intermediate := by
  intro i j hi hj
  cases i <;> cases j
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y0_ok tree00_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y1_ok tree01_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y0_ok tree10_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y1_ok tree11_ok

end Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R036
