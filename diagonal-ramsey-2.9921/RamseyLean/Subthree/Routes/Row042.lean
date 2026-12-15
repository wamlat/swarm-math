import Subthree.CheckedTree
import Subthree.Sides.Part276
import Subthree.Sides.Part277
import Subthree.Sides.Part278
import Subthree.Sides.Part279
import Subthree.Sides.Part280
import Subthree.Sides.Part281
import Subthree.Sides.Part282
import Subthree.Sides.Part283

/-! All 3269 leaves for one intermediate bound. -/
noncomputable section
namespace Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R042
open Curve Tables Kernel

set_option maxHeartbeats 1500000000
set_option maxRecDepth 100000

def row : PairRow := ⟨.b3,12,10,-3,87100206,61291327202431⟩
theorem member : row ∈ pairs := by decide +kernel
def gx : Grid := ⟨240,92,0,30⟩
def gy : Grid := ⟨200,92,0,0⟩

lemma gx_ok (h : row ∈ pairs) : gx.Matches (pairForm row h) 92 false := by
  norm_num [Grid.Matches,Grid.param,Grid.offset,gx,pairForm,row,PairRow.s,PairRow.t,PairRow.z]

def x0 : Box := ⟨0,235000000000000000000000000,0,5000000000000000000000000000,0,1000000000000000000000000000,false⟩
lemma x0_ok : x0.Matches ((valid_wide row.band).initial false) := by
  constructor <;> norm_num [x0,Cells.Valid.initial,wide,row,Band.L,val,D]

def x1 : Box := ⟨235000000000000000000000000,0,0,235000000000000000000000000,0,1000000000000000000000000000,true⟩
lemma x1_ok : x1.Matches ((valid_wide row.band).initial true) := by
  constructor <;> norm_num [x1,Cells.Valid.initial,wide,row,Band.L,val,D]

lemma gy_ok (h : row ∈ pairs) : gy.Matches (pairForm row h) 92 true := by
  norm_num [Grid.Matches,Grid.param,Grid.offset,gy,pairForm,row,PairRow.s,PairRow.t,PairRow.z]

def y0 : Box := ⟨0,235000000000000000000000000,0,285000000000000000000000000,0,755000000000000000000000000,false⟩
lemma y0_ok : y0.Matches ((valid_narrow row.band).initial false) := by
  constructor <;> norm_num [y0,Cells.Valid.initial,narrow,row,Band.L,Band.U,Band.cap,val,D]

def y1 : Box := ⟨235000000000000000000000000,0,0,235000000000000000000000000,0,755000000000000000000000000,true⟩
lemma y1_ok : y1.Matches ((valid_narrow row.band).initial true) := by
  constructor <;> norm_num [y1,Cells.Valid.initial,narrow,row,Band.L,Band.U,Band.cap,val,D]

def t21160 : Card gx false := ⟨Group276.side21160,Group276.side21160_sound⟩
def t21161 : Card gy true := ⟨Group276.side21161,Group276.side21161_sound⟩
def t21162 : Card gx false := ⟨Group276.side21162,Group276.side21162_sound⟩
def t21163 : Card gy true := ⟨Group276.side21163,Group276.side21163_sound⟩
def t21164 : Card gx false := ⟨Group276.side21164,Group276.side21164_sound⟩
def t21165 : Card gx false := ⟨Group276.side21165,Group276.side21165_sound⟩
def t21166 : Card gx false := ⟨Group276.side21166,Group276.side21166_sound⟩
def t21167 : Card gy true := ⟨Group276.side21167,Group276.side21167_sound⟩
def t21168 : Card gy true := ⟨Group276.side21168,Group276.side21168_sound⟩
def t21169 : Card gx false := ⟨Group276.side21169,Group276.side21169_sound⟩
def t21170 : Card gx false := ⟨Group276.side21170,Group276.side21170_sound⟩
def t21171 : Card gy true := ⟨Group276.side21171,Group276.side21171_sound⟩
def t21172 : Card gy true := ⟨Group276.side21172,Group276.side21172_sound⟩
def t21173 : Card gy true := ⟨Group276.side21173,Group276.side21173_sound⟩
def t21174 : Card gy true := ⟨Group276.side21174,Group276.side21174_sound⟩
def t21175 : Card gy true := ⟨Group276.side21175,Group276.side21175_sound⟩
def t21176 : Card gy true := ⟨Group276.side21176,Group276.side21176_sound⟩
def t21177 : Card gy true := ⟨Group276.side21177,Group276.side21177_sound⟩
def t21178 : Card gx false := ⟨Group276.side21178,Group276.side21178_sound⟩
def t21179 : Card gx false := ⟨Group276.side21179,Group276.side21179_sound⟩
def t21180 : Card gy true := ⟨Group276.side21180,Group276.side21180_sound⟩
def t21181 : Card gy true := ⟨Group276.side21181,Group276.side21181_sound⟩
def t21182 : Card gx false := ⟨Group276.side21182,Group276.side21182_sound⟩
def t21183 : Card gx false := ⟨Group276.side21183,Group276.side21183_sound⟩
def t21184 : Card gx false := ⟨Group276.side21184,Group276.side21184_sound⟩
def t21185 : Card gx false := ⟨Group276.side21185,Group276.side21185_sound⟩
def t21186 : Card gx false := ⟨Group276.side21186,Group276.side21186_sound⟩
def t21187 : Card gx false := ⟨Group276.side21187,Group276.side21187_sound⟩
def t21188 : Card gx false := ⟨Group276.side21188,Group276.side21188_sound⟩
def t21189 : Card gx false := ⟨Group276.side21189,Group276.side21189_sound⟩
def t21190 : Card gx false := ⟨Group276.side21190,Group276.side21190_sound⟩
def t21191 : Card gx false := ⟨Group276.side21191,Group276.side21191_sound⟩
def t21192 : Card gx false := ⟨Group276.side21192,Group276.side21192_sound⟩
def t21193 : Card gx false := ⟨Group276.side21193,Group276.side21193_sound⟩
def t21194 : Card gy true := ⟨Group276.side21194,Group276.side21194_sound⟩
def t21195 : Card gy true := ⟨Group276.side21195,Group276.side21195_sound⟩
def t21196 : Card gx false := ⟨Group276.side21196,Group276.side21196_sound⟩
def t21197 : Card gx false := ⟨Group276.side21197,Group276.side21197_sound⟩
def t21198 : Card gy true := ⟨Group276.side21198,Group276.side21198_sound⟩
def t21199 : Card gy true := ⟨Group276.side21199,Group276.side21199_sound⟩
def t21200 : Card gx false := ⟨Group276.side21200,Group276.side21200_sound⟩
def t21201 : Card gx false := ⟨Group276.side21201,Group276.side21201_sound⟩
def t21202 : Card gx false := ⟨Group276.side21202,Group276.side21202_sound⟩
def t21203 : Card gx false := ⟨Group276.side21203,Group276.side21203_sound⟩
def t21204 : Card gx false := ⟨Group276.side21204,Group276.side21204_sound⟩
def t21205 : Card gx false := ⟨Group276.side21205,Group276.side21205_sound⟩
def t21206 : Card gx false := ⟨Group276.side21206,Group276.side21206_sound⟩
def t21207 : Card gy true := ⟨Group276.side21207,Group276.side21207_sound⟩
def t21208 : Card gy true := ⟨Group276.side21208,Group276.side21208_sound⟩
def t21209 : Card gx false := ⟨Group276.side21209,Group276.side21209_sound⟩
def t21210 : Card gx false := ⟨Group276.side21210,Group276.side21210_sound⟩
def t21211 : Card gx false := ⟨Group276.side21211,Group276.side21211_sound⟩
def t21212 : Card gx false := ⟨Group276.side21212,Group276.side21212_sound⟩
def t21213 : Card gy true := ⟨Group276.side21213,Group276.side21213_sound⟩
def t21214 : Card gy true := ⟨Group276.side21214,Group276.side21214_sound⟩
def t21215 : Card gy true := ⟨Group276.side21215,Group276.side21215_sound⟩
def t21216 : Card gy true := ⟨Group276.side21216,Group276.side21216_sound⟩
def t21217 : Card gy true := ⟨Group276.side21217,Group276.side21217_sound⟩
def t21218 : Card gy true := ⟨Group276.side21218,Group276.side21218_sound⟩
def t21219 : Card gy true := ⟨Group277.side21219,Group277.side21219_sound⟩
def t21220 : Card gy true := ⟨Group277.side21220,Group277.side21220_sound⟩
def t21221 : Card gy true := ⟨Group277.side21221,Group277.side21221_sound⟩
def t21222 : Card gx false := ⟨Group277.side21222,Group277.side21222_sound⟩
def t21223 : Card gx false := ⟨Group277.side21223,Group277.side21223_sound⟩
def t21224 : Card gx false := ⟨Group277.side21224,Group277.side21224_sound⟩
def t21225 : Card gy true := ⟨Group277.side21225,Group277.side21225_sound⟩
def t21226 : Card gx false := ⟨Group277.side21226,Group277.side21226_sound⟩
def t21227 : Card gx false := ⟨Group277.side21227,Group277.side21227_sound⟩
def t21228 : Card gx false := ⟨Group277.side21228,Group277.side21228_sound⟩
def t21229 : Card gx false := ⟨Group277.side21229,Group277.side21229_sound⟩
def t21230 : Card gx false := ⟨Group277.side21230,Group277.side21230_sound⟩
def t21231 : Card gy true := ⟨Group277.side21231,Group277.side21231_sound⟩
def t21232 : Card gy true := ⟨Group277.side21232,Group277.side21232_sound⟩
def t21233 : Card gx false := ⟨Group277.side21233,Group277.side21233_sound⟩
def t21234 : Card gx false := ⟨Group277.side21234,Group277.side21234_sound⟩
def t21235 : Card gx false := ⟨Group277.side21235,Group277.side21235_sound⟩
def t21236 : Card gx false := ⟨Group277.side21236,Group277.side21236_sound⟩
def t21237 : Card gx false := ⟨Group277.side21237,Group277.side21237_sound⟩
def t21238 : Card gx false := ⟨Group277.side21238,Group277.side21238_sound⟩
def t21239 : Card gx false := ⟨Group277.side21239,Group277.side21239_sound⟩
def t21240 : Card gx false := ⟨Group277.side21240,Group277.side21240_sound⟩
def t21241 : Card gx false := ⟨Group277.side21241,Group277.side21241_sound⟩
def t21242 : Card gx false := ⟨Group277.side21242,Group277.side21242_sound⟩
def t21243 : Card gx false := ⟨Group277.side21243,Group277.side21243_sound⟩
def t21244 : Card gx false := ⟨Group277.side21244,Group277.side21244_sound⟩
def t21245 : Card gx false := ⟨Group277.side21245,Group277.side21245_sound⟩
def t21246 : Card gx false := ⟨Group277.side21246,Group277.side21246_sound⟩
def t21247 : Card gx false := ⟨Group277.side21247,Group277.side21247_sound⟩
def t21248 : Card gx false := ⟨Group277.side21248,Group277.side21248_sound⟩
def t21249 : Card gx false := ⟨Group277.side21249,Group277.side21249_sound⟩
def t21250 : Card gx false := ⟨Group277.side21250,Group277.side21250_sound⟩
def t21251 : Card gx false := ⟨Group277.side21251,Group277.side21251_sound⟩
def t21252 : Card gx false := ⟨Group277.side21252,Group277.side21252_sound⟩
def t21253 : Card gy true := ⟨Group277.side21253,Group277.side21253_sound⟩
def t21254 : Card gx false := ⟨Group277.side21254,Group277.side21254_sound⟩
def t21255 : Card gy true := ⟨Group277.side21255,Group277.side21255_sound⟩
def t21256 : Card gy true := ⟨Group277.side21256,Group277.side21256_sound⟩
def t21257 : Card gx false := ⟨Group277.side21257,Group277.side21257_sound⟩
def t21258 : Card gx false := ⟨Group277.side21258,Group277.side21258_sound⟩
def t21259 : Card gx false := ⟨Group277.side21259,Group277.side21259_sound⟩
def t21260 : Card gx false := ⟨Group277.side21260,Group277.side21260_sound⟩
def t21261 : Card gx false := ⟨Group277.side21261,Group277.side21261_sound⟩
def t21262 : Card gx false := ⟨Group277.side21262,Group277.side21262_sound⟩
def t21263 : Card gx false := ⟨Group277.side21263,Group277.side21263_sound⟩
def t21264 : Card gx false := ⟨Group277.side21264,Group277.side21264_sound⟩
def t21265 : Card gx false := ⟨Group277.side21265,Group277.side21265_sound⟩
def t21266 : Card gx false := ⟨Group277.side21266,Group277.side21266_sound⟩
def t21267 : Card gx false := ⟨Group277.side21267,Group277.side21267_sound⟩
def t21268 : Card gx false := ⟨Group277.side21268,Group277.side21268_sound⟩
def t21269 : Card gy true := ⟨Group277.side21269,Group277.side21269_sound⟩
def t21270 : Card gy true := ⟨Group277.side21270,Group277.side21270_sound⟩
def t21271 : Card gy true := ⟨Group277.side21271,Group277.side21271_sound⟩
def t21272 : Card gy true := ⟨Group277.side21272,Group277.side21272_sound⟩
def t21273 : Card gx false := ⟨Group277.side21273,Group277.side21273_sound⟩
def t21274 : Card gx false := ⟨Group277.side21274,Group277.side21274_sound⟩
def t21275 : Card gx false := ⟨Group277.side21275,Group277.side21275_sound⟩
def t21276 : Card gx false := ⟨Group277.side21276,Group277.side21276_sound⟩
def t21277 : Card gx false := ⟨Group277.side21277,Group277.side21277_sound⟩
def t21278 : Card gx false := ⟨Group277.side21278,Group277.side21278_sound⟩
def t21279 : Card gx false := ⟨Group277.side21279,Group277.side21279_sound⟩
def t21280 : Card gx false := ⟨Group277.side21280,Group277.side21280_sound⟩
def t21281 : Card gx false := ⟨Group277.side21281,Group277.side21281_sound⟩
def t21282 : Card gx false := ⟨Group277.side21282,Group277.side21282_sound⟩
def t21283 : Card gx false := ⟨Group277.side21283,Group277.side21283_sound⟩
def t21284 : Card gx false := ⟨Group277.side21284,Group277.side21284_sound⟩
def t21285 : Card gx false := ⟨Group277.side21285,Group277.side21285_sound⟩
def t21286 : Card gx false := ⟨Group277.side21286,Group277.side21286_sound⟩
def t21287 : Card gx false := ⟨Group277.side21287,Group277.side21287_sound⟩
def t21288 : Card gx false := ⟨Group277.side21288,Group277.side21288_sound⟩
def t21289 : Card gx false := ⟨Group277.side21289,Group277.side21289_sound⟩
def t21290 : Card gx false := ⟨Group277.side21290,Group277.side21290_sound⟩
def t21291 : Card gx false := ⟨Group277.side21291,Group277.side21291_sound⟩
def t21292 : Card gx false := ⟨Group277.side21292,Group277.side21292_sound⟩
def t21293 : Card gx false := ⟨Group277.side21293,Group277.side21293_sound⟩
def t21294 : Card gx false := ⟨Group277.side21294,Group277.side21294_sound⟩
def t21295 : Card gx false := ⟨Group277.side21295,Group277.side21295_sound⟩
def t21296 : Card gx false := ⟨Group277.side21296,Group277.side21296_sound⟩
def t21297 : Card gx false := ⟨Group277.side21297,Group277.side21297_sound⟩
def t21298 : Card gx false := ⟨Group277.side21298,Group277.side21298_sound⟩
def t21299 : Card gx false := ⟨Group277.side21299,Group277.side21299_sound⟩
def t21300 : Card gx false := ⟨Group277.side21300,Group277.side21300_sound⟩
def t21301 : Card gx false := ⟨Group277.side21301,Group277.side21301_sound⟩
def t21302 : Card gy true := ⟨Group277.side21302,Group277.side21302_sound⟩
def t21303 : Card gy true := ⟨Group277.side21303,Group277.side21303_sound⟩
def t21304 : Card gy true := ⟨Group277.side21304,Group277.side21304_sound⟩
def t21305 : Card gy true := ⟨Group277.side21305,Group277.side21305_sound⟩
def t21306 : Card gx false := ⟨Group277.side21306,Group277.side21306_sound⟩
def t21307 : Card gx false := ⟨Group277.side21307,Group277.side21307_sound⟩
def t21308 : Card gx false := ⟨Group277.side21308,Group277.side21308_sound⟩
def t21309 : Card gx false := ⟨Group277.side21309,Group277.side21309_sound⟩
def t21310 : Card gy true := ⟨Group277.side21310,Group277.side21310_sound⟩
def t21311 : Card gy true := ⟨Group277.side21311,Group277.side21311_sound⟩
def t21312 : Card gx false := ⟨Group277.side21312,Group277.side21312_sound⟩
def t21313 : Card gx false := ⟨Group277.side21313,Group277.side21313_sound⟩
def t21314 : Card gy true := ⟨Group278.side21314,Group278.side21314_sound⟩
def t21315 : Card gy true := ⟨Group278.side21315,Group278.side21315_sound⟩
def t21316 : Card gx false := ⟨Group278.side21316,Group278.side21316_sound⟩
def t21317 : Card gx false := ⟨Group278.side21317,Group278.side21317_sound⟩
def t21318 : Card gy true := ⟨Group278.side21318,Group278.side21318_sound⟩
def t21319 : Card gy true := ⟨Group278.side21319,Group278.side21319_sound⟩
def t21320 : Card gx false := ⟨Group278.side21320,Group278.side21320_sound⟩
def t21321 : Card gx false := ⟨Group278.side21321,Group278.side21321_sound⟩
def t21322 : Card gx false := ⟨Group278.side21322,Group278.side21322_sound⟩
def t21323 : Card gx false := ⟨Group278.side21323,Group278.side21323_sound⟩
def t21324 : Card gx false := ⟨Group278.side21324,Group278.side21324_sound⟩
def t21325 : Card gx false := ⟨Group278.side21325,Group278.side21325_sound⟩
def t21326 : Card gx false := ⟨Group278.side21326,Group278.side21326_sound⟩
def t21327 : Card gx false := ⟨Group278.side21327,Group278.side21327_sound⟩
def t21328 : Card gx false := ⟨Group278.side21328,Group278.side21328_sound⟩
def t21329 : Card gx false := ⟨Group278.side21329,Group278.side21329_sound⟩
def t21330 : Card gx false := ⟨Group278.side21330,Group278.side21330_sound⟩
def t21331 : Card gx false := ⟨Group278.side21331,Group278.side21331_sound⟩
def t21332 : Card gx false := ⟨Group278.side21332,Group278.side21332_sound⟩
def t21333 : Card gx false := ⟨Group278.side21333,Group278.side21333_sound⟩
def t21334 : Card gx false := ⟨Group278.side21334,Group278.side21334_sound⟩
def t21335 : Card gx false := ⟨Group278.side21335,Group278.side21335_sound⟩
def t21336 : Card gx false := ⟨Group278.side21336,Group278.side21336_sound⟩
def t21337 : Card gx false := ⟨Group278.side21337,Group278.side21337_sound⟩
def t21338 : Card gx false := ⟨Group278.side21338,Group278.side21338_sound⟩
def t21339 : Card gx false := ⟨Group278.side21339,Group278.side21339_sound⟩
def t21340 : Card gx false := ⟨Group278.side21340,Group278.side21340_sound⟩
def t21341 : Card gx false := ⟨Group278.side21341,Group278.side21341_sound⟩
def t21342 : Card gx false := ⟨Group278.side21342,Group278.side21342_sound⟩
def t21343 : Card gx false := ⟨Group278.side21343,Group278.side21343_sound⟩
def t21344 : Card gx false := ⟨Group278.side21344,Group278.side21344_sound⟩
def t21345 : Card gx false := ⟨Group278.side21345,Group278.side21345_sound⟩
def t21346 : Card gx false := ⟨Group278.side21346,Group278.side21346_sound⟩
def t21347 : Card gx false := ⟨Group278.side21347,Group278.side21347_sound⟩
def t21348 : Card gx false := ⟨Group278.side21348,Group278.side21348_sound⟩
def t21349 : Card gx false := ⟨Group278.side21349,Group278.side21349_sound⟩
def t21350 : Card gx false := ⟨Group278.side21350,Group278.side21350_sound⟩
def t21351 : Card gx false := ⟨Group278.side21351,Group278.side21351_sound⟩
def t21352 : Card gx false := ⟨Group278.side21352,Group278.side21352_sound⟩
def t21353 : Card gx false := ⟨Group278.side21353,Group278.side21353_sound⟩
def t21354 : Card gx false := ⟨Group278.side21354,Group278.side21354_sound⟩
def t21355 : Card gy true := ⟨Group278.side21355,Group278.side21355_sound⟩
def t21356 : Card gx false := ⟨Group278.side21356,Group278.side21356_sound⟩
def t21357 : Card gx false := ⟨Group278.side21357,Group278.side21357_sound⟩
def t21358 : Card gx false := ⟨Group278.side21358,Group278.side21358_sound⟩
def t21359 : Card gx false := ⟨Group278.side21359,Group278.side21359_sound⟩
def t21360 : Card gx false := ⟨Group278.side21360,Group278.side21360_sound⟩
def t21361 : Card gx false := ⟨Group278.side21361,Group278.side21361_sound⟩
def t21362 : Card gy true := ⟨Group278.side21362,Group278.side21362_sound⟩
def t21363 : Card gx false := ⟨Group278.side21363,Group278.side21363_sound⟩
def t21364 : Card gx false := ⟨Group278.side21364,Group278.side21364_sound⟩
def t21365 : Card gy true := ⟨Group278.side21365,Group278.side21365_sound⟩
def t21366 : Card gx false := ⟨Group278.side21366,Group278.side21366_sound⟩
def t21367 : Card gx false := ⟨Group278.side21367,Group278.side21367_sound⟩
def t21368 : Card gx false := ⟨Group278.side21368,Group278.side21368_sound⟩
def t21369 : Card gx false := ⟨Group278.side21369,Group278.side21369_sound⟩
def t21370 : Card gx false := ⟨Group278.side21370,Group278.side21370_sound⟩
def t21371 : Card gx false := ⟨Group278.side21371,Group278.side21371_sound⟩
def t21372 : Card gx false := ⟨Group278.side21372,Group278.side21372_sound⟩
def t21373 : Card gx false := ⟨Group278.side21373,Group278.side21373_sound⟩
def t21374 : Card gx false := ⟨Group278.side21374,Group278.side21374_sound⟩
def t21375 : Card gy true := ⟨Group278.side21375,Group278.side21375_sound⟩
def t21376 : Card gy true := ⟨Group278.side21376,Group278.side21376_sound⟩
def t21377 : Card gx false := ⟨Group278.side21377,Group278.side21377_sound⟩
def t21378 : Card gx false := ⟨Group278.side21378,Group278.side21378_sound⟩
def t21379 : Card gx false := ⟨Group278.side21379,Group278.side21379_sound⟩
def t21380 : Card gx false := ⟨Group278.side21380,Group278.side21380_sound⟩
def t21381 : Card gx false := ⟨Group278.side21381,Group278.side21381_sound⟩
def t21382 : Card gx false := ⟨Group278.side21382,Group278.side21382_sound⟩
def t21383 : Card gx false := ⟨Group278.side21383,Group278.side21383_sound⟩
def t21384 : Card gx false := ⟨Group278.side21384,Group278.side21384_sound⟩
def t21385 : Card gx false := ⟨Group278.side21385,Group278.side21385_sound⟩
def t21386 : Card gy true := ⟨Group278.side21386,Group278.side21386_sound⟩
def t21387 : Card gy true := ⟨Group278.side21387,Group278.side21387_sound⟩
def t21388 : Card gy true := ⟨Group278.side21388,Group278.side21388_sound⟩
def t21389 : Card gy true := ⟨Group278.side21389,Group278.side21389_sound⟩
def t21390 : Card gx false := ⟨Group278.side21390,Group278.side21390_sound⟩
def t21391 : Card gx false := ⟨Group278.side21391,Group278.side21391_sound⟩
def t21392 : Card gy true := ⟨Group278.side21392,Group278.side21392_sound⟩
def t21393 : Card gy true := ⟨Group278.side21393,Group278.side21393_sound⟩
def t21394 : Card gx false := ⟨Group278.side21394,Group278.side21394_sound⟩
def t21395 : Card gx false := ⟨Group278.side21395,Group278.side21395_sound⟩
def t21396 : Card gx false := ⟨Group278.side21396,Group278.side21396_sound⟩
def t21397 : Card gx false := ⟨Group278.side21397,Group278.side21397_sound⟩
def t21398 : Card gx false := ⟨Group278.side21398,Group278.side21398_sound⟩
def t21399 : Card gx false := ⟨Group278.side21399,Group278.side21399_sound⟩
def t21400 : Card gy true := ⟨Group278.side21400,Group278.side21400_sound⟩
def t21401 : Card gy true := ⟨Group278.side21401,Group278.side21401_sound⟩
def t21402 : Card gx false := ⟨Group278.side21402,Group278.side21402_sound⟩
def t21403 : Card gx false := ⟨Group279.side21403,Group279.side21403_sound⟩
def t21404 : Card gx false := ⟨Group279.side21404,Group279.side21404_sound⟩
def t21405 : Card gx false := ⟨Group279.side21405,Group279.side21405_sound⟩
def t21406 : Card gx false := ⟨Group279.side21406,Group279.side21406_sound⟩
def t21407 : Card gx false := ⟨Group279.side21407,Group279.side21407_sound⟩
def t21408 : Card gx false := ⟨Group279.side21408,Group279.side21408_sound⟩
def t21409 : Card gx false := ⟨Group279.side21409,Group279.side21409_sound⟩
def t21410 : Card gx false := ⟨Group279.side21410,Group279.side21410_sound⟩
def t21411 : Card gx false := ⟨Group279.side21411,Group279.side21411_sound⟩
def t21412 : Card gx false := ⟨Group279.side21412,Group279.side21412_sound⟩
def t21413 : Card gx false := ⟨Group279.side21413,Group279.side21413_sound⟩
def t21414 : Card gx false := ⟨Group279.side21414,Group279.side21414_sound⟩
def t21415 : Card gx false := ⟨Group279.side21415,Group279.side21415_sound⟩
def t21416 : Card gx false := ⟨Group279.side21416,Group279.side21416_sound⟩
def t21417 : Card gx false := ⟨Group279.side21417,Group279.side21417_sound⟩
def t21418 : Card gx false := ⟨Group279.side21418,Group279.side21418_sound⟩
def t21419 : Card gx false := ⟨Group279.side21419,Group279.side21419_sound⟩
def t21420 : Card gx false := ⟨Group279.side21420,Group279.side21420_sound⟩
def t21421 : Card gx false := ⟨Group279.side21421,Group279.side21421_sound⟩
def t21422 : Card gx false := ⟨Group279.side21422,Group279.side21422_sound⟩
def t21423 : Card gx false := ⟨Group279.side21423,Group279.side21423_sound⟩
def t21424 : Card gx false := ⟨Group279.side21424,Group279.side21424_sound⟩
def t21425 : Card gx false := ⟨Group279.side21425,Group279.side21425_sound⟩
def t21426 : Card gx false := ⟨Group279.side21426,Group279.side21426_sound⟩
def t21427 : Card gx false := ⟨Group279.side21427,Group279.side21427_sound⟩
def t21428 : Card gx false := ⟨Group279.side21428,Group279.side21428_sound⟩
def t21429 : Card gx false := ⟨Group279.side21429,Group279.side21429_sound⟩
def t21430 : Card gx false := ⟨Group279.side21430,Group279.side21430_sound⟩
def t21431 : Card gx false := ⟨Group279.side21431,Group279.side21431_sound⟩
def t21432 : Card gx false := ⟨Group279.side21432,Group279.side21432_sound⟩
def t21433 : Card gx false := ⟨Group279.side21433,Group279.side21433_sound⟩
def t21434 : Card gx false := ⟨Group279.side21434,Group279.side21434_sound⟩
def t21435 : Card gx false := ⟨Group279.side21435,Group279.side21435_sound⟩
def t21436 : Card gx false := ⟨Group279.side21436,Group279.side21436_sound⟩
def t21437 : Card gx false := ⟨Group279.side21437,Group279.side21437_sound⟩
def t21438 : Card gx false := ⟨Group279.side21438,Group279.side21438_sound⟩
def t21439 : Card gx false := ⟨Group279.side21439,Group279.side21439_sound⟩
def t21440 : Card gx false := ⟨Group279.side21440,Group279.side21440_sound⟩
def t21441 : Card gx false := ⟨Group279.side21441,Group279.side21441_sound⟩
def t21442 : Card gx false := ⟨Group279.side21442,Group279.side21442_sound⟩
def t21443 : Card gx false := ⟨Group279.side21443,Group279.side21443_sound⟩
def t21444 : Card gx false := ⟨Group279.side21444,Group279.side21444_sound⟩
def t21445 : Card gx false := ⟨Group279.side21445,Group279.side21445_sound⟩
def t21446 : Card gx false := ⟨Group279.side21446,Group279.side21446_sound⟩
def t21447 : Card gx false := ⟨Group279.side21447,Group279.side21447_sound⟩
def t21448 : Card gx false := ⟨Group279.side21448,Group279.side21448_sound⟩
def t21449 : Card gx false := ⟨Group279.side21449,Group279.side21449_sound⟩
def t21450 : Card gx false := ⟨Group279.side21450,Group279.side21450_sound⟩
def t21451 : Card gx false := ⟨Group279.side21451,Group279.side21451_sound⟩
def t21452 : Card gx false := ⟨Group279.side21452,Group279.side21452_sound⟩
def t21453 : Card gx false := ⟨Group279.side21453,Group279.side21453_sound⟩
def t21454 : Card gx false := ⟨Group279.side21454,Group279.side21454_sound⟩
def t21455 : Card gy true := ⟨Group279.side21455,Group279.side21455_sound⟩
def t21456 : Card gy true := ⟨Group279.side21456,Group279.side21456_sound⟩
def t21457 : Card gy true := ⟨Group279.side21457,Group279.side21457_sound⟩
def t21458 : Card gy true := ⟨Group279.side21458,Group279.side21458_sound⟩
def t21459 : Card gy true := ⟨Group279.side21459,Group279.side21459_sound⟩
def t21460 : Card gx false := ⟨Group279.side21460,Group279.side21460_sound⟩
def t21461 : Card gx false := ⟨Group279.side21461,Group279.side21461_sound⟩
def t21462 : Card gy true := ⟨Group279.side21462,Group279.side21462_sound⟩
def t21463 : Card gx false := ⟨Group279.side21463,Group279.side21463_sound⟩
def t21464 : Card gx false := ⟨Group279.side21464,Group279.side21464_sound⟩
def t21465 : Card gx false := ⟨Group279.side21465,Group279.side21465_sound⟩
def t21466 : Card gx false := ⟨Group280.side21466,Group280.side21466_sound⟩
def t21467 : Card gx false := ⟨Group280.side21467,Group280.side21467_sound⟩
def t21468 : Card gx false := ⟨Group280.side21468,Group280.side21468_sound⟩
def t21469 : Card gx false := ⟨Group280.side21469,Group280.side21469_sound⟩
def t21470 : Card gx false := ⟨Group280.side21470,Group280.side21470_sound⟩
def t21471 : Card gx false := ⟨Group280.side21471,Group280.side21471_sound⟩
def t21472 : Card gx false := ⟨Group280.side21472,Group280.side21472_sound⟩
def t21473 : Card gx false := ⟨Group280.side21473,Group280.side21473_sound⟩
def t21474 : Card gx false := ⟨Group280.side21474,Group280.side21474_sound⟩
def t21475 : Card gx false := ⟨Group280.side21475,Group280.side21475_sound⟩
def t21476 : Card gx false := ⟨Group280.side21476,Group280.side21476_sound⟩
def t21477 : Card gx false := ⟨Group280.side21477,Group280.side21477_sound⟩
def t21478 : Card gx false := ⟨Group280.side21478,Group280.side21478_sound⟩
def t21479 : Card gx false := ⟨Group280.side21479,Group280.side21479_sound⟩
def t21480 : Card gx false := ⟨Group280.side21480,Group280.side21480_sound⟩
def t21481 : Card gx false := ⟨Group280.side21481,Group280.side21481_sound⟩
def t21482 : Card gx false := ⟨Group280.side21482,Group280.side21482_sound⟩
def t21483 : Card gx false := ⟨Group280.side21483,Group280.side21483_sound⟩
def t21484 : Card gx false := ⟨Group280.side21484,Group280.side21484_sound⟩
def t21485 : Card gx false := ⟨Group280.side21485,Group280.side21485_sound⟩
def t21486 : Card gx false := ⟨Group280.side21486,Group280.side21486_sound⟩
def t21487 : Card gx false := ⟨Group280.side21487,Group280.side21487_sound⟩
def t21488 : Card gx false := ⟨Group280.side21488,Group280.side21488_sound⟩
def t21489 : Card gy true := ⟨Group280.side21489,Group280.side21489_sound⟩
def t21490 : Card gy true := ⟨Group280.side21490,Group280.side21490_sound⟩
def t21491 : Card gx false := ⟨Group280.side21491,Group280.side21491_sound⟩
def t21492 : Card gx false := ⟨Group280.side21492,Group280.side21492_sound⟩
def t21493 : Card gx false := ⟨Group280.side21493,Group280.side21493_sound⟩
def t21494 : Card gx false := ⟨Group280.side21494,Group280.side21494_sound⟩
def t21495 : Card gy true := ⟨Group280.side21495,Group280.side21495_sound⟩
def t21496 : Card gy true := ⟨Group280.side21496,Group280.side21496_sound⟩
def t21497 : Card gy true := ⟨Group280.side21497,Group280.side21497_sound⟩
def t21498 : Card gy true := ⟨Group280.side21498,Group280.side21498_sound⟩
def t21499 : Card gy true := ⟨Group280.side21499,Group280.side21499_sound⟩
def t21500 : Card gy true := ⟨Group280.side21500,Group280.side21500_sound⟩
def t21501 : Card gx false := ⟨Group280.side21501,Group280.side21501_sound⟩
def t21502 : Card gx false := ⟨Group280.side21502,Group280.side21502_sound⟩
def t21503 : Card gx false := ⟨Group280.side21503,Group280.side21503_sound⟩
def t21504 : Card gx false := ⟨Group280.side21504,Group280.side21504_sound⟩
def t21505 : Card gx false := ⟨Group280.side21505,Group280.side21505_sound⟩
def t21506 : Card gy true := ⟨Group280.side21506,Group280.side21506_sound⟩
def t21507 : Card gy true := ⟨Group280.side21507,Group280.side21507_sound⟩
def t21508 : Card gx false := ⟨Group280.side21508,Group280.side21508_sound⟩
def t21509 : Card gy true := ⟨Group280.side21509,Group280.side21509_sound⟩
def t21510 : Card gx false := ⟨Group280.side21510,Group280.side21510_sound⟩
def t21511 : Card gx false := ⟨Group280.side21511,Group280.side21511_sound⟩
def t21512 : Card gx false := ⟨Group280.side21512,Group280.side21512_sound⟩
def t21513 : Card gx false := ⟨Group280.side21513,Group280.side21513_sound⟩
def t21514 : Card gx false := ⟨Group280.side21514,Group280.side21514_sound⟩
def t21515 : Card gx false := ⟨Group280.side21515,Group280.side21515_sound⟩
def t21516 : Card gx false := ⟨Group280.side21516,Group280.side21516_sound⟩
def t21517 : Card gy true := ⟨Group280.side21517,Group280.side21517_sound⟩
def t21518 : Card gy true := ⟨Group280.side21518,Group280.side21518_sound⟩
def t21519 : Card gx false := ⟨Group280.side21519,Group280.side21519_sound⟩
def t21520 : Card gx false := ⟨Group280.side21520,Group280.side21520_sound⟩
def t21521 : Card gy true := ⟨Group280.side21521,Group280.side21521_sound⟩
def t21522 : Card gy true := ⟨Group280.side21522,Group280.side21522_sound⟩
def t21523 : Card gx false := ⟨Group280.side21523,Group280.side21523_sound⟩
def t21524 : Card gx false := ⟨Group280.side21524,Group280.side21524_sound⟩
def t21525 : Card gx false := ⟨Group280.side21525,Group280.side21525_sound⟩
def t21526 : Card gx false := ⟨Group280.side21526,Group280.side21526_sound⟩
def t21527 : Card gx false := ⟨Group280.side21527,Group280.side21527_sound⟩
def t21528 : Card gx false := ⟨Group280.side21528,Group280.side21528_sound⟩
def t21529 : Card gx false := ⟨Group280.side21529,Group280.side21529_sound⟩
def t21530 : Card gy true := ⟨Group280.side21530,Group280.side21530_sound⟩
def t21531 : Card gy true := ⟨Group281.side21531,Group281.side21531_sound⟩
def t21532 : Card gx false := ⟨Group281.side21532,Group281.side21532_sound⟩
def t21533 : Card gx false := ⟨Group281.side21533,Group281.side21533_sound⟩
def t21534 : Card gx false := ⟨Group281.side21534,Group281.side21534_sound⟩
def t21535 : Card gy true := ⟨Group281.side21535,Group281.side21535_sound⟩
def t21536 : Card gx false := ⟨Group281.side21536,Group281.side21536_sound⟩
def t21537 : Card gx false := ⟨Group281.side21537,Group281.side21537_sound⟩
def t21538 : Card gx false := ⟨Group281.side21538,Group281.side21538_sound⟩
def t21539 : Card gx false := ⟨Group281.side21539,Group281.side21539_sound⟩
def t21540 : Card gx false := ⟨Group281.side21540,Group281.side21540_sound⟩
def t21541 : Card gy true := ⟨Group281.side21541,Group281.side21541_sound⟩
def t21542 : Card gy true := ⟨Group281.side21542,Group281.side21542_sound⟩
def t21543 : Card gy true := ⟨Group281.side21543,Group281.side21543_sound⟩
def t21544 : Card gy true := ⟨Group281.side21544,Group281.side21544_sound⟩
def t21545 : Card gy true := ⟨Group281.side21545,Group281.side21545_sound⟩
def t21546 : Card gy true := ⟨Group281.side21546,Group281.side21546_sound⟩
def t21547 : Card gx false := ⟨Group281.side21547,Group281.side21547_sound⟩
def t21548 : Card gx false := ⟨Group281.side21548,Group281.side21548_sound⟩
def t21549 : Card gx false := ⟨Group281.side21549,Group281.side21549_sound⟩
def t21550 : Card gx false := ⟨Group281.side21550,Group281.side21550_sound⟩
def t21551 : Card gx false := ⟨Group281.side21551,Group281.side21551_sound⟩
def t21552 : Card gx false := ⟨Group281.side21552,Group281.side21552_sound⟩
def t21553 : Card gx false := ⟨Group281.side21553,Group281.side21553_sound⟩
def t21554 : Card gx false := ⟨Group281.side21554,Group281.side21554_sound⟩
def t21555 : Card gx false := ⟨Group281.side21555,Group281.side21555_sound⟩
def t21556 : Card gx false := ⟨Group281.side21556,Group281.side21556_sound⟩
def t21557 : Card gx false := ⟨Group281.side21557,Group281.side21557_sound⟩
def t21558 : Card gx false := ⟨Group281.side21558,Group281.side21558_sound⟩
def t21559 : Card gx false := ⟨Group281.side21559,Group281.side21559_sound⟩
def t21560 : Card gx false := ⟨Group281.side21560,Group281.side21560_sound⟩
def t21561 : Card gx false := ⟨Group281.side21561,Group281.side21561_sound⟩
def t21562 : Card gx false := ⟨Group281.side21562,Group281.side21562_sound⟩
def t21563 : Card gx false := ⟨Group281.side21563,Group281.side21563_sound⟩
def t21564 : Card gy true := ⟨Group281.side21564,Group281.side21564_sound⟩
def t21565 : Card gx false := ⟨Group281.side21565,Group281.side21565_sound⟩
def t21566 : Card gy true := ⟨Group281.side21566,Group281.side21566_sound⟩
def t21567 : Card gx false := ⟨Group281.side21567,Group281.side21567_sound⟩
def t21568 : Card gx false := ⟨Group281.side21568,Group281.side21568_sound⟩
def t21569 : Card gx false := ⟨Group281.side21569,Group281.side21569_sound⟩
def t21570 : Card gx false := ⟨Group281.side21570,Group281.side21570_sound⟩
def t21571 : Card gy true := ⟨Group281.side21571,Group281.side21571_sound⟩
def t21572 : Card gy true := ⟨Group281.side21572,Group281.side21572_sound⟩
def t21573 : Card gy true := ⟨Group281.side21573,Group281.side21573_sound⟩
def t21574 : Card gy true := ⟨Group281.side21574,Group281.side21574_sound⟩
def t21575 : Card gx false := ⟨Group281.side21575,Group281.side21575_sound⟩
def t21576 : Card gx false := ⟨Group281.side21576,Group281.side21576_sound⟩
def t21577 : Card gx false := ⟨Group281.side21577,Group281.side21577_sound⟩
def t21578 : Card gx false := ⟨Group281.side21578,Group281.side21578_sound⟩
def t21579 : Card gx false := ⟨Group281.side21579,Group281.side21579_sound⟩
def t21580 : Card gx false := ⟨Group281.side21580,Group281.side21580_sound⟩
def t21581 : Card gx false := ⟨Group281.side21581,Group281.side21581_sound⟩
def t21582 : Card gx false := ⟨Group281.side21582,Group281.side21582_sound⟩
def t21583 : Card gx false := ⟨Group281.side21583,Group281.side21583_sound⟩
def t21584 : Card gy true := ⟨Group281.side21584,Group281.side21584_sound⟩
def t21585 : Card gy true := ⟨Group281.side21585,Group281.side21585_sound⟩
def t21586 : Card gy true := ⟨Group281.side21586,Group281.side21586_sound⟩
def t21587 : Card gy true := ⟨Group281.side21587,Group281.side21587_sound⟩
def t21588 : Card gx false := ⟨Group281.side21588,Group281.side21588_sound⟩
def t21589 : Card gx false := ⟨Group281.side21589,Group281.side21589_sound⟩
def t21590 : Card gx false := ⟨Group281.side21590,Group281.side21590_sound⟩
def t21591 : Card gy true := ⟨Group281.side21591,Group281.side21591_sound⟩
def t21592 : Card gy true := ⟨Group281.side21592,Group281.side21592_sound⟩
def t21593 : Card gy true := ⟨Group281.side21593,Group281.side21593_sound⟩
def t21594 : Card gy true := ⟨Group281.side21594,Group281.side21594_sound⟩
def t21595 : Card gy true := ⟨Group281.side21595,Group281.side21595_sound⟩
def t21596 : Card gy true := ⟨Group281.side21596,Group281.side21596_sound⟩
def t21597 : Card gy true := ⟨Group281.side21597,Group281.side21597_sound⟩
def t21598 : Card gy true := ⟨Group281.side21598,Group281.side21598_sound⟩
def t21599 : Card gy true := ⟨Group281.side21599,Group281.side21599_sound⟩
def t21600 : Card gy true := ⟨Group281.side21600,Group281.side21600_sound⟩
def t21601 : Card gx false := ⟨Group281.side21601,Group281.side21601_sound⟩
def t21602 : Card gx false := ⟨Group281.side21602,Group281.side21602_sound⟩
def t21603 : Card gx false := ⟨Group281.side21603,Group281.side21603_sound⟩
def t21604 : Card gx false := ⟨Group281.side21604,Group281.side21604_sound⟩
def t21605 : Card gx false := ⟨Group281.side21605,Group281.side21605_sound⟩
def t21606 : Card gx false := ⟨Group281.side21606,Group281.side21606_sound⟩
def t21607 : Card gy true := ⟨Group281.side21607,Group281.side21607_sound⟩
def t21608 : Card gy true := ⟨Group281.side21608,Group281.side21608_sound⟩
def t21609 : Card gx false := ⟨Group281.side21609,Group281.side21609_sound⟩
def t21610 : Card gx false := ⟨Group281.side21610,Group281.side21610_sound⟩
def t21611 : Card gy true := ⟨Group281.side21611,Group281.side21611_sound⟩
def t21612 : Card gy true := ⟨Group281.side21612,Group281.side21612_sound⟩
def t21613 : Card gx false := ⟨Group281.side21613,Group281.side21613_sound⟩
def t21614 : Card gx false := ⟨Group281.side21614,Group281.side21614_sound⟩
def t21615 : Card gx false := ⟨Group281.side21615,Group281.side21615_sound⟩
def t21616 : Card gx false := ⟨Group281.side21616,Group281.side21616_sound⟩
def t21617 : Card gx false := ⟨Group281.side21617,Group281.side21617_sound⟩
def t21618 : Card gx false := ⟨Group281.side21618,Group281.side21618_sound⟩
def t21619 : Card gx false := ⟨Group281.side21619,Group281.side21619_sound⟩
def t21620 : Card gx false := ⟨Group281.side21620,Group281.side21620_sound⟩
def t21621 : Card gx false := ⟨Group281.side21621,Group281.side21621_sound⟩
def t21622 : Card gx false := ⟨Group281.side21622,Group281.side21622_sound⟩
def t21623 : Card gx false := ⟨Group281.side21623,Group281.side21623_sound⟩
def t21624 : Card gx false := ⟨Group281.side21624,Group281.side21624_sound⟩
def t21625 : Card gx false := ⟨Group281.side21625,Group281.side21625_sound⟩
def t21626 : Card gx false := ⟨Group281.side21626,Group281.side21626_sound⟩
def t21627 : Card gx false := ⟨Group281.side21627,Group281.side21627_sound⟩
def t21628 : Card gx false := ⟨Group281.side21628,Group281.side21628_sound⟩
def t21629 : Card gx false := ⟨Group282.side21629,Group282.side21629_sound⟩
def t21630 : Card gx false := ⟨Group282.side21630,Group282.side21630_sound⟩
def t21631 : Card gx false := ⟨Group282.side21631,Group282.side21631_sound⟩
def t21632 : Card gx false := ⟨Group282.side21632,Group282.side21632_sound⟩
def t21633 : Card gx false := ⟨Group282.side21633,Group282.side21633_sound⟩
def t21634 : Card gx false := ⟨Group282.side21634,Group282.side21634_sound⟩
def t21635 : Card gx false := ⟨Group282.side21635,Group282.side21635_sound⟩
def t21636 : Card gx false := ⟨Group282.side21636,Group282.side21636_sound⟩
def t21637 : Card gy true := ⟨Group282.side21637,Group282.side21637_sound⟩
def t21638 : Card gy true := ⟨Group282.side21638,Group282.side21638_sound⟩
def t21639 : Card gy true := ⟨Group282.side21639,Group282.side21639_sound⟩
def t21640 : Card gy true := ⟨Group282.side21640,Group282.side21640_sound⟩
def t21641 : Card gy true := ⟨Group282.side21641,Group282.side21641_sound⟩
def t21642 : Card gy true := ⟨Group282.side21642,Group282.side21642_sound⟩
def t21643 : Card gx false := ⟨Group282.side21643,Group282.side21643_sound⟩
def t21644 : Card gx false := ⟨Group282.side21644,Group282.side21644_sound⟩
def t21645 : Card gx false := ⟨Group282.side21645,Group282.side21645_sound⟩
def t21646 : Card gy true := ⟨Group282.side21646,Group282.side21646_sound⟩
def t21647 : Card gy true := ⟨Group282.side21647,Group282.side21647_sound⟩
def t21648 : Card gx false := ⟨Group282.side21648,Group282.side21648_sound⟩
def t21649 : Card gy true := ⟨Group282.side21649,Group282.side21649_sound⟩
def t21650 : Card gy true := ⟨Group282.side21650,Group282.side21650_sound⟩
def t21651 : Card gy true := ⟨Group282.side21651,Group282.side21651_sound⟩
def t21652 : Card gy true := ⟨Group282.side21652,Group282.side21652_sound⟩
def t21653 : Card gy true := ⟨Group282.side21653,Group282.side21653_sound⟩
def t21654 : Card gy true := ⟨Group282.side21654,Group282.side21654_sound⟩
def t21655 : Card gy true := ⟨Group282.side21655,Group282.side21655_sound⟩
def t21656 : Card gy true := ⟨Group282.side21656,Group282.side21656_sound⟩
def t21657 : Card gx false := ⟨Group282.side21657,Group282.side21657_sound⟩
def t21658 : Card gx false := ⟨Group282.side21658,Group282.side21658_sound⟩
def t21659 : Card gx false := ⟨Group282.side21659,Group282.side21659_sound⟩
def t21660 : Card gx false := ⟨Group282.side21660,Group282.side21660_sound⟩
def t21661 : Card gy true := ⟨Group282.side21661,Group282.side21661_sound⟩
def t21662 : Card gy true := ⟨Group282.side21662,Group282.side21662_sound⟩
def t21663 : Card gy true := ⟨Group282.side21663,Group282.side21663_sound⟩
def t21664 : Card gy true := ⟨Group282.side21664,Group282.side21664_sound⟩
def t21665 : Card gy true := ⟨Group282.side21665,Group282.side21665_sound⟩
def t21666 : Card gy true := ⟨Group282.side21666,Group282.side21666_sound⟩
def t21667 : Card gx false := ⟨Group282.side21667,Group282.side21667_sound⟩
def t21668 : Card gx false := ⟨Group282.side21668,Group282.side21668_sound⟩
def t21669 : Card gy true := ⟨Group282.side21669,Group282.side21669_sound⟩
def t21670 : Card gy true := ⟨Group282.side21670,Group282.side21670_sound⟩
def t21671 : Card gy true := ⟨Group282.side21671,Group282.side21671_sound⟩
def t21672 : Card gy true := ⟨Group282.side21672,Group282.side21672_sound⟩
def t21673 : Card gy true := ⟨Group282.side21673,Group282.side21673_sound⟩
def t21674 : Card gy true := ⟨Group282.side21674,Group282.side21674_sound⟩
def t21675 : Card gy true := ⟨Group282.side21675,Group282.side21675_sound⟩
def t21676 : Card gy true := ⟨Group282.side21676,Group282.side21676_sound⟩
def t21677 : Card gy true := ⟨Group282.side21677,Group282.side21677_sound⟩
def t21678 : Card gy true := ⟨Group282.side21678,Group282.side21678_sound⟩
def t21679 : Card gy true := ⟨Group282.side21679,Group282.side21679_sound⟩
def t21680 : Card gy true := ⟨Group282.side21680,Group282.side21680_sound⟩
def t21681 : Card gx false := ⟨Group282.side21681,Group282.side21681_sound⟩
def t21682 : Card gx false := ⟨Group282.side21682,Group282.side21682_sound⟩
def t21683 : Card gx false := ⟨Group282.side21683,Group282.side21683_sound⟩
def t21684 : Card gx false := ⟨Group282.side21684,Group282.side21684_sound⟩
def t21685 : Card gx false := ⟨Group282.side21685,Group282.side21685_sound⟩
def t21686 : Card gx false := ⟨Group282.side21686,Group282.side21686_sound⟩
def t21687 : Card gx false := ⟨Group282.side21687,Group282.side21687_sound⟩
def t21688 : Card gx false := ⟨Group282.side21688,Group282.side21688_sound⟩
def t21689 : Card gx false := ⟨Group282.side21689,Group282.side21689_sound⟩
def t21690 : Card gx false := ⟨Group282.side21690,Group282.side21690_sound⟩
def t21691 : Card gx false := ⟨Group282.side21691,Group282.side21691_sound⟩
def t21692 : Card gx false := ⟨Group282.side21692,Group282.side21692_sound⟩
def t21693 : Card gx false := ⟨Group282.side21693,Group282.side21693_sound⟩
def t21694 : Card gx false := ⟨Group282.side21694,Group282.side21694_sound⟩
def t21695 : Card gx false := ⟨Group282.side21695,Group282.side21695_sound⟩
def t21696 : Card gx false := ⟨Group282.side21696,Group282.side21696_sound⟩
def t21697 : Card gx false := ⟨Group282.side21697,Group282.side21697_sound⟩
def t21698 : Card gx false := ⟨Group282.side21698,Group282.side21698_sound⟩
def t21699 : Card gx false := ⟨Group282.side21699,Group282.side21699_sound⟩
def t21700 : Card gx false := ⟨Group282.side21700,Group282.side21700_sound⟩
def t21701 : Card gx false := ⟨Group282.side21701,Group282.side21701_sound⟩
def t21702 : Card gx false := ⟨Group282.side21702,Group282.side21702_sound⟩
def t21703 : Card gx false := ⟨Group282.side21703,Group282.side21703_sound⟩
def t21704 : Card gx false := ⟨Group282.side21704,Group282.side21704_sound⟩
def t21705 : Card gx false := ⟨Group282.side21705,Group282.side21705_sound⟩
def t21706 : Card gx false := ⟨Group282.side21706,Group282.side21706_sound⟩
def t21707 : Card gx false := ⟨Group282.side21707,Group282.side21707_sound⟩
def t21708 : Card gx false := ⟨Group282.side21708,Group282.side21708_sound⟩
def t21709 : Card gx false := ⟨Group282.side21709,Group282.side21709_sound⟩
def t21710 : Card gy true := ⟨Group282.side21710,Group282.side21710_sound⟩
def t21711 : Card gy true := ⟨Group282.side21711,Group282.side21711_sound⟩
def t21712 : Card gx false := ⟨Group282.side21712,Group282.side21712_sound⟩
def t21713 : Card gx false := ⟨Group282.side21713,Group282.side21713_sound⟩
def t21714 : Card gx false := ⟨Group282.side21714,Group282.side21714_sound⟩
def t21715 : Card gx false := ⟨Group282.side21715,Group282.side21715_sound⟩
def t21716 : Card gy true := ⟨Group282.side21716,Group282.side21716_sound⟩
def t21717 : Card gx false := ⟨Group282.side21717,Group282.side21717_sound⟩
def t21718 : Card gx false := ⟨Group282.side21718,Group282.side21718_sound⟩
def t21719 : Card gx false := ⟨Group282.side21719,Group282.side21719_sound⟩
def t21720 : Card gy true := ⟨Group282.side21720,Group282.side21720_sound⟩
def t21721 : Card gy true := ⟨Group282.side21721,Group282.side21721_sound⟩
def t21722 : Card gy true := ⟨Group282.side21722,Group282.side21722_sound⟩
def t21723 : Card gy true := ⟨Group282.side21723,Group282.side21723_sound⟩
def t21724 : Card gy true := ⟨Group282.side21724,Group282.side21724_sound⟩
def t21725 : Card gy true := ⟨Group282.side21725,Group282.side21725_sound⟩
def t21726 : Card gx false := ⟨Group282.side21726,Group282.side21726_sound⟩
def t21727 : Card gx false := ⟨Group282.side21727,Group282.side21727_sound⟩
def t21728 : Card gy true := ⟨Group282.side21728,Group282.side21728_sound⟩
def t21729 : Card gy true := ⟨Group282.side21729,Group282.side21729_sound⟩
def t21730 : Card gy true := ⟨Group282.side21730,Group282.side21730_sound⟩
def t21731 : Card gy true := ⟨Group282.side21731,Group282.side21731_sound⟩
def t21732 : Card gy true := ⟨Group282.side21732,Group282.side21732_sound⟩
def t21733 : Card gy true := ⟨Group282.side21733,Group282.side21733_sound⟩
def t21734 : Card gx false := ⟨Group282.side21734,Group282.side21734_sound⟩
def t21735 : Card gx false := ⟨Group283.side21735,Group283.side21735_sound⟩
def t21736 : Card gx false := ⟨Group283.side21736,Group283.side21736_sound⟩
def t21737 : Card gx false := ⟨Group283.side21737,Group283.side21737_sound⟩
def t21738 : Card gx false := ⟨Group283.side21738,Group283.side21738_sound⟩
def t21739 : Card gx false := ⟨Group283.side21739,Group283.side21739_sound⟩
def t21740 : Card gy true := ⟨Group283.side21740,Group283.side21740_sound⟩
def t21741 : Card gy true := ⟨Group283.side21741,Group283.side21741_sound⟩
def t21742 : Card gx false := ⟨Group283.side21742,Group283.side21742_sound⟩
def t21743 : Card gx false := ⟨Group283.side21743,Group283.side21743_sound⟩
def t21744 : Card gx false := ⟨Group283.side21744,Group283.side21744_sound⟩
def t21745 : Card gx false := ⟨Group283.side21745,Group283.side21745_sound⟩
def t21746 : Card gx false := ⟨Group283.side21746,Group283.side21746_sound⟩
def t21747 : Card gx false := ⟨Group283.side21747,Group283.side21747_sound⟩
def t21748 : Card gy true := ⟨Group283.side21748,Group283.side21748_sound⟩
def t21749 : Card gy true := ⟨Group283.side21749,Group283.side21749_sound⟩
def t21750 : Card gy true := ⟨Group283.side21750,Group283.side21750_sound⟩
def t21751 : Card gy true := ⟨Group283.side21751,Group283.side21751_sound⟩
def t21752 : Card gy true := ⟨Group283.side21752,Group283.side21752_sound⟩
def t21753 : Card gy true := ⟨Group283.side21753,Group283.side21753_sound⟩
def t21754 : Card gy true := ⟨Group283.side21754,Group283.side21754_sound⟩
def t21755 : Card gy true := ⟨Group283.side21755,Group283.side21755_sound⟩
def t21756 : Card gy true := ⟨Group283.side21756,Group283.side21756_sound⟩
def t21757 : Card gy true := ⟨Group283.side21757,Group283.side21757_sound⟩
def t21758 : Card gy true := ⟨Group283.side21758,Group283.side21758_sound⟩
def t21759 : Card gy true := ⟨Group283.side21759,Group283.side21759_sound⟩
def t21760 : Card gy true := ⟨Group283.side21760,Group283.side21760_sound⟩
def t21761 : Card gy true := ⟨Group283.side21761,Group283.side21761_sound⟩
def t21762 : Card gy true := ⟨Group283.side21762,Group283.side21762_sound⟩
def t21763 : Card gy true := ⟨Group283.side21763,Group283.side21763_sound⟩
def t21764 : Card gy true := ⟨Group283.side21764,Group283.side21764_sound⟩
def t21765 : Card gy true := ⟨Group283.side21765,Group283.side21765_sound⟩
def t21766 : Card gx false := ⟨Group283.side21766,Group283.side21766_sound⟩
def t21767 : Card gx false := ⟨Group283.side21767,Group283.side21767_sound⟩
def t21768 : Card gx false := ⟨Group283.side21768,Group283.side21768_sound⟩
def t21769 : Card gx false := ⟨Group283.side21769,Group283.side21769_sound⟩
def t21770 : Card gx false := ⟨Group283.side21770,Group283.side21770_sound⟩
def t21771 : Card gx false := ⟨Group283.side21771,Group283.side21771_sound⟩
def t21772 : Card gx false := ⟨Group283.side21772,Group283.side21772_sound⟩
def t21773 : Card gx false := ⟨Group283.side21773,Group283.side21773_sound⟩
def t21774 : Card gx false := ⟨Group283.side21774,Group283.side21774_sound⟩
def t21775 : Card gx false := ⟨Group283.side21775,Group283.side21775_sound⟩
def t21776 : Card gx false := ⟨Group283.side21776,Group283.side21776_sound⟩
def t21777 : Card gx false := ⟨Group283.side21777,Group283.side21777_sound⟩

def tree11 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 377500000000000000000000000
(.left false 250000000000000000000000000
(.right false 188750000000000000000000000
(.stop 63 t21160 t21161)
(.left false 125000000000000000000000000
(.stop 63 t21162 t21163)
(.stop 95 t21164 t21163)))
(.right false 188750000000000000000000000
(.left false 375000000000000000000000000
(.stop 63 t21165 t21161)
(.stop 63 t21166 t21161))
(.left false 375000000000000000000000000
(.right false 283125000000000000000000000
(.stop 63 t21165 t21167)
(.stop 95 t21165 t21168))
(.right false 283125000000000000000000000
(.stop 63 t21166 t21167)
(.left true 176250000000000000000000000
(.stop 63 t21170 t21168)
(.stop 95 t21169 t21168))))))
(.left false 250000000000000000000000000
(.right false 566250000000000000000000000
(.left false 125000000000000000000000000
(.stop 127 t21162 t21171)
(.right true 176250000000000000000000000
(.stop 63 t21164 t21173)
(.stop 95 t21164 t21172)))
(.left false 125000000000000000000000000
(.right true 176250000000000000000000000
(.stop 63 t21162 t21175)
(.stop 63 t21162 t21174))
(.right true 176250000000000000000000000
(.stop 63 t21164 t21175)
(.stop 95 t21164 t21174))))
(.right false 566250000000000000000000000
(.left false 375000000000000000000000000
(.right true 176250000000000000000000000
(.stop 95 t21165 t21173)
(.right false 471875000000000000000000000
(.stop 95 t21165 t21176)
(.stop 95 t21165 t21177)))
(.right true 176250000000000000000000000
(.stop 127 t21166 t21173)
(.left true 176250000000000000000000000
(.stop 95 t21170 t21172)
(.right false 471875000000000000000000000
(.stop 95 t21169 t21176)
(.stop 95 t21169 t21177)))))
(.left false 375000000000000000000000000
(.right true 176250000000000000000000000
(.stop 95 t21165 t21175)
(.left true 176250000000000000000000000
(.stop 95 t21179 t21174)
(.stop 127 t21178 t21174)))
(.right true 176250000000000000000000000
(.left true 176250000000000000000000000
(.stop 63 t21170 t21175)
(.stop 95 t21169 t21175))
(.left true 176250000000000000000000000
(.stop 127 t21170 t21174)
(.right false 660625000000000000000000000
(.stop 95 t21169 t21180)
(.stop 95 t21169 t21181))))))))
(.right false 377500000000000000000000000
(.left false 750000000000000000000000000
(.right false 188750000000000000000000000
(.left false 625000000000000000000000000
(.stop 63 t21182 t21161)
(.stop 95 t21183 t21161))
(.right false 283125000000000000000000000
(.left false 625000000000000000000000000
(.stop 95 t21182 t21167)
(.left true 176250000000000000000000000
(.stop 63 t21185 t21167)
(.stop 63 t21184 t21167)))
(.left true 176250000000000000000000000
(.left false 625000000000000000000000000
(.stop 63 t21187 t21168)
(.stop 95 t21185 t21168))
(.left false 625000000000000000000000000
(.stop 95 t21186 t21168)
(.stop 95 t21184 t21168)))))
(.right false 188750000000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t21188 t21161)
(.stop 95 t21189 t21161))
(.right false 283125000000000000000000000
(.left true 176250000000000000000000000
(.stop 95 t21192 t21167)
(.left false 875000000000000000000000000
(.stop 95 t21190 t21167)
(.stop 95 t21191 t21167)))
(.left true 176250000000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t21196 t21168)
(.stop 95 t21197 t21168))
(.right true 176250000000000000000000000
(.stop 95 t21193 t21195)
(.stop 127 t21193 t21194))))))
(.left false 750000000000000000000000000
(.right false 566250000000000000000000000
(.right true 176250000000000000000000000
(.left true 176250000000000000000000000
(.left false 625000000000000000000000000
(.stop 63 t21187 t21173)
(.stop 95 t21185 t21173))
(.left false 625000000000000000000000000
(.stop 95 t21186 t21173)
(.stop 95 t21184 t21173)))
(.left true 176250000000000000000000000
(.left false 625000000000000000000000000
(.stop 127 t21187 t21172)
(.right false 471875000000000000000000000
(.stop 95 t21185 t21176)
(.stop 95 t21185 t21177)))
(.left false 625000000000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t21186 t21176)
(.stop 95 t21186 t21177))
(.right false 471875000000000000000000000
(.stop 95 t21184 t21176)
(.stop 95 t21184 t21177)))))
(.right true 176250000000000000000000000
(.left true 176250000000000000000000000
(.left false 625000000000000000000000000
(.stop 95 t21187 t21175)
(.stop 95 t21185 t21175))
(.left false 625000000000000000000000000
(.stop 95 t21186 t21175)
(.stop 95 t21184 t21175)))
(.left true 176250000000000000000000000
(.left true 102812500000000000000000000
(.stop 95 t21204 t21174)
(.left false 625000000000000000000000000
(.stop 95 t21202 t21174)
(.stop 95 t21203 t21174)))
(.left false 625000000000000000000000000
(.right true 220312500000000000000000000
(.stop 95 t21186 t21199)
(.stop 127 t21186 t21198))
(.right true 220312500000000000000000000
(.stop 95 t21184 t21199)
(.left true 220312500000000000000000000
(.stop 95 t21201 t21198)
(.stop 127 t21200 t21198)))))))
(.right false 566250000000000000000000000
(.right true 176250000000000000000000000
(.left true 176250000000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t21196 t21173)
(.stop 95 t21197 t21173))
(.right true 102812500000000000000000000
(.stop 95 t21193 t21208)
(.stop 127 t21193 t21207)))
(.left true 176250000000000000000000000
(.right false 471875000000000000000000000
(.stop 127 t21192 t21176)
(.left true 102812500000000000000000000
(.stop 95 t21206 t21177)
(.stop 95 t21205 t21177)))
(.right false 471875000000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t21190 t21176)
(.stop 95 t21191 t21176))
(.left false 875000000000000000000000000
(.stop 95 t21190 t21177)
(.stop 95 t21191 t21177)))))
(.right true 176250000000000000000000000
(.left true 176250000000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t21196 t21175)
(.stop 95 t21197 t21175))
(.right true 102812500000000000000000000
(.stop 95 t21193 t21214)
(.stop 95 t21193 t21213)))
(.left true 176250000000000000000000000
(.left true 102812500000000000000000000
(.stop 95 t21206 t21174)
(.stop 127 t21205 t21174))
(.right true 220312500000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t21190 t21199)
(.stop 95 t21191 t21199))
(.left false 875000000000000000000000000
(.left true 220312500000000000000000000
(.stop 95 t21210 t21198)
(.stop 95 t21209 t21198))
(.left true 220312500000000000000000000
(.stop 95 t21212 t21198)
(.stop 95 t21211 t21198))))))))))

theorem tree11_ok : Route.test 92 359 61291327202431 tree11 x1 y1 = true := by
  decide +kernel

def tree10 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 377500000000000000000000000
(.left false 250000000000000000000000000
(.right false 188750000000000000000000000
(.stop 63 t21160 t21215)
(.right false 283125000000000000000000000
(.stop 63 t21160 t21216)
(.left false 125000000000000000000000000
(.stop 63 t21162 t21217)
(.stop 63 t21164 t21217))))
(.right false 188750000000000000000000000
(.left false 375000000000000000000000000
(.stop 63 t21165 t21215)
(.stop 95 t21166 t21215))
(.left false 375000000000000000000000000
(.right false 283125000000000000000000000
(.stop 63 t21165 t21216)
(.stop 95 t21165 t21217))
(.right false 283125000000000000000000000
(.stop 95 t21166 t21216)
(.left true 176250000000000000000000000
(.stop 95 t21170 t21217)
(.stop 95 t21169 t21217))))))
(.right false 566250000000000000000000000
(.left false 250000000000000000000000000
(.left false 125000000000000000000000000
(.right false 471875000000000000000000000
(.stop 63 t21162 t21218)
(.stop 63 t21162 t21219))
(.right false 471875000000000000000000000
(.stop 95 t21164 t21218)
(.stop 95 t21164 t21219)))
(.left false 375000000000000000000000000
(.right false 471875000000000000000000000
(.left true 176250000000000000000000000
(.stop 95 t21179 t21218)
(.stop 95 t21178 t21218))
(.left true 176250000000000000000000000
(.stop 95 t21179 t21219)
(.stop 127 t21178 t21219)))
(.right false 471875000000000000000000000
(.left true 176250000000000000000000000
(.stop 95 t21170 t21218)
(.stop 95 t21169 t21218))
(.left true 176250000000000000000000000
(.stop 95 t21170 t21219)
(.stop 127 t21169 t21219)))))
(.left false 250000000000000000000000000
(.left false 125000000000000000000000000
(.right false 660625000000000000000000000
(.stop 95 t21162 t21220)
(.stop 95 t21162 t21221))
(.right false 660625000000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t21222 t21220)
(.stop 95 t21223 t21220))
(.left false 187500000000000000000000000
(.stop 95 t21222 t21221)
(.stop 95 t21223 t21221))))
(.left false 375000000000000000000000000
(.left true 176250000000000000000000000
(.right false 660625000000000000000000000
(.stop 127 t21179 t21220)
(.left true 102812500000000000000000000
(.stop 95 t21228 t21221)
(.stop 95 t21227 t21221)))
(.left false 312500000000000000000000000
(.stop 159 t21224 t21225)
(.right false 660625000000000000000000000
(.stop 95 t21226 t21220)
(.stop 95 t21226 t21221))))
(.left true 176250000000000000000000000
(.right false 660625000000000000000000000
(.stop 159 t21170 t21220)
(.left true 102812500000000000000000000
(.stop 95 t21230 t21221)
(.stop 95 t21229 t21221)))
(.right false 660625000000000000000000000
(.stop 127 t21169 t21220)
(.stop 159 t21169 t21221)))))))
(.right false 377500000000000000000000000
(.left false 750000000000000000000000000
(.right false 188750000000000000000000000
(.left false 625000000000000000000000000
(.right false 94375000000000000000000000
(.stop 63 t21182 t21231)
(.stop 63 t21182 t21232))
(.right false 94375000000000000000000000
(.stop 63 t21183 t21231)
(.stop 95 t21183 t21232)))
(.right false 283125000000000000000000000
(.left false 625000000000000000000000000
(.left true 176250000000000000000000000
(.stop 63 t21187 t21216)
(.stop 95 t21186 t21216))
(.left true 176250000000000000000000000
(.stop 63 t21185 t21216)
(.stop 95 t21184 t21216)))
(.left true 176250000000000000000000000
(.left false 625000000000000000000000000
(.stop 95 t21187 t21217)
(.stop 95 t21185 t21217))
(.left false 625000000000000000000000000
(.stop 95 t21186 t21217)
(.stop 95 t21184 t21217)))))
(.right false 188750000000000000000000000
(.left false 875000000000000000000000000
(.right false 94375000000000000000000000
(.stop 63 t21188 t21231)
(.stop 95 t21188 t21232))
(.right false 94375000000000000000000000
(.stop 63 t21189 t21231)
(.stop 95 t21189 t21232)))
(.right false 283125000000000000000000000
(.left true 176250000000000000000000000
(.left false 875000000000000000000000000
(.stop 63 t21196 t21216)
(.stop 63 t21197 t21216))
(.left false 875000000000000000000000000
(.stop 95 t21190 t21216)
(.stop 95 t21191 t21216)))
(.left true 176250000000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t21196 t21217)
(.stop 95 t21197 t21217))
(.left false 875000000000000000000000000
(.stop 95 t21190 t21217)
(.stop 95 t21191 t21217))))))
(.left false 750000000000000000000000000
(.right false 566250000000000000000000000
(.left true 176250000000000000000000000
(.right false 471875000000000000000000000
(.left false 625000000000000000000000000
(.stop 95 t21187 t21218)
(.stop 95 t21185 t21218))
(.left false 625000000000000000000000000
(.stop 95 t21187 t21219)
(.stop 127 t21185 t21219)))
(.right false 471875000000000000000000000
(.left false 625000000000000000000000000
(.stop 95 t21186 t21218)
(.stop 127 t21184 t21218))
(.left false 625000000000000000000000000
(.stop 127 t21186 t21219)
(.stop 127 t21184 t21219))))
(.left true 176250000000000000000000000
(.left true 102812500000000000000000000
(.right false 660625000000000000000000000
(.stop 127 t21204 t21220)
(.left false 625000000000000000000000000
(.stop 95 t21235 t21221)
(.stop 95 t21236 t21221)))
(.left false 625000000000000000000000000
(.stop 159 t21202 t21225)
(.stop 159 t21203 t21225)))
(.left false 625000000000000000000000000
(.right false 660625000000000000000000000
(.stop 159 t21186 t21220)
(.left true 220312500000000000000000000
(.stop 127 t21234 t21221)
(.stop 127 t21233 t21221)))
(.right false 660625000000000000000000000
(.left true 220312500000000000000000000
(.stop 127 t21201 t21220)
(.stop 127 t21200 t21220))
(.left true 220312500000000000000000000
(.stop 127 t21201 t21221)
(.stop 127 t21200 t21221))))))
(.right false 566250000000000000000000000
(.left true 176250000000000000000000000
(.right false 471875000000000000000000000
(.left true 102812500000000000000000000
(.stop 95 t21206 t21218)
(.stop 127 t21205 t21218))
(.left true 102812500000000000000000000
(.stop 95 t21206 t21219)
(.left false 875000000000000000000000000
(.stop 95 t21237 t21219)
(.stop 95 t21238 t21219))))
(.right false 471875000000000000000000000
(.left false 875000000000000000000000000
(.stop 127 t21190 t21218)
(.stop 127 t21191 t21218))
(.left false 875000000000000000000000000
(.left true 220312500000000000000000000
(.stop 127 t21210 t21219)
(.stop 127 t21209 t21219))
(.left true 220312500000000000000000000
(.stop 127 t21212 t21219)
(.stop 127 t21211 t21219)))))
(.left true 176250000000000000000000000
(.left true 102812500000000000000000000
(.right false 660625000000000000000000000
(.stop 127 t21206 t21220)
(.left false 875000000000000000000000000
(.stop 95 t21239 t21221)
(.stop 95 t21240 t21221)))
(.left false 875000000000000000000000000
(.stop 159 t21237 t21225)
(.stop 159 t21238 t21225)))
(.left false 875000000000000000000000000
(.right false 660625000000000000000000000
(.left true 220312500000000000000000000
(.stop 127 t21210 t21220)
(.stop 127 t21209 t21220))
(.left true 220312500000000000000000000
(.stop 127 t21210 t21221)
(.stop 127 t21209 t21221)))
(.right false 660625000000000000000000000
(.left true 220312500000000000000000000
(.stop 127 t21212 t21220)
(.stop 127 t21211 t21220))
(.left true 220312500000000000000000000
(.stop 127 t21212 t21221)
(.stop 127 t21211 t21221)))))))))

theorem tree10_ok : Route.test 92 359 61291327202431 tree10 x1 y0 = true := by
  decide +kernel

def tree01 : Route gx gy :=
(.left false 500000000000000000000000000
(.left true 1426250000000000000000000000
(.left false 250000000000000000000000000
(.right false 377500000000000000000000000
(.left true 532812500000000000000000000
(.right false 188750000000000000000000000
(.left false 125000000000000000000000000
(.stop 63 t21241 t21161)
(.stop 95 t21242 t21161))
(.left false 125000000000000000000000000
(.left true 309453125000000000000000000
(.stop 63 t21243 t21163)
(.stop 63 t21244 t21163))
(.left true 309453125000000000000000000
(.right false 283125000000000000000000000
(.stop 63 t21245 t21167)
(.stop 63 t21245 t21168))
(.left true 402519531250000000000000000
(.right false 283125000000000000000000000
(.stop 47 t21246 t21167)
(.stop 63 t21246 t21168))
(.stop 63 t21247 t21163)))))
(.left true 905078125000000000000000000
(.left false 125000000000000000000000000
(.right false 188750000000000000000000000
(.stop 47 t21248 t21161)
(.stop 63 t21248 t21163))
(.right false 188750000000000000000000000
(.stop 47 t21249 t21161)
(.left true 700332031250000000000000000
(.stop 47 t21250 t21163)
(.stop 47 t21251 t21163))))
(.left false 125000000000000000000000000
(.stop 47 t21252 t21253)
(.stop 47 t21254 t21253))))
(.left true 532812500000000000000000000
(.right false 566250000000000000000000000
(.left false 125000000000000000000000000
(.left true 309453125000000000000000000
(.right false 471875000000000000000000000
(.stop 63 t21243 t21255)
(.stop 95 t21243 t21256))
(.left true 402519531250000000000000000
(.right false 471875000000000000000000000
(.stop 63 t21257 t21255)
(.stop 63 t21257 t21256))
(.right false 471875000000000000000000000
(.stop 63 t21258 t21255)
(.stop 63 t21258 t21256))))
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.stop 63 t21245 t21173)
(.right false 471875000000000000000000000
(.stop 63 t21245 t21176)
(.stop 95 t21245 t21177)))
(.left true 402519531250000000000000000
(.right false 471875000000000000000000000
(.stop 95 t21246 t21255)
(.left false 187500000000000000000000000
(.stop 63 t21259 t21256)
(.stop 95 t21260 t21256)))
(.right false 471875000000000000000000000
(.stop 63 t21247 t21255)
(.left false 187500000000000000000000000
(.stop 63 t21261 t21256)
(.stop 63 t21262 t21256))))))
(.left false 125000000000000000000000000
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.stop 63 t21243 t21175)
(.stop 95 t21243 t21174))
(.left true 402519531250000000000000000
(.right true 176250000000000000000000000
(.stop 63 t21257 t21175)
(.right false 660625000000000000000000000
(.stop 63 t21257 t21180)
(.stop 95 t21257 t21181)))
(.right true 176250000000000000000000000
(.stop 63 t21258 t21175)
(.right false 660625000000000000000000000
(.stop 63 t21258 t21180)
(.stop 63 t21258 t21181)))))
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.stop 95 t21245 t21175)
(.left false 187500000000000000000000000
(.stop 95 t21263 t21174)
(.stop 95 t21264 t21174)))
(.left true 402519531250000000000000000
(.right true 176250000000000000000000000
(.stop 95 t21246 t21175)
(.left false 187500000000000000000000000
(.right false 660625000000000000000000000
(.stop 63 t21259 t21180)
(.stop 95 t21259 t21181))
(.right false 660625000000000000000000000
(.stop 95 t21260 t21180)
(.stop 95 t21260 t21181))))
(.left false 187500000000000000000000000
(.right true 176250000000000000000000000
(.stop 63 t21261 t21175)
(.right false 660625000000000000000000000
(.stop 63 t21261 t21180)
(.stop 63 t21261 t21181)))
(.right true 176250000000000000000000000
(.stop 63 t21262 t21175)
(.right false 660625000000000000000000000
(.stop 63 t21262 t21180)
(.stop 95 t21262 t21181))))))))
(.left true 905078125000000000000000000
(.right false 566250000000000000000000000
(.left false 125000000000000000000000000
(.left true 700332031250000000000000000
(.stop 63 t21265 t21171)
(.stop 47 t21266 t21171))
(.left true 700332031250000000000000000
(.left false 187500000000000000000000000
(.stop 63 t21267 t21171)
(.stop 95 t21268 t21171))
(.stop 47 t21251 t21171)))
(.left false 125000000000000000000000000
(.left true 700332031250000000000000000
(.right false 660625000000000000000000000
(.stop 63 t21265 t21269)
(.stop 63 t21265 t21270))
(.stop 47 t21266 t21271))
(.left true 700332031250000000000000000
(.left false 187500000000000000000000000
(.right false 660625000000000000000000000
(.stop 63 t21267 t21269)
(.stop 63 t21267 t21270))
(.right false 660625000000000000000000000
(.stop 63 t21268 t21269)
(.right true 176250000000000000000000000
(.stop 47 t21268 t21272)
(.stop 63 t21268 t21181))))
(.left false 187500000000000000000000000
(.stop 47 t21273 t21271)
(.stop 63 t21274 t21271)))))
(.left false 125000000000000000000000000
(.right false 566250000000000000000000000
(.stop 47 t21252 t21171)
(.stop 47 t21252 t21271))
(.right false 566250000000000000000000000
(.stop 47 t21254 t21171)
(.left true 1147050781250000000000000000
(.stop 47 t21275 t21271)
(.stop 31 t21276 t21271)))))))
(.left true 532812500000000000000000000
(.right false 377500000000000000000000000
(.left false 375000000000000000000000000
(.right false 188750000000000000000000000
(.left true 309453125000000000000000000
(.stop 63 t21277 t21161)
(.stop 95 t21278 t21161))
(.left true 309453125000000000000000000
(.right false 283125000000000000000000000
(.stop 63 t21277 t21167)
(.stop 95 t21277 t21168))
(.right false 283125000000000000000000000
(.left true 402519531250000000000000000
(.stop 63 t21279 t21167)
(.stop 63 t21280 t21167))
(.left true 402519531250000000000000000
(.left false 312500000000000000000000000
(.stop 63 t21281 t21168)
(.stop 95 t21282 t21168))
(.left false 312500000000000000000000000
(.stop 63 t21283 t21168)
(.stop 63 t21284 t21168))))))
(.right false 188750000000000000000000000
(.left true 309453125000000000000000000
(.stop 63 t21285 t21161)
(.left true 402519531250000000000000000
(.stop 95 t21286 t21161)
(.stop 95 t21287 t21161)))
(.left true 309453125000000000000000000
(.right false 283125000000000000000000000
(.stop 95 t21285 t21167)
(.right true 176250000000000000000000000
(.stop 63 t21285 t21195)
(.stop 95 t21285 t21194)))
(.right false 283125000000000000000000000
(.left true 402519531250000000000000000
(.stop 95 t21286 t21167)
(.left false 437500000000000000000000000
(.stop 63 t21288 t21167)
(.stop 63 t21289 t21167)))
(.left true 402519531250000000000000000
(.right true 176250000000000000000000000
(.stop 95 t21286 t21195)
(.stop 95 t21286 t21194))
(.left false 437500000000000000000000000
(.stop 95 t21288 t21168)
(.right true 176250000000000000000000000
(.stop 63 t21289 t21195)
(.stop 95 t21289 t21194))))))))
(.left false 375000000000000000000000000
(.right false 566250000000000000000000000
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.stop 127 t21277 t21173)
(.right false 471875000000000000000000000
(.stop 95 t21277 t21176)
(.left false 312500000000000000000000000
(.stop 95 t21290 t21177)
(.stop 95 t21291 t21177))))
(.left true 402519531250000000000000000
(.right true 176250000000000000000000000
(.left false 312500000000000000000000000
(.stop 63 t21281 t21173)
(.stop 95 t21282 t21173))
(.right false 471875000000000000000000000
(.left false 312500000000000000000000000
(.stop 63 t21281 t21176)
(.stop 95 t21282 t21176))
(.left false 312500000000000000000000000
(.stop 95 t21281 t21177)
(.stop 95 t21282 t21177))))
(.left false 312500000000000000000000000
(.right false 471875000000000000000000000
(.stop 63 t21283 t21255)
(.stop 95 t21283 t21256))
(.right true 176250000000000000000000000
(.stop 95 t21284 t21173)
(.right false 471875000000000000000000000
(.stop 63 t21284 t21176)
(.stop 95 t21284 t21177))))))
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.stop 63 t21277 t21214)
(.stop 95 t21277 t21213))
(.left false 312500000000000000000000000
(.stop 127 t21290 t21174)
(.right false 660625000000000000000000000
(.stop 95 t21291 t21180)
(.stop 95 t21291 t21181))))
(.left false 312500000000000000000000000
(.right true 176250000000000000000000000
(.left true 402519531250000000000000000
(.stop 95 t21281 t21175)
(.stop 63 t21283 t21175))
(.left true 402519531250000000000000000
(.right false 660625000000000000000000000
(.stop 95 t21281 t21180)
(.stop 95 t21281 t21181))
(.right false 660625000000000000000000000
(.stop 95 t21283 t21180)
(.left true 463012695312500000000000000
(.stop 95 t21292 t21181)
(.stop 95 t21293 t21181)))))
(.right true 176250000000000000000000000
(.left true 402519531250000000000000000
(.stop 95 t21282 t21175)
(.right true 102812500000000000000000000
(.stop 63 t21284 t21214)
(.stop 95 t21284 t21213)))
(.left true 402519531250000000000000000
(.right false 660625000000000000000000000
(.stop 95 t21282 t21180)
(.stop 127 t21282 t21181))
(.right false 660625000000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t21294 t21180)
(.stop 95 t21295 t21180))
(.left true 463012695312500000000000000
(.stop 127 t21294 t21181)
(.stop 127 t21295 t21181))))))))
(.right false 566250000000000000000000000
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.stop 63 t21285 t21208)
(.stop 95 t21285 t21207))
(.right false 471875000000000000000000000
(.stop 95 t21285 t21176)
(.stop 127 t21285 t21177)))
(.right true 176250000000000000000000000
(.left true 402519531250000000000000000
(.right true 102812500000000000000000000
(.stop 63 t21286 t21208)
(.right false 471875000000000000000000000
(.stop 95 t21286 t21302)
(.stop 95 t21286 t21303)))
(.left false 437500000000000000000000000
(.right false 471875000000000000000000000
(.stop 63 t21288 t21304)
(.stop 95 t21288 t21305))
(.right false 471875000000000000000000000
(.stop 95 t21289 t21304)
(.stop 95 t21289 t21305))))
(.left true 402519531250000000000000000
(.right false 471875000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t21296 t21176)
(.stop 95 t21297 t21176))
(.left false 437500000000000000000000000
(.stop 95 t21296 t21177)
(.stop 127 t21297 t21177)))
(.right false 471875000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t21288 t21176)
(.stop 127 t21289 t21176))
(.left false 437500000000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t21298 t21177)
(.stop 95 t21299 t21177))
(.left true 463012695312500000000000000
(.stop 95 t21300 t21177)
(.stop 95 t21301 t21177)))))))
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.stop 63 t21285 t21214)
(.stop 95 t21285 t21213))
(.left false 437500000000000000000000000
(.right false 660625000000000000000000000
(.stop 95 t21306 t21180)
(.stop 95 t21306 t21181))
(.right false 660625000000000000000000000
(.stop 95 t21307 t21180)
(.stop 95 t21307 t21181))))
(.right true 176250000000000000000000000
(.left true 402519531250000000000000000
(.right true 102812500000000000000000000
(.stop 63 t21286 t21214)
(.left false 437500000000000000000000000
(.stop 95 t21296 t21213)
(.stop 95 t21297 t21213)))
(.left false 437500000000000000000000000
(.right true 102812500000000000000000000
(.stop 63 t21288 t21214)
(.stop 95 t21288 t21213))
(.right true 102812500000000000000000000
(.stop 63 t21289 t21214)
(.right false 660625000000000000000000000
(.stop 95 t21289 t21318)
(.stop 95 t21289 t21319)))))
(.left true 402519531250000000000000000
(.left false 437500000000000000000000000
(.right false 660625000000000000000000000
(.stop 127 t21296 t21180)
(.left true 351333007812500000000000000
(.stop 95 t21308 t21181)
(.stop 95 t21309 t21181)))
(.right false 660625000000000000000000000
(.stop 127 t21297 t21180)
(.right true 220312500000000000000000000
(.stop 127 t21297 t21311)
(.stop 127 t21297 t21310))))
(.left false 437500000000000000000000000
(.right false 660625000000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t21298 t21180)
(.stop 127 t21299 t21180))
(.left true 463012695312500000000000000
(.stop 159 t21298 t21181)
(.left false 406250000000000000000000000
(.stop 127 t21312 t21181)
(.stop 159 t21313 t21181))))
(.right false 660625000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t21300 t21180)
(.right true 220312500000000000000000000
(.stop 95 t21301 t21315)
(.stop 127 t21301 t21314)))
(.left true 463012695312500000000000000
(.right true 220312500000000000000000000
(.stop 95 t21300 t21311)
(.stop 127 t21300 t21310))
(.right true 220312500000000000000000000
(.stop 127 t21301 t21311)
(.left false 468750000000000000000000000
(.stop 127 t21316 t21310)
(.stop 159 t21317 t21310))))))))))))
(.right false 377500000000000000000000000
(.left true 905078125000000000000000000
(.left false 375000000000000000000000000
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.stop 47 t21320 t21161)
(.stop 47 t21321 t21161))
(.left true 700332031250000000000000000
(.left false 312500000000000000000000000
(.stop 47 t21322 t21163)
(.stop 63 t21323 t21163))
(.stop 47 t21321 t21163)))
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.stop 95 t21324 t21161)
(.stop 47 t21325 t21161))
(.left true 700332031250000000000000000
(.right false 283125000000000000000000000
(.left false 437500000000000000000000000
(.stop 63 t21326 t21167)
(.stop 63 t21327 t21167))
(.left false 437500000000000000000000000
(.stop 63 t21326 t21168)
(.stop 95 t21327 t21168)))
(.left false 437500000000000000000000000
(.stop 47 t21328 t21163)
(.stop 63 t21329 t21163)))))
(.left false 375000000000000000000000000
(.left true 1147050781250000000000000000
(.stop 47 t21330 t21253)
(.stop 31 t21331 t21253))
(.left true 1147050781250000000000000000
(.stop 63 t21332 t21253)
(.stop 31 t21333 t21253))))
(.left true 905078125000000000000000000
(.left false 375000000000000000000000000
(.right false 566250000000000000000000000
(.left true 700332031250000000000000000
(.left false 312500000000000000000000000
(.right false 471875000000000000000000000
(.stop 63 t21322 t21255)
(.stop 63 t21322 t21256))
(.right false 471875000000000000000000000
(.stop 63 t21323 t21255)
(.right true 176250000000000000000000000
(.stop 63 t21323 t21305)
(.stop 95 t21323 t21177))))
(.left false 312500000000000000000000000
(.stop 47 t21334 t21171)
(.stop 63 t21335 t21171)))
(.left true 700332031250000000000000000
(.left false 312500000000000000000000000
(.right true 176250000000000000000000000
(.stop 63 t21322 t21175)
(.right false 660625000000000000000000000
(.stop 95 t21322 t21180)
(.left true 611918945312500000000000000
(.stop 95 t21336 t21181)
(.stop 63 t21337 t21181))))
(.right true 176250000000000000000000000
(.stop 95 t21323 t21175)
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t21338 t21180)
(.stop 63 t21339 t21180))
(.left true 611918945312500000000000000
(.stop 95 t21338 t21181)
(.stop 95 t21339 t21181)))))
(.left false 312500000000000000000000000
(.right false 660625000000000000000000000
(.stop 47 t21334 t21269)
(.stop 63 t21334 t21270))
(.right false 660625000000000000000000000
(.stop 63 t21335 t21269)
(.left true 798051757812500000000000000
(.stop 63 t21340 t21270)
(.stop 47 t21341 t21270))))))
(.right false 566250000000000000000000000
(.left true 700332031250000000000000000
(.left false 437500000000000000000000000
(.right false 471875000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t21342 t21255)
(.stop 63 t21343 t21255))
(.right true 176250000000000000000000000
(.stop 63 t21326 t21305)
(.stop 127 t21326 t21177)))
(.right true 176250000000000000000000000
(.right false 471875000000000000000000000
(.stop 63 t21327 t21304)
(.stop 95 t21327 t21305))
(.right false 471875000000000000000000000
(.stop 95 t21327 t21176)
(.left true 611918945312500000000000000
(.stop 95 t21344 t21177)
(.stop 95 t21345 t21177)))))
(.left false 437500000000000000000000000
(.right false 471875000000000000000000000
(.stop 63 t21328 t21255)
(.stop 63 t21328 t21256))
(.right false 471875000000000000000000000
(.stop 63 t21329 t21255)
(.left true 798051757812500000000000000
(.stop 63 t21346 t21256)
(.stop 47 t21347 t21256)))))
(.left true 700332031250000000000000000
(.right true 176250000000000000000000000
(.left false 437500000000000000000000000
(.right false 660625000000000000000000000
(.stop 63 t21326 t21355)
(.stop 95 t21326 t21272))
(.right true 102812500000000000000000000
(.stop 63 t21327 t21214)
(.left true 611918945312500000000000000
(.stop 95 t21344 t21213)
(.stop 95 t21345 t21213))))
(.left false 437500000000000000000000000
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t21342 t21180)
(.stop 95 t21343 t21180))
(.left true 611918945312500000000000000
(.left false 406250000000000000000000000
(.stop 95 t21348 t21181)
(.stop 127 t21349 t21181))
(.stop 127 t21343 t21181)))
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t21344 t21180)
(.stop 127 t21345 t21180))
(.left true 611918945312500000000000000
(.left false 468750000000000000000000000
(.stop 159 t21350 t21181)
(.right true 220312500000000000000000000
(.stop 95 t21351 t21311)
(.stop 159 t21351 t21310)))
(.left false 468750000000000000000000000
(.stop 127 t21352 t21181)
(.left true 654962158203125000000000000
(.stop 127 t21353 t21181)
(.stop 95 t21354 t21181)))))))
(.left false 437500000000000000000000000
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.stop 63 t21356 t21269)
(.stop 127 t21356 t21270))
(.stop 63 t21357 t21271))
(.right true 176250000000000000000000000
(.left true 798051757812500000000000000
(.stop 63 t21346 t21175)
(.stop 47 t21347 t21175))
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.stop 63 t21346 t21180)
(.stop 95 t21346 t21181))
(.stop 63 t21347 t21174)))))))
(.left false 375000000000000000000000000
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.stop 47 t21330 t21171)
(.stop 31 t21331 t21171))
(.left true 1147050781250000000000000000
(.stop 47 t21330 t21271)
(.stop 31 t21331 t21271)))
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.stop 47 t21332 t21171)
(.stop 31 t21333 t21171))
(.left true 1147050781250000000000000000
(.left false 437500000000000000000000000
(.stop 47 t21358 t21271)
(.stop 47 t21359 t21271))
(.stop 31 t21333 t21271))))))))
(.left true 2915312500000000000000000000
(.left false 250000000000000000000000000
(.left true 2096328125000000000000000000
(.right false 377500000000000000000000000
(.stop 31 t21360 t21253)
(.left false 125000000000000000000000000
(.stop 31 t21361 t21362)
(.stop 31 t21363 t21362)))
(.stop 31 t21364 t21365))
(.left true 2096328125000000000000000000
(.right false 377500000000000000000000000
(.left false 375000000000000000000000000
(.stop 31 t21366 t21253)
(.stop 31 t21367 t21253))
(.left false 375000000000000000000000000
(.stop 31 t21366 t21362)
(.stop 31 t21367 t21362)))
(.right false 377500000000000000000000000
(.stop 23 t21368 t21253)
(.stop 31 t21368 t21362))))
(.left false 250000000000000000000000000
(.left true 3883203125000000000000000000
(.stop 23 t21369 t21365)
(.stop 23 t21370 t21365))
(.left true 3883203125000000000000000000
(.stop 23 t21371 t21365)
(.stop 23 t21372 t21365)))))
(.left true 1426250000000000000000000000
(.left false 750000000000000000000000000
(.left true 532812500000000000000000000
(.right false 377500000000000000000000000
(.right false 188750000000000000000000000
(.left false 625000000000000000000000000
(.left true 309453125000000000000000000
(.stop 95 t21373 t21161)
(.left true 402519531250000000000000000
(.right false 94375000000000000000000000
(.stop 63 t21374 t21375)
(.stop 95 t21374 t21376))
(.right false 94375000000000000000000000
(.stop 63 t21377 t21375)
(.left false 562500000000000000000000000
(.stop 63 t21378 t21376)
(.stop 95 t21379 t21376)))))
(.left true 309453125000000000000000000
(.stop 95 t21380 t21161)
(.right false 94375000000000000000000000
(.left true 402519531250000000000000000
(.stop 63 t21381 t21375)
(.left false 687500000000000000000000000
(.stop 63 t21382 t21375)
(.stop 95 t21383 t21375)))
(.left true 402519531250000000000000000
(.stop 95 t21381 t21376)
(.left false 687500000000000000000000000
(.stop 95 t21382 t21376)
(.left true 463012695312500000000000000
(.stop 95 t21384 t21376)
(.stop 95 t21385 t21376)))))))
(.left false 625000000000000000000000000
(.right false 283125000000000000000000000
(.left true 309453125000000000000000000
(.stop 95 t21373 t21167)
(.left true 402519531250000000000000000
(.right true 176250000000000000000000000
(.stop 95 t21374 t21387)
(.stop 95 t21374 t21386))
(.left false 562500000000000000000000000
(.stop 95 t21378 t21167)
(.right true 176250000000000000000000000
(.stop 95 t21379 t21387)
(.stop 95 t21379 t21386)))))
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.stop 95 t21373 t21195)
(.stop 95 t21373 t21194))
(.left true 402519531250000000000000000
(.right true 176250000000000000000000000
(.stop 95 t21374 t21195)
(.stop 127 t21374 t21194))
(.right true 176250000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t21378 t21195)
(.stop 95 t21379 t21195))
(.left false 562500000000000000000000000
(.stop 95 t21378 t21194)
(.stop 127 t21379 t21194))))))
(.right false 283125000000000000000000000
(.left true 309453125000000000000000000
(.stop 95 t21380 t21167)
(.left true 402519531250000000000000000
(.right true 176250000000000000000000000
(.stop 95 t21381 t21387)
(.stop 95 t21381 t21386))
(.right true 176250000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t21382 t21387)
(.stop 127 t21383 t21387))
(.left false 687500000000000000000000000
(.stop 127 t21382 t21386)
(.right false 235937500000000000000000000
(.stop 95 t21383 t21388)
(.stop 95 t21383 t21389))))))
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.stop 95 t21380 t21195)
(.stop 95 t21380 t21194))
(.right true 176250000000000000000000000
(.left true 402519531250000000000000000
(.stop 95 t21381 t21195)
(.left false 687500000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t21382 t21393)
(.stop 95 t21382 t21392))
(.right true 102812500000000000000000000
(.stop 95 t21383 t21393)
(.stop 95 t21383 t21392))))
(.left true 402519531250000000000000000
(.stop 127 t21381 t21194)
(.left false 687500000000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t21390 t21194)
(.stop 95 t21391 t21194))
(.left true 463012695312500000000000000
(.stop 95 t21384 t21194)
(.stop 127 t21385 t21194)))))))))
(.right false 566250000000000000000000000
(.left false 625000000000000000000000000
(.right true 176250000000000000000000000
(.left true 309453125000000000000000000
(.right true 102812500000000000000000000
(.stop 63 t21373 t21208)
(.stop 95 t21373 t21207))
(.left true 402519531250000000000000000
(.right true 102812500000000000000000000
(.stop 95 t21374 t21208)
(.right false 471875000000000000000000000
(.stop 95 t21374 t21302)
(.stop 95 t21374 t21303)))
(.right true 102812500000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t21378 t21208)
(.stop 95 t21379 t21208))
(.right false 471875000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t21378 t21302)
(.stop 95 t21379 t21302))
(.left false 562500000000000000000000000
(.stop 95 t21378 t21303)
(.stop 95 t21379 t21303))))))
(.left true 309453125000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t21373 t21176)
(.stop 127 t21373 t21177))
(.right false 471875000000000000000000000
(.left true 402519531250000000000000000
(.left false 562500000000000000000000000
(.stop 95 t21394 t21176)
(.stop 95 t21395 t21176))
(.left false 562500000000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t21396 t21176)
(.stop 95 t21397 t21176))
(.left true 463012695312500000000000000
(.stop 95 t21398 t21176)
(.stop 127 t21399 t21176))))
(.left true 402519531250000000000000000
(.left false 562500000000000000000000000
(.stop 127 t21394 t21177)
(.stop 127 t21395 t21177))
(.left false 562500000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t21396 t21177)
(.stop 127 t21397 t21177))
(.left true 463012695312500000000000000
(.stop 127 t21398 t21177)
(.right true 220312500000000000000000000
(.stop 95 t21399 t21401)
(.stop 127 t21399 t21400))))))))
(.right true 176250000000000000000000000
(.left true 309453125000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t21380 t21208)
(.stop 95 t21380 t21207))
(.right true 102812500000000000000000000
(.left true 402519531250000000000000000
(.stop 95 t21381 t21208)
(.left false 687500000000000000000000000
(.stop 95 t21382 t21208)
(.stop 127 t21383 t21208)))
(.left true 402519531250000000000000000
(.right false 471875000000000000000000000
(.stop 95 t21381 t21302)
(.stop 95 t21381 t21303))
(.right false 471875000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t21382 t21302)
(.stop 95 t21383 t21302))
(.left false 687500000000000000000000000
(.stop 95 t21382 t21303)
(.stop 127 t21383 t21303))))))
(.left true 309453125000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t21380 t21176)
(.stop 127 t21380 t21177))
(.right false 471875000000000000000000000
(.left true 402519531250000000000000000
(.left false 687500000000000000000000000
(.stop 95 t21402 t21176)
(.stop 127 t21403 t21176))
(.left false 687500000000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t21390 t21176)
(.stop 127 t21391 t21176))
(.left true 463012695312500000000000000
(.stop 127 t21384 t21176)
(.stop 127 t21385 t21176))))
(.left true 402519531250000000000000000
(.right true 220312500000000000000000000
(.stop 127 t21381 t21401)
(.stop 159 t21381 t21400))
(.left false 687500000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t21390 t21177)
(.right true 220312500000000000000000000
(.stop 127 t21391 t21401)
(.stop 127 t21391 t21400)))
(.right true 220312500000000000000000000
(.stop 191 t21383 t21401)
(.left true 463012695312500000000000000
(.stop 127 t21384 t21400)
(.stop 127 t21385 t21400)))))))))
(.left false 625000000000000000000000000
(.right true 176250000000000000000000000
(.left true 309453125000000000000000000
(.right true 102812500000000000000000000
(.stop 63 t21373 t21214)
(.stop 95 t21373 t21213))
(.left true 402519531250000000000000000
(.right true 102812500000000000000000000
(.stop 95 t21374 t21214)
(.stop 159 t21374 t21213))
(.right true 102812500000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t21378 t21214)
(.stop 95 t21379 t21214))
(.left false 562500000000000000000000000
(.right false 660625000000000000000000000
(.stop 95 t21378 t21318)
(.stop 95 t21378 t21319))
(.right false 660625000000000000000000000
(.stop 95 t21379 t21318)
(.stop 127 t21379 t21319))))))
(.left true 309453125000000000000000000
(.right true 220312500000000000000000000
(.stop 159 t21373 t21199)
(.right false 660625000000000000000000000
(.stop 127 t21373 t21314)
(.stop 127 t21373 t21310)))
(.left true 402519531250000000000000000
(.right false 660625000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t21394 t21180)
(.stop 127 t21395 t21180))
(.left false 562500000000000000000000000
(.right true 220312500000000000000000000
(.stop 127 t21394 t21311)
(.stop 127 t21394 t21310))
(.right true 220312500000000000000000000
(.stop 127 t21395 t21311)
(.stop 127 t21395 t21310))))
(.left false 562500000000000000000000000
(.right false 660625000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t21396 t21180)
(.right true 220312500000000000000000000
(.stop 127 t21397 t21315)
(.stop 159 t21397 t21314)))
(.left true 463012695312500000000000000
(.right true 220312500000000000000000000
(.stop 127 t21396 t21311)
(.stop 127 t21396 t21310))
(.right true 220312500000000000000000000
(.stop 159 t21397 t21311)
(.left false 531250000000000000000000000
(.stop 159 t21404 t21310)
(.stop 159 t21405 t21310)))))
(.right false 660625000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t21398 t21180)
(.right true 220312500000000000000000000
(.stop 127 t21399 t21315)
(.stop 191 t21399 t21314)))
(.left true 463012695312500000000000000
(.right true 220312500000000000000000000
(.stop 127 t21398 t21311)
(.stop 127 t21398 t21310))
(.right true 220312500000000000000000000
(.stop 159 t21399 t21311)
(.left false 593750000000000000000000000
(.stop 159 t21406 t21310)
(.stop 159 t21407 t21310)))))))))
(.right true 176250000000000000000000000
(.left true 309453125000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t21380 t21214)
(.stop 95 t21380 t21213))
(.right true 102812500000000000000000000
(.left true 402519531250000000000000000
(.stop 95 t21381 t21214)
(.left false 687500000000000000000000000
(.stop 95 t21382 t21214)
(.stop 95 t21383 t21214)))
(.left true 402519531250000000000000000
(.stop 127 t21381 t21213)
(.left false 687500000000000000000000000
(.right false 660625000000000000000000000
(.stop 127 t21382 t21318)
(.stop 127 t21382 t21319))
(.right false 660625000000000000000000000
(.stop 127 t21383 t21318)
(.stop 127 t21383 t21319))))))
(.left true 309453125000000000000000000
(.right true 220312500000000000000000000
(.stop 127 t21380 t21199)
(.stop 159 t21380 t21198))
(.left true 402519531250000000000000000
(.right true 220312500000000000000000000
(.right false 660625000000000000000000000
(.stop 127 t21381 t21315)
(.stop 127 t21381 t21311))
(.right false 660625000000000000000000000
(.stop 159 t21381 t21314)
(.stop 159 t21381 t21310)))
(.right false 660625000000000000000000000
(.left false 687500000000000000000000000
(.right true 220312500000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t21390 t21315)
(.stop 127 t21391 t21315))
(.left true 463012695312500000000000000
(.stop 127 t21390 t21314)
(.stop 159 t21391 t21314)))
(.right true 220312500000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t21384 t21315)
(.stop 127 t21385 t21315))
(.left true 463012695312500000000000000
(.stop 127 t21384 t21314)
(.stop 127 t21385 t21314))))
(.left false 687500000000000000000000000
(.right true 220312500000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t21390 t21311)
(.stop 127 t21391 t21311))
(.left true 463012695312500000000000000
(.stop 127 t21390 t21310)
(.stop 191 t21391 t21310)))
(.right true 220312500000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t21384 t21311)
(.stop 127 t21385 t21311))
(.left true 463012695312500000000000000
(.stop 127 t21384 t21310)
(.stop 159 t21385 t21310)))))))))))
(.right false 377500000000000000000000000
(.left true 905078125000000000000000000
(.left false 625000000000000000000000000
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.left false 562500000000000000000000000
(.stop 63 t21408 t21161)
(.right false 94375000000000000000000000
(.stop 63 t21409 t21375)
(.stop 63 t21409 t21376)))
(.left false 562500000000000000000000000
(.stop 63 t21410 t21161)
(.stop 63 t21411 t21161)))
(.left true 700332031250000000000000000
(.right false 283125000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t21408 t21167)
(.left true 611918945312500000000000000
(.stop 95 t21412 t21167)
(.stop 95 t21413 t21167)))
(.left false 562500000000000000000000000
(.right true 176250000000000000000000000
(.stop 63 t21408 t21195)
(.stop 95 t21408 t21194))
(.right true 176250000000000000000000000
(.stop 95 t21409 t21195)
(.stop 127 t21409 t21194))))
(.left false 562500000000000000000000000
(.right false 283125000000000000000000000
(.stop 63 t21410 t21167)
(.stop 63 t21410 t21168))
(.right false 283125000000000000000000000
(.stop 95 t21411 t21167)
(.left true 798051757812500000000000000
(.stop 95 t21414 t21168)
(.stop 63 t21415 t21168))))))
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.left false 687500000000000000000000000
(.right false 94375000000000000000000000
(.stop 63 t21416 t21375)
(.stop 95 t21416 t21376))
(.right false 94375000000000000000000000
(.stop 95 t21417 t21375)
(.left true 611918945312500000000000000
(.stop 95 t21418 t21376)
(.stop 95 t21419 t21376))))
(.left false 687500000000000000000000000
(.left true 798051757812500000000000000
(.stop 63 t21420 t21161)
(.stop 63 t21421 t21161))
(.left true 798051757812500000000000000
(.right false 94375000000000000000000000
(.stop 63 t21422 t21375)
(.stop 95 t21422 t21376))
(.stop 63 t21423 t21161))))
(.left true 700332031250000000000000000
(.right false 283125000000000000000000000
(.left false 687500000000000000000000000
(.left true 611918945312500000000000000
(.right true 176250000000000000000000000
(.stop 95 t21424 t21387)
(.stop 95 t21424 t21386))
(.stop 127 t21425 t21167))
(.right true 176250000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t21418 t21387)
(.stop 95 t21419 t21387))
(.left true 611918945312500000000000000
(.stop 95 t21418 t21386)
(.stop 95 t21419 t21386))))
(.right true 176250000000000000000000000
(.left false 687500000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t21424 t21195)
(.stop 95 t21425 t21195))
(.left true 611918945312500000000000000
(.stop 159 t21418 t21195)
(.stop 95 t21419 t21195)))
(.left false 687500000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t21424 t21194)
(.stop 95 t21425 t21194))
(.left true 611918945312500000000000000
(.stop 127 t21418 t21194)
(.stop 127 t21419 t21194)))))
(.right false 283125000000000000000000000
(.left false 687500000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t21420 t21167)
(.stop 63 t21421 t21167))
(.left true 798051757812500000000000000
(.right true 176250000000000000000000000
(.stop 95 t21422 t21387)
(.stop 95 t21422 t21386))
(.stop 63 t21423 t21167)))
(.left false 687500000000000000000000000
(.left true 798051757812500000000000000
(.right true 176250000000000000000000000
(.stop 63 t21420 t21195)
(.stop 95 t21420 t21194))
(.stop 63 t21421 t21168))
(.left true 798051757812500000000000000
(.right true 176250000000000000000000000
(.stop 95 t21422 t21195)
(.stop 95 t21422 t21194))
(.stop 95 t21423 t21168)))))))
(.left false 625000000000000000000000000
(.left true 1147050781250000000000000000
(.right false 188750000000000000000000000
(.stop 47 t21426 t21161)
(.left false 562500000000000000000000000
(.stop 47 t21427 t21163)
(.stop 47 t21428 t21163)))
(.stop 47 t21429 t21253))
(.left true 1147050781250000000000000000
(.right false 188750000000000000000000000
(.left false 687500000000000000000000000
(.stop 47 t21430 t21161)
(.stop 63 t21431 t21161))
(.left false 687500000000000000000000000
(.stop 63 t21430 t21163)
(.right false 283125000000000000000000000
(.stop 63 t21431 t21167)
(.stop 63 t21431 t21168))))
(.right false 188750000000000000000000000
(.stop 47 t21432 t21161)
(.stop 47 t21432 t21163)))))
(.left true 905078125000000000000000000
(.left false 625000000000000000000000000
(.right false 566250000000000000000000000
(.left true 700332031250000000000000000
(.right true 176250000000000000000000000
(.left false 562500000000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t21408 t21304)
(.stop 127 t21408 t21305))
(.right false 471875000000000000000000000
(.stop 159 t21409 t21304)
(.left true 611918945312500000000000000
(.stop 127 t21412 t21305)
(.stop 95 t21413 t21305))))
(.right false 471875000000000000000000000
(.left false 562500000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t21433 t21176)
(.stop 95 t21434 t21176))
(.left true 611918945312500000000000000
(.stop 127 t21412 t21176)
(.stop 95 t21413 t21176)))
(.left false 562500000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t21433 t21177)
(.stop 95 t21434 t21177))
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 127 t21412 t21401)
(.stop 159 t21412 t21400))
(.stop 255 t21413 t21177)))))
(.left false 562500000000000000000000000
(.right false 471875000000000000000000000
(.left true 798051757812500000000000000
(.stop 63 t21435 t21255)
(.stop 47 t21436 t21255))
(.left true 798051757812500000000000000
(.right true 176250000000000000000000000
(.stop 63 t21435 t21305)
(.stop 95 t21435 t21177))
(.stop 63 t21436 t21256)))
(.right true 176250000000000000000000000
(.left true 798051757812500000000000000
(.right false 471875000000000000000000000
(.stop 63 t21414 t21304)
(.stop 63 t21414 t21305))
(.stop 63 t21415 t21173))
(.right false 471875000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t21414 t21176)
(.stop 63 t21415 t21176))
(.left true 798051757812500000000000000
(.stop 95 t21414 t21177)
(.stop 63 t21415 t21177))))))
(.left true 700332031250000000000000000
(.right true 176250000000000000000000000
(.left false 562500000000000000000000000
(.right true 102812500000000000000000000
(.stop 63 t21408 t21214)
(.left true 611918945312500000000000000
(.stop 127 t21433 t21213)
(.stop 127 t21434 t21213)))
(.right true 102812500000000000000000000
(.stop 95 t21409 t21214)
(.left true 611918945312500000000000000
(.right false 660625000000000000000000000
(.stop 95 t21412 t21318)
(.stop 95 t21412 t21319))
(.right false 660625000000000000000000000
(.stop 95 t21413 t21318)
(.stop 95 t21413 t21319)))))
(.left false 562500000000000000000000000
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 127 t21433 t21315)
(.stop 191 t21433 t21314))
(.left false 531250000000000000000000000
(.stop 95 t21437 t21180)
(.stop 127 t21438 t21180)))
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 255 t21433 t21311)
(.left false 531250000000000000000000000
(.stop 191 t21439 t21310)
(.stop 255 t21440 t21310)))
(.left false 531250000000000000000000000
(.left true 654962158203125000000000000
(.stop 127 t21441 t21181)
(.stop 95 t21442 t21181))
(.left true 654962158203125000000000000
(.stop 191 t21443 t21181)
(.stop 127 t21444 t21181)))))
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 159 t21412 t21315)
(.left false 593750000000000000000000000
(.stop 159 t21445 t21314)
(.stop 159 t21446 t21314)))
(.right true 220312500000000000000000000
(.stop 127 t21413 t21315)
(.left false 593750000000000000000000000
(.stop 127 t21447 t21314)
(.stop 127 t21448 t21314))))
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.left false 593750000000000000000000000
(.stop 127 t21445 t21311)
(.stop 159 t21446 t21311))
(.left false 593750000000000000000000000
(.left true 571202392578125000000000000
(.stop 159 t21449 t21310)
(.stop 159 t21450 t21310))
(.left true 571202392578125000000000000
(.stop 159 t21451 t21310)
(.stop 159 t21452 t21310))))
(.right true 220312500000000000000000000
(.left false 593750000000000000000000000
(.stop 127 t21447 t21311)
(.stop 127 t21448 t21311))
(.left false 593750000000000000000000000
(.stop 255 t21447 t21310)
(.stop 255 t21448 t21310)))))))
(.left false 562500000000000000000000000
(.right true 176250000000000000000000000
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.stop 63 t21435 t21355)
(.stop 63 t21435 t21272))
(.stop 63 t21436 t21175))
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.stop 95 t21435 t21180)
(.stop 159 t21435 t21181))
(.stop 95 t21436 t21174)))
(.right true 176250000000000000000000000
(.left true 798051757812500000000000000
(.right true 102812500000000000000000000
(.stop 63 t21414 t21214)
(.stop 127 t21414 t21213))
(.stop 95 t21415 t21175))
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.stop 159 t21414 t21180)
(.left false 593750000000000000000000000
(.stop 127 t21453 t21181)
(.stop 159 t21454 t21181)))
(.right false 660625000000000000000000000
(.stop 63 t21415 t21180)
(.stop 95 t21415 t21181)))))))
(.right false 566250000000000000000000000
(.left true 700332031250000000000000000
(.right true 176250000000000000000000000
(.left false 687500000000000000000000000
(.right false 471875000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t21424 t21304)
(.stop 95 t21425 t21304))
(.right true 102812500000000000000000000
(.stop 95 t21416 t21459)
(.left true 611918945312500000000000000
(.stop 95 t21424 t21303)
(.stop 95 t21425 t21303))))
(.right true 102812500000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t21418 t21208)
(.stop 95 t21419 t21208))
(.right false 471875000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t21418 t21302)
(.stop 95 t21419 t21302))
(.left true 611918945312500000000000000
(.stop 95 t21418 t21303)
(.stop 95 t21419 t21303)))))
(.right false 471875000000000000000000000
(.left false 687500000000000000000000000
(.left true 611918945312500000000000000
(.stop 159 t21424 t21176)
(.stop 127 t21425 t21176))
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 127 t21418 t21456)
(.stop 127 t21418 t21455))
(.right false 424687500000000000000000000
(.stop 95 t21419 t21457)
(.stop 127 t21419 t21458))))
(.left false 687500000000000000000000000
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 127 t21424 t21401)
(.stop 191 t21424 t21400))
(.right true 220312500000000000000000000
(.stop 127 t21425 t21401)
(.stop 159 t21425 t21400)))
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 127 t21418 t21401)
(.stop 191 t21418 t21400))
(.right true 220312500000000000000000000
(.stop 127 t21419 t21401)
(.stop 159 t21419 t21400))))))
(.right true 176250000000000000000000000
(.left false 687500000000000000000000000
(.left true 798051757812500000000000000
(.right false 471875000000000000000000000
(.stop 95 t21420 t21304)
(.stop 95 t21420 t21305))
(.stop 95 t21421 t21173))
(.left true 798051757812500000000000000
(.right false 471875000000000000000000000
(.right true 102812500000000000000000000
(.stop 63 t21422 t21462)
(.stop 95 t21422 t21302))
(.right true 102812500000000000000000000
(.stop 95 t21422 t21459)
(.stop 95 t21422 t21303)))
(.right false 471875000000000000000000000
(.stop 95 t21423 t21304)
(.stop 95 t21423 t21305))))
(.left false 687500000000000000000000000
(.right false 471875000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t21420 t21176)
(.stop 63 t21421 t21176))
(.left true 798051757812500000000000000
(.stop 127 t21420 t21177)
(.stop 95 t21421 t21177)))
(.right false 471875000000000000000000000
(.left true 798051757812500000000000000
(.stop 127 t21422 t21176)
(.stop 95 t21423 t21176))
(.left true 798051757812500000000000000
(.left false 718750000000000000000000000
(.stop 127 t21460 t21177)
(.stop 127 t21461 t21177))
(.stop 95 t21423 t21177))))))
(.left true 700332031250000000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.left false 687500000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t21424 t21214)
(.stop 95 t21425 t21214))
(.left true 611918945312500000000000000
(.stop 95 t21418 t21214)
(.stop 95 t21419 t21214)))
(.left false 687500000000000000000000000
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t21424 t21318)
(.stop 95 t21425 t21318))
(.left true 611918945312500000000000000
(.stop 95 t21424 t21319)
(.stop 95 t21425 t21319)))
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t21418 t21318)
(.stop 95 t21419 t21318))
(.left true 611918945312500000000000000
(.stop 127 t21418 t21319)
(.stop 95 t21419 t21319)))))
(.left false 687500000000000000000000000
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 191 t21424 t21315)
(.left true 571202392578125000000000000
(.stop 159 t21463 t21314)
(.stop 191 t21464 t21314)))
(.right true 220312500000000000000000000
(.stop 159 t21425 t21315)
(.left false 656250000000000000000000000
(.stop 159 t21465 t21314)
(.stop 127 t21466 t21314))))
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.left false 656250000000000000000000000
(.stop 159 t21467 t21311)
(.stop 159 t21468 t21311))
(.left true 571202392578125000000000000
(.stop 191 t21463 t21310)
(.stop 319 t21464 t21310)))
(.right true 220312500000000000000000000
(.left false 656250000000000000000000000
(.stop 127 t21465 t21311)
(.stop 127 t21466 t21311))
(.left true 654962158203125000000000000
(.stop 255 t21469 t21310)
(.stop 255 t21470 t21310)))))
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 159 t21418 t21315)
(.left true 571202392578125000000000000
(.stop 127 t21471 t21314)
(.stop 159 t21472 t21314)))
(.right true 220312500000000000000000000
(.stop 159 t21419 t21315)
(.stop 255 t21419 t21314)))
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 255 t21418 t21311)
(.left true 571202392578125000000000000
(.stop 159 t21471 t21310)
(.stop 191 t21472 t21310)))
(.right true 220312500000000000000000000
(.stop 255 t21419 t21311)
(.left true 654962158203125000000000000
(.stop 191 t21473 t21310)
(.stop 191 t21474 t21310)))))))
(.right true 176250000000000000000000000
(.left false 687500000000000000000000000
(.left true 798051757812500000000000000
(.right true 102812500000000000000000000
(.stop 63 t21420 t21214)
(.right false 660625000000000000000000000
(.stop 95 t21420 t21318)
(.stop 95 t21420 t21319)))
(.right true 102812500000000000000000000
(.stop 63 t21421 t21214)
(.stop 95 t21421 t21213)))
(.left true 798051757812500000000000000
(.right true 102812500000000000000000000
(.stop 95 t21422 t21214)
(.right false 660625000000000000000000000
(.stop 95 t21422 t21318)
(.stop 95 t21422 t21319)))
(.right true 102812500000000000000000000
(.stop 63 t21423 t21214)
(.stop 95 t21423 t21213))))
(.left false 687500000000000000000000000
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.left false 656250000000000000000000000
(.stop 127 t21475 t21180)
(.stop 127 t21476 t21180))
(.right true 220312500000000000000000000
(.stop 159 t21420 t21311)
(.left false 656250000000000000000000000
(.stop 127 t21475 t21310)
(.stop 159 t21476 t21310))))
(.right false 660625000000000000000000000
(.stop 95 t21421 t21180)
(.stop 95 t21421 t21181)))
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.right true 220312500000000000000000000
(.stop 127 t21422 t21315)
(.stop 191 t21422 t21314))
(.right true 220312500000000000000000000
(.stop 191 t21422 t21311)
(.left true 748028564453125000000000000
(.stop 159 t21477 t21310)
(.stop 127 t21478 t21310))))
(.right false 660625000000000000000000000
(.stop 95 t21423 t21180)
(.stop 127 t21423 t21181))))))))
(.left false 625000000000000000000000000
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.left false 562500000000000000000000000
(.stop 47 t21427 t21171)
(.stop 63 t21428 t21171))
(.stop 47 t21429 t21171))
(.left true 1147050781250000000000000000
(.left false 562500000000000000000000000
(.stop 63 t21427 t21271)
(.left true 1021411132812500000000000000
(.stop 63 t21479 t21271)
(.stop 47 t21480 t21271)))
(.stop 47 t21429 t21271)))
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.left false 687500000000000000000000000
(.left true 1021411132812500000000000000
(.stop 63 t21481 t21171)
(.stop 47 t21482 t21171))
(.left true 1021411132812500000000000000
(.right true 176250000000000000000000000
(.stop 63 t21483 t21173)
(.stop 63 t21483 t21172))
(.stop 47 t21484 t21171)))
(.stop 47 t21432 t21171))
(.left true 1147050781250000000000000000
(.left false 687500000000000000000000000
(.left true 1021411132812500000000000000
(.right true 176250000000000000000000000
(.stop 63 t21481 t21175)
(.stop 63 t21481 t21174))
(.stop 47 t21482 t21271))
(.right true 176250000000000000000000000
(.left true 1021411132812500000000000000
(.stop 63 t21483 t21175)
(.stop 47 t21484 t21175))
(.left true 1021411132812500000000000000
(.stop 95 t21483 t21174)
(.stop 47 t21484 t21174))))
(.stop 47 t21432 t21271)))))))
(.right false 377500000000000000000000000
(.left true 532812500000000000000000000
(.right false 188750000000000000000000000
(.left false 875000000000000000000000000
(.left true 309453125000000000000000000
(.stop 95 t21485 t21161)
(.right false 94375000000000000000000000
(.left true 402519531250000000000000000
(.stop 63 t21486 t21375)
(.left false 812500000000000000000000000
(.stop 95 t21487 t21375)
(.stop 95 t21488 t21375)))
(.left true 402519531250000000000000000
(.stop 95 t21486 t21376)
(.left false 812500000000000000000000000
(.right true 176250000000000000000000000
(.stop 95 t21487 t21490)
(.stop 95 t21487 t21489))
(.right true 176250000000000000000000000
(.stop 95 t21488 t21490)
(.stop 127 t21488 t21489))))))
(.left true 309453125000000000000000000
(.stop 95 t21491 t21161)
(.right false 94375000000000000000000000
(.left true 402519531250000000000000000
(.stop 95 t21492 t21375)
(.left false 937500000000000000000000000
(.stop 95 t21493 t21375)
(.stop 95 t21494 t21375)))
(.left true 402519531250000000000000000
(.stop 95 t21492 t21376)
(.left false 937500000000000000000000000
(.right true 176250000000000000000000000
(.stop 127 t21493 t21490)
(.stop 159 t21493 t21489))
(.right true 176250000000000000000000000
(.stop 127 t21494 t21490)
(.right false 141562500000000000000000000
(.stop 95 t21494 t21495)
(.stop 95 t21494 t21496))))))))
(.left false 875000000000000000000000000
(.right false 283125000000000000000000000
(.left true 309453125000000000000000000
(.stop 95 t21485 t21167)
(.right true 176250000000000000000000000
(.left true 402519531250000000000000000
(.stop 95 t21486 t21387)
(.left false 812500000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t21487 t21498)
(.stop 95 t21487 t21497))
(.right true 102812500000000000000000000
(.stop 95 t21488 t21498)
(.stop 95 t21488 t21497))))
(.left true 402519531250000000000000000
(.stop 95 t21486 t21386)
(.left false 812500000000000000000000000
(.right false 235937500000000000000000000
(.stop 95 t21487 t21388)
(.stop 95 t21487 t21389))
(.right false 235937500000000000000000000
(.stop 95 t21488 t21388)
(.stop 127 t21488 t21389))))))
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.stop 95 t21485 t21195)
(.stop 95 t21485 t21194))
(.right true 176250000000000000000000000
(.left true 402519531250000000000000000
(.stop 95 t21486 t21195)
(.left false 812500000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t21487 t21393)
(.stop 95 t21487 t21392))
(.right true 102812500000000000000000000
(.stop 95 t21488 t21393)
(.stop 127 t21488 t21392))))
(.left true 402519531250000000000000000
(.stop 127 t21486 t21194)
(.left false 812500000000000000000000000
(.right false 330312500000000000000000000
(.stop 127 t21487 t21499)
(.stop 127 t21487 t21500))
(.right false 330312500000000000000000000
(.stop 127 t21488 t21499)
(.stop 127 t21488 t21500)))))))
(.right false 283125000000000000000000000
(.left true 309453125000000000000000000
(.stop 95 t21491 t21167)
(.right true 176250000000000000000000000
(.left true 402519531250000000000000000
(.stop 95 t21492 t21387)
(.left false 937500000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t21493 t21498)
(.stop 127 t21493 t21497))
(.right true 102812500000000000000000000
(.stop 95 t21494 t21498)
(.stop 127 t21494 t21497))))
(.left true 402519531250000000000000000
(.stop 95 t21492 t21386)
(.left false 937500000000000000000000000
(.right false 235937500000000000000000000
(.stop 95 t21493 t21388)
(.stop 127 t21493 t21389))
(.right false 235937500000000000000000000
(.stop 95 t21494 t21388)
(.stop 127 t21494 t21389))))))
(.right true 176250000000000000000000000
(.left true 309453125000000000000000000
(.stop 95 t21491 t21195)
(.left true 402519531250000000000000000
(.stop 95 t21492 t21195)
(.right true 102812500000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t21493 t21393)
(.stop 95 t21494 t21393))
(.left false 937500000000000000000000000
(.stop 127 t21493 t21392)
(.stop 127 t21494 t21392)))))
(.left true 309453125000000000000000000
(.stop 95 t21491 t21194)
(.left true 402519531250000000000000000
(.stop 127 t21492 t21194)
(.left false 937500000000000000000000000
(.right false 330312500000000000000000000
(.stop 127 t21493 t21499)
(.stop 127 t21493 t21500))
(.right false 330312500000000000000000000
(.stop 127 t21494 t21499)
(.stop 127 t21494 t21500)))))))))
(.left true 905078125000000000000000000
(.left false 875000000000000000000000000
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.right false 94375000000000000000000000
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t21501 t21375)
(.stop 95 t21502 t21375))
(.left true 611918945312500000000000000
(.stop 95 t21503 t21375)
(.left false 843750000000000000000000000
(.stop 95 t21504 t21375)
(.stop 95 t21505 t21375))))
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.right false 141562500000000000000000000
(.stop 95 t21501 t21506)
(.stop 95 t21501 t21507))
(.right false 141562500000000000000000000
(.stop 95 t21502 t21506)
(.stop 95 t21502 t21507)))
(.left true 611918945312500000000000000
(.right true 176250000000000000000000000
(.stop 191 t21503 t21490)
(.right false 141562500000000000000000000
(.stop 95 t21503 t21495)
(.stop 95 t21503 t21496)))
(.right false 141562500000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t21504 t21506)
(.stop 95 t21505 t21506))
(.right true 176250000000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t21504 t21509)
(.stop 95 t21505 t21509))
(.stop 127 t21508 t21496))))))
(.left false 812500000000000000000000000
(.right false 94375000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t21510 t21375)
(.stop 63 t21511 t21375))
(.left true 798051757812500000000000000
(.right false 141562500000000000000000000
(.stop 95 t21510 t21506)
(.stop 95 t21510 t21507))
(.stop 95 t21511 t21376)))
(.right false 94375000000000000000000000
(.left true 798051757812500000000000000
(.left false 843750000000000000000000000
(.stop 95 t21512 t21375)
(.stop 95 t21513 t21375))
(.stop 95 t21514 t21375))
(.left true 798051757812500000000000000
(.right false 141562500000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t21512 t21506)
(.stop 95 t21513 t21506))
(.left false 843750000000000000000000000
(.stop 95 t21512 t21507)
(.right true 176250000000000000000000000
(.stop 95 t21513 t21509)
(.stop 95 t21513 t21496))))
(.left false 843750000000000000000000000
(.stop 95 t21515 t21376)
(.stop 95 t21516 t21376))))))
(.left true 700332031250000000000000000
(.right false 283125000000000000000000000
(.left false 812500000000000000000000000
(.right true 176250000000000000000000000
(.left true 611918945312500000000000000
(.right true 102812500000000000000000000
(.stop 95 t21501 t21498)
(.stop 95 t21501 t21497))
(.right true 102812500000000000000000000
(.stop 95 t21502 t21498)
(.stop 95 t21502 t21497)))
(.left true 611918945312500000000000000
(.right false 235937500000000000000000000
(.stop 95 t21501 t21388)
(.stop 95 t21501 t21389))
(.right false 235937500000000000000000000
(.stop 95 t21502 t21388)
(.stop 95 t21502 t21389))))
(.right true 176250000000000000000000000
(.left true 611918945312500000000000000
(.right true 102812500000000000000000000
(.stop 95 t21503 t21498)
(.stop 127 t21503 t21497))
(.right true 102812500000000000000000000
(.stop 127 t21508 t21498)
(.right false 235937500000000000000000000
(.stop 95 t21508 t21517)
(.stop 127 t21508 t21518))))
(.left true 611918945312500000000000000
(.right false 235937500000000000000000000
(.stop 95 t21503 t21388)
(.stop 127 t21503 t21389))
(.right false 235937500000000000000000000
(.stop 127 t21508 t21388)
(.stop 127 t21508 t21389)))))
(.right true 176250000000000000000000000
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.right true 102812500000000000000000000
(.stop 95 t21501 t21393)
(.stop 95 t21501 t21392))
(.right true 102812500000000000000000000
(.stop 95 t21502 t21393)
(.stop 95 t21502 t21392)))
(.left true 611918945312500000000000000
(.right true 102812500000000000000000000
(.stop 95 t21503 t21393)
(.stop 127 t21503 t21392))
(.right true 102812500000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t21504 t21393)
(.stop 95 t21505 t21393))
(.left false 843750000000000000000000000
(.stop 95 t21504 t21392)
(.stop 127 t21505 t21392)))))
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.right false 330312500000000000000000000
(.stop 127 t21501 t21499)
(.stop 127 t21501 t21500))
(.right false 330312500000000000000000000
(.stop 127 t21502 t21499)
(.stop 127 t21502 t21500)))
(.left true 611918945312500000000000000
(.right false 330312500000000000000000000
(.stop 127 t21503 t21499)
(.stop 127 t21503 t21500))
(.right false 330312500000000000000000000
(.stop 159 t21508 t21499)
(.stop 255 t21508 t21500))))))
(.right false 283125000000000000000000000
(.left false 812500000000000000000000000
(.left true 798051757812500000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t21510 t21498)
(.stop 95 t21510 t21497))
(.right false 235937500000000000000000000
(.stop 95 t21510 t21388)
(.stop 95 t21510 t21389)))
(.stop 159 t21511 t21167))
(.left true 798051757812500000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t21512 t21498)
(.stop 95 t21513 t21498))
(.left false 843750000000000000000000000
(.stop 95 t21512 t21497)
(.stop 127 t21513 t21497)))
(.right false 235937500000000000000000000
(.stop 159 t21519 t21388)
(.stop 159 t21519 t21389)))
(.right true 176250000000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t21515 t21387)
(.stop 95 t21516 t21387))
(.right false 235937500000000000000000000
(.stop 95 t21514 t21388)
(.stop 95 t21514 t21389)))))
(.left false 812500000000000000000000000
(.right true 176250000000000000000000000
(.left true 798051757812500000000000000
(.right true 102812500000000000000000000
(.stop 95 t21510 t21393)
(.stop 95 t21510 t21392))
(.stop 95 t21511 t21195))
(.left true 798051757812500000000000000
(.right false 330312500000000000000000000
(.stop 95 t21510 t21499)
(.stop 127 t21510 t21500))
(.stop 95 t21511 t21194)))
(.right true 176250000000000000000000000
(.left true 798051757812500000000000000
(.right true 102812500000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t21512 t21393)
(.stop 95 t21513 t21393))
(.left false 843750000000000000000000000
(.stop 95 t21512 t21392)
(.stop 127 t21513 t21392)))
(.right true 102812500000000000000000000
(.stop 95 t21514 t21393)
(.stop 95 t21514 t21392)))
(.left true 798051757812500000000000000
(.right false 330312500000000000000000000
(.stop 159 t21519 t21499)
(.stop 191 t21519 t21500))
(.left false 843750000000000000000000000
(.stop 95 t21515 t21194)
(.stop 95 t21516 t21194))))))))
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.right false 94375000000000000000000000
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.right false 47187500000000000000000000
(.stop 95 t21520 t21521)
(.stop 95 t21520 t21522))
(.left false 906250000000000000000000000
(.right false 47187500000000000000000000
(.stop 95 t21523 t21521)
(.stop 95 t21523 t21522))
(.right false 47187500000000000000000000
(.stop 95 t21524 t21521)
(.left true 654962158203125000000000000
(.stop 95 t21525 t21522)
(.stop 95 t21526 t21522)))))
(.left true 611918945312500000000000000
(.right false 47187500000000000000000000
(.stop 95 t21527 t21521)
(.stop 127 t21527 t21522))
(.left false 968750000000000000000000000
(.right false 47187500000000000000000000
(.left true 654962158203125000000000000
(.stop 95 t21528 t21521)
(.stop 95 t21529 t21521))
(.left true 654962158203125000000000000
(.stop 95 t21528 t21522)
(.right true 176250000000000000000000000
(.stop 95 t21529 t21531)
(.stop 95 t21529 t21530))))
(.right false 47187500000000000000000000
(.left true 654962158203125000000000000
(.stop 95 t21532 t21521)
(.left false 984375000000000000000000000
(.stop 95 t21533 t21521)
(.stop 95 t21534 t21521)))
(.left true 654962158203125000000000000
(.stop 95 t21532 t21522)
(.right true 176250000000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t21533 t21531)
(.stop 127 t21534 t21531))
(.left false 984375000000000000000000000
(.stop 95 t21533 t21530)
(.stop 95 t21534 t21530))))))))
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.right true 176250000000000000000000000
(.right false 141562500000000000000000000
(.stop 95 t21520 t21535)
(.stop 127 t21520 t21509))
(.right false 141562500000000000000000000
(.stop 95 t21520 t21495)
(.stop 95 t21520 t21496)))
(.right false 141562500000000000000000000
(.left false 906250000000000000000000000
(.left true 654962158203125000000000000
(.stop 95 t21536 t21506)
(.stop 95 t21537 t21506))
(.left true 654962158203125000000000000
(.stop 95 t21525 t21506)
(.stop 159 t21526 t21506)))
(.right true 176250000000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t21523 t21509)
(.left true 654962158203125000000000000
(.stop 95 t21525 t21509)
(.stop 95 t21526 t21509)))
(.left false 906250000000000000000000000
(.stop 95 t21523 t21496)
(.stop 127 t21524 t21496)))))
(.left true 611918945312500000000000000
(.right true 176250000000000000000000000
(.right false 141562500000000000000000000
(.stop 127 t21527 t21535)
(.left false 968750000000000000000000000
(.stop 95 t21538 t21509)
(.stop 95 t21539 t21509)))
(.right false 141562500000000000000000000
(.stop 95 t21527 t21495)
(.stop 127 t21527 t21496)))
(.right true 176250000000000000000000000
(.left false 968750000000000000000000000
(.right false 141562500000000000000000000
(.left true 654962158203125000000000000
(.stop 95 t21528 t21535)
(.stop 127 t21529 t21535))
(.left true 654962158203125000000000000
(.stop 95 t21528 t21509)
(.right true 102812500000000000000000000
(.stop 95 t21529 t21544)
(.stop 95 t21529 t21543))))
(.right false 141562500000000000000000000
(.left true 654962158203125000000000000
(.stop 95 t21532 t21535)
(.right true 102812500000000000000000000
(.stop 127 t21540 t21546)
(.stop 127 t21540 t21545)))
(.left true 654962158203125000000000000
(.stop 127 t21532 t21509)
(.right true 102812500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t21533 t21544)
(.stop 127 t21534 t21544))
(.stop 127 t21540 t21543)))))
(.right false 141562500000000000000000000
(.left false 968750000000000000000000000
(.left true 654962158203125000000000000
(.stop 95 t21528 t21495)
(.stop 95 t21529 t21495))
(.left true 654962158203125000000000000
(.stop 95 t21532 t21495)
(.right false 117968750000000000000000000
(.stop 95 t21540 t21541)
(.stop 95 t21540 t21542))))
(.left false 968750000000000000000000000
(.left true 654962158203125000000000000
(.stop 95 t21528 t21496)
(.stop 127 t21529 t21496))
(.left true 654962158203125000000000000
(.stop 95 t21532 t21496)
(.stop 127 t21540 t21496))))))))
(.left false 937500000000000000000000000
(.right false 94375000000000000000000000
(.left true 798051757812500000000000000
(.left false 906250000000000000000000000
(.left true 748028564453125000000000000
(.stop 95 t21547 t21375)
(.stop 95 t21548 t21375))
(.right false 47187500000000000000000000
(.left true 748028564453125000000000000
(.stop 95 t21549 t21521)
(.stop 95 t21550 t21521))
(.left true 748028564453125000000000000
(.stop 95 t21549 t21522)
(.stop 95 t21550 t21522))))
(.left false 906250000000000000000000000
(.stop 95 t21551 t21375)
(.left true 850401611328125000000000000
(.stop 95 t21552 t21375)
(.stop 95 t21553 t21375))))
(.left true 798051757812500000000000000
(.right false 141562500000000000000000000
(.left false 906250000000000000000000000
(.left true 748028564453125000000000000
(.stop 95 t21547 t21506)
(.stop 95 t21548 t21506))
(.left true 748028564453125000000000000
(.stop 127 t21549 t21506)
(.stop 95 t21550 t21506)))
(.left false 906250000000000000000000000
(.right true 176250000000000000000000000
(.stop 127 t21554 t21509)
(.stop 95 t21554 t21496))
(.right true 176250000000000000000000000
(.left true 748028564453125000000000000
(.stop 95 t21549 t21509)
(.stop 95 t21550 t21509))
(.stop 159 t21555 t21496))))
(.left false 906250000000000000000000000
(.right false 141562500000000000000000000
(.stop 95 t21551 t21506)
(.stop 95 t21551 t21507))
(.right false 141562500000000000000000000
(.left true 850401611328125000000000000
(.stop 95 t21552 t21506)
(.stop 95 t21553 t21506))
(.left true 850401611328125000000000000
(.stop 95 t21552 t21507)
(.stop 95 t21553 t21507))))))
(.right false 94375000000000000000000000
(.left true 798051757812500000000000000
(.left false 968750000000000000000000000
(.right false 47187500000000000000000000
(.left true 748028564453125000000000000
(.stop 95 t21556 t21521)
(.stop 95 t21557 t21521))
(.left true 748028564453125000000000000
(.left false 953125000000000000000000000
(.stop 95 t21558 t21522)
(.stop 127 t21559 t21522))
(.left false 953125000000000000000000000
(.stop 95 t21560 t21522)
(.stop 95 t21561 t21522))))
(.right false 47187500000000000000000000
(.left true 748028564453125000000000000
(.left false 984375000000000000000000000
(.stop 127 t21562 t21521)
(.right false 23593750000000000000000000
(.stop 127 t21563 t21564)
(.left true 723889465332031250000000000
(.stop 95 t21565 t21566)
(.stop 95 t21567 t21566))))
(.left false 984375000000000000000000000
(.stop 127 t21568 t21521)
(.left true 772749328613281250000000000
(.stop 127 t21569 t21521)
(.stop 127 t21570 t21521))))
(.left true 748028564453125000000000000
(.left false 984375000000000000000000000
(.right true 176250000000000000000000000
(.stop 127 t21562 t21531)
(.stop 127 t21562 t21530))
(.right true 176250000000000000000000000
(.left true 723889465332031250000000000
(.stop 127 t21565 t21531)
(.right false 70781250000000000000000000
(.stop 95 t21567 t21573)
(.stop 95 t21567 t21574)))
(.right false 70781250000000000000000000
(.stop 127 t21563 t21571)
(.stop 95 t21563 t21572))))
(.left false 984375000000000000000000000
(.right true 176250000000000000000000000
(.stop 127 t21568 t21531)
(.stop 127 t21568 t21530))
(.right true 176250000000000000000000000
(.left true 772749328613281250000000000
(.right false 70781250000000000000000000
(.stop 95 t21569 t21573)
(.stop 95 t21569 t21574))
(.stop 127 t21570 t21531))
(.left true 772749328613281250000000000
(.stop 127 t21569 t21530)
(.stop 95 t21570 t21530)))))))
(.left false 968750000000000000000000000
(.left true 850401611328125000000000000
(.right false 47187500000000000000000000
(.stop 95 t21575 t21521)
(.stop 95 t21575 t21522))
(.stop 95 t21576 t21375))
(.left true 850401611328125000000000000
(.right false 47187500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t21577 t21521)
(.stop 127 t21578 t21521))
(.left false 984375000000000000000000000
(.stop 95 t21577 t21522)
(.left true 823935852050781250000000000
(.stop 127 t21579 t21522)
(.stop 95 t21580 t21522))))
(.right false 47187500000000000000000000
(.stop 95 t21581 t21521)
(.stop 95 t21581 t21522)))))
(.left true 798051757812500000000000000
(.right false 141562500000000000000000000
(.left false 968750000000000000000000000
(.left true 748028564453125000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t21556 t21546)
(.stop 95 t21556 t21545))
(.stop 127 t21556 t21495))
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t21557 t21546)
(.stop 95 t21557 t21545))
(.stop 127 t21557 t21495)))
(.left true 748028564453125000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t21562 t21546)
(.left true 723889465332031250000000000
(.stop 95 t21565 t21546)
(.stop 127 t21567 t21546)))
(.left false 984375000000000000000000000
(.stop 95 t21562 t21545)
(.left true 723889465332031250000000000
(.stop 95 t21565 t21545)
(.stop 127 t21567 t21545))))
(.left false 984375000000000000000000000
(.stop 127 t21562 t21495)
(.right false 117968750000000000000000000
(.stop 95 t21563 t21541)
(.stop 95 t21563 t21542))))
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t21568 t21546)
(.left true 772749328613281250000000000
(.stop 127 t21569 t21546)
(.stop 95 t21570 t21546)))
(.left false 984375000000000000000000000
(.stop 95 t21568 t21545)
(.left true 772749328613281250000000000
(.stop 95 t21569 t21545)
(.stop 95 t21570 t21545))))
(.left false 984375000000000000000000000
(.stop 127 t21568 t21495)
(.right false 117968750000000000000000000
(.stop 95 t21582 t21541)
(.stop 95 t21582 t21542))))))
(.left false 968750000000000000000000000
(.right true 176250000000000000000000000
(.left true 748028564453125000000000000
(.right true 102812500000000000000000000
(.stop 95 t21556 t21544)
(.stop 95 t21556 t21543))
(.right true 102812500000000000000000000
(.stop 95 t21557 t21544)
(.stop 95 t21557 t21543)))
(.left true 748028564453125000000000000
(.stop 127 t21556 t21496)
(.stop 127 t21557 t21496)))
(.right true 176250000000000000000000000
(.left true 748028564453125000000000000
(.right true 102812500000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t21562 t21544)
(.left true 723889465332031250000000000
(.stop 127 t21565 t21544)
(.right true 55078125000000000000000000
(.stop 95 t21567 t21587)
(.stop 95 t21567 t21586))))
(.left false 984375000000000000000000000
(.stop 95 t21562 t21543)
(.stop 127 t21563 t21543)))
(.right true 102812500000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t21568 t21544)
(.left true 772749328613281250000000000
(.stop 127 t21569 t21544)
(.stop 127 t21570 t21544)))
(.left false 984375000000000000000000000
(.stop 95 t21568 t21543)
(.stop 127 t21582 t21543))))
(.left true 748028564453125000000000000
(.right false 165156250000000000000000000
(.stop 127 t21583 t21584)
(.stop 127 t21583 t21585))
(.left false 984375000000000000000000000
(.stop 95 t21568 t21496)
(.stop 127 t21582 t21496))))))
(.left false 968750000000000000000000000
(.right false 141562500000000000000000000
(.left true 850401611328125000000000000
(.right true 176250000000000000000000000
(.stop 95 t21575 t21535)
(.stop 95 t21575 t21495))
(.stop 95 t21576 t21506))
(.left true 850401611328125000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t21575 t21544)
(.stop 95 t21575 t21543))
(.stop 95 t21575 t21496))
(.stop 95 t21576 t21507)))
(.right false 141562500000000000000000000
(.left true 850401611328125000000000000
(.right true 176250000000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t21577 t21535)
(.right true 102812500000000000000000000
(.stop 127 t21578 t21546)
(.stop 95 t21578 t21545)))
(.left false 984375000000000000000000000
(.stop 95 t21577 t21495)
(.stop 95 t21578 t21495)))
(.right true 176250000000000000000000000
(.stop 95 t21581 t21535)
(.stop 95 t21581 t21495)))
(.left true 850401611328125000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t21577 t21544)
(.stop 127 t21578 t21544))
(.stop 127 t21588 t21543))
(.stop 127 t21588 t21496))
(.right true 176250000000000000000000000
(.stop 127 t21581 t21509)
(.stop 95 t21581 t21496)))))))))
(.left true 700332031250000000000000000
(.right false 283125000000000000000000000
(.left false 937500000000000000000000000
(.right true 176250000000000000000000000
(.left true 611918945312500000000000000
(.right true 102812500000000000000000000
(.stop 95 t21520 t21498)
(.right false 235937500000000000000000000
(.stop 95 t21520 t21517)
(.stop 95 t21520 t21518)))
(.right true 102812500000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t21523 t21498)
(.left true 654962158203125000000000000
(.stop 95 t21525 t21498)
(.stop 95 t21526 t21498)))
(.right false 235937500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t21523 t21517)
(.stop 127 t21524 t21517))
(.left false 906250000000000000000000000
(.stop 95 t21523 t21518)
(.stop 127 t21524 t21518)))))
(.left true 611918945312500000000000000
(.right false 235937500000000000000000000
(.stop 127 t21520 t21388)
(.stop 127 t21520 t21389))
(.right false 235937500000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t21523 t21388)
(.stop 127 t21524 t21388))
(.left false 906250000000000000000000000
(.stop 127 t21523 t21389)
(.stop 127 t21524 t21389)))))
(.right true 176250000000000000000000000
(.left true 611918945312500000000000000
(.right true 102812500000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t21538 t21498)
(.stop 95 t21539 t21498))
(.right false 235937500000000000000000000
(.stop 95 t21527 t21517)
(.stop 95 t21527 t21518)))
(.right true 102812500000000000000000000
(.left false 968750000000000000000000000
(.left true 654962158203125000000000000
(.stop 95 t21528 t21498)
(.right false 235937500000000000000000000
(.stop 95 t21529 t21591)
(.stop 127 t21529 t21592)))
(.left true 654962158203125000000000000
(.stop 127 t21532 t21498)
(.right false 235937500000000000000000000
(.right true 55078125000000000000000000
(.stop 95 t21540 t21594)
(.stop 95 t21540 t21593))
(.right true 55078125000000000000000000
(.stop 127 t21540 t21596)
(.stop 95 t21540 t21595)))))
(.right false 235937500000000000000000000
(.left false 968750000000000000000000000
(.left true 654962158203125000000000000
(.stop 95 t21528 t21517)
(.stop 95 t21529 t21517))
(.left true 654962158203125000000000000
(.stop 95 t21532 t21517)
(.stop 127 t21540 t21517)))
(.left false 968750000000000000000000000
(.stop 159 t21589 t21518)
(.left true 654962158203125000000000000
(.stop 95 t21532 t21518)
(.stop 127 t21540 t21518))))))
(.left true 611918945312500000000000000
(.right false 235937500000000000000000000
(.stop 127 t21527 t21388)
(.stop 127 t21527 t21389))
(.right false 235937500000000000000000000
(.left false 968750000000000000000000000
(.stop 319 t21589 t21388)
(.left true 654962158203125000000000000
(.stop 95 t21532 t21388)
(.stop 127 t21540 t21388)))
(.left false 968750000000000000000000000
(.stop 159 t21589 t21389)
(.stop 159 t21590 t21389))))))
(.right true 176250000000000000000000000
(.left false 937500000000000000000000000
(.right true 102812500000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t21520 t21393)
(.left false 906250000000000000000000000
(.stop 127 t21523 t21393)
(.left true 654962158203125000000000000
(.stop 95 t21525 t21393)
(.stop 127 t21526 t21393))))
(.left true 611918945312500000000000000
(.stop 159 t21520 t21392)
(.left false 906250000000000000000000000
(.right false 330312500000000000000000000
(.stop 95 t21523 t21597)
(.stop 127 t21523 t21598))
(.right false 330312500000000000000000000
(.stop 127 t21524 t21597)
(.stop 127 t21524 t21598)))))
(.right true 102812500000000000000000000
(.left true 611918945312500000000000000
(.left false 968750000000000000000000000
(.stop 95 t21538 t21393)
(.stop 127 t21539 t21393))
(.left false 968750000000000000000000000
(.left true 654962158203125000000000000
(.stop 127 t21528 t21393)
(.right true 55078125000000000000000000
(.stop 95 t21529 t21600)
(.stop 95 t21529 t21599)))
(.left true 654962158203125000000000000
(.right true 55078125000000000000000000
(.stop 95 t21532 t21600)
(.stop 95 t21532 t21599))
(.right true 55078125000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t21533 t21600)
(.stop 127 t21534 t21600))
(.stop 127 t21540 t21599)))))
(.left true 611918945312500000000000000
(.right false 330312500000000000000000000
(.stop 127 t21527 t21597)
(.stop 127 t21527 t21598))
(.left false 968750000000000000000000000
(.right false 330312500000000000000000000
(.stop 127 t21589 t21597)
(.stop 127 t21589 t21598))
(.right false 330312500000000000000000000
(.left true 654962158203125000000000000
(.stop 95 t21532 t21597)
(.stop 127 t21540 t21597))
(.stop 127 t21590 t21598))))))
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.right false 330312500000000000000000000
(.stop 127 t21520 t21499)
(.stop 127 t21520 t21500))
(.right false 330312500000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t21523 t21499)
(.stop 127 t21524 t21499))
(.left false 906250000000000000000000000
(.stop 127 t21523 t21500)
(.stop 159 t21524 t21500))))
(.left true 611918945312500000000000000
(.right false 330312500000000000000000000
(.stop 127 t21527 t21499)
(.stop 127 t21527 t21500))
(.right false 330312500000000000000000000
(.left false 968750000000000000000000000
(.stop 159 t21589 t21499)
(.stop 159 t21590 t21499))
(.left false 968750000000000000000000000
(.stop 159 t21589 t21500)
(.stop 159 t21590 t21500)))))))
(.right false 283125000000000000000000000
(.left false 937500000000000000000000000
(.left true 798051757812500000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t21554 t21498)
(.left true 748028564453125000000000000
(.stop 95 t21549 t21498)
(.stop 95 t21550 t21498)))
(.left false 906250000000000000000000000
(.right false 235937500000000000000000000
(.stop 95 t21554 t21517)
(.stop 95 t21554 t21518))
(.right false 235937500000000000000000000
(.stop 127 t21555 t21517)
(.stop 127 t21555 t21518))))
(.right false 235937500000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t21554 t21388)
(.stop 127 t21555 t21388))
(.left false 906250000000000000000000000
(.stop 127 t21554 t21389)
(.stop 127 t21555 t21389))))
(.right true 176250000000000000000000000
(.left false 906250000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t21551 t21498)
(.stop 95 t21551 t21497))
(.right true 102812500000000000000000000
(.left true 850401611328125000000000000
(.stop 95 t21552 t21498)
(.stop 95 t21553 t21498))
(.left true 850401611328125000000000000
(.stop 95 t21552 t21497)
(.stop 95 t21553 t21497))))
(.right false 235937500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t21551 t21388)
(.stop 95 t21601 t21388))
(.left false 906250000000000000000000000
(.stop 95 t21551 t21389)
(.stop 95 t21601 t21389)))))
(.left true 798051757812500000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.left false 968750000000000000000000000
(.left true 748028564453125000000000000
(.right false 235937500000000000000000000
(.stop 127 t21556 t21591)
(.right true 55078125000000000000000000
(.stop 95 t21556 t21596)
(.stop 95 t21556 t21595)))
(.right false 235937500000000000000000000
(.stop 127 t21557 t21591)
(.right true 55078125000000000000000000
(.stop 95 t21557 t21596)
(.stop 95 t21557 t21595))))
(.left true 748028564453125000000000000
(.right false 235937500000000000000000000
(.right true 55078125000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t21562 t21594)
(.left true 723889465332031250000000000
(.stop 95 t21565 t21594)
(.stop 95 t21567 t21594)))
(.left false 984375000000000000000000000
(.stop 95 t21562 t21593)
(.stop 95 t21563 t21593)))
(.right true 55078125000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t21562 t21596)
(.left true 723889465332031250000000000
(.stop 95 t21565 t21596)
(.stop 95 t21567 t21596)))
(.stop 127 t21583 t21595)))
(.right false 235937500000000000000000000
(.left false 984375000000000000000000000
(.right true 55078125000000000000000000
(.stop 95 t21568 t21594)
(.stop 95 t21568 t21593))
(.right true 55078125000000000000000000
(.left true 772749328613281250000000000
(.stop 95 t21569 t21594)
(.stop 95 t21570 t21594))
(.stop 95 t21582 t21593)))
(.right true 55078125000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t21568 t21596)
(.left true 772749328613281250000000000
(.stop 95 t21569 t21596)
(.stop 95 t21570 t21596)))
(.stop 127 t21602 t21595)))))
(.left false 968750000000000000000000000
(.right false 235937500000000000000000000
(.left true 748028564453125000000000000
(.stop 127 t21556 t21517)
(.stop 95 t21557 t21517))
(.left true 748028564453125000000000000
(.stop 127 t21556 t21518)
(.stop 95 t21557 t21518)))
(.right false 235937500000000000000000000
(.left true 748028564453125000000000000
(.stop 191 t21583 t21517)
(.left false 984375000000000000000000000
(.stop 95 t21568 t21517)
(.stop 127 t21582 t21517)))
(.left true 748028564453125000000000000
(.stop 127 t21583 t21518)
(.stop 127 t21602 t21518)))))
(.right false 235937500000000000000000000
(.left false 968750000000000000000000000
(.left true 748028564453125000000000000
(.stop 127 t21556 t21388)
(.stop 127 t21557 t21388))
(.left true 748028564453125000000000000
(.stop 127 t21583 t21388)
(.stop 127 t21602 t21388)))
(.left false 968750000000000000000000000
(.stop 159 t21603 t21389)
(.stop 159 t21604 t21389))))
(.right true 176250000000000000000000000
(.left false 968750000000000000000000000
(.right true 102812500000000000000000000
(.left true 850401611328125000000000000
(.right false 235937500000000000000000000
(.stop 95 t21575 t21591)
(.stop 95 t21575 t21592))
(.stop 95 t21576 t21498))
(.left true 850401611328125000000000000
(.right false 235937500000000000000000000
(.stop 95 t21575 t21517)
(.stop 95 t21575 t21518))
(.stop 95 t21576 t21497)))
(.right true 102812500000000000000000000
(.left true 850401611328125000000000000
(.right false 235937500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t21577 t21591)
(.left true 823935852050781250000000000
(.stop 127 t21579 t21591)
(.stop 95 t21580 t21591)))
(.left false 984375000000000000000000000
(.stop 127 t21577 t21592)
(.right true 55078125000000000000000000
(.stop 95 t21578 t21596)
(.stop 95 t21578 t21595))))
(.right false 235937500000000000000000000
(.stop 95 t21581 t21591)
(.stop 95 t21581 t21592)))
(.left true 850401611328125000000000000
(.right false 235937500000000000000000000
(.stop 127 t21588 t21517)
(.stop 127 t21588 t21518))
(.stop 127 t21581 t21497))))
(.right false 235937500000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t21605 t21388)
(.left true 850401611328125000000000000
(.stop 95 t21588 t21388)
(.stop 95 t21581 t21388)))
(.left false 968750000000000000000000000
(.stop 127 t21605 t21389)
(.stop 159 t21606 t21389))))))
(.left false 937500000000000000000000000
(.right true 176250000000000000000000000
(.left true 798051757812500000000000000
(.right true 102812500000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t21554 t21393)
(.left true 748028564453125000000000000
(.stop 127 t21549 t21393)
(.stop 127 t21550 t21393)))
(.left false 906250000000000000000000000
(.left true 748028564453125000000000000
(.stop 127 t21547 t21392)
(.stop 95 t21548 t21392))
(.left true 748028564453125000000000000
(.stop 127 t21549 t21392)
(.stop 127 t21550 t21392))))
(.right true 102812500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t21551 t21393)
(.left true 850401611328125000000000000
(.stop 95 t21552 t21393)
(.stop 95 t21553 t21393)))
(.left false 906250000000000000000000000
(.stop 95 t21551 t21392)
(.left true 850401611328125000000000000
(.stop 95 t21552 t21392)
(.stop 95 t21553 t21392)))))
(.left true 798051757812500000000000000
(.right false 330312500000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t21554 t21499)
(.stop 127 t21555 t21499))
(.left false 906250000000000000000000000
(.stop 127 t21554 t21500)
(.stop 127 t21555 t21500)))
(.left false 906250000000000000000000000
(.stop 159 t21551 t21194)
(.right false 330312500000000000000000000
(.stop 95 t21601 t21499)
(.stop 127 t21601 t21500)))))
(.right true 176250000000000000000000000
(.left true 798051757812500000000000000
(.right true 102812500000000000000000000
(.left false 968750000000000000000000000
(.left true 748028564453125000000000000
(.right true 55078125000000000000000000
(.stop 127 t21556 t21600)
(.stop 127 t21556 t21599))
(.right true 55078125000000000000000000
(.stop 127 t21557 t21600)
(.stop 127 t21557 t21599)))
(.left true 748028564453125000000000000
(.right true 55078125000000000000000000
(.left false 984375000000000000000000000
(.left true 723889465332031250000000000
(.stop 95 t21609 t21600)
(.stop 95 t21610 t21600))
(.left true 723889465332031250000000000
(.stop 127 t21565 t21600)
(.right false 330312500000000000000000000
(.stop 127 t21567 t21611)
(.stop 127 t21567 t21612))))
(.right false 330312500000000000000000000
(.stop 127 t21583 t21607)
(.stop 127 t21583 t21608)))
(.right true 55078125000000000000000000
(.left false 984375000000000000000000000
(.left true 772749328613281250000000000
(.stop 95 t21613 t21600)
(.stop 95 t21614 t21600))
(.left true 772749328613281250000000000
(.right false 330312500000000000000000000
(.stop 127 t21569 t21611)
(.stop 127 t21569 t21612))
(.right false 330312500000000000000000000
(.stop 95 t21570 t21611)
(.stop 127 t21570 t21612))))
(.right false 330312500000000000000000000
(.stop 127 t21602 t21607)
(.stop 95 t21602 t21608)))))
(.left false 968750000000000000000000000
(.left true 748028564453125000000000000
(.right false 330312500000000000000000000
(.stop 127 t21556 t21597)
(.stop 127 t21556 t21598))
(.right false 330312500000000000000000000
(.stop 95 t21557 t21597)
(.stop 95 t21557 t21598)))
(.left true 748028564453125000000000000
(.right false 330312500000000000000000000
(.stop 127 t21583 t21597)
(.stop 127 t21583 t21598))
(.right false 330312500000000000000000000
(.stop 127 t21602 t21597)
(.stop 127 t21602 t21598)))))
(.right true 102812500000000000000000000
(.left false 968750000000000000000000000
(.left true 850401611328125000000000000
(.right true 55078125000000000000000000
(.stop 95 t21575 t21600)
(.stop 95 t21575 t21599))
(.stop 95 t21576 t21393))
(.left true 850401611328125000000000000
(.right true 55078125000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t21577 t21600)
(.left true 823935852050781250000000000
(.stop 127 t21579 t21600)
(.stop 95 t21580 t21600)))
(.stop 127 t21588 t21599))
(.right true 55078125000000000000000000
(.stop 95 t21581 t21600)
(.stop 95 t21581 t21599))))
(.left false 968750000000000000000000000
(.left true 850401611328125000000000000
(.stop 127 t21575 t21392)
(.stop 95 t21576 t21392))
(.left true 850401611328125000000000000
(.right false 330312500000000000000000000
(.stop 127 t21588 t21597)
(.stop 95 t21588 t21598))
(.stop 95 t21581 t21392)))))
(.left true 798051757812500000000000000
(.right false 330312500000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t21603 t21499)
(.stop 159 t21604 t21499))
(.left false 968750000000000000000000000
(.stop 127 t21603 t21500)
(.stop 127 t21604 t21500)))
(.left false 968750000000000000000000000
(.right false 330312500000000000000000000
(.stop 127 t21605 t21499)
(.stop 127 t21605 t21500))
(.right false 330312500000000000000000000
(.stop 127 t21606 t21499)
(.stop 127 t21606 t21500))))))))))
(.left false 875000000000000000000000000
(.left true 1147050781250000000000000000
(.right false 188750000000000000000000000
(.left false 812500000000000000000000000
(.left true 1021411132812500000000000000
(.stop 63 t21615 t21161)
(.stop 47 t21616 t21161))
(.left true 1021411132812500000000000000
(.stop 95 t21617 t21161)
(.stop 47 t21618 t21161)))
(.left false 812500000000000000000000000
(.right false 283125000000000000000000000
(.stop 95 t21619 t21167)
(.left true 1021411132812500000000000000
(.stop 63 t21615 t21168)
(.stop 47 t21616 t21168)))
(.right false 283125000000000000000000000
(.left true 1021411132812500000000000000
(.stop 95 t21617 t21167)
(.stop 47 t21618 t21167))
(.left true 1021411132812500000000000000
(.stop 255 t21617 t21168)
(.stop 63 t21618 t21168)))))
(.right false 188750000000000000000000000
(.left false 812500000000000000000000000
(.stop 47 t21620 t21161)
(.stop 47 t21621 t21161))
(.left false 812500000000000000000000000
(.stop 47 t21620 t21163)
(.stop 47 t21621 t21163))))
(.left true 1147050781250000000000000000
(.right false 188750000000000000000000000
(.left false 937500000000000000000000000
(.left true 1021411132812500000000000000
(.right false 94375000000000000000000000
(.stop 95 t21622 t21375)
(.left false 906250000000000000000000000
(.stop 63 t21623 t21376)
(.stop 95 t21624 t21376)))
(.stop 63 t21625 t21161))
(.left true 1021411132812500000000000000
(.right false 94375000000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t21626 t21375)
(.stop 95 t21627 t21375))
(.left false 968750000000000000000000000
(.stop 127 t21626 t21376)
(.left true 962081298828125000000000000
(.stop 191 t21628 t21376)
(.stop 63 t21629 t21376))))
(.right false 94375000000000000000000000
(.stop 63 t21630 t21375)
(.stop 63 t21630 t21376))))
(.left false 937500000000000000000000000
(.right false 283125000000000000000000000
(.left true 1021411132812500000000000000
(.right true 176250000000000000000000000
(.left false 906250000000000000000000000
(.stop 63 t21623 t21387)
(.stop 95 t21624 t21387))
(.stop 95 t21622 t21386))
(.stop 63 t21625 t21167))
(.left true 1021411132812500000000000000
(.right true 176250000000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t21623 t21195)
(.stop 95 t21624 t21195))
(.stop 95 t21622 t21194))
(.stop 95 t21625 t21168)))
(.right false 283125000000000000000000000
(.left true 1021411132812500000000000000
(.right true 176250000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t21626 t21387)
(.left true 962081298828125000000000000
(.stop 127 t21628 t21387)
(.stop 95 t21629 t21387)))
(.left false 968750000000000000000000000
(.stop 95 t21626 t21386)
(.stop 95 t21627 t21386)))
(.stop 95 t21630 t21167))
(.left true 1021411132812500000000000000
(.right true 176250000000000000000000000
(.left false 968750000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t21626 t21393)
(.stop 95 t21626 t21392))
(.right true 102812500000000000000000000
(.stop 127 t21627 t21393)
(.stop 95 t21627 t21392)))
(.left false 968750000000000000000000000
(.stop 95 t21626 t21194)
(.stop 95 t21627 t21194)))
(.right true 176250000000000000000000000
(.stop 95 t21630 t21195)
(.stop 63 t21630 t21194))))))
(.right false 188750000000000000000000000
(.left false 937500000000000000000000000
(.stop 47 t21631 t21161)
(.stop 95 t21632 t21161))
(.left false 937500000000000000000000000
(.stop 127 t21631 t21163)
(.left true 1281997070312500000000000000
(.stop 95 t21633 t21163)
(.stop 47 t21634 t21163))))))))
(.left true 532812500000000000000000000
(.right false 566250000000000000000000000
(.right true 176250000000000000000000000
(.left false 875000000000000000000000000
(.left true 309453125000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t21485 t21208)
(.stop 95 t21485 t21207))
(.right true 102812500000000000000000000
(.left true 402519531250000000000000000
(.stop 95 t21486 t21208)
(.left false 812500000000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t21487 t21462)
(.stop 95 t21487 t21459))
(.right false 471875000000000000000000000
(.stop 95 t21488 t21462)
(.stop 95 t21488 t21459))))
(.left true 402519531250000000000000000
(.right false 471875000000000000000000000
(.stop 95 t21486 t21302)
(.stop 95 t21486 t21303))
(.right false 471875000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t21487 t21302)
(.stop 127 t21488 t21302))
(.left false 812500000000000000000000000
(.stop 127 t21487 t21303)
(.stop 127 t21488 t21303))))))
(.left true 309453125000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t21491 t21208)
(.stop 95 t21491 t21207))
(.right true 102812500000000000000000000
(.left true 402519531250000000000000000
(.stop 95 t21492 t21208)
(.left false 937500000000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t21493 t21462)
(.stop 95 t21493 t21459))
(.right false 471875000000000000000000000
(.stop 95 t21494 t21462)
(.stop 95 t21494 t21459))))
(.right false 471875000000000000000000000
(.left true 402519531250000000000000000
(.stop 95 t21492 t21302)
(.left false 937500000000000000000000000
(.stop 127 t21493 t21302)
(.stop 127 t21494 t21302)))
(.left true 402519531250000000000000000
(.stop 95 t21492 t21303)
(.left false 937500000000000000000000000
(.stop 127 t21493 t21303)
(.stop 127 t21494 t21303)))))))
(.left false 875000000000000000000000000
(.left true 309453125000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t21485 t21176)
(.stop 95 t21485 t21177))
(.right false 471875000000000000000000000
(.left true 402519531250000000000000000
(.stop 127 t21486 t21176)
(.left false 812500000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t21635 t21176)
(.stop 127 t21636 t21176))
(.right true 220312500000000000000000000
(.stop 159 t21488 t21456)
(.stop 191 t21488 t21455))))
(.left true 402519531250000000000000000
(.right true 220312500000000000000000000
(.stop 127 t21486 t21401)
(.stop 127 t21486 t21400))
(.right true 220312500000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t21487 t21401)
(.stop 159 t21488 t21401))
(.left false 812500000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t21635 t21400)
(.stop 127 t21636 t21400))
(.stop 191 t21488 t21400))))))
(.right false 471875000000000000000000000
(.left true 309453125000000000000000000
(.stop 95 t21491 t21176)
(.left true 402519531250000000000000000
(.stop 127 t21492 t21176)
(.left false 937500000000000000000000000
(.right true 220312500000000000000000000
(.stop 159 t21493 t21456)
(.stop 159 t21493 t21455))
(.right true 220312500000000000000000000
(.stop 127 t21494 t21456)
(.stop 159 t21494 t21455)))))
(.left true 309453125000000000000000000
(.stop 95 t21491 t21177)
(.left true 402519531250000000000000000
(.right true 220312500000000000000000000
(.stop 127 t21492 t21401)
(.stop 127 t21492 t21400))
(.right true 220312500000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t21493 t21401)
(.stop 127 t21494 t21401))
(.left false 937500000000000000000000000
(.stop 159 t21493 t21400)
(.stop 127 t21494 t21400))))))))
(.right true 176250000000000000000000000
(.left false 875000000000000000000000000
(.left true 309453125000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t21485 t21214)
(.stop 95 t21485 t21213))
(.right true 102812500000000000000000000
(.left true 402519531250000000000000000
(.stop 95 t21486 t21214)
(.left false 812500000000000000000000000
(.stop 127 t21487 t21214)
(.right false 660625000000000000000000000
(.stop 95 t21488 t21637)
(.stop 95 t21488 t21638))))
(.left true 402519531250000000000000000
(.stop 127 t21486 t21213)
(.left false 812500000000000000000000000
(.right false 660625000000000000000000000
(.stop 127 t21487 t21318)
(.stop 127 t21487 t21319))
(.right false 660625000000000000000000000
(.stop 127 t21488 t21318)
(.stop 127 t21488 t21319))))))
(.right true 102812500000000000000000000
(.left true 309453125000000000000000000
(.stop 95 t21491 t21214)
(.left true 402519531250000000000000000
(.stop 95 t21492 t21214)
(.left false 937500000000000000000000000
(.right true 55078125000000000000000000
(.stop 95 t21493 t21640)
(.stop 95 t21493 t21639))
(.right true 55078125000000000000000000
(.stop 95 t21494 t21640)
(.stop 95 t21494 t21639)))))
(.left true 309453125000000000000000000
(.stop 95 t21491 t21213)
(.left true 402519531250000000000000000
(.stop 127 t21492 t21213)
(.left false 937500000000000000000000000
(.right false 660625000000000000000000000
(.stop 127 t21493 t21318)
(.stop 127 t21493 t21319))
(.right false 660625000000000000000000000
(.stop 127 t21494 t21318)
(.stop 127 t21494 t21319)))))))
(.left false 875000000000000000000000000
(.left true 309453125000000000000000000
(.right true 220312500000000000000000000
(.stop 127 t21485 t21199)
(.stop 127 t21485 t21198))
(.left true 402519531250000000000000000
(.right true 220312500000000000000000000
(.right false 660625000000000000000000000
(.stop 127 t21486 t21315)
(.stop 127 t21486 t21311))
(.right false 660625000000000000000000000
(.stop 127 t21486 t21314)
(.stop 127 t21486 t21310)))
(.right true 220312500000000000000000000
(.right false 660625000000000000000000000
(.left false 812500000000000000000000000
(.stop 191 t21487 t21315)
(.stop 159 t21488 t21315))
(.left false 812500000000000000000000000
(.stop 191 t21487 t21311)
(.stop 159 t21488 t21311)))
(.right false 660625000000000000000000000
(.left false 812500000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t21635 t21314)
(.stop 127 t21636 t21314))
(.stop 191 t21488 t21314))
(.left false 812500000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t21635 t21310)
(.stop 127 t21636 t21310))
(.stop 191 t21488 t21310))))))
(.left true 309453125000000000000000000
(.right true 220312500000000000000000000
(.stop 127 t21491 t21199)
(.stop 127 t21491 t21198))
(.left true 402519531250000000000000000
(.right true 220312500000000000000000000
(.stop 191 t21492 t21199)
(.right false 660625000000000000000000000
(.stop 127 t21492 t21314)
(.stop 127 t21492 t21310)))
(.right true 220312500000000000000000000
(.right false 660625000000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t21493 t21315)
(.stop 127 t21494 t21315))
(.left false 937500000000000000000000000
(.stop 159 t21493 t21311)
(.stop 127 t21494 t21311)))
(.right false 660625000000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t21493 t21314)
(.stop 127 t21494 t21314))
(.left false 937500000000000000000000000
(.stop 159 t21493 t21310)
(.stop 127 t21494 t21310)))))))))
(.left true 905078125000000000000000000
(.right false 566250000000000000000000000
(.left false 875000000000000000000000000
(.left true 700332031250000000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.right false 471875000000000000000000000
(.stop 95 t21501 t21462)
(.stop 95 t21501 t21459))
(.right false 471875000000000000000000000
(.stop 95 t21502 t21462)
(.stop 95 t21502 t21459)))
(.left true 611918945312500000000000000
(.right false 471875000000000000000000000
(.stop 95 t21503 t21462)
(.stop 95 t21503 t21459))
(.right false 471875000000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t21504 t21462)
(.stop 95 t21505 t21462))
(.left false 843750000000000000000000000
(.stop 95 t21504 t21459)
(.stop 95 t21505 t21459)))))
(.right false 471875000000000000000000000
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t21501 t21302)
(.stop 127 t21502 t21302))
(.left true 611918945312500000000000000
(.stop 127 t21503 t21302)
(.left false 843750000000000000000000000
(.stop 95 t21504 t21302)
(.stop 127 t21505 t21302))))
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t21501 t21303)
(.stop 127 t21502 t21303))
(.left true 611918945312500000000000000
(.stop 127 t21503 t21303)
(.left false 843750000000000000000000000
(.stop 127 t21504 t21303)
(.stop 127 t21505 t21303))))))
(.right false 471875000000000000000000000
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 127 t21501 t21456)
(.stop 159 t21501 t21455))
(.right true 220312500000000000000000000
(.stop 159 t21502 t21456)
(.stop 159 t21502 t21455)))
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 159 t21503 t21456)
(.stop 159 t21503 t21455))
(.right true 220312500000000000000000000
(.right false 424687500000000000000000000
(.stop 127 t21508 t21641)
(.stop 127 t21508 t21642))
(.stop 255 t21508 t21455))))
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 159 t21501 t21401)
(.stop 159 t21501 t21400))
(.right true 220312500000000000000000000
(.stop 159 t21502 t21401)
(.stop 191 t21502 t21400)))
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 159 t21503 t21401)
(.stop 159 t21503 t21400))
(.right true 220312500000000000000000000
(.stop 191 t21508 t21401)
(.stop 255 t21508 t21400))))))
(.right true 176250000000000000000000000
(.left false 812500000000000000000000000
(.left true 798051757812500000000000000
(.right false 471875000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t21510 t21462)
(.stop 95 t21510 t21302))
(.right true 102812500000000000000000000
(.stop 95 t21510 t21459)
(.stop 95 t21510 t21303)))
(.right false 471875000000000000000000000
(.stop 95 t21511 t21304)
(.stop 127 t21511 t21305)))
(.right true 102812500000000000000000000
(.left true 798051757812500000000000000
(.right false 471875000000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t21512 t21462)
(.stop 95 t21513 t21462))
(.left false 843750000000000000000000000
(.stop 95 t21512 t21459)
(.stop 95 t21513 t21459)))
(.right false 471875000000000000000000000
(.stop 95 t21514 t21462)
(.stop 95 t21514 t21459)))
(.right false 471875000000000000000000000
(.left true 798051757812500000000000000
(.left false 843750000000000000000000000
(.stop 95 t21512 t21302)
(.stop 127 t21513 t21302))
(.stop 127 t21514 t21302))
(.left true 798051757812500000000000000
(.left false 843750000000000000000000000
(.stop 95 t21512 t21303)
(.stop 127 t21513 t21303))
(.stop 127 t21514 t21303)))))
(.right false 471875000000000000000000000
(.left false 812500000000000000000000000
(.left true 798051757812500000000000000
(.left false 781250000000000000000000000
(.stop 127 t21643 t21176)
(.stop 127 t21644 t21176))
(.stop 95 t21511 t21176))
(.left true 798051757812500000000000000
(.right true 220312500000000000000000000
(.left false 843750000000000000000000000
(.stop 127 t21512 t21456)
(.stop 127 t21513 t21456))
(.stop 191 t21519 t21455))
(.left false 843750000000000000000000000
(.stop 95 t21515 t21176)
(.stop 127 t21516 t21176))))
(.left false 812500000000000000000000000
(.left true 798051757812500000000000000
(.right true 220312500000000000000000000
(.stop 159 t21510 t21401)
(.stop 159 t21510 t21400))
(.stop 127 t21511 t21177))
(.left true 798051757812500000000000000
(.right true 220312500000000000000000000
(.stop 191 t21519 t21401)
(.stop 191 t21519 t21400))
(.right true 220312500000000000000000000
(.stop 127 t21514 t21401)
(.stop 127 t21514 t21400)))))))
(.left true 700332031250000000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.right false 471875000000000000000000000
(.stop 127 t21520 t21462)
(.right true 55078125000000000000000000
(.stop 95 t21520 t21654)
(.stop 95 t21520 t21653)))
(.right false 471875000000000000000000000
(.left false 906250000000000000000000000
(.right true 55078125000000000000000000
(.stop 95 t21523 t21656)
(.stop 95 t21523 t21655))
(.right true 55078125000000000000000000
(.stop 95 t21524 t21656)
(.stop 127 t21524 t21655)))
(.left false 906250000000000000000000000
(.right true 55078125000000000000000000
(.stop 95 t21523 t21654)
(.stop 95 t21523 t21653))
(.right true 55078125000000000000000000
(.stop 127 t21524 t21654)
(.stop 95 t21524 t21653)))))
(.left true 611918945312500000000000000
(.right false 471875000000000000000000000
(.right true 55078125000000000000000000
(.stop 95 t21527 t21656)
(.stop 95 t21527 t21655))
(.right true 55078125000000000000000000
(.stop 95 t21527 t21654)
(.stop 95 t21527 t21653)))
(.right false 471875000000000000000000000
(.left false 968750000000000000000000000
(.right true 55078125000000000000000000
(.left true 654962158203125000000000000
(.stop 95 t21528 t21656)
(.stop 95 t21529 t21656))
(.stop 127 t21589 t21655))
(.right true 55078125000000000000000000
(.left true 654962158203125000000000000
(.stop 95 t21532 t21656)
(.left false 984375000000000000000000000
(.stop 95 t21533 t21656)
(.stop 127 t21534 t21656)))
(.left true 654962158203125000000000000
(.stop 95 t21532 t21655)
(.stop 95 t21540 t21655))))
(.left false 968750000000000000000000000
(.right true 55078125000000000000000000
(.left true 654962158203125000000000000
(.stop 95 t21528 t21654)
(.stop 95 t21529 t21654))
(.stop 127 t21589 t21653))
(.right true 55078125000000000000000000
(.left true 654962158203125000000000000
(.stop 95 t21532 t21654)
(.left false 984375000000000000000000000
(.stop 95 t21533 t21654)
(.stop 127 t21534 t21654)))
(.stop 127 t21590 t21653))))))
(.left false 937500000000000000000000000
(.right false 471875000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t21520 t21302)
(.left false 906250000000000000000000000
(.stop 159 t21523 t21302)
(.left true 654962158203125000000000000
(.stop 127 t21525 t21302)
(.stop 127 t21526 t21302))))
(.left true 611918945312500000000000000
(.stop 127 t21520 t21303)
(.left false 906250000000000000000000000
(.stop 127 t21523 t21303)
(.stop 159 t21524 t21303))))
(.right false 471875000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t21527 t21302)
(.left false 968750000000000000000000000
(.left true 654962158203125000000000000
(.stop 127 t21528 t21302)
(.stop 127 t21529 t21302))
(.right true 143203125000000000000000000
(.stop 127 t21590 t21650)
(.stop 127 t21590 t21649))))
(.left true 611918945312500000000000000
(.stop 127 t21527 t21303)
(.left false 968750000000000000000000000
(.stop 191 t21589 t21303)
(.right true 143203125000000000000000000
(.stop 127 t21590 t21652)
(.stop 127 t21590 t21651)))))))
(.right false 471875000000000000000000000
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 159 t21520 t21456)
(.stop 159 t21520 t21455))
(.right true 220312500000000000000000000
(.right false 424687500000000000000000000
(.stop 159 t21645 t21641)
(.stop 159 t21645 t21642))
(.right false 424687500000000000000000000
(.stop 127 t21645 t21646)
(.stop 127 t21645 t21647))))
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 159 t21527 t21456)
(.stop 159 t21527 t21455))
(.right true 220312500000000000000000000
(.right false 424687500000000000000000000
(.stop 159 t21648 t21641)
(.stop 159 t21648 t21642))
(.right false 424687500000000000000000000
(.stop 127 t21648 t21646)
(.stop 127 t21648 t21647)))))
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 159 t21520 t21401)
(.stop 159 t21520 t21400))
(.right true 220312500000000000000000000
(.left false 906250000000000000000000000
(.stop 159 t21523 t21401)
(.stop 159 t21524 t21401))
(.stop 191 t21645 t21400)))
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 127 t21527 t21401)
(.stop 127 t21527 t21400))
(.right true 220312500000000000000000000
(.left false 968750000000000000000000000
(.stop 159 t21589 t21401)
(.stop 159 t21590 t21401))
(.stop 159 t21648 t21400))))))
(.right true 176250000000000000000000000
(.left false 937500000000000000000000000
(.right true 102812500000000000000000000
(.left true 798051757812500000000000000
(.right false 471875000000000000000000000
(.left false 906250000000000000000000000
(.stop 159 t21554 t21462)
(.left true 748028564453125000000000000
(.right true 55078125000000000000000000
(.stop 95 t21549 t21656)
(.stop 95 t21549 t21655))
(.right true 55078125000000000000000000
(.stop 95 t21550 t21656)
(.stop 95 t21550 t21655))))
(.left false 906250000000000000000000000
(.left true 748028564453125000000000000
(.stop 95 t21547 t21459)
(.stop 95 t21548 t21459))
(.left true 748028564453125000000000000
(.right true 55078125000000000000000000
(.stop 95 t21549 t21654)
(.stop 95 t21549 t21653))
(.right true 55078125000000000000000000
(.stop 95 t21550 t21654)
(.stop 95 t21550 t21653)))))
(.right false 471875000000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t21551 t21462)
(.left true 850401611328125000000000000
(.stop 95 t21552 t21462)
(.stop 95 t21553 t21462)))
(.left false 906250000000000000000000000
(.stop 95 t21551 t21459)
(.left true 850401611328125000000000000
(.stop 95 t21552 t21459)
(.stop 95 t21553 t21459)))))
(.right false 471875000000000000000000000
(.left true 798051757812500000000000000
(.left false 906250000000000000000000000
(.stop 127 t21554 t21302)
(.left true 748028564453125000000000000
(.stop 127 t21549 t21302)
(.stop 127 t21550 t21302)))
(.left false 906250000000000000000000000
(.stop 95 t21551 t21302)
(.stop 127 t21601 t21302)))
(.left true 798051757812500000000000000
(.left false 906250000000000000000000000
(.stop 127 t21554 t21303)
(.stop 159 t21555 t21303))
(.left false 906250000000000000000000000
(.stop 95 t21551 t21303)
(.stop 127 t21601 t21303)))))
(.right true 102812500000000000000000000
(.left true 798051757812500000000000000
(.right false 471875000000000000000000000
(.left false 968750000000000000000000000
(.left true 748028564453125000000000000
(.right true 55078125000000000000000000
(.stop 127 t21556 t21656)
(.stop 95 t21556 t21655))
(.right true 55078125000000000000000000
(.stop 127 t21557 t21656)
(.stop 95 t21557 t21655)))
(.left true 748028564453125000000000000
(.right true 55078125000000000000000000
(.left false 984375000000000000000000000
(.left true 723889465332031250000000000
(.stop 95 t21609 t21656)
(.stop 127 t21610 t21656))
(.left true 723889465332031250000000000
(.right true 28457031250000000000000000
(.stop 95 t21565 t21664)
(.stop 95 t21565 t21663))
(.right true 28457031250000000000000000
(.stop 95 t21567 t21664)
(.stop 95 t21567 t21663))))
(.stop 127 t21583 t21655))
(.right true 55078125000000000000000000
(.left false 984375000000000000000000000
(.left true 772749328613281250000000000
(.stop 127 t21613 t21656)
(.stop 95 t21614 t21656))
(.left true 772749328613281250000000000
(.right true 28457031250000000000000000
(.stop 95 t21569 t21664)
(.stop 95 t21569 t21663))
(.right true 28457031250000000000000000
(.stop 95 t21570 t21664)
(.stop 95 t21570 t21663))))
(.stop 127 t21602 t21655))))
(.left false 968750000000000000000000000
(.right true 55078125000000000000000000
(.left true 748028564453125000000000000
(.stop 127 t21556 t21654)
(.stop 127 t21557 t21654))
(.stop 127 t21603 t21653))
(.right true 55078125000000000000000000
(.left true 748028564453125000000000000
(.left false 984375000000000000000000000
(.right true 28457031250000000000000000
(.stop 95 t21562 t21666)
(.stop 95 t21562 t21665))
(.right true 28457031250000000000000000
(.left true 723889465332031250000000000
(.stop 95 t21565 t21666)
(.stop 95 t21567 t21666))
(.stop 95 t21563 t21665)))
(.left false 984375000000000000000000000
(.left true 772749328613281250000000000
(.stop 127 t21613 t21654)
(.stop 95 t21614 t21654))
(.left true 772749328613281250000000000
(.right true 28457031250000000000000000
(.stop 95 t21569 t21666)
(.stop 95 t21569 t21665))
(.right true 28457031250000000000000000
(.stop 95 t21570 t21666)
(.stop 95 t21570 t21665)))))
(.left true 748028564453125000000000000
(.stop 127 t21583 t21653)
(.stop 95 t21602 t21653)))))
(.right false 471875000000000000000000000
(.left false 968750000000000000000000000
(.left true 850401611328125000000000000
(.right true 55078125000000000000000000
(.stop 95 t21575 t21656)
(.stop 95 t21575 t21655))
(.stop 95 t21576 t21462))
(.left true 850401611328125000000000000
(.right true 55078125000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t21577 t21656)
(.left true 823935852050781250000000000
(.stop 127 t21579 t21656)
(.stop 95 t21580 t21656)))
(.stop 95 t21588 t21655))
(.right true 55078125000000000000000000
(.stop 95 t21581 t21656)
(.stop 95 t21581 t21655))))
(.left false 968750000000000000000000000
(.left true 850401611328125000000000000
(.right true 55078125000000000000000000
(.stop 95 t21575 t21654)
(.stop 95 t21575 t21653))
(.stop 95 t21576 t21459))
(.left true 850401611328125000000000000
(.right true 55078125000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t21577 t21654)
(.left true 823935852050781250000000000
(.stop 127 t21579 t21654)
(.stop 95 t21580 t21654)))
(.stop 95 t21588 t21653))
(.right true 55078125000000000000000000
(.stop 95 t21581 t21654)
(.stop 95 t21581 t21653))))))
(.right false 471875000000000000000000000
(.left true 798051757812500000000000000
(.left false 968750000000000000000000000
(.left true 748028564453125000000000000
(.stop 127 t21556 t21302)
(.stop 127 t21557 t21302))
(.left true 748028564453125000000000000
(.right false 424687500000000000000000000
(.stop 127 t21583 t21661)
(.stop 127 t21583 t21662))
(.stop 159 t21602 t21302)))
(.left false 968750000000000000000000000
(.left true 850401611328125000000000000
(.stop 127 t21575 t21302)
(.stop 95 t21576 t21302))
(.left true 850401611328125000000000000
(.stop 127 t21588 t21302)
(.stop 95 t21581 t21302))))
(.left true 798051757812500000000000000
(.left false 968750000000000000000000000
(.stop 159 t21603 t21303)
(.left true 748028564453125000000000000
(.stop 127 t21583 t21303)
(.stop 127 t21602 t21303)))
(.left false 968750000000000000000000000
(.stop 127 t21605 t21303)
(.left true 850401611328125000000000000
(.stop 127 t21588 t21303)
(.stop 95 t21581 t21303)))))))
(.right false 471875000000000000000000000
(.left false 937500000000000000000000000
(.left true 798051757812500000000000000
(.right true 220312500000000000000000000
(.left false 906250000000000000000000000
(.stop 159 t21554 t21456)
(.stop 159 t21555 t21456))
(.right false 424687500000000000000000000
(.stop 127 t21657 t21646)
(.stop 127 t21657 t21647)))
(.left false 906250000000000000000000000
(.stop 127 t21551 t21176)
(.left true 850401611328125000000000000
(.stop 127 t21552 t21176)
(.stop 95 t21553 t21176))))
(.left true 798051757812500000000000000
(.right true 220312500000000000000000000
(.left false 968750000000000000000000000
(.stop 159 t21603 t21456)
(.stop 159 t21604 t21456))
(.right false 424687500000000000000000000
(.stop 127 t21658 t21646)
(.stop 127 t21658 t21647)))
(.left false 968750000000000000000000000
(.right true 220312500000000000000000000
(.stop 127 t21605 t21456)
(.stop 127 t21605 t21455))
(.right true 220312500000000000000000000
(.stop 127 t21606 t21456)
(.stop 127 t21606 t21455)))))
(.left false 937500000000000000000000000
(.left true 798051757812500000000000000
(.right true 220312500000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t21554 t21401)
(.stop 127 t21555 t21401))
(.stop 191 t21657 t21400))
(.right true 220312500000000000000000000
(.stop 159 t21659 t21401)
(.stop 127 t21659 t21400)))
(.left true 798051757812500000000000000
(.right true 220312500000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t21603 t21401)
(.stop 127 t21604 t21401))
(.stop 159 t21658 t21400))
(.right true 220312500000000000000000000
(.stop 255 t21660 t21401)
(.stop 159 t21660 t21400))))))))
(.left false 875000000000000000000000000
(.left true 700332031250000000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.right false 660625000000000000000000000
(.stop 95 t21501 t21637)
(.stop 95 t21501 t21638))
(.right false 660625000000000000000000000
(.stop 95 t21502 t21637)
(.stop 95 t21502 t21638)))
(.left true 611918945312500000000000000
(.right false 660625000000000000000000000
(.stop 95 t21503 t21637)
(.stop 95 t21503 t21638))
(.right false 660625000000000000000000000
(.right true 55078125000000000000000000
(.stop 95 t21508 t21670)
(.stop 95 t21508 t21669))
(.right true 55078125000000000000000000
(.stop 95 t21508 t21672)
(.stop 95 t21508 t21671)))))
(.left false 812500000000000000000000000
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t21501 t21318)
(.stop 127 t21502 t21318))
(.left true 611918945312500000000000000
(.stop 127 t21501 t21319)
(.stop 127 t21502 t21319)))
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t21503 t21318)
(.stop 191 t21508 t21318))
(.left true 611918945312500000000000000
(.stop 127 t21503 t21319)
(.stop 159 t21508 t21319)))))
(.left false 812500000000000000000000000
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 159 t21501 t21315)
(.stop 191 t21501 t21314))
(.right true 220312500000000000000000000
(.stop 159 t21502 t21315)
(.stop 255 t21502 t21314)))
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 159 t21501 t21311)
(.stop 191 t21501 t21310))
(.right true 220312500000000000000000000
(.stop 191 t21502 t21311)
(.left true 654962158203125000000000000
(.stop 159 t21667 t21310)
(.stop 159 t21668 t21310)))))
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 159 t21503 t21315)
(.stop 159 t21503 t21314))
(.right true 220312500000000000000000000
(.stop 191 t21508 t21315)
(.stop 255 t21508 t21314)))
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 159 t21503 t21311)
(.stop 159 t21503 t21310))
(.right true 220312500000000000000000000
(.stop 191 t21508 t21311)
(.stop 255 t21508 t21310))))))
(.right true 176250000000000000000000000
(.left false 812500000000000000000000000
(.right true 102812500000000000000000000
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.stop 95 t21510 t21637)
(.stop 95 t21510 t21638))
(.stop 95 t21511 t21214))
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.stop 127 t21510 t21318)
(.stop 127 t21510 t21319))
(.right false 660625000000000000000000000
(.stop 95 t21511 t21318)
(.stop 95 t21511 t21319))))
(.right true 102812500000000000000000000
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t21512 t21637)
(.stop 95 t21513 t21637))
(.left false 843750000000000000000000000
(.stop 95 t21512 t21638)
(.stop 95 t21513 t21638)))
(.right false 660625000000000000000000000
(.stop 95 t21514 t21637)
(.stop 95 t21514 t21638)))
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.stop 191 t21519 t21318)
(.stop 159 t21519 t21319))
(.right false 660625000000000000000000000
(.stop 127 t21514 t21318)
(.stop 127 t21514 t21319)))))
(.left false 812500000000000000000000000
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.right true 220312500000000000000000000
(.stop 159 t21510 t21315)
(.stop 191 t21510 t21314))
(.right true 220312500000000000000000000
(.stop 159 t21510 t21311)
(.stop 255 t21510 t21310)))
(.right false 660625000000000000000000000
(.stop 127 t21511 t21180)
(.stop 127 t21511 t21181)))
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.right true 220312500000000000000000000
(.stop 159 t21519 t21315)
(.stop 191 t21519 t21314))
(.right true 220312500000000000000000000
(.stop 159 t21519 t21311)
(.stop 191 t21519 t21310)))
(.right false 660625000000000000000000000
(.right true 220312500000000000000000000
(.stop 127 t21514 t21315)
(.stop 127 t21514 t21314))
(.right true 220312500000000000000000000
(.stop 127 t21514 t21311)
(.stop 127 t21514 t21310)))))))
(.right true 176250000000000000000000000
(.left true 700332031250000000000000000
(.right true 102812500000000000000000000
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.right false 660625000000000000000000000
(.right true 55078125000000000000000000
(.stop 95 t21520 t21670)
(.stop 95 t21520 t21669))
(.right true 55078125000000000000000000
(.stop 95 t21520 t21672)
(.stop 95 t21520 t21671)))
(.right false 660625000000000000000000000
(.right true 55078125000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t21523 t21670)
(.stop 127 t21524 t21670))
(.left false 906250000000000000000000000
(.stop 95 t21523 t21669)
(.stop 95 t21524 t21669)))
(.right true 55078125000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t21523 t21672)
(.stop 127 t21524 t21672))
(.stop 127 t21645 t21671))))
(.left true 611918945312500000000000000
(.right false 660625000000000000000000000
(.right true 55078125000000000000000000
(.stop 95 t21527 t21670)
(.stop 95 t21527 t21669))
(.right true 55078125000000000000000000
(.stop 95 t21527 t21672)
(.stop 95 t21527 t21671)))
(.right false 660625000000000000000000000
(.right true 55078125000000000000000000
(.left false 968750000000000000000000000
(.left true 654962158203125000000000000
(.stop 95 t21528 t21670)
(.stop 95 t21529 t21670))
(.left true 654962158203125000000000000
(.stop 95 t21532 t21670)
(.right true 28457031250000000000000000
(.stop 127 t21540 t21678)
(.stop 95 t21540 t21677))))
(.left false 968750000000000000000000000
(.stop 127 t21589 t21669)
(.stop 127 t21590 t21669)))
(.right true 55078125000000000000000000
(.left false 968750000000000000000000000
(.left true 654962158203125000000000000
(.stop 95 t21528 t21672)
(.stop 127 t21529 t21672))
(.left true 654962158203125000000000000
(.stop 95 t21532 t21672)
(.right true 28457031250000000000000000
(.stop 127 t21540 t21680)
(.stop 95 t21540 t21679))))
(.left false 968750000000000000000000000
(.stop 95 t21589 t21671)
(.stop 95 t21590 t21671))))))
(.left false 937500000000000000000000000
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t21520 t21318)
(.right true 143203125000000000000000000
(.stop 127 t21645 t21674)
(.stop 127 t21645 t21673)))
(.left true 611918945312500000000000000
(.stop 127 t21520 t21319)
(.right true 143203125000000000000000000
(.stop 127 t21645 t21676)
(.stop 127 t21645 t21675))))
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t21527 t21318)
(.right true 143203125000000000000000000
(.stop 127 t21648 t21674)
(.stop 127 t21648 t21673)))
(.left true 611918945312500000000000000
(.stop 127 t21527 t21319)
(.right true 143203125000000000000000000
(.stop 127 t21648 t21676)
(.stop 127 t21648 t21675))))))
(.left false 937500000000000000000000000
(.right true 102812500000000000000000000
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.left false 906250000000000000000000000
(.right true 55078125000000000000000000
(.stop 95 t21554 t21670)
(.stop 95 t21554 t21669))
(.right true 55078125000000000000000000
(.stop 127 t21555 t21670)
(.stop 95 t21555 t21669)))
(.left false 906250000000000000000000000
(.right true 55078125000000000000000000
(.stop 95 t21554 t21672)
(.stop 95 t21554 t21671))
(.right true 55078125000000000000000000
(.left true 748028564453125000000000000
(.stop 95 t21549 t21672)
(.stop 95 t21550 t21672))
(.stop 95 t21555 t21671))))
(.right false 660625000000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t21551 t21637)
(.left true 850401611328125000000000000
(.stop 127 t21552 t21637)
(.stop 95 t21553 t21637)))
(.left false 906250000000000000000000000
(.stop 127 t21551 t21638)
(.left true 850401611328125000000000000
(.stop 127 t21552 t21638)
(.stop 95 t21553 t21638)))))
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t21554 t21318)
(.stop 127 t21555 t21318))
(.left false 906250000000000000000000000
(.stop 127 t21554 t21319)
(.stop 127 t21555 t21319)))
(.right false 660625000000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t21551 t21318)
(.stop 127 t21601 t21318))
(.stop 159 t21659 t21319))))
(.right true 102812500000000000000000000
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.left false 968750000000000000000000000
(.right true 55078125000000000000000000
(.left true 748028564453125000000000000
(.left false 953125000000000000000000000
(.stop 95 t21558 t21670)
(.stop 95 t21559 t21670))
(.left false 953125000000000000000000000
(.stop 95 t21560 t21670)
(.stop 95 t21561 t21670)))
(.stop 95 t21603 t21669))
(.right true 55078125000000000000000000
(.left true 748028564453125000000000000
(.left false 984375000000000000000000000
(.right true 28457031250000000000000000
(.stop 95 t21562 t21678)
(.stop 95 t21562 t21677))
(.right true 28457031250000000000000000
(.left true 723889465332031250000000000
(.stop 95 t21565 t21678)
(.stop 95 t21567 t21678))
(.stop 95 t21563 t21677)))
(.left false 984375000000000000000000000
(.right true 28457031250000000000000000
(.stop 95 t21568 t21678)
(.stop 95 t21568 t21677))
(.right true 28457031250000000000000000
(.left true 772749328613281250000000000
(.stop 95 t21569 t21678)
(.stop 95 t21570 t21678))
(.stop 95 t21582 t21677))))
(.stop 127 t21604 t21669)))
(.left false 968750000000000000000000000
(.right true 55078125000000000000000000
(.left true 748028564453125000000000000
(.right true 28457031250000000000000000
(.stop 95 t21556 t21680)
(.stop 95 t21556 t21679))
(.left false 953125000000000000000000000
(.stop 95 t21560 t21672)
(.stop 95 t21561 t21672)))
(.stop 95 t21603 t21671))
(.right true 55078125000000000000000000
(.left true 748028564453125000000000000
(.right true 28457031250000000000000000
(.left false 984375000000000000000000000
(.stop 95 t21562 t21680)
(.left true 723889465332031250000000000
(.stop 95 t21565 t21680)
(.stop 95 t21567 t21680)))
(.stop 95 t21583 t21679))
(.left false 984375000000000000000000000
(.right true 28457031250000000000000000
(.stop 95 t21568 t21680)
(.stop 95 t21568 t21679))
(.right true 28457031250000000000000000
(.left true 772749328613281250000000000
(.stop 95 t21569 t21680)
(.stop 95 t21570 t21680))
(.stop 95 t21582 t21679))))
(.stop 127 t21604 t21671))))
(.right false 660625000000000000000000000
(.left false 968750000000000000000000000
(.left true 850401611328125000000000000
(.right true 55078125000000000000000000
(.stop 95 t21575 t21670)
(.stop 95 t21575 t21669))
(.stop 95 t21576 t21637))
(.left true 850401611328125000000000000
(.right true 55078125000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t21577 t21670)
(.left true 823935852050781250000000000
(.stop 127 t21579 t21670)
(.stop 95 t21580 t21670)))
(.stop 95 t21588 t21669))
(.right true 55078125000000000000000000
(.stop 95 t21581 t21670)
(.stop 95 t21581 t21669))))
(.left false 968750000000000000000000000
(.left true 850401611328125000000000000
(.right true 55078125000000000000000000
(.stop 95 t21575 t21672)
(.stop 95 t21575 t21671))
(.stop 127 t21576 t21638))
(.right true 55078125000000000000000000
(.left true 850401611328125000000000000
(.left false 984375000000000000000000000
(.stop 127 t21577 t21672)
(.right true 28457031250000000000000000
(.stop 95 t21578 t21680)
(.stop 95 t21578 t21679)))
(.stop 95 t21581 t21672))
(.stop 127 t21606 t21671)))))
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t21603 t21318)
(.stop 127 t21604 t21318))
(.left false 968750000000000000000000000
(.stop 127 t21603 t21319)
(.stop 127 t21604 t21319)))
(.right false 660625000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t21605 t21318)
(.stop 127 t21606 t21318))
(.left false 968750000000000000000000000
(.stop 127 t21605 t21319)
(.stop 127 t21606 t21319)))))))
(.left true 700332031250000000000000000
(.right true 220312500000000000000000000
(.left false 937500000000000000000000000
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 159 t21520 t21315)
(.stop 255 t21645 t21315))
(.left true 611918945312500000000000000
(.stop 159 t21520 t21311)
(.stop 191 t21645 t21311)))
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t21527 t21315)
(.stop 191 t21648 t21315))
(.left true 611918945312500000000000000
(.stop 127 t21527 t21311)
(.stop 159 t21648 t21311))))
(.right false 660625000000000000000000000
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.stop 159 t21520 t21314)
(.stop 191 t21645 t21314))
(.left true 611918945312500000000000000
(.stop 127 t21527 t21314)
(.stop 159 t21648 t21314)))
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.stop 159 t21520 t21310)
(.stop 191 t21645 t21310))
(.left true 611918945312500000000000000
(.stop 127 t21527 t21310)
(.stop 159 t21648 t21310)))))
(.left false 937500000000000000000000000
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.right true 220312500000000000000000000
(.stop 191 t21657 t21315)
(.stop 159 t21657 t21314))
(.right true 220312500000000000000000000
(.stop 159 t21657 t21311)
(.stop 159 t21657 t21310)))
(.right false 660625000000000000000000000
(.right true 220312500000000000000000000
(.stop 127 t21659 t21315)
(.stop 127 t21659 t21314))
(.right true 220312500000000000000000000
(.stop 127 t21659 t21311)
(.stop 127 t21659 t21310))))
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.right true 220312500000000000000000000
(.stop 159 t21658 t21315)
(.stop 159 t21658 t21314))
(.right true 220312500000000000000000000
(.stop 159 t21658 t21311)
(.stop 159 t21658 t21310)))
(.right false 660625000000000000000000000
(.right true 220312500000000000000000000
(.stop 159 t21660 t21315)
(.stop 127 t21660 t21314))
(.right true 220312500000000000000000000
(.stop 127 t21660 t21311)
(.stop 127 t21660 t21310)))))))))
(.left false 875000000000000000000000000
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.left false 812500000000000000000000000
(.right true 176250000000000000000000000
(.left true 1021411132812500000000000000
(.stop 95 t21615 t21173)
(.stop 47 t21616 t21173))
(.left true 1021411132812500000000000000
(.stop 95 t21615 t21172)
(.stop 63 t21616 t21172)))
(.right true 176250000000000000000000000
(.left true 1021411132812500000000000000
(.right false 471875000000000000000000000
(.stop 95 t21617 t21304)
(.stop 95 t21617 t21305))
(.stop 63 t21618 t21173))
(.right false 471875000000000000000000000
(.left true 1021411132812500000000000000
(.stop 95 t21617 t21176)
(.stop 63 t21618 t21176))
(.left true 1021411132812500000000000000
(.stop 95 t21617 t21177)
(.stop 63 t21618 t21177)))))
(.left false 812500000000000000000000000
(.stop 47 t21620 t21171)
(.stop 63 t21621 t21171)))
(.left true 1147050781250000000000000000
(.right true 176250000000000000000000000
(.left false 812500000000000000000000000
(.left true 1021411132812500000000000000
(.stop 95 t21615 t21175)
(.stop 63 t21616 t21175))
(.left true 1021411132812500000000000000
(.right true 102812500000000000000000000
(.stop 95 t21617 t21214)
(.stop 95 t21617 t21213))
(.stop 63 t21618 t21175)))
(.left false 812500000000000000000000000
(.left true 1021411132812500000000000000
(.stop 95 t21615 t21174)
(.stop 63 t21616 t21174))
(.left true 1021411132812500000000000000
(.right false 660625000000000000000000000
(.stop 95 t21617 t21180)
(.stop 95 t21617 t21181))
(.stop 63 t21618 t21174))))
(.left false 812500000000000000000000000
(.stop 47 t21620 t21271)
(.stop 95 t21621 t21271))))
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.left false 937500000000000000000000000
(.right true 176250000000000000000000000
(.left true 1021411132812500000000000000
(.right false 471875000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t21622 t21462)
(.stop 95 t21622 t21302))
(.right true 102812500000000000000000000
(.stop 95 t21622 t21459)
(.stop 95 t21622 t21303)))
(.stop 127 t21625 t21173))
(.right false 471875000000000000000000000
(.left true 1021411132812500000000000000
(.stop 95 t21622 t21176)
(.stop 63 t21625 t21176))
(.left true 1021411132812500000000000000
(.stop 95 t21622 t21177)
(.stop 63 t21625 t21177))))
(.right true 176250000000000000000000000
(.left true 1021411132812500000000000000
(.right true 102812500000000000000000000
(.right false 471875000000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t21626 t21462)
(.stop 127 t21627 t21462))
(.left false 968750000000000000000000000
(.stop 95 t21626 t21459)
(.left true 962081298828125000000000000
(.stop 95 t21628 t21459)
(.stop 95 t21629 t21459))))
(.right false 471875000000000000000000000
(.stop 127 t21681 t21302)
(.stop 127 t21681 t21303)))
(.right false 471875000000000000000000000
(.stop 95 t21630 t21304)
(.stop 127 t21630 t21305)))
(.right false 471875000000000000000000000
(.left true 1021411132812500000000000000
(.stop 127 t21681 t21176)
(.stop 63 t21630 t21176))
(.left true 1021411132812500000000000000
(.stop 127 t21681 t21177)
(.stop 63 t21630 t21177)))))
(.left false 937500000000000000000000000
(.left true 1281997070312500000000000000
(.stop 63 t21682 t21171)
(.stop 47 t21683 t21171))
(.left true 1281997070312500000000000000
(.right true 176250000000000000000000000
(.stop 63 t21633 t21173)
(.stop 63 t21633 t21172))
(.stop 47 t21634 t21171))))
(.left true 1147050781250000000000000000
(.right true 176250000000000000000000000
(.left false 937500000000000000000000000
(.left true 1021411132812500000000000000
(.right true 102812500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t21623 t21214)
(.stop 95 t21624 t21214))
(.right false 660625000000000000000000000
(.stop 95 t21622 t21318)
(.stop 95 t21622 t21319)))
(.right true 102812500000000000000000000
(.stop 63 t21625 t21214)
(.stop 63 t21625 t21213)))
(.left true 1021411132812500000000000000
(.right true 102812500000000000000000000
(.left false 968750000000000000000000000
(.right false 660625000000000000000000000
(.stop 95 t21626 t21637)
(.stop 95 t21626 t21638))
(.right false 660625000000000000000000000
(.left true 962081298828125000000000000
(.stop 95 t21628 t21637)
(.stop 95 t21629 t21637))
(.left true 962081298828125000000000000
(.stop 95 t21628 t21638)
(.stop 95 t21629 t21638))))
(.right false 660625000000000000000000000
(.stop 127 t21681 t21318)
(.stop 95 t21681 t21319)))
(.right true 102812500000000000000000000
(.stop 95 t21630 t21214)
(.stop 95 t21630 t21213))))
(.left false 937500000000000000000000000
(.left true 1021411132812500000000000000
(.right false 660625000000000000000000000
(.stop 95 t21622 t21180)
(.stop 95 t21622 t21181))
(.stop 95 t21625 t21174))
(.left true 1021411132812500000000000000
(.right false 660625000000000000000000000
(.stop 127 t21681 t21180)
(.stop 127 t21681 t21181))
(.stop 95 t21630 t21174))))
(.left false 937500000000000000000000000
(.left true 1281997070312500000000000000
(.stop 95 t21682 t21271)
(.stop 47 t21683 t21271))
(.right true 176250000000000000000000000
(.left true 1281997070312500000000000000
(.stop 63 t21633 t21175)
(.stop 47 t21634 t21175))
(.stop 95 t21632 t21174))))))))))
(.left false 750000000000000000000000000
(.left true 2915312500000000000000000000
(.left true 2096328125000000000000000000
(.left false 625000000000000000000000000
(.right false 377500000000000000000000000
(.stop 31 t21684 t21253)
(.left true 1742675781250000000000000000
(.stop 31 t21685 t21362)
(.stop 23 t21686 t21362)))
(.right false 377500000000000000000000000
(.left true 1742675781250000000000000000
(.stop 31 t21687 t21253)
(.stop 23 t21688 t21253))
(.left true 1742675781250000000000000000
(.stop 47 t21687 t21362)
(.stop 23 t21688 t21362))))
(.left false 625000000000000000000000000
(.stop 31 t21689 t21365)
(.right false 377500000000000000000000000
(.stop 23 t21690 t21253)
(.stop 23 t21690 t21362))))
(.left true 3883203125000000000000000000
(.left false 625000000000000000000000000
(.stop 23 t21691 t21365)
(.stop 23 t21692 t21365))
(.left false 625000000000000000000000000
(.stop 15 t21693 t21365)
(.stop 15 t21694 t21365))))
(.left true 2915312500000000000000000000
(.left false 875000000000000000000000000
(.left true 2096328125000000000000000000
(.right false 377500000000000000000000000
(.left true 1742675781250000000000000000
(.stop 47 t21695 t21253)
(.stop 31 t21696 t21253))
(.left true 1742675781250000000000000000
(.right false 566250000000000000000000000
(.stop 47 t21695 t21171)
(.stop 47 t21695 t21271))
(.stop 31 t21696 t21362)))
(.right false 377500000000000000000000000
(.stop 31 t21697 t21253)
(.stop 31 t21697 t21362)))
(.left true 2096328125000000000000000000
(.right false 377500000000000000000000000
(.left true 1742675781250000000000000000
(.left false 937500000000000000000000000
(.stop 47 t21698 t21253)
(.stop 47 t21699 t21253))
(.stop 31 t21700 t21253))
(.left true 1742675781250000000000000000
(.right false 566250000000000000000000000
(.left false 937500000000000000000000000
(.stop 31 t21698 t21171)
(.stop 47 t21699 t21171))
(.left false 937500000000000000000000000
(.stop 47 t21698 t21271)
(.stop 47 t21699 t21271)))
(.stop 47 t21700 t21362)))
(.right false 377500000000000000000000000
(.left true 2487207031250000000000000000
(.stop 23 t21701 t21253)
(.stop 23 t21702 t21253))
(.left true 2487207031250000000000000000
(.stop 23 t21701 t21362)
(.stop 23 t21702 t21362)))))
(.left false 875000000000000000000000000
(.left true 3883203125000000000000000000
(.stop 31 t21703 t21365)
(.stop 23 t21704 t21365))
(.left true 3883203125000000000000000000
(.left true 3380644531250000000000000000
(.stop 23 t21705 t21365)
(.stop 15 t21706 t21365))
(.left true 4422988281250000000000000000
(.stop 15 t21707 t21365)
(.stop 15 t21708 t21365))))))))

theorem tree01_ok : Route.test 92 359 61291327202431 tree01 x0 y1 = true := by
  decide +kernel

def tree00 : Route gx gy :=
(.left false 500000000000000000000000000
(.left true 1426250000000000000000000000
(.left false 250000000000000000000000000
(.right false 377500000000000000000000000
(.left true 532812500000000000000000000
(.right false 188750000000000000000000000
(.left false 125000000000000000000000000
(.stop 63 t21241 t21215)
(.left true 309453125000000000000000000
(.stop 63 t21245 t21215)
(.stop 63 t21709 t21215)))
(.left false 125000000000000000000000000
(.left true 309453125000000000000000000
(.stop 63 t21243 t21710)
(.right false 283125000000000000000000000
(.stop 47 t21244 t21216)
(.stop 63 t21244 t21217)))
(.left true 309453125000000000000000000
(.right false 283125000000000000000000000
(.stop 63 t21245 t21216)
(.stop 63 t21245 t21217))
(.right false 283125000000000000000000000
(.stop 63 t21709 t21216)
(.left true 402519531250000000000000000
(.stop 63 t21246 t21217)
(.stop 63 t21247 t21217))))))
(.left true 905078125000000000000000000
(.left false 125000000000000000000000000
(.right false 188750000000000000000000000
(.stop 47 t21248 t21215)
(.stop 47 t21248 t21710))
(.right false 188750000000000000000000000
(.stop 47 t21249 t21215)
(.left true 700332031250000000000000000
(.stop 47 t21250 t21710)
(.stop 47 t21251 t21710))))
(.left false 125000000000000000000000000
(.stop 47 t21252 t21711)
(.stop 47 t21254 t21711))))
(.left true 532812500000000000000000000
(.right false 566250000000000000000000000
(.left false 125000000000000000000000000
(.left true 309453125000000000000000000
(.right false 471875000000000000000000000
(.stop 63 t21243 t21218)
(.stop 95 t21243 t21219))
(.right false 471875000000000000000000000
(.stop 95 t21244 t21218)
(.left true 402519531250000000000000000
(.stop 63 t21257 t21219)
(.stop 63 t21258 t21219))))
(.left true 309453125000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t21245 t21218)
(.left false 187500000000000000000000000
(.stop 95 t21263 t21219)
(.stop 95 t21264 t21219)))
(.left true 402519531250000000000000000
(.right false 471875000000000000000000000
(.stop 95 t21246 t21218)
(.stop 127 t21246 t21219))
(.right false 471875000000000000000000000
(.stop 63 t21247 t21218)
(.stop 95 t21247 t21219)))))
(.left false 125000000000000000000000000
(.left true 309453125000000000000000000
(.right false 660625000000000000000000000
(.stop 95 t21243 t21220)
(.left false 62500000000000000000000000
(.stop 95 t21712 t21221)
(.stop 95 t21713 t21221)))
(.left true 402519531250000000000000000
(.right false 660625000000000000000000000
(.stop 95 t21257 t21220)
(.left false 62500000000000000000000000
(.stop 63 t21714 t21221)
(.stop 95 t21715 t21221)))
(.right false 660625000000000000000000000
(.stop 63 t21258 t21220)
(.stop 127 t21258 t21221))))
(.left true 309453125000000000000000000
(.left false 187500000000000000000000000
(.right false 660625000000000000000000000
(.stop 95 t21263 t21220)
(.stop 95 t21263 t21221))
(.right false 660625000000000000000000000
(.stop 95 t21264 t21220)
(.stop 127 t21264 t21221)))
(.left true 402519531250000000000000000
(.left false 187500000000000000000000000
(.right false 660625000000000000000000000
(.stop 95 t21259 t21220)
(.stop 95 t21259 t21221))
(.right false 660625000000000000000000000
(.stop 95 t21260 t21220)
(.stop 95 t21260 t21221)))
(.left false 187500000000000000000000000
(.right false 660625000000000000000000000
(.stop 63 t21261 t21220)
(.stop 95 t21261 t21221))
(.right false 660625000000000000000000000
(.stop 95 t21262 t21220)
(.stop 95 t21262 t21221)))))))
(.left true 905078125000000000000000000
(.right false 566250000000000000000000000
(.left false 125000000000000000000000000
(.left true 700332031250000000000000000
(.stop 63 t21265 t21716)
(.stop 47 t21266 t21716))
(.left true 700332031250000000000000000
(.right false 471875000000000000000000000
(.stop 47 t21250 t21218)
(.stop 63 t21250 t21219))
(.stop 47 t21251 t21716)))
(.left false 125000000000000000000000000
(.left true 700332031250000000000000000
(.right false 660625000000000000000000000
(.stop 63 t21265 t21220)
(.stop 63 t21265 t21221))
(.stop 47 t21266 t21225))
(.left true 700332031250000000000000000
(.left false 187500000000000000000000000
(.right false 660625000000000000000000000
(.stop 63 t21267 t21220)
(.stop 63 t21267 t21221))
(.right false 660625000000000000000000000
(.stop 63 t21268 t21220)
(.stop 63 t21268 t21221)))
(.left false 187500000000000000000000000
(.stop 47 t21273 t21225)
(.stop 47 t21274 t21225)))))
(.right false 566250000000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t21252 t21716)
(.stop 47 t21254 t21716))
(.left false 125000000000000000000000000
(.stop 47 t21252 t21225)
(.left true 1147050781250000000000000000
(.stop 47 t21275 t21225)
(.stop 31 t21276 t21225)))))))
(.right false 377500000000000000000000000
(.left true 532812500000000000000000000
(.left false 375000000000000000000000000
(.right false 188750000000000000000000000
(.left true 309453125000000000000000000
(.stop 63 t21277 t21215)
(.left true 402519531250000000000000000
(.stop 63 t21279 t21215)
(.stop 63 t21280 t21215)))
(.left true 309453125000000000000000000
(.right false 283125000000000000000000000
(.stop 63 t21277 t21216)
(.stop 95 t21277 t21217))
(.right false 283125000000000000000000000
(.left true 402519531250000000000000000
(.stop 63 t21279 t21216)
(.stop 63 t21280 t21216))
(.left true 402519531250000000000000000
(.stop 95 t21279 t21217)
(.stop 95 t21280 t21217)))))
(.right false 188750000000000000000000000
(.left true 309453125000000000000000000
(.stop 95 t21285 t21215)
(.left true 402519531250000000000000000
(.stop 95 t21286 t21215)
(.stop 127 t21287 t21215)))
(.right false 283125000000000000000000000
(.left true 309453125000000000000000000
(.stop 95 t21285 t21216)
(.left true 402519531250000000000000000
(.stop 95 t21286 t21216)
(.stop 95 t21287 t21216)))
(.left true 309453125000000000000000000
(.stop 95 t21285 t21217)
(.left true 402519531250000000000000000
(.stop 127 t21286 t21217)
(.left false 437500000000000000000000000
(.stop 63 t21288 t21217)
(.stop 95 t21289 t21217)))))))
(.left true 905078125000000000000000000
(.left false 375000000000000000000000000
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.stop 47 t21320 t21215)
(.stop 47 t21321 t21215))
(.left true 700332031250000000000000000
(.right false 283125000000000000000000000
(.stop 47 t21320 t21216)
(.stop 63 t21320 t21217))
(.stop 47 t21321 t21710)))
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.stop 95 t21324 t21215)
(.stop 63 t21325 t21215))
(.left true 700332031250000000000000000
(.right false 283125000000000000000000000
(.stop 95 t21324 t21216)
(.left false 437500000000000000000000000
(.stop 63 t21326 t21217)
(.stop 95 t21327 t21217)))
(.left false 437500000000000000000000000
(.stop 47 t21328 t21710)
(.stop 63 t21329 t21710)))))
(.left false 375000000000000000000000000
(.left true 1147050781250000000000000000
(.stop 47 t21330 t21711)
(.stop 31 t21331 t21711))
(.left true 1147050781250000000000000000
(.right false 188750000000000000000000000
(.stop 47 t21332 t21215)
(.stop 47 t21332 t21710))
(.stop 31 t21333 t21711)))))
(.left true 532812500000000000000000000
(.right false 566250000000000000000000000
(.left false 375000000000000000000000000
(.left true 309453125000000000000000000
(.right false 471875000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t21290 t21218)
(.stop 95 t21291 t21218))
(.left false 312500000000000000000000000
(.stop 95 t21290 t21219)
(.stop 95 t21291 t21219)))
(.left true 402519531250000000000000000
(.right false 471875000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t21281 t21218)
(.stop 95 t21282 t21218))
(.left false 312500000000000000000000000
(.stop 95 t21281 t21219)
(.stop 95 t21282 t21219)))
(.right false 471875000000000000000000000
(.left false 312500000000000000000000000
(.stop 63 t21283 t21218)
(.stop 63 t21284 t21218))
(.left false 312500000000000000000000000
(.stop 95 t21283 t21219)
(.stop 95 t21284 t21219)))))
(.left true 309453125000000000000000000
(.right false 471875000000000000000000000
(.stop 159 t21285 t21218)
(.left false 437500000000000000000000000
(.stop 127 t21306 t21219)
(.stop 127 t21307 t21219)))
(.right false 471875000000000000000000000
(.left true 402519531250000000000000000
(.left false 437500000000000000000000000
(.stop 95 t21296 t21218)
(.stop 95 t21297 t21218))
(.left false 437500000000000000000000000
(.stop 95 t21288 t21218)
(.stop 127 t21289 t21218)))
(.left true 402519531250000000000000000
(.left false 437500000000000000000000000
(.stop 95 t21296 t21219)
(.stop 127 t21297 t21219))
(.left false 437500000000000000000000000
(.stop 159 t21288 t21219)
(.left true 463012695312500000000000000
(.stop 95 t21300 t21219)
(.stop 95 t21301 t21219)))))))
(.left false 375000000000000000000000000
(.left true 309453125000000000000000000
(.left false 312500000000000000000000000
(.right false 660625000000000000000000000
(.stop 127 t21290 t21220)
(.stop 127 t21290 t21221))
(.right false 660625000000000000000000000
(.stop 127 t21291 t21220)
(.stop 127 t21291 t21221)))
(.left false 312500000000000000000000000
(.left true 402519531250000000000000000
(.right false 660625000000000000000000000
(.stop 95 t21281 t21220)
(.stop 159 t21281 t21221))
(.right false 660625000000000000000000000
(.stop 95 t21283 t21220)
(.left true 463012695312500000000000000
(.stop 95 t21292 t21221)
(.stop 95 t21293 t21221))))
(.left true 402519531250000000000000000
(.right false 660625000000000000000000000
(.stop 127 t21282 t21220)
(.left true 351333007812500000000000000
(.stop 127 t21717 t21221)
(.stop 127 t21718 t21221)))
(.right false 660625000000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t21294 t21220)
(.stop 95 t21295 t21220))
(.left true 463012695312500000000000000
(.stop 127 t21294 t21221)
(.stop 127 t21295 t21221))))))
(.left true 309453125000000000000000000
(.right false 660625000000000000000000000
(.left false 437500000000000000000000000
(.stop 127 t21306 t21220)
(.stop 127 t21307 t21220))
(.left false 437500000000000000000000000
(.stop 127 t21306 t21221)
(.stop 127 t21307 t21221)))
(.left true 402519531250000000000000000
(.left false 437500000000000000000000000
(.right false 660625000000000000000000000
(.stop 127 t21296 t21220)
(.left true 351333007812500000000000000
(.stop 127 t21308 t21221)
(.stop 127 t21309 t21221)))
(.right false 660625000000000000000000000
(.stop 159 t21297 t21220)
(.stop 255 t21297 t21221)))
(.left false 437500000000000000000000000
(.right false 660625000000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t21298 t21220)
(.stop 127 t21299 t21220))
(.left true 463012695312500000000000000
(.stop 127 t21298 t21221)
(.left false 406250000000000000000000000
(.stop 127 t21312 t21221)
(.stop 159 t21313 t21221))))
(.right false 660625000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t21300 t21220)
(.stop 159 t21301 t21220))
(.left true 463012695312500000000000000
(.stop 159 t21300 t21221)
(.left false 468750000000000000000000000
(.stop 159 t21316 t21221)
(.stop 191 t21317 t21221)))))))))
(.left true 905078125000000000000000000
(.left false 375000000000000000000000000
(.right false 566250000000000000000000000
(.left true 700332031250000000000000000
(.left false 312500000000000000000000000
(.right false 471875000000000000000000000
(.stop 63 t21322 t21218)
(.stop 63 t21322 t21219))
(.right false 471875000000000000000000000
(.stop 63 t21323 t21218)
(.stop 95 t21323 t21219)))
(.left false 312500000000000000000000000
(.stop 47 t21334 t21716)
(.stop 63 t21335 t21716)))
(.left true 700332031250000000000000000
(.left false 312500000000000000000000000
(.right false 660625000000000000000000000
(.stop 95 t21322 t21220)
(.left true 611918945312500000000000000
(.stop 95 t21336 t21221)
(.stop 63 t21337 t21221)))
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t21338 t21220)
(.stop 63 t21339 t21220))
(.left true 611918945312500000000000000
(.stop 95 t21338 t21221)
(.stop 95 t21339 t21221))))
(.left false 312500000000000000000000000
(.stop 63 t21334 t21225)
(.right false 660625000000000000000000000
(.stop 63 t21335 t21220)
(.stop 63 t21335 t21221)))))
(.right false 566250000000000000000000000
(.left true 700332031250000000000000000
(.right false 471875000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t21326 t21218)
(.stop 95 t21327 t21218))
(.left false 437500000000000000000000000
(.stop 255 t21326 t21219)
(.left true 611918945312500000000000000
(.stop 95 t21344 t21219)
(.stop 95 t21345 t21219))))
(.left false 437500000000000000000000000
(.right false 471875000000000000000000000
(.stop 47 t21328 t21218)
(.stop 63 t21328 t21219))
(.right false 471875000000000000000000000
(.stop 63 t21329 t21218)
(.stop 95 t21329 t21219))))
(.left true 700332031250000000000000000
(.left false 437500000000000000000000000
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t21342 t21220)
(.stop 95 t21343 t21220))
(.left true 611918945312500000000000000
(.left false 406250000000000000000000000
(.stop 95 t21348 t21221)
(.stop 127 t21349 t21221))
(.stop 127 t21343 t21221)))
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t21344 t21220)
(.stop 127 t21345 t21220))
(.left true 611918945312500000000000000
(.left false 468750000000000000000000000
(.stop 159 t21350 t21221)
(.stop 255 t21351 t21221))
(.left false 468750000000000000000000000
(.stop 127 t21352 t21221)
(.stop 159 t21719 t21221)))))
(.left false 437500000000000000000000000
(.right false 660625000000000000000000000
(.stop 63 t21328 t21220)
(.left true 798051757812500000000000000
(.stop 63 t21356 t21221)
(.stop 47 t21357 t21221)))
(.right false 660625000000000000000000000
(.left true 798051757812500000000000000
(.stop 63 t21346 t21220)
(.stop 47 t21347 t21220))
(.left true 798051757812500000000000000
(.stop 95 t21346 t21221)
(.stop 63 t21347 t21221)))))))
(.left false 375000000000000000000000000
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.stop 47 t21330 t21716)
(.stop 31 t21331 t21716))
(.left true 1147050781250000000000000000
(.stop 47 t21330 t21225)
(.stop 31 t21331 t21225)))
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.stop 47 t21332 t21716)
(.stop 31 t21333 t21716))
(.left true 1147050781250000000000000000
(.stop 191 t21332 t21225)
(.stop 31 t21333 t21225))))))))
(.left true 2915312500000000000000000000
(.left false 250000000000000000000000000
(.left true 2096328125000000000000000000
(.right false 377500000000000000000000000
(.stop 31 t21360 t21711)
(.left false 125000000000000000000000000
(.stop 31 t21361 t21720)
(.stop 31 t21363 t21720)))
(.right false 377500000000000000000000000
(.stop 23 t21364 t21711)
(.stop 23 t21364 t21720)))
(.left true 2096328125000000000000000000
(.right false 377500000000000000000000000
(.left false 375000000000000000000000000
(.stop 31 t21366 t21711)
(.stop 31 t21367 t21711))
(.left false 375000000000000000000000000
(.stop 31 t21366 t21720)
(.stop 31 t21367 t21720)))
(.right false 377500000000000000000000000
(.stop 23 t21368 t21711)
(.stop 23 t21368 t21720))))
(.left false 250000000000000000000000000
(.left true 3883203125000000000000000000
(.stop 23 t21369 t21721)
(.stop 23 t21370 t21721))
(.left true 3883203125000000000000000000
(.stop 31 t21371 t21721)
(.stop 23 t21372 t21721)))))
(.left true 1426250000000000000000000000
(.left false 750000000000000000000000000
(.right false 377500000000000000000000000
(.left true 532812500000000000000000000
(.right false 188750000000000000000000000
(.left false 625000000000000000000000000
(.left true 309453125000000000000000000
(.stop 127 t21373 t21215)
(.right false 94375000000000000000000000
(.left true 402519531250000000000000000
(.stop 63 t21374 t21231)
(.stop 95 t21377 t21231))
(.left true 402519531250000000000000000
(.stop 95 t21374 t21232)
(.left false 562500000000000000000000000
(.stop 63 t21378 t21232)
(.stop 95 t21379 t21232)))))
(.left true 309453125000000000000000000
(.right false 94375000000000000000000000
(.stop 63 t21380 t21231)
(.stop 95 t21380 t21232))
(.right false 94375000000000000000000000
(.left true 402519531250000000000000000
(.stop 63 t21381 t21231)
(.left false 687500000000000000000000000
(.stop 63 t21382 t21231)
(.stop 95 t21383 t21231)))
(.left true 402519531250000000000000000
(.stop 95 t21381 t21232)
(.left false 687500000000000000000000000
(.stop 95 t21382 t21232)
(.stop 127 t21383 t21232))))))
(.left false 625000000000000000000000000
(.right false 283125000000000000000000000
(.left true 309453125000000000000000000
(.stop 95 t21373 t21216)
(.left true 402519531250000000000000000
(.stop 95 t21374 t21216)
(.left false 562500000000000000000000000
(.stop 95 t21378 t21216)
(.stop 95 t21379 t21216))))
(.left true 309453125000000000000000000
(.stop 127 t21373 t21217)
(.left true 402519531250000000000000000
(.stop 127 t21374 t21217)
(.left false 562500000000000000000000000
(.stop 127 t21378 t21217)
(.left true 463012695312500000000000000
(.stop 95 t21398 t21217)
(.stop 95 t21399 t21217))))))
(.right false 283125000000000000000000000
(.left true 309453125000000000000000000
(.stop 95 t21380 t21216)
(.left true 402519531250000000000000000
(.stop 127 t21381 t21216)
(.left false 687500000000000000000000000
(.right false 235937500000000000000000000
(.stop 95 t21382 t21722)
(.stop 95 t21382 t21723))
(.right false 235937500000000000000000000
(.stop 95 t21383 t21722)
(.stop 95 t21383 t21723)))))
(.left true 309453125000000000000000000
(.stop 127 t21380 t21217)
(.left true 402519531250000000000000000
(.stop 191 t21381 t21217)
(.left false 687500000000000000000000000
(.right false 330312500000000000000000000
(.stop 95 t21382 t21724)
(.stop 127 t21382 t21725))
(.right false 330312500000000000000000000
(.stop 127 t21383 t21724)
(.stop 127 t21383 t21725))))))))
(.left true 905078125000000000000000000
(.left false 625000000000000000000000000
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.right false 94375000000000000000000000
(.stop 95 t21726 t21231)
(.left false 562500000000000000000000000
(.stop 63 t21408 t21232)
(.stop 63 t21409 t21232)))
(.left false 562500000000000000000000000
(.stop 63 t21410 t21215)
(.stop 63 t21411 t21215)))
(.left true 700332031250000000000000000
(.right false 283125000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t21408 t21216)
(.stop 95 t21409 t21216))
(.left false 562500000000000000000000000
(.stop 95 t21408 t21217)
(.left true 611918945312500000000000000
(.stop 95 t21412 t21217)
(.stop 95 t21413 t21217))))
(.right false 283125000000000000000000000
(.left false 562500000000000000000000000
(.stop 63 t21410 t21216)
(.stop 63 t21411 t21216))
(.left false 562500000000000000000000000
(.stop 63 t21410 t21217)
(.stop 95 t21411 t21217)))))
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.right false 94375000000000000000000000
(.left false 687500000000000000000000000
(.stop 63 t21416 t21231)
(.stop 95 t21417 t21231))
(.left false 687500000000000000000000000
(.stop 95 t21416 t21232)
(.left true 611918945312500000000000000
(.stop 95 t21418 t21232)
(.stop 95 t21419 t21232))))
(.left false 687500000000000000000000000
(.right false 94375000000000000000000000
(.stop 63 t21727 t21231)
(.stop 95 t21727 t21232))
(.right false 94375000000000000000000000
(.left true 798051757812500000000000000
(.stop 63 t21422 t21231)
(.stop 63 t21423 t21231))
(.left true 798051757812500000000000000
(.stop 95 t21422 t21232)
(.stop 63 t21423 t21232)))))
(.left true 700332031250000000000000000
(.right false 283125000000000000000000000
(.left false 687500000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t21424 t21216)
(.stop 95 t21425 t21216))
(.left true 611918945312500000000000000
(.right false 235937500000000000000000000
(.stop 95 t21418 t21722)
(.stop 95 t21418 t21723))
(.stop 127 t21419 t21216)))
(.left false 687500000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t21424 t21217)
(.stop 95 t21425 t21217))
(.left true 611918945312500000000000000
(.stop 255 t21418 t21217)
(.stop 127 t21419 t21217))))
(.right false 283125000000000000000000000
(.left false 687500000000000000000000000
(.left true 798051757812500000000000000
(.stop 63 t21420 t21216)
(.stop 63 t21421 t21216))
(.left true 798051757812500000000000000
(.stop 95 t21422 t21216)
(.stop 63 t21423 t21216)))
(.left false 687500000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t21420 t21217)
(.stop 63 t21421 t21217))
(.left true 798051757812500000000000000
(.stop 127 t21422 t21217)
(.stop 95 t21423 t21217)))))))
(.left false 625000000000000000000000000
(.left true 1147050781250000000000000000
(.right false 188750000000000000000000000
(.stop 47 t21426 t21215)
(.left false 562500000000000000000000000
(.stop 47 t21427 t21710)
(.stop 47 t21428 t21710)))
(.stop 47 t21429 t21711))
(.left true 1147050781250000000000000000
(.right false 188750000000000000000000000
(.left false 687500000000000000000000000
(.stop 47 t21430 t21215)
(.stop 63 t21431 t21215))
(.left false 687500000000000000000000000
(.stop 63 t21430 t21710)
(.right false 283125000000000000000000000
(.stop 63 t21431 t21216)
(.stop 63 t21431 t21217))))
(.right false 188750000000000000000000000
(.stop 47 t21432 t21215)
(.stop 47 t21432 t21710))))))
(.left true 532812500000000000000000000
(.right false 566250000000000000000000000
(.left false 625000000000000000000000000
(.left true 309453125000000000000000000
(.right false 471875000000000000000000000
(.stop 159 t21373 t21218)
(.stop 191 t21373 t21219))
(.right false 471875000000000000000000000
(.left true 402519531250000000000000000
(.left false 562500000000000000000000000
(.stop 95 t21394 t21218)
(.stop 127 t21395 t21218))
(.left false 562500000000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t21396 t21218)
(.stop 95 t21397 t21218))
(.left true 463012695312500000000000000
(.stop 95 t21398 t21218)
(.stop 127 t21399 t21218))))
(.left true 402519531250000000000000000
(.left false 562500000000000000000000000
(.stop 127 t21394 t21219)
(.stop 127 t21395 t21219))
(.left false 562500000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t21396 t21219)
(.stop 127 t21397 t21219))
(.left true 463012695312500000000000000
(.stop 127 t21398 t21219)
(.stop 159 t21399 t21219))))))
(.left true 309453125000000000000000000
(.right false 471875000000000000000000000
(.stop 159 t21380 t21218)
(.stop 159 t21380 t21219))
(.right false 471875000000000000000000000
(.left true 402519531250000000000000000
(.left false 687500000000000000000000000
(.stop 127 t21402 t21218)
(.stop 127 t21403 t21218))
(.left false 687500000000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t21390 t21218)
(.stop 127 t21391 t21218))
(.left true 463012695312500000000000000
(.stop 127 t21384 t21218)
(.stop 127 t21385 t21218))))
(.left true 402519531250000000000000000
(.left false 687500000000000000000000000
(.stop 127 t21402 t21219)
(.stop 127 t21403 t21219))
(.left false 687500000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t21390 t21219)
(.stop 159 t21391 t21219))
(.left true 463012695312500000000000000
(.stop 127 t21384 t21219)
(.stop 159 t21385 t21219)))))))
(.left false 625000000000000000000000000
(.left true 309453125000000000000000000
(.right false 660625000000000000000000000
(.stop 255 t21373 t21220)
(.stop 255 t21373 t21221))
(.left true 402519531250000000000000000
(.right false 660625000000000000000000000
(.left false 562500000000000000000000000
(.stop 159 t21394 t21220)
(.stop 127 t21395 t21220))
(.left false 562500000000000000000000000
(.stop 159 t21394 t21221)
(.stop 159 t21395 t21221)))
(.right false 660625000000000000000000000
(.left false 562500000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t21396 t21220)
(.stop 255 t21397 t21220))
(.left true 463012695312500000000000000
(.stop 127 t21398 t21220)
(.stop 319 t21399 t21220)))
(.left false 562500000000000000000000000
(.left true 463012695312500000000000000
(.stop 159 t21396 t21221)
(.left false 531250000000000000000000000
(.stop 255 t21404 t21221)
(.stop 255 t21405 t21221)))
(.left true 463012695312500000000000000
(.stop 127 t21398 t21221)
(.left false 593750000000000000000000000
(.stop 191 t21406 t21221)
(.stop 191 t21407 t21221)))))))
(.left true 309453125000000000000000000
(.right false 660625000000000000000000000
(.stop 159 t21380 t21220)
(.stop 159 t21380 t21221))
(.left true 402519531250000000000000000
(.right false 660625000000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t21402 t21220)
(.stop 127 t21403 t21220))
(.left false 687500000000000000000000000
(.stop 127 t21402 t21221)
(.stop 127 t21403 t21221)))
(.right false 660625000000000000000000000
(.left false 687500000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t21390 t21220)
(.stop 191 t21391 t21220))
(.left true 463012695312500000000000000
(.stop 127 t21384 t21220)
(.stop 159 t21385 t21220)))
(.left false 687500000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t21390 t21221)
(.stop 255 t21391 t21221))
(.left true 463012695312500000000000000
(.stop 127 t21384 t21221)
(.stop 159 t21385 t21221))))))))
(.left true 905078125000000000000000000
(.right false 566250000000000000000000000
(.left false 625000000000000000000000000
(.left true 700332031250000000000000000
(.right false 471875000000000000000000000
(.left false 562500000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t21433 t21218)
(.stop 95 t21434 t21218))
(.left true 611918945312500000000000000
(.stop 127 t21412 t21218)
(.stop 95 t21413 t21218)))
(.left false 562500000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t21433 t21219)
(.stop 95 t21434 t21219))
(.left true 611918945312500000000000000
(.stop 255 t21412 t21219)
(.stop 159 t21413 t21219))))
(.left false 562500000000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t21410 t21218)
(.left true 798051757812500000000000000
(.stop 95 t21435 t21219)
(.stop 63 t21436 t21219)))
(.right false 471875000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t21414 t21218)
(.stop 63 t21415 t21218))
(.left true 798051757812500000000000000
(.stop 95 t21414 t21219)
(.stop 63 t21415 t21219)))))
(.left true 700332031250000000000000000
(.right false 471875000000000000000000000
(.left false 687500000000000000000000000
(.left true 611918945312500000000000000
(.stop 159 t21424 t21218)
(.stop 127 t21425 t21218))
(.left true 611918945312500000000000000
(.right false 424687500000000000000000000
(.stop 127 t21418 t21728)
(.stop 127 t21418 t21729))
(.stop 191 t21419 t21218)))
(.left false 687500000000000000000000000
(.left true 611918945312500000000000000
(.right false 519062500000000000000000000
(.stop 127 t21424 t21730)
(.stop 159 t21424 t21731))
(.right false 519062500000000000000000000
(.stop 127 t21425 t21730)
(.stop 127 t21425 t21731)))
(.left true 611918945312500000000000000
(.right false 519062500000000000000000000
(.stop 127 t21418 t21730)
(.stop 159 t21418 t21731))
(.right false 519062500000000000000000000
(.stop 127 t21419 t21730)
(.stop 127 t21419 t21731)))))
(.right false 471875000000000000000000000
(.left false 687500000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t21420 t21218)
(.stop 63 t21421 t21218))
(.left true 798051757812500000000000000
(.stop 159 t21422 t21218)
(.stop 95 t21423 t21218)))
(.left false 687500000000000000000000000
(.left true 798051757812500000000000000
(.stop 127 t21420 t21219)
(.stop 95 t21421 t21219))
(.left true 798051757812500000000000000
(.stop 191 t21422 t21219)
(.stop 95 t21423 t21219))))))
(.left false 625000000000000000000000000
(.left true 700332031250000000000000000
(.left false 562500000000000000000000000
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.left false 531250000000000000000000000
(.stop 127 t21439 t21220)
(.stop 159 t21440 t21220))
(.left false 531250000000000000000000000
(.stop 95 t21437 t21220)
(.stop 127 t21438 t21220)))
(.left true 611918945312500000000000000
(.left false 531250000000000000000000000
(.right false 707812500000000000000000000
(.stop 127 t21439 t21732)
(.stop 159 t21439 t21733))
(.left true 571202392578125000000000000
(.stop 191 t21734 t21221)
(.stop 159 t21735 t21221)))
(.left false 531250000000000000000000000
(.left true 654962158203125000000000000
(.stop 127 t21441 t21221)
(.stop 95 t21442 t21221))
(.left true 654962158203125000000000000
(.stop 159 t21443 t21221)
(.stop 127 t21444 t21221)))))
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.left false 593750000000000000000000000
(.stop 191 t21445 t21220)
(.stop 255 t21446 t21220))
(.left false 593750000000000000000000000
(.stop 159 t21447 t21220)
(.stop 159 t21448 t21220)))
(.left true 611918945312500000000000000
(.left false 593750000000000000000000000
(.left true 571202392578125000000000000
(.stop 191 t21449 t21221)
(.stop 191 t21450 t21221))
(.left true 571202392578125000000000000
(.stop 159 t21451 t21221)
(.stop 191 t21452 t21221)))
(.left false 593750000000000000000000000
(.left true 654962158203125000000000000
(.stop 159 t21736 t21221)
(.stop 127 t21737 t21221))
(.left true 654962158203125000000000000
(.stop 191 t21738 t21221)
(.stop 159 t21739 t21221))))))
(.left false 562500000000000000000000000
(.right false 660625000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t21435 t21220)
(.stop 63 t21436 t21220))
(.left true 798051757812500000000000000
(.stop 159 t21435 t21221)
(.stop 63 t21436 t21221)))
(.right false 660625000000000000000000000
(.left true 798051757812500000000000000
(.stop 159 t21414 t21220)
(.stop 63 t21415 t21220))
(.left true 798051757812500000000000000
(.left false 593750000000000000000000000
(.stop 127 t21453 t21221)
(.stop 127 t21454 t21221))
(.stop 95 t21415 t21221)))))
(.left true 700332031250000000000000000
(.right false 660625000000000000000000000
(.left false 687500000000000000000000000
(.left true 611918945312500000000000000
(.right false 613437500000000000000000000
(.stop 191 t21424 t21740)
(.stop 255 t21424 t21741))
(.left false 656250000000000000000000000
(.stop 191 t21465 t21220)
(.stop 191 t21466 t21220)))
(.left true 611918945312500000000000000
(.right false 613437500000000000000000000
(.stop 191 t21418 t21740)
(.stop 191 t21418 t21741))
(.left true 654962158203125000000000000
(.stop 255 t21473 t21220)
(.stop 191 t21474 t21220))))
(.left false 687500000000000000000000000
(.left true 611918945312500000000000000
(.left true 571202392578125000000000000
(.stop 255 t21463 t21221)
(.left false 656250000000000000000000000
(.stop 191 t21742 t21221)
(.stop 191 t21743 t21221)))
(.left true 654962158203125000000000000
(.left false 656250000000000000000000000
(.stop 159 t21744 t21221)
(.stop 159 t21745 t21221))
(.left false 656250000000000000000000000
(.stop 159 t21746 t21221)
(.stop 159 t21747 t21221))))
(.left true 611918945312500000000000000
(.left true 571202392578125000000000000
(.stop 159 t21471 t21221)
(.stop 255 t21472 t21221))
(.left true 654962158203125000000000000
(.stop 319 t21473 t21221)
(.stop 255 t21474 t21221)))))
(.left false 687500000000000000000000000
(.right false 660625000000000000000000000
(.left true 798051757812500000000000000
(.stop 255 t21420 t21220)
(.stop 95 t21421 t21220))
(.left true 798051757812500000000000000
(.left false 656250000000000000000000000
(.stop 159 t21475 t21221)
(.stop 159 t21476 t21221))
(.stop 95 t21421 t21221)))
(.right false 660625000000000000000000000
(.left true 798051757812500000000000000
(.left true 748028564453125000000000000
(.stop 159 t21477 t21220)
(.stop 127 t21478 t21220))
(.stop 95 t21423 t21220))
(.left true 798051757812500000000000000
(.left true 748028564453125000000000000
(.stop 191 t21477 t21221)
(.stop 127 t21478 t21221))
(.stop 95 t21423 t21221)))))))
(.left false 625000000000000000000000000
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.left false 562500000000000000000000000
(.stop 47 t21427 t21716)
(.stop 63 t21428 t21716))
(.stop 47 t21429 t21716))
(.left true 1147050781250000000000000000
(.left false 562500000000000000000000000
(.stop 63 t21427 t21225)
(.stop 95 t21428 t21225))
(.stop 47 t21429 t21225)))
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.left false 687500000000000000000000000
(.stop 127 t21430 t21716)
(.right false 471875000000000000000000000
(.stop 63 t21431 t21218)
(.stop 95 t21431 t21219)))
(.stop 47 t21432 t21716))
(.left true 1147050781250000000000000000
(.left false 687500000000000000000000000
(.left true 1021411132812500000000000000
(.stop 63 t21481 t21225)
(.stop 47 t21482 t21225))
(.left true 1021411132812500000000000000
(.stop 95 t21483 t21225)
(.stop 47 t21484 t21225)))
(.stop 47 t21432 t21225)))))))
(.right false 377500000000000000000000000
(.left true 532812500000000000000000000
(.right false 188750000000000000000000000
(.left false 875000000000000000000000000
(.right false 94375000000000000000000000
(.left true 309453125000000000000000000
(.stop 63 t21485 t21231)
(.left true 402519531250000000000000000
(.stop 95 t21486 t21231)
(.left false 812500000000000000000000000
(.stop 95 t21487 t21231)
(.stop 95 t21488 t21231))))
(.left true 309453125000000000000000000
(.stop 95 t21485 t21232)
(.left true 402519531250000000000000000
(.stop 95 t21486 t21232)
(.left false 812500000000000000000000000
(.right false 141562500000000000000000000
(.stop 95 t21487 t21748)
(.stop 95 t21487 t21749))
(.right false 141562500000000000000000000
(.stop 95 t21488 t21748)
(.stop 95 t21488 t21749))))))
(.right false 94375000000000000000000000
(.left true 309453125000000000000000000
(.stop 63 t21491 t21231)
(.left true 402519531250000000000000000
(.stop 95 t21492 t21231)
(.left false 937500000000000000000000000
(.stop 95 t21493 t21231)
(.stop 127 t21494 t21231))))
(.left true 309453125000000000000000000
(.stop 95 t21491 t21232)
(.left true 402519531250000000000000000
(.stop 95 t21492 t21232)
(.left false 937500000000000000000000000
(.right false 141562500000000000000000000
(.stop 95 t21493 t21748)
(.stop 95 t21493 t21749))
(.right false 141562500000000000000000000
(.stop 95 t21494 t21748)
(.stop 95 t21494 t21749)))))))
(.left false 875000000000000000000000000
(.right false 283125000000000000000000000
(.left true 309453125000000000000000000
(.stop 95 t21485 t21216)
(.left true 402519531250000000000000000
(.right false 235937500000000000000000000
(.stop 95 t21486 t21722)
(.stop 95 t21486 t21723))
(.right false 235937500000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t21487 t21722)
(.stop 95 t21488 t21722))
(.left false 812500000000000000000000000
(.stop 127 t21487 t21723)
(.stop 127 t21488 t21723)))))
(.left true 309453125000000000000000000
(.stop 127 t21485 t21217)
(.left true 402519531250000000000000000
(.right false 330312500000000000000000000
(.stop 95 t21486 t21724)
(.stop 127 t21486 t21725))
(.left false 812500000000000000000000000
(.right false 330312500000000000000000000
(.stop 127 t21487 t21724)
(.stop 127 t21487 t21725))
(.right false 330312500000000000000000000
(.stop 127 t21488 t21724)
(.stop 127 t21488 t21725))))))
(.right false 283125000000000000000000000
(.left true 309453125000000000000000000
(.stop 127 t21491 t21216)
(.left true 402519531250000000000000000
(.right false 235937500000000000000000000
(.stop 95 t21492 t21722)
(.stop 95 t21492 t21723))
(.right false 235937500000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t21493 t21722)
(.stop 127 t21494 t21722))
(.left false 937500000000000000000000000
(.stop 127 t21493 t21723)
(.stop 127 t21494 t21723)))))
(.left true 309453125000000000000000000
(.stop 127 t21491 t21217)
(.left true 402519531250000000000000000
(.right false 330312500000000000000000000
(.stop 127 t21492 t21724)
(.stop 127 t21492 t21725))
(.left false 937500000000000000000000000
(.right false 330312500000000000000000000
(.stop 127 t21493 t21724)
(.stop 127 t21493 t21725))
(.right false 330312500000000000000000000
(.stop 127 t21494 t21724)
(.stop 127 t21494 t21725))))))))
(.left true 905078125000000000000000000
(.left false 875000000000000000000000000
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.right false 94375000000000000000000000
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t21501 t21231)
(.stop 95 t21502 t21231))
(.left true 611918945312500000000000000
(.right false 47187500000000000000000000
(.stop 95 t21503 t21750)
(.stop 95 t21503 t21751))
(.right false 47187500000000000000000000
(.stop 95 t21508 t21750)
(.left false 843750000000000000000000000
(.stop 95 t21504 t21751)
(.stop 95 t21505 t21751)))))
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.right false 141562500000000000000000000
(.stop 95 t21501 t21748)
(.stop 95 t21501 t21749))
(.right false 141562500000000000000000000
(.stop 95 t21502 t21748)
(.stop 95 t21502 t21749)))
(.left true 611918945312500000000000000
(.right false 141562500000000000000000000
(.stop 95 t21503 t21748)
(.stop 95 t21503 t21749))
(.right false 141562500000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t21504 t21748)
(.stop 95 t21505 t21748))
(.left false 843750000000000000000000000
(.stop 95 t21504 t21749)
(.stop 95 t21505 t21749))))))
(.left false 812500000000000000000000000
(.right false 94375000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t21510 t21231)
(.stop 63 t21511 t21231))
(.left true 798051757812500000000000000
(.right false 141562500000000000000000000
(.stop 95 t21510 t21748)
(.stop 95 t21510 t21749))
(.stop 95 t21511 t21232)))
(.right false 94375000000000000000000000
(.left true 798051757812500000000000000
(.left false 843750000000000000000000000
(.stop 95 t21512 t21231)
(.right false 47187500000000000000000000
(.stop 95 t21513 t21750)
(.stop 95 t21513 t21751)))
(.left false 843750000000000000000000000
(.stop 63 t21515 t21231)
(.stop 95 t21516 t21231)))
(.left true 798051757812500000000000000
(.right false 141562500000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t21512 t21748)
(.stop 95 t21513 t21748))
(.left false 843750000000000000000000000
(.stop 95 t21512 t21749)
(.stop 95 t21513 t21749)))
(.right false 141562500000000000000000000
(.stop 95 t21514 t21748)
(.stop 95 t21514 t21749))))))
(.left true 700332031250000000000000000
(.right false 283125000000000000000000000
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.right false 235937500000000000000000000
(.stop 95 t21501 t21722)
(.stop 95 t21501 t21723))
(.right false 235937500000000000000000000
(.stop 95 t21502 t21722)
(.stop 95 t21502 t21723)))
(.right false 235937500000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t21503 t21722)
(.left false 843750000000000000000000000
(.stop 95 t21504 t21722)
(.stop 127 t21505 t21722)))
(.left true 611918945312500000000000000
(.stop 127 t21503 t21723)
(.stop 159 t21508 t21723))))
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.right false 330312500000000000000000000
(.stop 127 t21501 t21724)
(.stop 127 t21501 t21725))
(.right false 330312500000000000000000000
(.stop 127 t21502 t21724)
(.stop 127 t21502 t21725)))
(.left true 611918945312500000000000000
(.right false 330312500000000000000000000
(.stop 127 t21503 t21724)
(.stop 127 t21503 t21725))
(.right false 330312500000000000000000000
(.stop 159 t21508 t21724)
(.stop 127 t21508 t21725)))))
(.right false 283125000000000000000000000
(.left false 812500000000000000000000000
(.left true 798051757812500000000000000
(.right false 235937500000000000000000000
(.stop 95 t21510 t21722)
(.stop 95 t21510 t21723))
(.stop 95 t21511 t21216))
(.left true 798051757812500000000000000
(.right false 235937500000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t21512 t21722)
(.stop 95 t21513 t21722))
(.left false 843750000000000000000000000
(.stop 95 t21512 t21723)
(.stop 95 t21513 t21723)))
(.right false 235937500000000000000000000
(.stop 95 t21514 t21722)
(.stop 95 t21514 t21723))))
(.left false 812500000000000000000000000
(.left true 798051757812500000000000000
(.right false 330312500000000000000000000
(.stop 127 t21510 t21724)
(.stop 127 t21510 t21725))
(.stop 95 t21511 t21217))
(.left true 798051757812500000000000000
(.right false 330312500000000000000000000
(.stop 159 t21519 t21724)
(.stop 127 t21519 t21725))
(.right false 330312500000000000000000000
(.stop 95 t21514 t21724)
(.stop 95 t21514 t21725)))))))
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.right false 94375000000000000000000000
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.right false 47187500000000000000000000
(.stop 95 t21520 t21750)
(.stop 95 t21520 t21751))
(.right false 47187500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t21523 t21750)
(.left true 654962158203125000000000000
(.stop 95 t21525 t21750)
(.stop 95 t21526 t21750)))
(.left false 906250000000000000000000000
(.stop 95 t21523 t21751)
(.left true 654962158203125000000000000
(.stop 95 t21525 t21751)
(.stop 95 t21526 t21751)))))
(.left true 611918945312500000000000000
(.right false 47187500000000000000000000
(.stop 127 t21527 t21750)
(.left false 968750000000000000000000000
(.stop 95 t21538 t21751)
(.stop 95 t21539 t21751)))
(.right false 47187500000000000000000000
(.left false 968750000000000000000000000
(.left true 654962158203125000000000000
(.stop 95 t21528 t21750)
(.right true 247500000000000000000000000
(.stop 95 t21529 t21752)
(.stop 95 t21529 t21753)))
(.left true 654962158203125000000000000
(.stop 95 t21532 t21750)
(.right true 247500000000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t21533 t21752)
(.stop 95 t21534 t21752))
(.stop 95 t21540 t21753))))
(.left false 968750000000000000000000000
(.left true 654962158203125000000000000
(.stop 95 t21528 t21751)
(.right true 247500000000000000000000000
(.stop 95 t21529 t21754)
(.stop 95 t21529 t21755)))
(.left true 654962158203125000000000000
(.stop 95 t21532 t21751)
(.right true 247500000000000000000000000
(.right false 70781250000000000000000000
(.stop 95 t21540 t21756)
(.stop 95 t21540 t21757))
(.stop 95 t21540 t21755)))))))
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.right false 141562500000000000000000000
(.stop 127 t21520 t21748)
(.stop 127 t21520 t21749))
(.right false 141562500000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t21523 t21748)
(.left true 654962158203125000000000000
(.stop 95 t21525 t21748)
(.stop 95 t21526 t21748)))
(.left false 906250000000000000000000000
(.stop 127 t21523 t21749)
(.left true 654962158203125000000000000
(.stop 95 t21525 t21749)
(.stop 127 t21526 t21749)))))
(.left true 611918945312500000000000000
(.right false 141562500000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t21538 t21748)
(.stop 95 t21539 t21748))
(.stop 159 t21527 t21749))
(.right false 141562500000000000000000000
(.left false 968750000000000000000000000
(.left true 654962158203125000000000000
(.stop 95 t21528 t21748)
(.right true 247500000000000000000000000
(.stop 95 t21529 t21758)
(.stop 95 t21529 t21759)))
(.left true 654962158203125000000000000
(.stop 127 t21532 t21748)
(.right true 247500000000000000000000000
(.stop 159 t21540 t21758)
(.stop 95 t21540 t21759))))
(.left false 968750000000000000000000000
(.left true 654962158203125000000000000
(.stop 95 t21528 t21749)
(.stop 127 t21529 t21749))
(.left true 654962158203125000000000000
(.stop 127 t21532 t21749)
(.right true 247500000000000000000000000
(.stop 127 t21540 t21760)
(.stop 95 t21540 t21761))))))))
(.left false 937500000000000000000000000
(.right false 94375000000000000000000000
(.left true 798051757812500000000000000
(.left false 906250000000000000000000000
(.right false 47187500000000000000000000
(.stop 95 t21554 t21750)
(.stop 127 t21554 t21751))
(.right false 47187500000000000000000000
(.left true 748028564453125000000000000
(.stop 95 t21549 t21750)
(.stop 95 t21550 t21750))
(.left true 748028564453125000000000000
(.stop 95 t21549 t21751)
(.stop 95 t21550 t21751))))
(.left false 906250000000000000000000000
(.stop 95 t21551 t21231)
(.left true 850401611328125000000000000
(.stop 95 t21552 t21231)
(.stop 95 t21553 t21231))))
(.left true 798051757812500000000000000
(.right false 141562500000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t21554 t21748)
(.left true 748028564453125000000000000
(.stop 95 t21549 t21748)
(.stop 95 t21550 t21748)))
(.left false 906250000000000000000000000
(.stop 159 t21554 t21749)
(.left true 748028564453125000000000000
(.stop 95 t21549 t21749)
(.stop 95 t21550 t21749))))
(.right false 141562500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t21551 t21748)
(.stop 127 t21601 t21748))
(.left false 906250000000000000000000000
(.stop 95 t21551 t21749)
(.stop 127 t21601 t21749)))))
(.right false 94375000000000000000000000
(.left true 798051757812500000000000000
(.left false 968750000000000000000000000
(.right false 47187500000000000000000000
(.left true 748028564453125000000000000
(.right true 247500000000000000000000000
(.stop 95 t21556 t21752)
(.stop 95 t21556 t21753))
(.right true 247500000000000000000000000
(.stop 95 t21557 t21752)
(.stop 63 t21557 t21753)))
(.left true 748028564453125000000000000
(.right true 247500000000000000000000000
(.stop 127 t21556 t21754)
(.stop 95 t21556 t21755))
(.right true 247500000000000000000000000
(.stop 127 t21557 t21754)
(.stop 63 t21557 t21755))))
(.right false 47187500000000000000000000
(.left true 748028564453125000000000000
(.right true 247500000000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t21562 t21752)
(.right false 23593750000000000000000000
(.stop 127 t21563 t21762)
(.stop 127 t21563 t21763)))
(.stop 95 t21583 t21753))
(.right true 247500000000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t21568 t21752)
(.left true 772749328613281250000000000
(.stop 127 t21569 t21752)
(.stop 95 t21570 t21752)))
(.stop 95 t21602 t21753)))
(.left true 748028564453125000000000000
(.right true 247500000000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t21562 t21754)
(.right false 70781250000000000000000000
(.stop 127 t21563 t21756)
(.stop 95 t21563 t21757)))
(.stop 95 t21583 t21755))
(.right true 247500000000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t21568 t21754)
(.right false 70781250000000000000000000
(.stop 127 t21582 t21756)
(.stop 95 t21582 t21757)))
(.stop 95 t21602 t21755)))))
(.left false 968750000000000000000000000
(.left true 850401611328125000000000000
(.right false 47187500000000000000000000
(.stop 95 t21575 t21750)
(.stop 95 t21575 t21751))
(.stop 95 t21576 t21231))
(.right false 47187500000000000000000000
(.left true 850401611328125000000000000
(.left false 984375000000000000000000000
(.stop 127 t21577 t21750)
(.right true 247500000000000000000000000
(.stop 127 t21578 t21752)
(.stop 63 t21578 t21753)))
(.stop 95 t21581 t21750))
(.left true 850401611328125000000000000
(.left false 984375000000000000000000000
(.stop 127 t21577 t21751)
(.right true 247500000000000000000000000
(.stop 95 t21578 t21754)
(.stop 63 t21578 t21755)))
(.stop 95 t21581 t21751)))))
(.left true 798051757812500000000000000
(.right false 141562500000000000000000000
(.left false 968750000000000000000000000
(.left true 748028564453125000000000000
(.right true 247500000000000000000000000
(.stop 127 t21556 t21758)
(.stop 95 t21556 t21759))
(.right true 247500000000000000000000000
(.stop 127 t21557 t21758)
(.stop 95 t21557 t21759)))
(.left true 748028564453125000000000000
(.right true 247500000000000000000000000
(.right false 117968750000000000000000000
(.stop 127 t21583 t21764)
(.stop 127 t21583 t21765))
(.stop 95 t21583 t21759))
(.right true 247500000000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t21568 t21758)
(.stop 127 t21582 t21758))
(.stop 95 t21602 t21759))))
(.left false 968750000000000000000000000
(.left true 748028564453125000000000000
(.stop 159 t21556 t21749)
(.stop 127 t21557 t21749))
(.left true 748028564453125000000000000
(.right true 247500000000000000000000000
(.stop 127 t21583 t21760)
(.stop 95 t21583 t21761))
(.right true 247500000000000000000000000
(.stop 127 t21602 t21760)
(.stop 95 t21602 t21761)))))
(.right false 141562500000000000000000000
(.left false 968750000000000000000000000
(.left true 850401611328125000000000000
(.stop 95 t21575 t21748)
(.stop 95 t21576 t21748))
(.left true 850401611328125000000000000
(.right true 247500000000000000000000000
(.stop 127 t21588 t21758)
(.stop 63 t21588 t21759))
(.stop 95 t21581 t21748)))
(.left false 968750000000000000000000000
(.left true 850401611328125000000000000
(.stop 95 t21575 t21749)
(.stop 95 t21576 t21749))
(.left true 850401611328125000000000000
(.stop 127 t21588 t21749)
(.stop 95 t21581 t21749))))))))
(.right false 283125000000000000000000000
(.left true 700332031250000000000000000
(.left false 937500000000000000000000000
(.right false 235937500000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t21520 t21722)
(.left false 906250000000000000000000000
(.stop 127 t21523 t21722)
(.stop 159 t21524 t21722)))
(.left true 611918945312500000000000000
(.stop 127 t21520 t21723)
(.left false 906250000000000000000000000
(.stop 127 t21523 t21723)
(.stop 127 t21524 t21723))))
(.right false 235937500000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t21527 t21722)
(.left false 968750000000000000000000000
(.left true 654962158203125000000000000
(.stop 95 t21528 t21722)
(.stop 127 t21529 t21722))
(.left true 654962158203125000000000000
(.stop 95 t21532 t21722)
(.stop 127 t21540 t21722))))
(.left true 611918945312500000000000000
(.stop 127 t21527 t21723)
(.left false 968750000000000000000000000
(.stop 127 t21589 t21723)
(.stop 127 t21590 t21723)))))
(.left false 937500000000000000000000000
(.left true 798051757812500000000000000
(.right false 235937500000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t21554 t21722)
(.left true 748028564453125000000000000
(.stop 95 t21549 t21722)
(.stop 95 t21550 t21722)))
(.left false 906250000000000000000000000
(.stop 127 t21554 t21723)
(.stop 127 t21555 t21723)))
(.right false 235937500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t21551 t21722)
(.stop 95 t21601 t21722))
(.left false 906250000000000000000000000
(.stop 95 t21551 t21723)
(.stop 95 t21601 t21723))))
(.left true 798051757812500000000000000
(.right false 235937500000000000000000000
(.left false 968750000000000000000000000
(.left true 748028564453125000000000000
(.stop 127 t21556 t21722)
(.stop 127 t21557 t21722))
(.left true 748028564453125000000000000
(.stop 127 t21583 t21722)
(.stop 127 t21602 t21722)))
(.left false 968750000000000000000000000
(.stop 127 t21603 t21723)
(.stop 127 t21604 t21723)))
(.right false 235937500000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t21605 t21722)
(.left true 850401611328125000000000000
(.stop 95 t21588 t21722)
(.stop 95 t21581 t21722)))
(.left false 968750000000000000000000000
(.stop 127 t21605 t21723)
(.stop 127 t21606 t21723))))))
(.left true 700332031250000000000000000
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.right false 330312500000000000000000000
(.stop 127 t21520 t21724)
(.stop 127 t21520 t21725))
(.right false 330312500000000000000000000
(.stop 159 t21645 t21724)
(.stop 159 t21645 t21725)))
(.left true 611918945312500000000000000
(.right false 330312500000000000000000000
(.stop 127 t21527 t21724)
(.stop 127 t21527 t21725))
(.right false 330312500000000000000000000
(.stop 191 t21648 t21724)
(.stop 159 t21648 t21725))))
(.left false 937500000000000000000000000
(.left true 798051757812500000000000000
(.right false 330312500000000000000000000
(.stop 191 t21657 t21724)
(.stop 159 t21657 t21725))
(.right false 330312500000000000000000000
(.stop 127 t21659 t21724)
(.stop 127 t21659 t21725)))
(.left true 798051757812500000000000000
(.right false 330312500000000000000000000
(.stop 359 t21658 t21724)
(.stop 159 t21658 t21725))
(.right false 330312500000000000000000000
(.stop 159 t21660 t21724)
(.stop 127 t21660 t21725))))))))
(.left false 875000000000000000000000000
(.left true 1147050781250000000000000000
(.right false 188750000000000000000000000
(.left false 812500000000000000000000000
(.left true 1021411132812500000000000000
(.stop 63 t21615 t21215)
(.stop 47 t21616 t21215))
(.left true 1021411132812500000000000000
(.right false 94375000000000000000000000
(.stop 63 t21617 t21231)
(.stop 63 t21617 t21232))
(.stop 47 t21618 t21215)))
(.left false 812500000000000000000000000
(.right false 283125000000000000000000000
(.stop 95 t21619 t21216)
(.stop 95 t21619 t21217))
(.right false 283125000000000000000000000
(.left true 1021411132812500000000000000
(.stop 63 t21617 t21216)
(.stop 47 t21618 t21216))
(.left true 1021411132812500000000000000
(.stop 95 t21617 t21217)
(.stop 47 t21618 t21217)))))
(.right false 188750000000000000000000000
(.left false 812500000000000000000000000
(.stop 47 t21620 t21215)
(.stop 47 t21621 t21215))
(.left false 812500000000000000000000000
(.stop 47 t21620 t21710)
(.stop 47 t21621 t21710))))
(.left true 1147050781250000000000000000
(.right false 188750000000000000000000000
(.left false 937500000000000000000000000
(.left true 1021411132812500000000000000
(.right false 94375000000000000000000000
(.stop 95 t21622 t21231)
(.stop 95 t21622 t21232))
(.stop 63 t21625 t21215))
(.left true 1021411132812500000000000000
(.right false 94375000000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t21626 t21231)
(.left true 962081298828125000000000000
(.stop 95 t21628 t21231)
(.stop 63 t21629 t21231)))
(.left false 968750000000000000000000000
(.stop 95 t21626 t21232)
(.right false 141562500000000000000000000
(.stop 95 t21627 t21748)
(.stop 95 t21627 t21749))))
(.right false 94375000000000000000000000
(.stop 63 t21630 t21231)
(.stop 63 t21630 t21232))))
(.left false 937500000000000000000000000
(.right false 283125000000000000000000000
(.left true 1021411132812500000000000000
(.stop 95 t21622 t21216)
(.stop 63 t21625 t21216))
(.left true 1021411132812500000000000000
(.stop 95 t21622 t21217)
(.stop 63 t21625 t21217)))
(.right false 283125000000000000000000000
(.left true 1021411132812500000000000000
(.right false 235937500000000000000000000
(.stop 95 t21681 t21722)
(.stop 95 t21681 t21723))
(.stop 63 t21630 t21216))
(.left true 1021411132812500000000000000
(.stop 127 t21681 t21217)
(.stop 63 t21630 t21217)))))
(.right false 188750000000000000000000000
(.left false 937500000000000000000000000
(.stop 63 t21631 t21215)
(.stop 95 t21632 t21215))
(.left false 937500000000000000000000000
(.stop 63 t21631 t21710)
(.right false 283125000000000000000000000
(.stop 63 t21632 t21216)
(.stop 63 t21632 t21217))))))))
(.left true 532812500000000000000000000
(.right false 566250000000000000000000000
(.left false 875000000000000000000000000
(.right false 471875000000000000000000000
(.left true 309453125000000000000000000
(.stop 159 t21485 t21218)
(.left true 402519531250000000000000000
(.right false 424687500000000000000000000
(.stop 127 t21486 t21728)
(.stop 127 t21486 t21729))
(.left false 812500000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t21635 t21218)
(.stop 127 t21636 t21218))
(.left true 463012695312500000000000000
(.stop 127 t21766 t21218)
(.stop 127 t21767 t21218)))))
(.left true 309453125000000000000000000
(.stop 159 t21485 t21219)
(.left true 402519531250000000000000000
(.stop 191 t21486 t21219)
(.left false 812500000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t21635 t21219)
(.stop 127 t21636 t21219))
(.stop 191 t21488 t21219)))))
(.right false 471875000000000000000000000
(.left true 309453125000000000000000000
(.stop 159 t21491 t21218)
(.left true 402519531250000000000000000
(.right false 424687500000000000000000000
(.stop 127 t21492 t21728)
(.stop 127 t21492 t21729))
(.left false 937500000000000000000000000
(.stop 191 t21493 t21218)
(.stop 159 t21494 t21218))))
(.left true 309453125000000000000000000
(.stop 127 t21491 t21219)
(.left true 402519531250000000000000000
(.stop 159 t21492 t21219)
(.left false 937500000000000000000000000
(.stop 159 t21493 t21219)
(.stop 127 t21494 t21219))))))
(.left false 875000000000000000000000000
(.left true 309453125000000000000000000
(.right false 660625000000000000000000000
(.stop 127 t21485 t21220)
(.stop 127 t21485 t21221))
(.left true 402519531250000000000000000
(.right false 660625000000000000000000000
(.stop 159 t21486 t21220)
(.stop 159 t21486 t21221))
(.right false 660625000000000000000000000
(.left false 812500000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t21635 t21220)
(.stop 127 t21636 t21220))
(.stop 159 t21488 t21220))
(.left false 812500000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t21635 t21221)
(.stop 127 t21636 t21221))
(.stop 159 t21488 t21221)))))
(.left true 309453125000000000000000000
(.right false 660625000000000000000000000
(.stop 127 t21491 t21220)
(.stop 127 t21491 t21221))
(.left true 402519531250000000000000000
(.right false 660625000000000000000000000
(.stop 127 t21492 t21220)
(.stop 127 t21492 t21221))
(.right false 660625000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t21493 t21220)
(.stop 127 t21494 t21220))
(.left false 937500000000000000000000000
(.stop 127 t21493 t21221)
(.stop 127 t21494 t21221)))))))
(.left true 905078125000000000000000000
(.right false 566250000000000000000000000
(.left false 875000000000000000000000000
(.left true 700332031250000000000000000
(.right false 471875000000000000000000000
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.right false 424687500000000000000000000
(.stop 127 t21501 t21728)
(.stop 127 t21501 t21729))
(.right false 424687500000000000000000000
(.stop 127 t21502 t21728)
(.stop 127 t21502 t21729)))
(.left true 611918945312500000000000000
(.right false 424687500000000000000000000
(.stop 127 t21503 t21728)
(.stop 127 t21503 t21729))
(.right false 424687500000000000000000000
(.stop 127 t21508 t21728)
(.stop 159 t21508 t21729))))
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.stop 319 t21501 t21219)
(.right false 519062500000000000000000000
(.stop 159 t21502 t21730)
(.stop 159 t21502 t21731)))
(.left true 611918945312500000000000000
(.stop 191 t21503 t21219)
(.right false 519062500000000000000000000
(.stop 159 t21508 t21730)
(.stop 159 t21508 t21731)))))
(.right false 471875000000000000000000000
(.left false 812500000000000000000000000
(.left true 798051757812500000000000000
(.right false 424687500000000000000000000
(.stop 127 t21510 t21728)
(.stop 127 t21510 t21729))
(.stop 95 t21511 t21218))
(.left true 798051757812500000000000000
(.right false 424687500000000000000000000
(.stop 127 t21519 t21728)
(.stop 127 t21519 t21729))
(.stop 127 t21514 t21218)))
(.left false 812500000000000000000000000
(.left true 798051757812500000000000000
(.left false 781250000000000000000000000
(.stop 127 t21643 t21219)
(.stop 127 t21644 t21219))
(.stop 127 t21511 t21219))
(.left true 798051757812500000000000000
(.right false 519062500000000000000000000
(.stop 127 t21519 t21730)
(.stop 159 t21519 t21731))
(.stop 127 t21514 t21219)))))
(.left true 700332031250000000000000000
(.right false 471875000000000000000000000
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.stop 191 t21520 t21218)
(.right false 424687500000000000000000000
(.stop 159 t21645 t21728)
(.stop 159 t21645 t21729)))
(.left true 611918945312500000000000000
(.stop 159 t21527 t21218)
(.right false 424687500000000000000000000
(.stop 127 t21648 t21728)
(.stop 127 t21648 t21729))))
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.stop 159 t21520 t21219)
(.right false 519062500000000000000000000
(.stop 159 t21645 t21730)
(.stop 159 t21645 t21731)))
(.left true 611918945312500000000000000
(.stop 127 t21527 t21219)
(.stop 191 t21648 t21219))))
(.right false 471875000000000000000000000
(.left false 937500000000000000000000000
(.left true 798051757812500000000000000
(.right false 424687500000000000000000000
(.stop 127 t21657 t21728)
(.stop 127 t21657 t21729))
(.stop 255 t21659 t21218))
(.left true 798051757812500000000000000
(.right false 424687500000000000000000000
(.stop 127 t21658 t21728)
(.stop 127 t21658 t21729))
(.left false 968750000000000000000000000
(.stop 127 t21605 t21218)
(.stop 127 t21606 t21218))))
(.left false 937500000000000000000000000
(.left true 798051757812500000000000000
(.stop 255 t21657 t21219)
(.stop 159 t21659 t21219))
(.left true 798051757812500000000000000
(.stop 191 t21658 t21219)
(.stop 159 t21660 t21219))))))
(.left false 875000000000000000000000000
(.left true 700332031250000000000000000
(.right false 660625000000000000000000000
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.stop 255 t21501 t21220)
(.left true 654962158203125000000000000
(.stop 191 t21667 t21220)
(.stop 191 t21668 t21220)))
(.left true 611918945312500000000000000
(.stop 159 t21503 t21220)
(.left true 654962158203125000000000000
(.stop 159 t21768 t21220)
(.stop 159 t21769 t21220))))
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.stop 255 t21501 t21221)
(.left true 654962158203125000000000000
(.stop 191 t21667 t21221)
(.stop 191 t21668 t21221)))
(.left true 611918945312500000000000000
(.stop 159 t21503 t21221)
(.stop 255 t21508 t21221))))
(.left false 812500000000000000000000000
(.right false 660625000000000000000000000
(.left true 798051757812500000000000000
(.left true 748028564453125000000000000
(.stop 159 t21770 t21220)
(.stop 127 t21771 t21220))
(.stop 127 t21511 t21220))
(.left true 798051757812500000000000000
(.left true 748028564453125000000000000
(.stop 191 t21770 t21221)
(.stop 159 t21771 t21221))
(.stop 127 t21511 t21221)))
(.right false 660625000000000000000000000
(.left true 798051757812500000000000000
(.stop 255 t21519 t21220)
(.stop 127 t21514 t21220))
(.left true 798051757812500000000000000
(.stop 255 t21519 t21221)
(.stop 127 t21514 t21221)))))
(.left true 700332031250000000000000000
(.right false 660625000000000000000000000
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t21520 t21220)
(.stop 191 t21645 t21220))
(.left true 611918945312500000000000000
(.stop 127 t21527 t21220)
(.stop 159 t21648 t21220)))
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t21520 t21221)
(.stop 191 t21645 t21221))
(.left true 611918945312500000000000000
(.stop 127 t21527 t21221)
(.stop 159 t21648 t21221))))
(.left false 937500000000000000000000000
(.right false 660625000000000000000000000
(.left true 798051757812500000000000000
(.stop 159 t21657 t21220)
(.stop 159 t21659 t21220))
(.left true 798051757812500000000000000
(.stop 159 t21657 t21221)
(.stop 127 t21659 t21221)))
(.right false 660625000000000000000000000
(.left true 798051757812500000000000000
(.stop 159 t21658 t21220)
(.stop 127 t21660 t21220))
(.left true 798051757812500000000000000
(.stop 159 t21658 t21221)
(.stop 127 t21660 t21221)))))))
(.left false 875000000000000000000000000
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.left false 812500000000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t21619 t21218)
(.stop 95 t21619 t21219))
(.right false 471875000000000000000000000
(.left true 1021411132812500000000000000
(.stop 95 t21617 t21218)
(.stop 47 t21618 t21218))
(.left true 1021411132812500000000000000
(.stop 95 t21617 t21219)
(.stop 63 t21618 t21219))))
(.left false 812500000000000000000000000
(.stop 47 t21620 t21716)
(.stop 47 t21621 t21716)))
(.left true 1147050781250000000000000000
(.left false 812500000000000000000000000
(.left true 1021411132812500000000000000
(.stop 127 t21615 t21225)
(.stop 63 t21616 t21225))
(.left true 1021411132812500000000000000
(.stop 191 t21617 t21225)
(.stop 63 t21618 t21225)))
(.stop 95 t21772 t21225)))
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.left false 937500000000000000000000000
(.right false 471875000000000000000000000
(.left true 1021411132812500000000000000
(.stop 95 t21622 t21218)
(.stop 63 t21625 t21218))
(.left true 1021411132812500000000000000
(.stop 95 t21622 t21219)
(.stop 63 t21625 t21219)))
(.right false 471875000000000000000000000
(.left true 1021411132812500000000000000
(.stop 95 t21681 t21218)
(.stop 63 t21630 t21218))
(.left true 1021411132812500000000000000
(.stop 95 t21681 t21219)
(.stop 63 t21630 t21219))))
(.left false 937500000000000000000000000
(.stop 63 t21631 t21716)
(.stop 95 t21632 t21716)))
(.left true 1147050781250000000000000000
(.left false 937500000000000000000000000
(.left true 1021411132812500000000000000
(.right false 660625000000000000000000000
(.stop 95 t21622 t21220)
(.stop 95 t21622 t21221))
(.stop 63 t21625 t21225))
(.left true 1021411132812500000000000000
(.right false 660625000000000000000000000
(.stop 95 t21681 t21220)
(.stop 95 t21681 t21221))
(.stop 95 t21630 t21225)))
(.left false 937500000000000000000000000
(.stop 63 t21631 t21225)
(.stop 63 t21632 t21225)))))))))
(.left false 750000000000000000000000000
(.left true 2915312500000000000000000000
(.left true 2096328125000000000000000000
(.right false 377500000000000000000000000
(.left false 625000000000000000000000000
(.stop 31 t21684 t21711)
(.left true 1742675781250000000000000000
(.stop 31 t21687 t21711)
(.stop 23 t21688 t21711)))
(.left false 625000000000000000000000000
(.left true 1742675781250000000000000000
(.stop 31 t21685 t21720)
(.stop 23 t21686 t21720))
(.left true 1742675781250000000000000000
(.stop 47 t21687 t21720)
(.stop 23 t21688 t21720))))
(.left false 625000000000000000000000000
(.right false 377500000000000000000000000
(.stop 23 t21689 t21711)
(.stop 23 t21689 t21720))
(.right false 377500000000000000000000000
(.stop 23 t21690 t21711)
(.stop 23 t21690 t21720))))
(.left true 3883203125000000000000000000
(.left false 625000000000000000000000000
(.stop 23 t21691 t21721)
(.stop 23 t21692 t21721))
(.left false 625000000000000000000000000
(.stop 15 t21693 t21721)
(.stop 15 t21694 t21721))))
(.left true 2915312500000000000000000000
(.left false 875000000000000000000000000
(.left true 2096328125000000000000000000
(.right false 377500000000000000000000000
(.left true 1742675781250000000000000000
(.stop 47 t21695 t21711)
(.stop 31 t21696 t21711))
(.left true 1742675781250000000000000000
(.right false 566250000000000000000000000
(.stop 31 t21695 t21716)
(.stop 31 t21695 t21225))
(.stop 31 t21696 t21720)))
(.right false 377500000000000000000000000
(.stop 31 t21697 t21711)
(.stop 31 t21697 t21720)))
(.left true 2096328125000000000000000000
(.right false 377500000000000000000000000
(.left true 1742675781250000000000000000
(.left false 937500000000000000000000000
(.stop 47 t21698 t21711)
(.stop 47 t21699 t21711))
(.stop 31 t21700 t21711))
(.left true 1742675781250000000000000000
(.right false 566250000000000000000000000
(.stop 47 t21773 t21716)
(.stop 47 t21773 t21225))
(.stop 31 t21700 t21720)))
(.right false 377500000000000000000000000
(.left true 2487207031250000000000000000
(.stop 23 t21701 t21711)
(.stop 23 t21702 t21711))
(.left true 2487207031250000000000000000
(.stop 23 t21701 t21720)
(.stop 23 t21702 t21720)))))
(.left false 875000000000000000000000000
(.left true 3883203125000000000000000000
(.left true 3380644531250000000000000000
(.stop 15 t21774 t21721)
(.stop 15 t21775 t21721))
(.left true 4422988281250000000000000000
(.stop 15 t21776 t21721)
(.stop 11 t21777 t21721)))
(.left true 3883203125000000000000000000
(.left true 3380644531250000000000000000
(.stop 23 t21705 t21721)
(.stop 15 t21706 t21721))
(.left true 4422988281250000000000000000
(.stop 15 t21707 t21721)
(.stop 15 t21708 t21721))))))))

theorem tree00_ok : Route.test 92 359 61291327202431 tree00 x0 y0 = true := by
  decide +kernel

theorem proved (h : row ∈ pairs) : Packed.Proved (valid_wide row.band) (valid_narrow row.band)
    (pairForm row h) 92 359 row.intermediate := by
  intro i j hi hj
  cases i <;> cases j
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y0_ok tree00_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y1_ok tree01_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y0_ok tree10_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y1_ok tree11_ok

end Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R042
