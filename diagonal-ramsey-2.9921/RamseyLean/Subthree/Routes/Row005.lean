import Subthree.CheckedTree
import Subthree.Sides.Part002
import Subthree.Sides.Part042
import Subthree.Sides.Part043
import Subthree.Sides.Part044
import Subthree.Sides.Part045
import Subthree.Sides.Part046
import Subthree.Sides.Part047

/-! All 175 leaves for one intermediate bound. -/
noncomputable section
namespace Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R005
open Curve Tables Kernel

set_option maxHeartbeats 1500000000
set_option maxRecDepth 100000

def row : SoloRow := ⟨520,70,99178525,67390281381506⟩
theorem member : row ∈ solo := by decide +kernel
def gx : Grid := ⟨520,145,70,0⟩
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

def t01180 : Card gx false := ⟨Group042.side01180,Group042.side01180_sound⟩
def t00197 : Card gy true := ⟨Group002.side00197,Group002.side00197_sound⟩
def t01181 : Card gx false := ⟨Group042.side01181,Group042.side01181_sound⟩
def t01182 : Card gx false := ⟨Group042.side01182,Group042.side01182_sound⟩
def t01183 : Card gx false := ⟨Group042.side01183,Group042.side01183_sound⟩
def t01184 : Card gx false := ⟨Group042.side01184,Group042.side01184_sound⟩
def t01185 : Card gx false := ⟨Group042.side01185,Group042.side01185_sound⟩
def t01186 : Card gx false := ⟨Group042.side01186,Group042.side01186_sound⟩
def t01187 : Card gx false := ⟨Group042.side01187,Group042.side01187_sound⟩
def t01188 : Card gx false := ⟨Group042.side01188,Group042.side01188_sound⟩
def t01189 : Card gx false := ⟨Group042.side01189,Group042.side01189_sound⟩
def t01190 : Card gx false := ⟨Group042.side01190,Group042.side01190_sound⟩
def t01191 : Card gx false := ⟨Group042.side01191,Group042.side01191_sound⟩
def t01192 : Card gx false := ⟨Group042.side01192,Group042.side01192_sound⟩
def t01193 : Card gx false := ⟨Group042.side01193,Group042.side01193_sound⟩
def t01194 : Card gx false := ⟨Group042.side01194,Group042.side01194_sound⟩
def t01195 : Card gx false := ⟨Group042.side01195,Group042.side01195_sound⟩
def t01196 : Card gx false := ⟨Group042.side01196,Group042.side01196_sound⟩
def t01197 : Card gx false := ⟨Group042.side01197,Group042.side01197_sound⟩
def t01198 : Card gx false := ⟨Group042.side01198,Group042.side01198_sound⟩
def t01199 : Card gx false := ⟨Group042.side01199,Group042.side01199_sound⟩
def t01200 : Card gx false := ⟨Group042.side01200,Group042.side01200_sound⟩
def t01201 : Card gx false := ⟨Group042.side01201,Group042.side01201_sound⟩
def t01202 : Card gx false := ⟨Group042.side01202,Group042.side01202_sound⟩
def t01203 : Card gx false := ⟨Group042.side01203,Group042.side01203_sound⟩
def t01204 : Card gx false := ⟨Group042.side01204,Group042.side01204_sound⟩
def t01205 : Card gx false := ⟨Group042.side01205,Group042.side01205_sound⟩
def t01206 : Card gx false := ⟨Group042.side01206,Group042.side01206_sound⟩
def t01207 : Card gx false := ⟨Group042.side01207,Group042.side01207_sound⟩
def t01208 : Card gx false := ⟨Group042.side01208,Group042.side01208_sound⟩
def t01209 : Card gx false := ⟨Group042.side01209,Group042.side01209_sound⟩
def t01210 : Card gx false := ⟨Group042.side01210,Group042.side01210_sound⟩
def t01211 : Card gx false := ⟨Group042.side01211,Group042.side01211_sound⟩
def t01212 : Card gx false := ⟨Group043.side01212,Group043.side01212_sound⟩
def t01213 : Card gx false := ⟨Group043.side01213,Group043.side01213_sound⟩
def t01214 : Card gx false := ⟨Group043.side01214,Group043.side01214_sound⟩
def t01215 : Card gx false := ⟨Group043.side01215,Group043.side01215_sound⟩
def t01216 : Card gx false := ⟨Group043.side01216,Group043.side01216_sound⟩
def t01217 : Card gx false := ⟨Group043.side01217,Group043.side01217_sound⟩
def t01218 : Card gx false := ⟨Group043.side01218,Group043.side01218_sound⟩
def t01219 : Card gx false := ⟨Group043.side01219,Group043.side01219_sound⟩
def t01220 : Card gx false := ⟨Group043.side01220,Group043.side01220_sound⟩
def t01221 : Card gx false := ⟨Group043.side01221,Group043.side01221_sound⟩
def t01222 : Card gx false := ⟨Group043.side01222,Group043.side01222_sound⟩
def t01223 : Card gx false := ⟨Group043.side01223,Group043.side01223_sound⟩
def t01224 : Card gx false := ⟨Group043.side01224,Group043.side01224_sound⟩
def t01225 : Card gx false := ⟨Group043.side01225,Group043.side01225_sound⟩
def t01226 : Card gx false := ⟨Group043.side01226,Group043.side01226_sound⟩
def t01227 : Card gx false := ⟨Group043.side01227,Group043.side01227_sound⟩
def t01228 : Card gx false := ⟨Group043.side01228,Group043.side01228_sound⟩
def t01229 : Card gx false := ⟨Group043.side01229,Group043.side01229_sound⟩
def t01230 : Card gx false := ⟨Group043.side01230,Group043.side01230_sound⟩
def t01231 : Card gx false := ⟨Group043.side01231,Group043.side01231_sound⟩
def t01232 : Card gx false := ⟨Group043.side01232,Group043.side01232_sound⟩
def t01233 : Card gx false := ⟨Group043.side01233,Group043.side01233_sound⟩
def t01234 : Card gx false := ⟨Group043.side01234,Group043.side01234_sound⟩
def t01235 : Card gx false := ⟨Group043.side01235,Group043.side01235_sound⟩
def t01236 : Card gx false := ⟨Group043.side01236,Group043.side01236_sound⟩
def t01237 : Card gx false := ⟨Group043.side01237,Group043.side01237_sound⟩
def t01238 : Card gx false := ⟨Group043.side01238,Group043.side01238_sound⟩
def t01239 : Card gx false := ⟨Group043.side01239,Group043.side01239_sound⟩
def t01240 : Card gx false := ⟨Group043.side01240,Group043.side01240_sound⟩
def t01241 : Card gx false := ⟨Group043.side01241,Group043.side01241_sound⟩
def t01242 : Card gx false := ⟨Group043.side01242,Group043.side01242_sound⟩
def t01243 : Card gx false := ⟨Group043.side01243,Group043.side01243_sound⟩
def t01244 : Card gx false := ⟨Group043.side01244,Group043.side01244_sound⟩
def t01245 : Card gx false := ⟨Group043.side01245,Group043.side01245_sound⟩
def t01246 : Card gx false := ⟨Group043.side01246,Group043.side01246_sound⟩
def t01247 : Card gx false := ⟨Group043.side01247,Group043.side01247_sound⟩
def t01248 : Card gx false := ⟨Group043.side01248,Group043.side01248_sound⟩
def t01249 : Card gx false := ⟨Group043.side01249,Group043.side01249_sound⟩
def t01250 : Card gx false := ⟨Group043.side01250,Group043.side01250_sound⟩
def t01251 : Card gx false := ⟨Group043.side01251,Group043.side01251_sound⟩
def t01252 : Card gx false := ⟨Group044.side01252,Group044.side01252_sound⟩
def t01253 : Card gx false := ⟨Group044.side01253,Group044.side01253_sound⟩
def t01254 : Card gx false := ⟨Group044.side01254,Group044.side01254_sound⟩
def t01255 : Card gx false := ⟨Group044.side01255,Group044.side01255_sound⟩
def t01256 : Card gx false := ⟨Group044.side01256,Group044.side01256_sound⟩
def t01257 : Card gx false := ⟨Group044.side01257,Group044.side01257_sound⟩
def t01258 : Card gx false := ⟨Group044.side01258,Group044.side01258_sound⟩
def t01259 : Card gx false := ⟨Group044.side01259,Group044.side01259_sound⟩
def t01260 : Card gx false := ⟨Group044.side01260,Group044.side01260_sound⟩
def t01261 : Card gx false := ⟨Group044.side01261,Group044.side01261_sound⟩
def t01262 : Card gx false := ⟨Group044.side01262,Group044.side01262_sound⟩
def t01263 : Card gx false := ⟨Group044.side01263,Group044.side01263_sound⟩
def t01264 : Card gx false := ⟨Group044.side01264,Group044.side01264_sound⟩
def t01265 : Card gx false := ⟨Group044.side01265,Group044.side01265_sound⟩
def t01266 : Card gx false := ⟨Group044.side01266,Group044.side01266_sound⟩
def t01267 : Card gx false := ⟨Group044.side01267,Group044.side01267_sound⟩
def t01268 : Card gx false := ⟨Group044.side01268,Group044.side01268_sound⟩
def t01269 : Card gx false := ⟨Group044.side01269,Group044.side01269_sound⟩
def t01270 : Card gx false := ⟨Group044.side01270,Group044.side01270_sound⟩
def t01271 : Card gx false := ⟨Group044.side01271,Group044.side01271_sound⟩
def t01272 : Card gx false := ⟨Group044.side01272,Group044.side01272_sound⟩
def t01273 : Card gx false := ⟨Group044.side01273,Group044.side01273_sound⟩
def t01274 : Card gx false := ⟨Group045.side01274,Group045.side01274_sound⟩
def t01275 : Card gx false := ⟨Group045.side01275,Group045.side01275_sound⟩
def t01276 : Card gx false := ⟨Group045.side01276,Group045.side01276_sound⟩
def t01277 : Card gx false := ⟨Group045.side01277,Group045.side01277_sound⟩
def t01278 : Card gx false := ⟨Group045.side01278,Group045.side01278_sound⟩
def t01279 : Card gx false := ⟨Group045.side01279,Group045.side01279_sound⟩
def t01280 : Card gx false := ⟨Group045.side01280,Group045.side01280_sound⟩
def t01281 : Card gx false := ⟨Group045.side01281,Group045.side01281_sound⟩
def t01282 : Card gx false := ⟨Group045.side01282,Group045.side01282_sound⟩
def t01283 : Card gx false := ⟨Group045.side01283,Group045.side01283_sound⟩
def t01284 : Card gx false := ⟨Group045.side01284,Group045.side01284_sound⟩
def t01285 : Card gx false := ⟨Group045.side01285,Group045.side01285_sound⟩
def t01286 : Card gx false := ⟨Group045.side01286,Group045.side01286_sound⟩
def t01287 : Card gx false := ⟨Group045.side01287,Group045.side01287_sound⟩
def t01288 : Card gx false := ⟨Group045.side01288,Group045.side01288_sound⟩
def t01289 : Card gx false := ⟨Group045.side01289,Group045.side01289_sound⟩
def t01290 : Card gx false := ⟨Group045.side01290,Group045.side01290_sound⟩
def t01291 : Card gx false := ⟨Group045.side01291,Group045.side01291_sound⟩
def t01292 : Card gx false := ⟨Group045.side01292,Group045.side01292_sound⟩
def t01293 : Card gx false := ⟨Group045.side01293,Group045.side01293_sound⟩
def t01294 : Card gx false := ⟨Group045.side01294,Group045.side01294_sound⟩
def t01295 : Card gx false := ⟨Group045.side01295,Group045.side01295_sound⟩
def t01296 : Card gx false := ⟨Group045.side01296,Group045.side01296_sound⟩
def t01297 : Card gx false := ⟨Group045.side01297,Group045.side01297_sound⟩
def t01298 : Card gx false := ⟨Group045.side01298,Group045.side01298_sound⟩
def t01299 : Card gx false := ⟨Group045.side01299,Group045.side01299_sound⟩
def t01300 : Card gx false := ⟨Group045.side01300,Group045.side01300_sound⟩
def t01301 : Card gx false := ⟨Group045.side01301,Group045.side01301_sound⟩
def t01302 : Card gx false := ⟨Group045.side01302,Group045.side01302_sound⟩
def t01303 : Card gx false := ⟨Group045.side01303,Group045.side01303_sound⟩
def t01304 : Card gx false := ⟨Group045.side01304,Group045.side01304_sound⟩
def t01305 : Card gx false := ⟨Group046.side01305,Group046.side01305_sound⟩
def t01306 : Card gx false := ⟨Group046.side01306,Group046.side01306_sound⟩
def t01307 : Card gx false := ⟨Group046.side01307,Group046.side01307_sound⟩
def t01308 : Card gx false := ⟨Group046.side01308,Group046.side01308_sound⟩
def t01309 : Card gx false := ⟨Group046.side01309,Group046.side01309_sound⟩
def t01310 : Card gx false := ⟨Group046.side01310,Group046.side01310_sound⟩
def t01311 : Card gx false := ⟨Group046.side01311,Group046.side01311_sound⟩
def t01312 : Card gx false := ⟨Group046.side01312,Group046.side01312_sound⟩
def t01313 : Card gx false := ⟨Group046.side01313,Group046.side01313_sound⟩
def t01314 : Card gx false := ⟨Group046.side01314,Group046.side01314_sound⟩
def t01315 : Card gx false := ⟨Group046.side01315,Group046.side01315_sound⟩
def t01316 : Card gx false := ⟨Group046.side01316,Group046.side01316_sound⟩
def t01317 : Card gx false := ⟨Group046.side01317,Group046.side01317_sound⟩
def t01318 : Card gx false := ⟨Group046.side01318,Group046.side01318_sound⟩
def t01319 : Card gx false := ⟨Group046.side01319,Group046.side01319_sound⟩
def t01320 : Card gx false := ⟨Group046.side01320,Group046.side01320_sound⟩
def t01321 : Card gx false := ⟨Group046.side01321,Group046.side01321_sound⟩
def t01322 : Card gx false := ⟨Group046.side01322,Group046.side01322_sound⟩
def t01323 : Card gx false := ⟨Group046.side01323,Group046.side01323_sound⟩
def t01324 : Card gx false := ⟨Group046.side01324,Group046.side01324_sound⟩
def t01325 : Card gx false := ⟨Group046.side01325,Group046.side01325_sound⟩
def t01326 : Card gx false := ⟨Group046.side01326,Group046.side01326_sound⟩
def t01327 : Card gx false := ⟨Group046.side01327,Group046.side01327_sound⟩
def t01328 : Card gx false := ⟨Group046.side01328,Group046.side01328_sound⟩
def t01329 : Card gx false := ⟨Group046.side01329,Group046.side01329_sound⟩
def t01330 : Card gx false := ⟨Group046.side01330,Group046.side01330_sound⟩
def t01331 : Card gx false := ⟨Group046.side01331,Group046.side01331_sound⟩
def t01332 : Card gx false := ⟨Group046.side01332,Group046.side01332_sound⟩
def t01333 : Card gx false := ⟨Group046.side01333,Group046.side01333_sound⟩
def t01334 : Card gx false := ⟨Group046.side01334,Group046.side01334_sound⟩
def t01335 : Card gx false := ⟨Group046.side01335,Group046.side01335_sound⟩
def t01336 : Card gx false := ⟨Group046.side01336,Group046.side01336_sound⟩
def t01337 : Card gx false := ⟨Group047.side01337,Group047.side01337_sound⟩
def t01338 : Card gx false := ⟨Group047.side01338,Group047.side01338_sound⟩
def t01339 : Card gx false := ⟨Group047.side01339,Group047.side01339_sound⟩
def t01340 : Card gx false := ⟨Group047.side01340,Group047.side01340_sound⟩
def t01341 : Card gx false := ⟨Group047.side01341,Group047.side01341_sound⟩
def t01342 : Card gx false := ⟨Group047.side01342,Group047.side01342_sound⟩
def t01343 : Card gx false := ⟨Group047.side01343,Group047.side01343_sound⟩
def t01344 : Card gx false := ⟨Group047.side01344,Group047.side01344_sound⟩
def t01345 : Card gx false := ⟨Group047.side01345,Group047.side01345_sound⟩
def t01346 : Card gx false := ⟨Group047.side01346,Group047.side01346_sound⟩
def t01347 : Card gx false := ⟨Group047.side01347,Group047.side01347_sound⟩
def t01348 : Card gx false := ⟨Group047.side01348,Group047.side01348_sound⟩
def t01349 : Card gx false := ⟨Group047.side01349,Group047.side01349_sound⟩
def t01350 : Card gx false := ⟨Group047.side01350,Group047.side01350_sound⟩
def t01351 : Card gx false := ⟨Group047.side01351,Group047.side01351_sound⟩
def t01352 : Card gx false := ⟨Group047.side01352,Group047.side01352_sound⟩
def t01353 : Card gx false := ⟨Group047.side01353,Group047.side01353_sound⟩
def t01354 : Card gx false := ⟨Group047.side01354,Group047.side01354_sound⟩

def tree00 : Route gx gy :=
(.left false 500000000000000000000000000
(.left false 250000000000000000000000000
(.left true 125000000000000000000000000
(.left false 125000000000000000000000000
(.left true 15625000000000000000000000
(.left false 62500000000000000000000000
(.left false 31250000000000000000000000
(.left true 1953125000000000000000000
(.stop 191 t01180 t00197)
(.stop 255 t01181 t00197))
(.left true 1953125000000000000000000
(.stop 255 t01182 t00197)
(.left true 6591796875000000000000000
(.stop 191 t01183 t00197)
(.stop 191 t01184 t00197))))
(.left false 93750000000000000000000000
(.left true 1953125000000000000000000
(.stop 255 t01185 t00197)
(.left true 6591796875000000000000000
(.stop 255 t01186 t00197)
(.stop 191 t01187 t00197)))
(.left true 1953125000000000000000000
(.stop 255 t01188 t00197)
(.left true 6591796875000000000000000
(.stop 255 t01189 t00197)
(.stop 255 t01190 t00197)))))
(.left true 52734375000000000000000000
(.left false 62500000000000000000000000
(.stop 319 t01191 t00197)
(.left true 30517578125000000000000000
(.left false 93750000000000000000000000
(.stop 159 t01192 t00197)
(.stop 191 t01193 t00197))
(.stop 191 t01194 t00197)))
(.left false 62500000000000000000000000
(.stop 127 t01195 t00197)
(.left true 83740234375000000000000000
(.stop 127 t01196 t00197)
(.stop 95 t01197 t00197)))))
(.left true 15625000000000000000000000
(.left false 187500000000000000000000000
(.left true 1953125000000000000000000
(.stop 255 t01198 t00197)
(.left true 6591796875000000000000000
(.stop 479 t01199 t00197)
(.left false 156250000000000000000000000
(.stop 319 t01200 t00197)
(.stop 359 t01201 t00197))))
(.left true 1953125000000000000000000
(.stop 255 t01202 t00197)
(.left true 6591796875000000000000000
(.stop 479 t01203 t00197)
(.stop 479 t01204 t00197))))
(.left true 52734375000000000000000000
(.left false 187500000000000000000000000
(.left true 30517578125000000000000000
(.left false 156250000000000000000000000
(.stop 255 t01205 t00197)
(.stop 319 t01206 t00197))
(.left false 156250000000000000000000000
(.stop 191 t01207 t00197)
(.stop 255 t01208 t00197)))
(.left true 30517578125000000000000000
(.left true 22247314453125000000000000
(.stop 479 t01209 t00197)
(.stop 479 t01210 t00197))
(.left true 40618896484375000000000000
(.left false 218750000000000000000000000
(.stop 319 t01211 t00197)
(.stop 319 t01212 t00197))
(.left false 218750000000000000000000000
(.stop 255 t01213 t00197)
(.stop 319 t01214 t00197)))))
(.left false 187500000000000000000000000
(.left true 83740234375000000000000000
(.left false 156250000000000000000000000
(.stop 127 t01215 t00197)
(.stop 159 t01216 t00197))
(.stop 127 t01217 t00197))
(.left true 83740234375000000000000000
(.left false 218750000000000000000000000
(.stop 255 t01218 t00197)
(.stop 319 t01219 t00197))
(.left false 218750000000000000000000000
(.stop 127 t01220 t00197)
(.stop 191 t01221 t00197)))))))
(.left true 421875000000000000000000000
(.left false 125000000000000000000000000
(.left true 244140625000000000000000000
(.stop 95 t01222 t00197)
(.stop 63 t01223 t00197))
(.left true 244140625000000000000000000
(.left false 187500000000000000000000000
(.stop 127 t01224 t00197)
(.left true 177978515625000000000000000
(.stop 95 t01225 t00197)
(.stop 63 t01226 t00197)))
(.stop 63 t01227 t00197)))
(.left true 669921875000000000000000000
(.stop 47 t01228 t00197)
(.stop 23 t01229 t00197))))
(.left true 125000000000000000000000000
(.left false 375000000000000000000000000
(.left true 15625000000000000000000000
(.left true 1953125000000000000000000
(.stop 255 t01230 t00197)
(.left true 6591796875000000000000000
(.stop 479 t01231 t00197)
(.left false 312500000000000000000000000
(.stop 479 t01232 t00197)
(.stop 479 t01233 t00197))))
(.left true 52734375000000000000000000
(.left false 312500000000000000000000000
(.left true 30517578125000000000000000
(.left true 22247314453125000000000000
(.stop 479 t01234 t00197)
(.stop 479 t01235 t00197))
(.left true 40618896484375000000000000
(.stop 639 t01236 t00197)
(.left false 281250000000000000000000000
(.stop 359 t01237 t00197)
(.stop 479 t01238 t00197))))
(.left true 30517578125000000000000000
(.left true 22247314453125000000000000
(.stop 479 t01239 t00197)
(.stop 479 t01240 t00197))
(.left true 40618896484375000000000000
(.stop 639 t01241 t00197)
(.left false 343750000000000000000000000
(.stop 479 t01242 t00197)
(.stop 639 t01243 t00197)))))
(.left false 312500000000000000000000000
(.left true 83740234375000000000000000
(.left true 67047119140625000000000000
(.left false 281250000000000000000000000
(.stop 319 t01244 t00197)
(.stop 359 t01245 t00197))
(.left false 281250000000000000000000000
(.stop 255 t01246 t00197)
(.stop 319 t01247 t00197)))
(.left true 102996826171875000000000000
(.stop 319 t01248 t00197)
(.stop 255 t01249 t00197)))
(.left true 83740234375000000000000000
(.left true 67047119140625000000000000
(.left false 343750000000000000000000000
(.stop 479 t01250 t00197)
(.stop 639 t01251 t00197))
(.left false 343750000000000000000000000
(.stop 359 t01252 t00197)
(.stop 479 t01253 t00197)))
(.left true 102996826171875000000000000
(.left false 343750000000000000000000000
(.stop 319 t01254 t00197)
(.stop 319 t01255 t00197))
(.stop 319 t01256 t00197))))))
(.left true 15625000000000000000000000
(.left true 1953125000000000000000000
(.stop 255 t01257 t00197)
(.stop 639 t01258 t00197))
(.left true 52734375000000000000000000
(.left true 30517578125000000000000000
(.left true 22247314453125000000000000
(.stop 639 t01259 t00197)
(.left false 437500000000000000000000000
(.stop 479 t01260 t00197)
(.stop 639 t01261 t00197)))
(.left false 437500000000000000000000000
(.left true 40618896484375000000000000
(.stop 799 t01262 t00197)
(.left true 46413421630859375000000000
(.stop 639 t01263 t00197)
(.stop 639 t01264 t00197)))
(.left true 40618896484375000000000000
(.stop 639 t01265 t00197)
(.stop 799 t01266 t00197))))
(.left true 83740234375000000000000000
(.left false 437500000000000000000000000
(.left true 67047119140625000000000000
(.left true 59604644775390625000000000
(.stop 639 t01267 t00197)
(.stop 639 t01268 t00197))
(.left true 75084686279296875000000000
(.stop 639 t01269 t00197)
(.stop 639 t01270 t00197)))
(.left true 67047119140625000000000000
(.left true 59604644775390625000000000
(.stop 799 t01271 t00197)
(.stop 799 t01272 t00197))
(.left true 75084686279296875000000000
(.stop 639 t01273 t00197)
(.stop 639 t01274 t00197))))
(.left false 437500000000000000000000000
(.left true 102996826171875000000000000
(.left false 406250000000000000000000000
(.stop 359 t01275 t00197)
(.stop 479 t01276 t00197))
(.stop 319 t01277 t00197))
(.left true 102996826171875000000000000
(.left true 93036651611328125000000000
(.stop 639 t01278 t00197)
(.stop 479 t01279 t00197))
(.stop 479 t01280 t00197)))))))
(.left true 421875000000000000000000000
(.left false 375000000000000000000000000
(.left true 244140625000000000000000000
(.left false 312500000000000000000000000
(.left true 177978515625000000000000000
(.stop 159 t01281 t00197)
(.stop 95 t01282 t00197))
(.left true 177978515625000000000000000
(.stop 255 t01283 t00197)
(.stop 95 t01284 t00197)))
(.stop 63 t01285 t00197))
(.left true 244140625000000000000000000
(.left true 177978515625000000000000000
(.left false 437500000000000000000000000
(.left true 149932861328125000000000000
(.stop 255 t01286 t00197)
(.stop 127 t01287 t00197))
(.left true 149932861328125000000000000
(.stop 255 t01288 t00197)
(.stop 159 t01289 t00197)))
(.left false 437500000000000000000000000
(.stop 95 t01290 t00197)
(.stop 95 t01291 t00197)))
(.stop 95 t01292 t00197)))
(.left false 375000000000000000000000000
(.stop 47 t01293 t00197)
(.stop 47 t01294 t00197)))))
(.left false 750000000000000000000000000
(.left true 125000000000000000000000000
(.left true 15625000000000000000000000
(.left false 625000000000000000000000000
(.stop 639 t01295 t00197)
(.stop 479 t01296 t00197))
(.left true 52734375000000000000000000
(.left false 625000000000000000000000000
(.left true 30517578125000000000000000
(.stop 799 t01297 t00197)
(.left true 40618896484375000000000000
(.stop 999 t01298 t00197)
(.left false 562500000000000000000000000
(.stop 799 t01299 t00197)
(.stop 639 t01300 t00197))))
(.left true 30517578125000000000000000
(.stop 639 t01301 t00197)
(.left true 40618896484375000000000000
(.stop 639 t01302 t00197)
(.stop 799 t01303 t00197))))
(.left false 625000000000000000000000000
(.left true 83740234375000000000000000
(.left true 67047119140625000000000000
(.left false 562500000000000000000000000
(.stop 799 t01304 t00197)
(.stop 799 t01305 t00197))
(.left false 562500000000000000000000000
(.stop 799 t01306 t00197)
(.stop 639 t01307 t00197)))
(.left false 562500000000000000000000000
(.left true 102996826171875000000000000
(.stop 639 t01308 t00197)
(.stop 479 t01309 t00197))
(.left true 102996826171875000000000000
(.stop 639 t01310 t00197)
(.stop 359 t01311 t00197))))
(.left true 83740234375000000000000000
(.left true 67047119140625000000000000
(.stop 799 t01312 t00197)
(.left false 687500000000000000000000000
(.stop 479 t01313 t00197)
(.stop 479 t01314 t00197)))
(.left true 102996826171875000000000000
(.left false 687500000000000000000000000
(.stop 479 t01315 t00197)
(.stop 479 t01316 t00197))
(.left false 687500000000000000000000000
(.stop 359 t01317 t00197)
(.stop 319 t01318 t00197)))))))
(.left true 421875000000000000000000000
(.left false 625000000000000000000000000
(.left true 244140625000000000000000000
(.left true 177978515625000000000000000
(.left false 562500000000000000000000000
(.left true 149932861328125000000000000
(.stop 319 t01319 t00197)
(.stop 191 t01320 t00197))
(.left true 149932861328125000000000000
(.stop 319 t01321 t00197)
(.stop 191 t01322 t00197)))
(.stop 191 t01323 t00197))
(.stop 95 t01324 t00197))
(.left true 244140625000000000000000000
(.left true 177978515625000000000000000
(.left true 149932861328125000000000000
(.stop 359 t01325 t00197)
(.stop 255 t01326 t00197))
(.stop 191 t01327 t00197))
(.stop 95 t01328 t00197)))
(.left false 625000000000000000000000000
(.stop 63 t01329 t00197)
(.left true 669921875000000000000000000
(.stop 47 t01330 t00197)
(.stop 23 t01331 t00197)))))
(.left false 875000000000000000000000000
(.left true 125000000000000000000000000
(.left true 15625000000000000000000000
(.stop 479 t01332 t00197)
(.left true 52734375000000000000000000
(.left true 30517578125000000000000000
(.stop 479 t01333 t00197)
(.stop 639 t01334 t00197))
(.left true 83740234375000000000000000
(.left true 67047119140625000000000000
(.stop 479 t01335 t00197)
(.stop 479 t01336 t00197))
(.left true 102996826171875000000000000
(.stop 479 t01337 t00197)
(.stop 359 t01338 t00197)))))
(.left true 421875000000000000000000000
(.left true 244140625000000000000000000
(.left true 177978515625000000000000000
(.left true 149932861328125000000000000
(.stop 319 t01339 t00197)
(.stop 255 t01340 t00197))
(.stop 191 t01341 t00197))
(.stop 95 t01342 t00197))
(.left true 669921875000000000000000000
(.stop 47 t01343 t00197)
(.stop 23 t01344 t00197))))
(.left true 125000000000000000000000000
(.left true 15625000000000000000000000
(.stop 479 t01345 t00197)
(.left true 52734375000000000000000000
(.stop 479 t01346 t00197)
(.left true 83740234375000000000000000
(.stop 479 t01347 t00197)
(.stop 479 t01348 t00197))))
(.left true 421875000000000000000000000
(.left true 244140625000000000000000000
(.left true 177978515625000000000000000
(.stop 319 t01349 t00197)
(.stop 159 t01350 t00197))
(.left true 324951171875000000000000000
(.stop 95 t01351 t00197)
(.stop 47 t01352 t00197)))
(.left true 669921875000000000000000000
(.stop 47 t01353 t00197)
(.stop 23 t01354 t00197)))))))

theorem tree00_ok : Route.test 145 1599 67390281381506 tree00 x0 y0 = true := by
  decide +kernel

theorem proved (h : row ∈ solo) : Packed.Proved valid_unit valid_null
    (soloForm row h) 145 1599 row.intermediate := by
  intro i j hi hj
  have ha : i = false := hi.resolve_right (by norm_num [unitRange])
  have hb : j = false := hj.resolve_right (by norm_num [nullRange])
  subst i j
  exact Route.sound (gx_ok h) (gy_ok h) x0_ok y0_ok tree00_ok

end Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R005
