import Subthree.PriceTail

/-! Certified tail tests on the half-open index interval [235,265). -/
namespace Subthree.Regular.Enclose
set_option maxRecDepth 60000
set_option maxHeartbeats 4000000000

theorem tail_0235_0236 : Complete tail 235 236 :=
  of_batch [0] (by decide +kernel)

theorem tail_0236_0237 : Complete tail 236 237 :=
  of_batch [30802217047140783132468807192287304400719228730439] (by decide +kernel)

theorem tail_0237_0238 : Complete tail 237 238 :=
  of_batch [30873977720244836429967107159859896110715985989610] (by decide +kernel)

theorem tail_0238_0239 : Complete tail 238 239 :=
  of_batch [30945414495423741735746507127507602210712750760220] (by decide +kernel)

theorem tail_0239_0240 : Complete tail 239 240 :=
  of_batch [31016528120397322434897307095229738450709522973844] (by decide +kernel)

theorem tail_0240_0241 : Complete tail 240 241 :=
  of_batch [31087319336038480701790607063025628410706302562840] (by decide +kernel)

theorem tail_0241_0242 : Complete tail 241 242 :=
  of_batch [31157788876587966668964207030894603310703089460330] (by decide +kernel)

theorem tail_0242_0243 : Complete tail 242 243 :=
  of_batch [31227937469521901570555506998836001980699883600197] (by decide +kernel)

theorem tail_0243_0244 : Complete tail 243 244 :=
  of_batch [31297765835840696309106906966849170640696684917063] (by decide +kernel)

theorem tail_0244_0245 : Complete tail 244 245 :=
  of_batch [31367274690011028429028006934933462840693493346283] (by decide +kernel)

theorem tail_0245_0246 : Complete tail 245 246 :=
  of_batch [31436464740043851321404106903088239340690308823933] (by decide +kernel)

theorem tail_0246_0247 : Complete tail 246 247 :=
  of_batch [31505336687641151077029906871312867960687131286795] (by decide +kernel)

theorem tail_0247_0248 : Complete tail 247 248 :=
  of_batch [31573891228172604171384306839606723510683960672350] (by decide +kernel)

theorem tail_0248_0249 : Complete tail 248 249 :=
  of_batch [31642129050808045966888606807969187650680796918764] (by decide +kernel)

theorem tail_0249_0250 : Complete tail 249 250 :=
  of_batch [31710050838588095359263906776399648780677639964877] (by decide +kernel)

theorem tail_0250_0251 : Complete tail 250 251 :=
  of_batch [31777657268412445458444306744897501970674489750196] (by decide +kernel)

theorem tail_0251_0252 : Complete tail 251 252 :=
  of_batch [31844949011267870004692606713462148780671346214877] (by decide +kernel)

theorem tail_0252_0253 : Complete tail 252 253 :=
  of_batch [31911926732073178560326006682092997260668209299725] (by decide +kernel)

theorem tail_0253_0254 : Complete tail 253 254 :=
  of_batch [31978591089934822564583706650789461760665078946175] (by decide +kernel)

theorem tail_0254_0255 : Complete tail 254 255 :=
  of_batch [0] (by decide +kernel)

theorem tail_0255_0256 : Complete tail 255 256 :=
  of_batch [32110982324053975842938506588376927370658837692736] (by decide +kernel)

theorem tail_0256_0257 : Complete tail 256 257 :=
  of_batch [0] (by decide +kernel)

theorem tail_0257_0258 : Complete tail 257 258 :=
  of_batch [32242127870942106606173806526219983480652621998347] (by decide +kernel)

theorem tail_0258_0259 : Complete tail 258 259 :=
  of_batch [32307235098555346168453806495235958450649523595844] (by decide +kernel)

theorem tail_0259_0260 : Complete tail 259 260 :=
  of_batch [32372032797534799015995806464314163250646431416324] (by decide +kernel)

theorem tail_0260_0261 : Complete tail 260 261 :=
  of_batch [32436521587451532299923006433454053930643345405392] (by decide +kernel)

theorem tail_0261_0262 : Complete tail 261 262 :=
  of_batch [32500702082437124165743406402655092150640265509214] (by decide +kernel)

theorem tail_0262_0263 : Complete tail 262 263 :=
  of_batch [32564574891333472076524206371916745050637191674504] (by decide +kernel)

theorem tail_0263_0264 : Complete tail 263 264 :=
  of_batch [32628140617636477879866206341238485220634123848521] (by decide +kernel)

theorem tail_0264_0265 : Complete tail 264 265 :=
  of_batch [32691399859588364322250206310619790600631061979059] (by decide +kernel)

theorem tail_0235_0265 : Complete tail 235 265 :=
  (Complete.join (Complete.join (Complete.join (Complete.join tail_0235_0236 (Complete.join tail_0236_0237 tail_0237_0238)) (Complete.join (Complete.join tail_0238_0239 tail_0239_0240) (Complete.join tail_0240_0241 tail_0241_0242))) (Complete.join (Complete.join (Complete.join tail_0242_0243 tail_0243_0244) (Complete.join tail_0244_0245 tail_0245_0246)) (Complete.join (Complete.join tail_0246_0247 tail_0247_0248) (Complete.join tail_0248_0249 tail_0249_0250)))) (Complete.join (Complete.join (Complete.join tail_0250_0251 (Complete.join tail_0251_0252 tail_0252_0253)) (Complete.join (Complete.join tail_0253_0254 tail_0254_0255) (Complete.join tail_0255_0256 tail_0256_0257))) (Complete.join (Complete.join (Complete.join tail_0257_0258 tail_0258_0259) (Complete.join tail_0259_0260 tail_0260_0261)) (Complete.join (Complete.join tail_0261_0262 tail_0262_0263) (Complete.join tail_0263_0264 tail_0264_0265)))))

end Subthree.Regular.Enclose
