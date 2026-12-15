import Subthree.PriceTail

/-! Certified tail tests on the half-open index interval [1216,1252). -/
namespace Subthree.Regular.Enclose
set_option maxRecDepth 60000
set_option maxHeartbeats 4000000000

theorem tail_1216_1217 : Complete tail 1216 1217 :=
  of_batch [37154283306350647295640503772335898420377233589841] (by decide +kernel)

theorem tail_1217_1218 : Complete tail 1217 1218 :=
  of_batch [39757664099095614760980900828133170900082813317089] (by decide +kernel)

theorem tail_1218_1219 : Complete tail 1218 1219 :=
  of_batch [37191872136787383671416603745434723070374543472306] (by decide +kernel)

theorem tail_1219_1220 : Complete tail 1219 1220 :=
  of_batch [39781376467302064768018900752698872430075269887242] (by decide +kernel)

theorem tail_1220_1221 : Complete tail 1220 1221 :=
  of_batch [37266243438726373856273903691713356640369171335663] (by decide +kernel)

theorem tail_1221_1222 : Complete tail 1221 1222 :=
  of_batch [39795927759283445368256700702433389560070243338955] (by decide +kernel)

theorem tail_1222_1223 : Complete tail 1222 1223 :=
  of_batch [37339541379923562582940303638098322440363809832243] (by decide +kernel)

theorem tail_1223_1224 : Complete tail 1223 1224 :=
  of_batch [39815870186194641270106600627068030640062706803063] (by decide +kernel)

theorem tail_1224_1225 : Complete tail 1224 1225 :=
  of_batch [37375788500238459185430003611330067970361133006796] (by decide +kernel)

theorem tail_1225_1226 : Complete tail 1225 1226 :=
  of_batch [39833552197125915497284200551738272480055173827247] (by decide +kernel)

theorem tail_1226_1227 : Complete tail 1226 1227 :=
  of_batch [37447480338909711648724703557870873260355787087325] (by decide +kernel)

theorem tail_1227_1228 : Complete tail 1227 1228 :=
  of_batch [39844084918585831523745700501536085680050153608567] (by decide +kernel)

theorem tail_1228_1229 : Complete tail 1228 1229 :=
  of_batch [37482925569497764363835603531179452900353117945289] (by decide +kernel)

theorem tail_1229_1230 : Complete tail 1229 1230 :=
  of_batch [39858001735687272855602900426256102720042625610271] (by decide +kernel)

theorem tail_1230_1231 : Complete tail 1230 1231 :=
  of_batch [37553015915807192341790803477871776450347787177644] (by decide +kernel)

theorem tail_1231_1232 : Complete tail 1231 1232 :=
  of_batch [39866025111158550022702400376083127510037608312750] (by decide +kernel)

theorem tail_1232_1233 : Complete tail 1232 1233 :=
  of_batch [37587661529483617467396803451255048610345125504860] (by decide +kernel)

theorem tail_1233_1234 : Complete tail 1233 1234 :=
  of_batch [39876178925423156231866500300841017030030084101702] (by decide +kernel)

theorem tail_1234_1235 : Complete tail 1234 1235 :=
  of_batch [37656154865112308039171403398094644520339809464451] (by decide +kernel)

theorem tail_1235_1236 : Complete tail 1235 1236 :=
  of_batch [39881694217367088118711700250689333380025068933337] (by decide +kernel)

theorem tail_1236_1237 : Complete tail 1236 1237 :=
  of_batch [37723585954312424734821203345030099100334503009909] (by decide +kernel)

theorem tail_1237_1238 : Complete tail 1237 1238 :=
  of_batch [39888086625746773441163700175473234480017547323447] (by decide +kernel)

theorem tail_1238_1239 : Complete tail 1238 1239 :=
  of_batch [37756903751311893233825203318533199470331853319946] (by decide +kernel)

theorem tail_1239_1240 : Complete tail 1239 1240 :=
  of_batch [39891094701248044992449400125334945820012533494581] (by decide +kernel)

theorem tail_1240_1241 : Complete tail 1240 1241 :=
  of_batch [37822745019728498554653003265609009680326560900967] (by decide +kernel)

theorem tail_1241_1242 : Complete tail 1241 1242 :=
  of_batch [39893726708424176240211100050133026210005013302620] (by decide +kernel)

theorem tail_1242_1243 : Complete tail 1242 1243 :=
  of_batch [37855268952183786756263903239181268600323918126859] (by decide +kernel)

theorem tail_1243_1244 : Complete tail 1243 1244 :=
  of_batch [39894228040143255256158100000000250720000000025071] (by decide +kernel)

theorem tail_1244_1245 : Complete tail 1244 1245 :=
  of_batch [37919524549418219244218703186393375880318639337587] (by decide +kernel)

theorem tail_1245_1246 : Complete tail 1245 1246 :=
  of_batch [39893100059625728182891700075199306270007519930626] (by decide +kernel)

theorem tail_1246_1247 : Complete tail 1246 1247 :=
  of_batch [37951256661827336061471803160032780580316003278057] (by decide +kernel)

theorem tail_1247_1248 : Complete tail 1247 1248 :=
  of_batch [39891094726320232104685600125334444350012533444434] (by decide +kernel)

theorem tail_1248_1249 : Complete tail 1248 1249 :=
  of_batch [38013930616736471405927503107377191770310737719176] (by decide +kernel)

theorem tail_1249_1250 : Complete tail 1249 1250 :=
  of_batch [39889716039240183690554400150403116050015040311604] (by decide +kernel)

theorem tail_1250_1251 : Complete tail 1250 1251 :=
  of_batch [38075552322928697649968603054807618310305480761830] (by decide +kernel)

theorem tail_1251_1252 : Complete tail 1251 1252 :=
  of_batch [39881694267514581729969500250688831800025068883179] (by decide +kernel)

theorem tail_1216_1252 : Complete tail 1216 1252 :=
  (Complete.join (Complete.join (Complete.join (Complete.join (Complete.join tail_1216_1217 tail_1217_1218) (Complete.join tail_1218_1219 tail_1219_1220)) (Complete.join (Complete.join tail_1220_1221 tail_1221_1222) (Complete.join tail_1222_1223 (Complete.join tail_1223_1224 tail_1224_1225)))) (Complete.join (Complete.join (Complete.join tail_1225_1226 tail_1226_1227) (Complete.join tail_1227_1228 tail_1228_1229)) (Complete.join (Complete.join tail_1229_1230 tail_1230_1231) (Complete.join tail_1231_1232 (Complete.join tail_1232_1233 tail_1233_1234))))) (Complete.join (Complete.join (Complete.join (Complete.join tail_1234_1235 tail_1235_1236) (Complete.join tail_1236_1237 tail_1237_1238)) (Complete.join (Complete.join tail_1238_1239 tail_1239_1240) (Complete.join tail_1240_1241 (Complete.join tail_1241_1242 tail_1242_1243)))) (Complete.join (Complete.join (Complete.join tail_1243_1244 tail_1244_1245) (Complete.join tail_1245_1246 tail_1246_1247)) (Complete.join (Complete.join tail_1247_1248 tail_1248_1249) (Complete.join tail_1249_1250 (Complete.join tail_1250_1251 tail_1251_1252))))))

end Subthree.Regular.Enclose
