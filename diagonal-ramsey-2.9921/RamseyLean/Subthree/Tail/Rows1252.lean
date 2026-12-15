import Subthree.PriceTail

/-! Certified tail tests on the half-open index interval [1252,1288). -/
namespace Subthree.Regular.Enclose
set_option maxRecDepth 60000
set_option maxHeartbeats 4000000000

theorem tail_1252_1253 : Complete tail 1252 1253 :=
  of_batch [38105969116281438079991003028554546440302855454643] (by decide +kernel)

theorem tail_1253_1254 : Complete tail 1253 1254 :=
  of_batch [39876178985602997655189800300840515380030084051537] (by decide +kernel)

theorem tail_1254_1255 : Complete tail 1254 1255 :=
  of_batch [38136123483380949909504503002322331540300232233153] (by decide +kernel)

theorem tail_1255_1256 : Complete tail 1255 1256 :=
  of_batch [39866025186390071251095800376082625730037608262572] (by decide +kernel)

theorem tail_1256_1257 : Complete tail 1256 1257 :=
  of_batch [38166015631728903818634802976110760270297611076026] (by decide +kernel)

theorem tail_1257_1258 : Complete tail 1257 1258 :=
  of_batch [39858001820956910796740600426255600830042625560082] (by decide +kernel)

theorem tail_1258_1259 : Complete tail 1258 1259 :=
  of_batch [38225014091533854584834702923748700610292374870060] (by decide +kernel)

theorem tail_1259_1260 : Complete tail 1259 1260 :=
  of_batch [39848974890807611699543200476439308550047643930854] (by decide +kernel)

theorem tail_1260_1261 : Complete tail 1260 1261 :=
  of_batch [38254120807403492689441402897597790830289759779082] (by decide +kernel)

theorem tail_1261_1262 : Complete tail 1261 1262 :=
  of_batch [39838944168605332005285500526635017880052663501787] (by decide +kernel)

theorem tail_1262_1263 : Complete tail 1262 1263 :=
  of_batch [38282966113348005006705602871466681890287146668188] (by decide +kernel)

theorem tail_1263_1264 : Complete tail 1263 1264 :=
  of_batch [39822015415373622458101800601953866130060195386612] (by decide +kernel)

theorem tail_1264_1265 : Complete tail 1264 1265 :=
  of_batch [38339873281280412823444002819263035000281926303499] (by decide +kernel)

theorem tail_1265_1266 : Complete tail 1265 1266 :=
  of_batch [39809474051625852875996900652185145850065218514584] (by decide +kernel)

theorem tail_1266_1267 : Complete tail 1266 1267 :=
  of_batch [38367935530982119678073902793190083790279319008378] (by decide +kernel)

theorem tail_1267_1268 : Complete tail 1267 1268 :=
  of_batch [39795927899799708960915800702432886890070243288688] (by decide +kernel)

theorem tail_1268_1269 : Complete tail 1268 1269 :=
  of_batch [38395737146210447312805602767136106870276713610686] (by decide +kernel)

theorem tail_1269_1270 : Complete tail 1269 1270 :=
  of_batch [39781376617872387629506700752698369580075269836957] (by decide +kernel)

theorem tail_1270_1271 : Complete tail 1270 1271 :=
  of_batch [38450559226092435373743002715084260060271508426005] (by decide +kernel)

theorem tail_1271_1272 : Complete tail 1271 1272 :=
  of_batch [39757664264755893142476200828132667750082813266774] (by decide +kernel)

theorem tail_1272_1273 : Complete tail 1272 1273 :=
  of_batch [38477580062097352236155702689085984600268908598459] (by decide +kernel)

theorem tail_1273_1274 : Complete tail 1273 1274 :=
  of_batch [39740598492810209365946500878448127280087844812727] (by decide +kernel)

theorem tail_1274_1275 : Complete tail 1274 1275 :=
  of_batch [38504341006334025599206602663105872280266310587227] (by decide +kernel)

theorem tail_1275_1276 : Complete tail 1275 1276 :=
  of_batch [39722526191338563353649000928785835980092878583597] (by decide +kernel)

theorem tail_1276_1277 : Complete tail 1276 1277 :=
  of_batch [38583066284684413771731302585272513940258527251393] (by decide +kernel)

theorem tail_1277_1278 : Complete tail 1277 1278 :=
  of_batch [39703446902402521191740000979147090200097914709019] (by decide +kernel)

theorem tail_1278_1279 : Complete tail 1278 1279 :=
  of_batch [38608789448162451700059602559363058380255936305837] (by decide +kernel)

theorem tail_1279_1280 : Complete tail 1279 1280 :=
  of_batch [39672938801827739491069301054735965580105473596557] (by decide +kernel)

theorem tail_1280_1281 : Complete tail 1280 1281 :=
  of_batch [38608789448162451700059602559363058380255936305837] (by decide +kernel)

theorem tail_1281_1282 : Complete tail 1281 1282 :=
  of_batch [39651339870103472421845401105161783380110516178337] (by decide +kernel)

theorem tail_1282_1283 : Complete tail 1282 1283 :=
  of_batch [38634253603092187815296702533470772470253347077246] (by decide +kernel)

theorem tail_1283_1284 : Complete tail 1283 1284 :=
  of_batch [39628732143041530385705801155615718670115561571866] (by decide +kernel)

theorem tail_1284_1285 : Complete tail 1284 1285 :=
  of_batch [38684405568222473815044702481736926040248173692603] (by decide +kernel)

theorem tail_1285_1286 : Complete tail 1285 1286 :=
  of_batch [39605115045130881005804801206099088650120609908864] (by decide +kernel)

theorem tail_1286_1287 : Complete tail 1286 1287 :=
  of_batch [38709093713985604290876302455894975840245589497583] (by decide +kernel)

theorem tail_1287_1288 : Complete tail 1287 1288 :=
  of_batch [39580487974448373974844301256613215860125661321585] (by decide +kernel)

theorem tail_1252_1288 : Complete tail 1252 1288 :=
  (Complete.join (Complete.join (Complete.join (Complete.join (Complete.join tail_1252_1253 tail_1253_1254) (Complete.join tail_1254_1255 tail_1255_1256)) (Complete.join (Complete.join tail_1256_1257 tail_1257_1258) (Complete.join tail_1258_1259 (Complete.join tail_1259_1260 tail_1260_1261)))) (Complete.join (Complete.join (Complete.join tail_1261_1262 tail_1262_1263) (Complete.join tail_1263_1264 tail_1264_1265)) (Complete.join (Complete.join tail_1265_1266 tail_1266_1267) (Complete.join tail_1267_1268 (Complete.join tail_1268_1269 tail_1269_1270))))) (Complete.join (Complete.join (Complete.join (Complete.join tail_1270_1271 tail_1271_1272) (Complete.join tail_1272_1273 tail_1273_1274)) (Complete.join (Complete.join tail_1274_1275 tail_1275_1276) (Complete.join tail_1276_1277 (Complete.join tail_1277_1278 tail_1278_1279)))) (Complete.join (Complete.join (Complete.join tail_1279_1280 tail_1280_1281) (Complete.join tail_1281_1282 tail_1282_1283)) (Complete.join (Complete.join tail_1283_1284 tail_1284_1285) (Complete.join tail_1285_1286 (Complete.join tail_1286_1287 tail_1287_1288))))))

end Subthree.Regular.Enclose
