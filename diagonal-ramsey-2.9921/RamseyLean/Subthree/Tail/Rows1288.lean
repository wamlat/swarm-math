import Subthree.PriceTail

/-! Certified tail tests on the half-open index interval [1288,1324). -/
namespace Subthree.Regular.Enclose
set_option maxRecDepth 60000
set_option maxHeartbeats 4000000000

theorem tail_1288_1289 : Complete tail 1288 1289 :=
  of_batch [38733523522367899752479002430069415880243006941587] (by decide +kernel)

theorem tail_1289_1290 : Complete tail 1289 1290 :=
  of_batch [39554850302593881954777301307159428340130715942833] (by decide +kernel)

theorem tail_1290_1291 : Complete tail 1290 1291 :=
  of_batch [38757695156300289413849902404260053360240426005335] (by decide +kernel)

theorem tail_1291_1292 : Complete tail 1291 1292 :=
  of_batch [39514497477401595641541701383041826500138304182649] (by decide +kernel)

theorem tail_1292_1293 : Complete tail 1292 1293 :=
  of_batch [38781608776784346244670802378466696280237846669627] (by decide +kernel)

theorem tail_1293_1294 : Complete tail 1293 1294 :=
  of_batch [39486330378300725590319201433674101280143367410127] (by decide +kernel)

theorem tail_1294_1295 : Complete tail 1294 1295 :=
  of_batch [38805264542935888447356102352689153390235268915338] (by decide +kernel)

theorem tail_1295_1296 : Complete tail 1295 1296 :=
  of_batch [39457150268147255486265801484343157060148434315705] (by decide +kernel)

theorem tail_1296_1297 : Complete tail 1296 1297 :=
  of_batch [38828662611936011701927702326927234240232692723423] (by decide +kernel)

theorem tail_1297_1298 : Complete tail 1297 1298 :=
  of_batch [39442180100869147934896601509691901390150969190138] (by decide +kernel)

theorem tail_1298_1299 : Complete tail 1298 1299 :=
  of_batch [38851803139066029638054902301180749140230118074913] (by decide +kernel)

theorem tail_1299_1300 : Complete tail 1299 1300 :=
  of_batch [39411479060953771207072201560418673830156041867382] (by decide +kernel)

theorem tail_1300_1301 : Complete tail 1300 1301 :=
  of_batch [38874686277731903092688602275449509130227544950912] (by decide +kernel)

theorem tail_1301_1302 : Complete tail 1301 1302 :=
  of_batch [39379763086023715054827601611185631120161118563111] (by decide +kernel)

theorem tail_1302_1303 : Complete tail 1302 1303 :=
  of_batch [38897312179443804436471502249733326000224973332599] (by decide +kernel)

theorem tail_1303_1304 : Complete tail 1303 1304 :=
  of_batch [39347031358648656871742701661994147510166199414750] (by decide +kernel)

theorem tail_1304_1305 : Complete tail 1304 1305 :=
  of_batch [38919680993814721182104402224032012290222403201228] (by decide +kernel)

theorem tail_1305_1306 : Complete tail 1305 1306 :=
  of_batch [39330284324822191397469701687414421900168741442189] (by decide +kernel)

theorem tail_1306_1307 : Complete tail 1306 1307 :=
  of_batch [38985246381268944307276702147015423460214701542345] (by decide +kernel)

theorem tail_1307_1308 : Complete tail 1307 1308 :=
  of_batch [39313283033851015082272401712845604900171284560489] (by decide +kernel)

theorem tail_1308_1309 : Complete tail 1308 1309 :=
  of_batch [39006588305323060847892102121371726760212137172675] (by decide +kernel)

theorem tail_1309_1310 : Complete tail 1309 1310 :=
  of_batch [39260752509810481707243401789206347960178920634795] (by decide +kernel)

theorem tail_1310_1311 : Complete tail 1310 1311 :=
  of_batch [39006588305323060847892102121371726760212137172675] (by decide +kernel)

theorem tail_1311_1312 : Complete tail 1311 1312 :=
  of_batch [39242733073268376128006001814682910410181468291040] (by decide +kernel)

theorem tail_1312_1313 : Complete tail 1312 1313 :=
  of_batch [39048503190640809877528802070125977710207012597770] (by decide +kernel)

theorem tail_1313_1314 : Complete tail 1313 1314 :=
  of_batch [39205929608261617289492601865671563260186567156325] (by decide +kernel)

theorem tail_1314_1315 : Complete tail 1314 1315 :=
  of_batch [39048503190640809877528802070125977710207012597770] (by decide +kernel)

theorem tail_1315_1316 : Complete tail 1315 1316 :=
  of_batch [39187145340596908179158301891184007500189118400749] (by decide +kernel)

theorem tail_1316_1317 : Complete tail 1316 1317 :=
  of_batch [39069076427081198037569202044523559370204452355936] (by decide +kernel)

theorem tail_1317_1318 : Complete tail 1317 1318 :=
  of_batch [39148811123609454047082401942246020510194224602050] (by decide +kernel)

theorem tail_1318_1319 : Complete tail 1318 1319 :=
  of_batch [39027673862277374709008302095741972620209574197261] (by decide +kernel)

theorem tail_1319_1320 : Complete tail 1319 1320 :=
  of_batch [39109455161842175320699901993358724870199335872486] (by decide +kernel)

theorem tail_1320_1321 : Complete tail 1320 1321 :=
  of_batch [39027673862277374709008302095741972620209574197261] (by decide +kernel)

theorem tail_1321_1322 : Complete tail 1321 1322 :=
  of_batch [39109455161842175320699901993358724870199335872486] (by decide +kernel)

theorem tail_1322_1323 : Complete tail 1322 1323 :=
  of_batch [39048503190640809877528802070125977710207012597770] (by decide +kernel)

theorem tail_1323_1324 : Complete tail 1323 1324 :=
  of_batch [39048503190640809877528802070125977710207012597770] (by decide +kernel)

theorem tail_1288_1324 : Complete tail 1288 1324 :=
  (Complete.join (Complete.join (Complete.join (Complete.join (Complete.join tail_1288_1289 tail_1289_1290) (Complete.join tail_1290_1291 tail_1291_1292)) (Complete.join (Complete.join tail_1292_1293 tail_1293_1294) (Complete.join tail_1294_1295 (Complete.join tail_1295_1296 tail_1296_1297)))) (Complete.join (Complete.join (Complete.join tail_1297_1298 tail_1298_1299) (Complete.join tail_1299_1300 tail_1300_1301)) (Complete.join (Complete.join tail_1301_1302 tail_1302_1303) (Complete.join tail_1303_1304 (Complete.join tail_1304_1305 tail_1305_1306))))) (Complete.join (Complete.join (Complete.join (Complete.join tail_1306_1307 tail_1307_1308) (Complete.join tail_1308_1309 tail_1309_1310)) (Complete.join (Complete.join tail_1310_1311 tail_1311_1312) (Complete.join tail_1312_1313 (Complete.join tail_1313_1314 tail_1314_1315)))) (Complete.join (Complete.join (Complete.join tail_1315_1316 tail_1316_1317) (Complete.join tail_1317_1318 tail_1318_1319)) (Complete.join (Complete.join tail_1319_1320 tail_1320_1321) (Complete.join tail_1321_1322 (Complete.join tail_1322_1323 tail_1323_1324))))))

end Subthree.Regular.Enclose
