import Subthree.PriceTail

/-! Certified tail tests on the half-open index interval [295,325). -/
namespace Subthree.Regular.Enclose
set_option maxRecDepth 60000
set_option maxHeartbeats 4000000000

theorem tail_0295_0296 : Complete tail 295 296 :=
  of_batch [34503456900100487003749605388360302790538836030278] (by decide +kernel)

theorem tail_0296_0297 : Complete tail 296 297 :=
  of_batch [34557195665389291538670805359400266480535940026647] (by decide +kernel)

theorem tail_0297_0298 : Complete tail 297 298 :=
  of_batch [34610645055034232723759105330485109030533048510902] (by decide +kernel)

theorem tail_0298_0299 : Complete tail 298 299 :=
  of_batch [34663805515899883283132105301614450560530161445055] (by decide +kernel)

theorem tail_0299_0300 : Complete tail 299 300 :=
  of_batch [34716677491111898248960205272787914400527278791439] (by decide +kernel)

theorem tail_0300_0301 : Complete tail 300 301 :=
  of_batch [34769261420008119929086805244005127090524400512708] (by decide +kernel)

theorem tail_0301_0302 : Complete tail 301 302 :=
  of_batch [34821557738255861713217105215265718290521526571828] (by decide +kernel)

theorem tail_0302_0303 : Complete tail 302 303 :=
  of_batch [34873566877750913407998205186569320810518656932080] (by decide +kernel)

theorem tail_0303_0304 : Complete tail 303 304 :=
  of_batch [34925289266826750073872505157915570470515791557046] (by decide +kernel)

theorem tail_0304_0305 : Complete tail 304 305 :=
  of_batch [34976725330119324031026205129304106150512930410614] (by decide +kernel)

theorem tail_0305_0306 : Complete tail 305 306 :=
  of_batch [35027875488704620061297705100734569690510073456968] (by decide +kernel)

theorem tail_0306_0307 : Complete tail 306 307 :=
  of_batch [35078740160091966037208205072206605870507220660586] (by decide +kernel)

theorem tail_0307_0308 : Complete tail 307 308 :=
  of_batch [35129319758218927605213405043719862390504371986238] (by decide +kernel)

theorem tail_0308_0309 : Complete tail 308 309 :=
  of_batch [35179614693571256531457305015273989780501527398977] (by decide +kernel)

theorem tail_0309_0310 : Complete tail 309 310 :=
  of_batch [35229625373090380926582404986868641430498686864142] (by decide +kernel)

theorem tail_0310_0311 : Complete tail 310 311 :=
  of_batch [0] (by decide +kernel)

theorem tail_0311_0312 : Complete tail 311 312 :=
  of_batch [35328795575363244262405504930178144850493017814484] (by decide +kernel)

theorem tail_0312_0313 : Complete tail 312 313 :=
  of_batch [0] (by decide +kernel)

theorem tail_0313_0314 : Complete tail 313 314 :=
  of_batch [35426833552256287148412404873645654700487364565469] (by decide +kernel)

theorem tail_0314_0315 : Complete tail 314 315 :=
  of_batch [35475428937423503841684404845437824420484543782441] (by decide +kernel)

theorem tail_0315_0316 : Complete tail 315 316 :=
  of_batch [0] (by decide +kernel)

theorem tail_0316_0317 : Complete tail 316 317 :=
  of_batch [35571774434589295571152904789137341130478913734112] (by decide +kernel)

theorem tail_0317_0318 : Complete tail 317 318 :=
  of_batch [35619525310066201742616604761044034900476104403489] (by decide +kernel)

theorem tail_0318_0319 : Complete tail 318 319 :=
  of_batch [35666995440375448261238404732988254330473298825432] (by decide +kernel)

theorem tail_0319_0320 : Complete tail 319 320 :=
  of_batch [35714185199179185387849304704969679050470496967904] (by decide +kernel)

theorem tail_0320_0321 : Complete tail 320 321 :=
  of_batch [35761094956915194879433904676987991150467698799114] (by decide +kernel)

theorem tail_0321_0322 : Complete tail 321 322 :=
  of_batch [35807725080902085373445904649042875100464904287509] (by decide +kernel)

theorem tail_0322_0323 : Complete tail 322 323 :=
  of_batch [35854075935276994149476304621134017770462113401776] (by decide +kernel)

theorem tail_0323_0324 : Complete tail 323 324 :=
  of_batch [35900147881084555614529404593261108360459326110835] (by decide +kernel)

theorem tail_0324_0325 : Complete tail 324 325 :=
  of_batch [35945941276249577344845104565423838400456542383839] (by decide +kernel)

theorem tail_0295_0325 : Complete tail 295 325 :=
  (Complete.join (Complete.join (Complete.join (Complete.join tail_0295_0296 (Complete.join tail_0296_0297 tail_0297_0298)) (Complete.join (Complete.join tail_0298_0299 tail_0299_0300) (Complete.join tail_0300_0301 tail_0301_0302))) (Complete.join (Complete.join (Complete.join tail_0302_0303 tail_0303_0304) (Complete.join tail_0304_0305 tail_0305_0306)) (Complete.join (Complete.join tail_0306_0307 tail_0307_0308) (Complete.join tail_0308_0309 tail_0309_0310)))) (Complete.join (Complete.join (Complete.join tail_0310_0311 (Complete.join tail_0311_0312 tail_0312_0313)) (Complete.join (Complete.join tail_0313_0314 tail_0314_0315) (Complete.join tail_0315_0316 tail_0316_0317))) (Complete.join (Complete.join (Complete.join tail_0317_0318 tail_0318_0319) (Complete.join tail_0319_0320 tail_0320_0321)) (Complete.join (Complete.join tail_0321_0322 tail_0322_0323) (Complete.join tail_0323_0324 tail_0324_0325)))))

end Subthree.Regular.Enclose
