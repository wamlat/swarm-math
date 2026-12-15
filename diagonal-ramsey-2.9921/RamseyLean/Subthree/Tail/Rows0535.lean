import Subthree.PriceTail

/-! Certified tail tests on the half-open index interval [535,565). -/
namespace Subthree.Regular.Enclose
set_option maxRecDepth 60000
set_option maxHeartbeats 4000000000

theorem tail_0535_0536 : Complete tail 535 536 :=
  of_batch [39740598404948572157548000878448378960087844837895] (by decide +kernel)

theorem tail_0536_0537 : Complete tail 536 537 :=
  of_batch [39731688095897820051262500903614371300090361437129] (by decide +kernel)

theorem tail_0537_0538 : Complete tail 537 538 :=
  of_batch [39722526098440164676424300928786087780092878608777] (by decide +kernel)

theorem tail_0538_0539 : Complete tail 538 539 :=
  of_batch [39713112354523793710561000953963690570095396369056] (by decide +kernel)

theorem tail_0539_0540 : Complete tail 539 540 :=
  of_batch [39703446804467312572892200979147342120097914734211] (by decide +kernel)

theorem tail_0540_0541 : Complete tail 540 541 :=
  of_batch [39693529386975173045414001004337205120100433720511] (by decide +kernel)

theorem tail_0541_0542 : Complete tail 541 542 :=
  of_batch [39683360039115005953381901029533442560102953344255] (by decide +kernel)

theorem tail_0542_0543 : Complete tail 542 543 :=
  of_batch [39672938696333620056773001054736217690105473621768] (by decide +kernel)

theorem tail_0543_0544 : Complete tail 543 544 :=
  of_batch [39662265292424362641443701079945694100107994569409] (by decide +kernel)

theorem tail_0544_0545 : Complete tail 544 545 :=
  of_batch [39651339759564620477804901105162035630110516203562] (by decide +kernel)

theorem tail_0545_0546 : Complete tail 545 546 :=
  of_batch [39640162028282873827059301130385406450113038540644] (by decide +kernel)

theorem tail_0546_0547 : Complete tail 546 547 :=
  of_batch [39628732027458038994680301155615971060115561597105] (by decide +kernel)

theorem tail_0547_0548 : Complete tail 547 548 :=
  of_batch [39617049684333243245172401180853894260118085389425] (by decide +kernel)

theorem tail_0548_0549 : Complete tail 548 549 :=
  of_batch [39605114924493559480015501206099341200120609934119] (by decide +kernel)

theorem tail_0549_0550 : Complete tail 549 550 :=
  of_batch [39592927671880186378570201231352477350123135247734] (by decide +kernel)

theorem tail_0550_0551 : Complete tail 550 551 :=
  of_batch [39580487848762042005149201256613468560125661346855] (by decide +kernel)

theorem tail_0551_0552 : Complete tail 551 552 :=
  of_batch [39567795375770157064243601281882480990128188248098] (by decide +kernel)

theorem tail_0552_0553 : Complete tail 552 553 :=
  of_batch [39554850171853882180915501307159681200130715968119] (by decide +kernel)

theorem tail_0553_0554 : Complete tail 553 554 :=
  of_batch [39541652154295420488774801332445236120133244523611] (by decide +kernel)

theorem tail_0554_0555 : Complete tail 554 555 :=
  of_batch [39528201238721178341575801357739313030135773931302] (by decide +kernel)

theorem tail_0555_0556 : Complete tail 555 556 :=
  of_batch [39514497339070989989069901383042079620138304207961] (by decide +kernel)

theorem tail_0556_0557 : Complete tail 556 557 :=
  of_batch [39500540367603170509440401408353703980140835370397] (by decide +kernel)

theorem tail_0557_0558 : Complete tail 557 558 :=
  of_batch [39486330234906242675217901433674354580143367435457] (by decide +kernel)

theorem tail_0558_0559 : Complete tail 558 559 :=
  of_batch [39471866849866193172955801459004200330145900420032] (by decide +kernel)

theorem tail_0559_0560 : Complete tail 559 560 :=
  of_batch [39457150119683344105693101484343410550148434341054] (by decide +kernel)

theorem tail_0560_0561 : Complete tail 560 561 :=
  of_batch [39442179949873555537690001509692154970150969215496] (by decide +kernel)

theorem tail_0561_0562 : Complete tail 561 562 :=
  of_batch [39426956244233548633143201535050603790153505060378] (by decide +kernel)

theorem tail_0562_0563 : Complete tail 562 563 :=
  of_batch [39411478904876949440809201560418927620156041892761] (by decide +kernel)

theorem tail_0563_0564 : Complete tail 563 564 :=
  of_batch [39395747832199320914885301585797297540158579729753] (by decide +kernel)

theorem tail_0564_0565 : Complete tail 564 565 :=
  of_batch [39379762924871852053841801611185885110161118588510] (by decide +kernel)

theorem tail_0535_0565 : Complete tail 535 565 :=
  (Complete.join (Complete.join (Complete.join (Complete.join tail_0535_0536 (Complete.join tail_0536_0537 tail_0537_0538)) (Complete.join (Complete.join tail_0538_0539 tail_0539_0540) (Complete.join tail_0540_0541 tail_0541_0542))) (Complete.join (Complete.join (Complete.join tail_0542_0543 tail_0543_0544) (Complete.join tail_0544_0545 tail_0545_0546)) (Complete.join (Complete.join tail_0546_0547 tail_0547_0548) (Complete.join tail_0548_0549 tail_0549_0550)))) (Complete.join (Complete.join (Complete.join tail_0550_0551 (Complete.join tail_0551_0552 tail_0552_0553)) (Complete.join (Complete.join tail_0553_0554 tail_0554_0555) (Complete.join tail_0555_0556 tail_0556_0557))) (Complete.join (Complete.join (Complete.join tail_0557_0558 tail_0558_0559) (Complete.join tail_0559_0560 tail_0560_0561)) (Complete.join (Complete.join tail_0561_0562 tail_0562_0563) (Complete.join tail_0563_0564 tail_0564_0565)))))

end Subthree.Regular.Enclose
