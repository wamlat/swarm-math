import Subthree.PriceTail

/-! Certified tail tests on the half-open index interval [565,595). -/
namespace Subthree.Regular.Enclose
set_option maxRecDepth 60000
set_option maxHeartbeats 4000000000

theorem tail_0565_0566 : Complete tail 565 566 :=
  of_batch [39363524079860682315585701636584862340163658486233] (by decide +kernel)

theorem tail_0566_0567 : Complete tail 566 567 :=
  of_batch [39347031192415734406153101661994401710166199440170] (by decide +kernel)

theorem tail_0567_0568 : Complete tail 567 568 :=
  of_batch [39330284156045560899280701687414676210168741467620] (by decide +kernel)

theorem tail_0568_0569 : Complete tail 568 569 :=
  of_batch [39313282862530721370706101712845859320171284585931] (by decide +kernel)

theorem tail_0569_0570 : Complete tail 569 570 :=
  of_batch [39296027201918297912342801738288125020173828812501] (by decide +kernel)

theorem tail_0570_0571 : Complete tail 570 571 :=
  of_batch [39278517062509367970571301763741647810176374164780] (by decide +kernel)

theorem tail_0571_0572 : Complete tail 571 572 :=
  of_batch [39260752330852810364330301789206602720178920660271] (by decide +kernel)

theorem tail_0572_0573 : Complete tail 572 573 :=
  of_batch [39242732891760371024562101814683165290181468316528] (by decide +kernel)

theorem tail_0573_0574 : Complete tail 573 574 :=
  of_batch [39224458628272843459118001840171511620184017151161] (by decide +kernel)

theorem tail_0574_0575 : Complete tail 574 575 :=
  of_batch [39205929421660405697633601865671818370186567181836] (by decide +kernel)

theorem tail_0575_0576 : Complete tail 575 576 :=
  of_batch [39187145151445681089364001891184262730189118426272] (by decide +kernel)

theorem tail_0576_0577 : Complete tail 576 577 :=
  of_batch [39168105695353953957558601916709022490191670902248] (by decide +kernel)

theorem tail_0577_0578 : Complete tail 577 578 :=
  of_batch [39148810929351078303334701942246275990194224627598] (by decide +kernel)

theorem tail_0578_0579 : Complete tail 578 579 :=
  of_batch [39129260727592379932639901967796202190196779620218] (by decide +kernel)

theorem tail_0579_0580 : Complete tail 579 580 :=
  of_batch [39109454962461576373997601993358980620199335898061] (by decide +kernel)

theorem tail_0580_0581 : Complete tail 580 581 :=
  of_batch [39089393504542064888217502018934791420201893479141] (by decide +kernel)

theorem tail_0581_0582 : Complete tail 581 582 :=
  of_batch [39069076222594408944693802044523815370204452381536] (by decide +kernel)

theorem tail_0582_0583 : Complete tail 582 583 :=
  of_batch [39048502983581123271006102070126233860207012623385] (by decide +kernel)

theorem tail_0583_0584 : Complete tail 583 584 :=
  of_batch [39027673652660993470911502095742228900209574222889] (by decide +kernel)

theorem tail_0584_0585 : Complete tail 584 585 :=
  of_batch [39006588093141976827262702121371983180212137198317] (by decide +kernel)

theorem tail_0585_0586 : Complete tail 585 586 :=
  of_batch [38985246166523272601576002147015680020214701568001] (by decide +kernel)

theorem tail_0586_0587 : Complete tail 586 587 :=
  of_batch [38963647732456143981433502172673503420217267350341] (by decide +kernel)

theorem tail_0587_0588 : Complete tail 587 588 :=
  of_batch [38941792648745229480386302198345638060219834563805] (by decide +kernel)

theorem tail_0588_0589 : Complete tail 588 589 :=
  of_batch [38919680771367720581831302224032269280222403226927] (by decide +kernel)

theorem tail_0589_0590 : Complete tail 589 590 :=
  of_batch [38897311954424230897462802249733583140224973358313] (by decide +kernel)

theorem tail_0590_0591 : Complete tail 590 591 :=
  of_batch [38874686050139882946693702275449766420227544976641] (by decide +kernel)

theorem tail_0591_0592 : Complete tail 591 592 :=
  of_batch [38851802908901730217647602301181006580230118100657] (by decide +kernel)

theorem tail_0592_0593 : Complete tail 592 593 :=
  of_batch [38828662379190606355425102326927491840232692749183] (by decide +kernel)

theorem tail_0593_0594 : Complete tail 593 594 :=
  of_batch [38805264307618567623905502352689411140235268941113] (by decide +kernel)

theorem tail_0594_0595 : Complete tail 594 595 :=
  of_batch [38781608538895401391236002378466954180237846695417] (by decide +kernel)

theorem tail_0565_0595 : Complete tail 565 595 :=
  (Complete.join (Complete.join (Complete.join (Complete.join tail_0565_0566 (Complete.join tail_0566_0567 tail_0567_0568)) (Complete.join (Complete.join tail_0568_0569 tail_0569_0570) (Complete.join tail_0570_0571 tail_0571_0572))) (Complete.join (Complete.join (Complete.join tail_0572_0573 tail_0573_0574) (Complete.join tail_0574_0575 tail_0575_0576)) (Complete.join (Complete.join tail_0576_0577 tail_0577_0578) (Complete.join tail_0578_0579 tail_0579_0580)))) (Complete.join (Complete.join (Complete.join tail_0580_0581 (Complete.join tail_0581_0582 tail_0582_0583)) (Complete.join (Complete.join tail_0583_0584 tail_0584_0585) (Complete.join tail_0585_0586 tail_0586_0587))) (Complete.join (Complete.join (Complete.join tail_0587_0588 tail_0588_0589) (Complete.join tail_0589_0590 tail_0590_0591)) (Complete.join (Complete.join tail_0591_0592 tail_0592_0593) (Complete.join tail_0593_0594 tail_0594_0595)))))

end Subthree.Regular.Enclose
