import Subthree.PriceTail

/-! Certified tail tests on the half-open index interval [715,745). -/
namespace Subthree.Regular.Enclose
set_option maxRecDepth 60000
set_option maxHeartbeats 4000000000

theorem tail_0715_0716 : Complete tail 715 716 :=
  of_batch [0] (by decide +kernel)

theorem tail_0716_0717 : Complete tail 716 717 :=
  of_batch [33893099992881536571376505709994731130570999473112] (by decide +kernel)

theorem tail_0717_0718 : Complete tail 717 718 :=
  of_batch [33835852439888847563950205739524185690573952418568] (by decide +kernel)

theorem tail_0718_0719 : Complete tail 718 719 :=
  of_batch [33778309342044138762968005769103773340576910377333] (by decide +kernel)

theorem tail_0719_0720 : Complete tail 719 720 :=
  of_batch [33720470195880957303717105798733924280579873392427] (by decide +kernel)

theorem tail_0720_0723 : Complete tail 720 723 :=
  of_batch [0,
    0,
    0] (by decide +kernel)

theorem tail_0723_0724 : Complete tail 723 724 :=
  of_batch [33486142906172856676652505917768905920591776890591] (by decide +kernel)

theorem tail_0724_0725 : Complete tail 724 725 :=
  of_batch [33426815813476176225384305947658468020594765846801] (by decide +kernel)

theorem tail_0725_0726 : Complete tail 725 726 :=
  of_batch [33367189559379346299425105977601260430597760126042] (by decide +kernel)

theorem tail_0726_0727 : Complete tail 726 727 :=
  of_batch [33307263609295532426742406007597742500600759774249] (by decide +kernel)

theorem tail_0727_0728 : Complete tail 727 728 :=
  of_batch [33247037424021661161520206037648377990603764837798] (by decide +kernel)

theorem tail_0728_0729 : Complete tail 728 729 :=
  of_batch [33186510459663056180566806067753635150606775363514] (by decide +kernel)

theorem tail_0729_0730 : Complete tail 729 730 :=
  of_batch [33125682167660154443339206097913986750609791398674] (by decide +kernel)

theorem tail_0730_0731 : Complete tail 730 731 :=
  of_batch [33064551994696709385365306128129910170612812991016] (by decide +kernel)

theorem tail_0731_0732 : Complete tail 731 732 :=
  of_batch [33003119382629202279370406158401887480615840188747] (by decide +kernel)

theorem tail_0732_0733 : Complete tail 732 733 :=
  of_batch [32941383768478779217845306188730405490618873040548] (by decide +kernel)

theorem tail_0733_0734 : Complete tail 733 734 :=
  of_batch [32879344584405318030267606219115955810621911595580] (by decide +kernel)

theorem tail_0734_0735 : Complete tail 734 735 :=
  of_batch [32817001257601751937494206249559034950624955903494] (by decide +kernel)

theorem tail_0735_0736 : Complete tail 735 736 :=
  of_batch [0] (by decide +kernel)

theorem tail_0736_0737 : Complete tail 736 737 :=
  of_batch [32691399859588364322250206310619790600631061979059] (by decide +kernel)

theorem tail_0737_0738 : Complete tail 737 738 :=
  of_batch [0] (by decide +kernel)

theorem tail_0738_0739 : Complete tail 738 739 :=
  of_batch [32564574891333472076524206371916745050637191674504] (by decide +kernel)

theorem tail_0739_0740 : Complete tail 739 740 :=
  of_batch [32500702082437124165743406402655092150640265509214] (by decide +kernel)

theorem tail_0740_0741 : Complete tail 740 741 :=
  of_batch [32436521587451532299923006433454053930643345405392] (by decide +kernel)

theorem tail_0741_0742 : Complete tail 741 742 :=
  of_batch [32372032797534799015995806464314163250646431416324] (by decide +kernel)

theorem tail_0742_0745 : Complete tail 742 745 :=
  of_batch [0,
    0,
    0] (by decide +kernel)

theorem tail_0715_0745 : Complete tail 715 745 :=
  (Complete.join (Complete.join (Complete.join (Complete.join tail_0715_0716 (Complete.join tail_0716_0717 tail_0717_0718)) (Complete.join tail_0718_0719 (Complete.join tail_0719_0720 tail_0720_0723))) (Complete.join (Complete.join tail_0723_0724 (Complete.join tail_0724_0725 tail_0725_0726)) (Complete.join (Complete.join tail_0726_0727 tail_0727_0728) (Complete.join tail_0728_0729 tail_0729_0730)))) (Complete.join (Complete.join (Complete.join tail_0730_0731 (Complete.join tail_0731_0732 tail_0732_0733)) (Complete.join tail_0733_0734 (Complete.join tail_0734_0735 tail_0735_0736))) (Complete.join (Complete.join tail_0736_0737 (Complete.join tail_0737_0738 tail_0738_0739)) (Complete.join (Complete.join tail_0739_0740 tail_0740_0741) (Complete.join tail_0741_0742 tail_0742_0745)))))

end Subthree.Regular.Enclose
