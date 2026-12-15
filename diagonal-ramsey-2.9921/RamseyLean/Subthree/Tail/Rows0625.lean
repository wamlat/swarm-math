import Subthree.PriceTail

/-! Certified tail tests on the half-open index interval [625,655). -/
namespace Subthree.Regular.Enclose
set_option maxRecDepth 60000
set_option maxHeartbeats 4000000000

theorem tail_0625_0626 : Complete tail 625 626 :=
  of_batch [37919524230714090733903703186393639650318639363964] (by decide +kernel)

theorem tail_0626_0627 : Complete tail 626 627 :=
  of_batch [37887528399105085222560503212776395460321277639545] (by decide +kernel)

theorem tail_0627_0628 : Complete tail 627 628 :=
  of_batch [37855268628197004553661903239181532820323918153281] (by decide +kernel)

theorem tail_0628_0629 : Complete tail 628 629 :=
  of_batch [37822744693094928569375103265609274130326560927412] (by decide +kernel)

theorem tail_0629_0630 : Complete tail 629 630 :=
  of_batch [37789956366629166143788803292059843030329205984302] (by decide +kernel)

theorem tail_0630_0631 : Complete tail 630 631 :=
  of_batch [37756903419398701673941203318533464370331853346436] (by decide +kernel)

theorem tail_0631_0632 : Complete tail 631 632 :=
  of_batch [37723585619741446089744603345030364240334503036423] (by decide +kernel)

theorem tail_0632_0633 : Complete tail 632 633 :=
  of_batch [37690002733754636455796003371550769960337155076995] (by decide +kernel)

theorem tail_0633_0634 : Complete tail 633 634 :=
  of_batch [37656154525227127207447203398094910140339809491013] (by decide +kernel)

theorem tail_0634_0635 : Complete tail 634 635 :=
  of_batch [37622040755672511561501603424663014660342466301465] (by decide +kernel)

theorem tail_0635_0636 : Complete tail 635 636 :=
  of_batch [37587661184286427532381003451255314710345125531470] (by decide +kernel)

theorem tail_0636_0637 : Complete tail 636 637 :=
  of_batch [37553015567954957778901403477872042790347787204278] (by decide +kernel)

theorem tail_0637_0638 : Complete tail 637 638 :=
  of_batch [37518103661224567816647703504513432740350451343273] (by decide +kernel)

theorem tail_0638_0639 : Complete tail 638 639 :=
  of_batch [37482925216311166245845703531179719740353117971973] (by decide +kernel)

theorem tail_0639_0640 : Complete tail 639 640 :=
  of_batch [37447479983056880149242503557871140350355787114034] (by decide +kernel)

theorem tail_0640_0641 : Complete tail 640 641 :=
  of_batch [37411767708925985446873503584587932520358458793251] (by decide +kernel)

theorem tail_0641_0642 : Complete tail 641 642 :=
  of_batch [37375788139028347501915903611330335580361133033557] (by decide +kernel)

theorem tail_0642_0643 : Complete tail 642 643 :=
  of_batch [37339541016049340602195003638098590300363809859029] (by decide +kernel)

theorem tail_0643_0644 : Complete tail 643 644 :=
  of_batch [37303026080246058522812803664892938900366489293889] (by decide +kernel)

theorem tail_0644_0645 : Complete tail 644 645 :=
  of_batch [0] (by decide +kernel)

theorem tail_0645_0646 : Complete tail 645 646 :=
  of_batch [37229191719131767783390603718560893860371856089385] (by decide +kernel)

theorem tail_0646_0647 : Complete tail 646 647 :=
  of_batch [37191871762168610057413503745434992000374543499199] (by decide +kernel)

theorem tail_0647_0648 : Complete tail 647 648 :=
  of_batch [37154282929044124162537503772336167620377233616761] (by decide +kernel)

theorem tail_0648_0649 : Complete tail 648 649 :=
  of_batch [37116424947724017889627603799264670420379926467041] (by decide +kernel)

theorem tail_0649_0650 : Complete tail 649 650 :=
  of_batch [37078297543704181606770503826220751630382622075162] (by decide +kernel)

theorem tail_0650_0651 : Complete tail 650 651 :=
  of_batch [37039900439924661206915903853204664080385320466407] (by decide +kernel)

theorem tail_0651_0652 : Complete tail 651 652 :=
  of_batch [37001233356810452315536803880216662180388021666217] (by decide +kernel)

theorem tail_0652_0653 : Complete tail 652 653 :=
  of_batch [36962296012213427762789103907257001970390725700196] (by decide +kernel)

theorem tail_0653_0654 : Complete tail 653 654 :=
  of_batch [36923088121440101094707003934325941110393432594110] (by decide +kernel)

theorem tail_0654_0655 : Complete tail 654 655 :=
  of_batch [36883609397193470593243603961423738930396142373892] (by decide +kernel)

theorem tail_0625_0655 : Complete tail 625 655 :=
  (Complete.join (Complete.join (Complete.join (Complete.join tail_0625_0626 (Complete.join tail_0626_0627 tail_0627_0628)) (Complete.join (Complete.join tail_0628_0629 tail_0629_0630) (Complete.join tail_0630_0631 tail_0631_0632))) (Complete.join (Complete.join (Complete.join tail_0632_0633 tail_0633_0634) (Complete.join tail_0634_0635 tail_0635_0636)) (Complete.join (Complete.join tail_0636_0637 tail_0637_0638) (Complete.join tail_0638_0639 tail_0639_0640)))) (Complete.join (Complete.join (Complete.join tail_0640_0641 (Complete.join tail_0641_0642 tail_0642_0643)) (Complete.join (Complete.join tail_0643_0644 tail_0644_0645) (Complete.join tail_0645_0646 tail_0646_0647))) (Complete.join (Complete.join (Complete.join tail_0647_0648 tail_0648_0649) (Complete.join tail_0649_0650 tail_0650_0651)) (Complete.join (Complete.join tail_0651_0652 tail_0652_0653) (Complete.join tail_0653_0654 tail_0654_0655)))))

end Subthree.Regular.Enclose
