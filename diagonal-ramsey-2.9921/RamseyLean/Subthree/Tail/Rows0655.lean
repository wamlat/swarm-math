import Subthree.PriceTail

/-! Certified tail tests on the half-open index interval [655,685). -/
namespace Subthree.Regular.Enclose
set_option maxRecDepth 60000
set_option maxHeartbeats 4000000000

theorem tail_0655_0656 : Complete tail 655 656 :=
  of_batch [36843859549587062845377303988550656430398855065642] (by decide +kernel)

theorem tail_0656_0657 : Complete tail 656 657 :=
  of_batch [36803838286115914210633604015706956310401570695630] (by decide +kernel)

theorem tail_0657_0658 : Complete tail 657 658 :=
  of_batch [36763545311642194864821904042892902990404289290298] (by decide +kernel)

theorem tail_0658_0659 : Complete tail 658 659 :=
  of_batch [0] (by decide +kernel)

theorem tail_0659_0660 : Complete tail 659 660 :=
  of_batch [36682143035782090810266604097354803220409735480321] (by decide +kernel)

theorem tail_0660_0661 : Complete tail 660 661 :=
  of_batch [36641033130784238256207904124631294420412463129441] (by decide +kernel)

theorem tail_0661_0662 : Complete tail 661 662 :=
  of_batch [36599650307489044152280904151938507790415193850778] (by decide +kernel)

theorem tail_0662_0663 : Complete tail 662 663 :=
  of_batch [36557994257311535698991904179276716700417927671669] (by decide +kernel)

theorem tail_0663_0664 : Complete tail 663 664 :=
  of_batch [36516064668922425293444604206646196380420664619637] (by decide +kernel)

theorem tail_0664_0665 : Complete tail 664 665 :=
  of_batch [36473861228220070398134104234047223950423404722394] (by decide +kernel)

theorem tail_0665_0666 : Complete tail 665 666 :=
  of_batch [36431383618348981785137804261480078420426148007841] (by decide +kernel)

theorem tail_0666_0667 : Complete tail 666 667 :=
  of_batch [36388631519626162072139904288945040750428894504074] (by decide +kernel)

theorem tail_0667_0668 : Complete tail 667 668 :=
  of_batch [36345604609575814134666004316442393840431644239383] (by decide +kernel)

theorem tail_0668_0669 : Complete tail 668 669 :=
  of_batch [36302302562839899503886304343972422600434397242259] (by decide +kernel)

theorem tail_0669_0670 : Complete tail 669 670 :=
  of_batch [36258725051245330217490304371535413920437153541391] (by decide +kernel)

theorem tail_0670_0671 : Complete tail 670 671 :=
  of_batch [36214871743714869117263904399131656740439913165673] (by decide +kernel)

theorem tail_0671_0672 : Complete tail 671 672 :=
  of_batch [36170742306304315340273304426761442040442676144203] (by decide +kernel)

theorem tail_0672_0673 : Complete tail 672 673 :=
  of_batch [36126336402096953318220904454425062920445442506291] (by decide +kernel)

theorem tail_0673_0674 : Complete tail 673 674 :=
  of_batch [0] (by decide +kernel)

theorem tail_0674_0675 : Complete tail 674 675 :=
  of_batch [36036693831039951068686104509854994330450985499432] (by decide +kernel)

theorem tail_0675_0676 : Complete tail 675 676 :=
  of_batch [35991456475633232420449304537621901700453762190169] (by decide +kernel)

theorem tail_0676_0677 : Complete tail 676 677 :=
  of_batch [35945941276249577344845104565423838400456542383839] (by decide +kernel)

theorem tail_0677_0678 : Complete tail 677 678 :=
  of_batch [35900147881084555614529404593261108360459326110835] (by decide +kernel)

theorem tail_0678_0679 : Complete tail 678 679 :=
  of_batch [35854075935276994149476304621134017770462113401776] (by decide +kernel)

theorem tail_0679_0680 : Complete tail 679 680 :=
  of_batch [35807725080902085373445904649042875100464904287509] (by decide +kernel)

theorem tail_0680_0681 : Complete tail 680 681 :=
  of_batch [35761094956915194879433904676987991150467698799114] (by decide +kernel)

theorem tail_0681_0682 : Complete tail 681 682 :=
  of_batch [35714185199179185387849304704969679050470496967904] (by decide +kernel)

theorem tail_0682_0683 : Complete tail 682 683 :=
  of_batch [35666995440375448261238404732988254330473298825432] (by decide +kernel)

theorem tail_0683_0684 : Complete tail 683 684 :=
  of_batch [35619525310066201742616604761044034900476104403489] (by decide +kernel)

theorem tail_0684_0685 : Complete tail 684 685 :=
  of_batch [0] (by decide +kernel)

theorem tail_0655_0685 : Complete tail 655 685 :=
  (Complete.join (Complete.join (Complete.join (Complete.join tail_0655_0656 (Complete.join tail_0656_0657 tail_0657_0658)) (Complete.join (Complete.join tail_0658_0659 tail_0659_0660) (Complete.join tail_0660_0661 tail_0661_0662))) (Complete.join (Complete.join (Complete.join tail_0662_0663 tail_0663_0664) (Complete.join tail_0664_0665 tail_0665_0666)) (Complete.join (Complete.join tail_0666_0667 tail_0667_0668) (Complete.join tail_0668_0669 tail_0669_0670)))) (Complete.join (Complete.join (Complete.join tail_0670_0671 (Complete.join tail_0671_0672 tail_0672_0673)) (Complete.join (Complete.join tail_0673_0674 tail_0674_0675) (Complete.join tail_0675_0676 tail_0676_0677))) (Complete.join (Complete.join (Complete.join tail_0677_0678 tail_0678_0679) (Complete.join tail_0679_0680 tail_0680_0681)) (Complete.join (Complete.join tail_0681_0682 tail_0682_0683) (Complete.join tail_0683_0684 tail_0684_0685)))))

end Subthree.Regular.Enclose
