import Subthree.PriceTail

/-! Certified tail tests on the half-open index interval [745,775). -/
namespace Subthree.Regular.Enclose
set_option maxRecDepth 60000
set_option maxHeartbeats 4000000000

theorem tail_0745_0746 : Complete tail 745 746 :=
  of_batch [0] (by decide +kernel)

theorem tail_0746_0747 : Complete tail 746 747 :=
  of_batch [32044942738084424489760206619550962890661955096288] (by decide +kernel)

theorem tail_0747_0748 : Complete tail 747 748 :=
  of_batch [31978591089934822564583706650789461760665078946175] (by decide +kernel)

theorem tail_0748_0749 : Complete tail 748 749 :=
  of_batch [0] (by decide +kernel)

theorem tail_0749_0750 : Complete tail 749 750 :=
  of_batch [31844949011267870004692606713462148780671346214877] (by decide +kernel)

theorem tail_0750_0751 : Complete tail 750 751 :=
  of_batch [31777657268412445458444306744897501970674489750196] (by decide +kernel)

theorem tail_0751_0752 : Complete tail 751 752 :=
  of_batch [31710050838588095359263906776399648780677639964877] (by decide +kernel)

theorem tail_0752_0753 : Complete tail 752 753 :=
  of_batch [31642129050808045966888606807969187650680796918764] (by decide +kernel)

theorem tail_0753_0754 : Complete tail 753 754 :=
  of_batch [31573891228172604171384306839606723510683960672350] (by decide +kernel)

theorem tail_0754_0755 : Complete tail 754 755 :=
  of_batch [31505336687641151077029906871312867960687131286795] (by decide +kernel)

theorem tail_0755_0756 : Complete tail 755 756 :=
  of_batch [31436464740043851321404106903088239340690308823933] (by decide +kernel)

theorem tail_0756_0757 : Complete tail 756 757 :=
  of_batch [0] (by decide +kernel)

theorem tail_0757_0758 : Complete tail 757 758 :=
  of_batch [31297765835840696309106906966849170640696684917063] (by decide +kernel)

theorem tail_0758_0759 : Complete tail 758 759 :=
  of_batch [0] (by decide +kernel)

theorem tail_0759_0760 : Complete tail 759 760 :=
  of_batch [31157788876587966668964207030894603310703089460330] (by decide +kernel)

theorem tail_0760_0761 : Complete tail 760 761 :=
  of_batch [0] (by decide +kernel)

theorem tail_0761_0762 : Complete tail 761 762 :=
  of_batch [31016528120397322434897307095229738450709522973844] (by decide +kernel)

theorem tail_0762_0775 : Complete tail 762 775 :=
  of_batch [0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0] (by decide +kernel)

theorem tail_0745_0775 : Complete tail 745 775 :=
  (Complete.join (Complete.join (Complete.join (Complete.join tail_0745_0746 tail_0746_0747) (Complete.join tail_0747_0748 tail_0748_0749)) (Complete.join (Complete.join tail_0749_0750 tail_0750_0751) (Complete.join tail_0751_0752 (Complete.join tail_0752_0753 tail_0753_0754)))) (Complete.join (Complete.join (Complete.join tail_0754_0755 tail_0755_0756) (Complete.join tail_0756_0757 tail_0757_0758)) (Complete.join (Complete.join tail_0758_0759 tail_0759_0760) (Complete.join tail_0760_0761 (Complete.join tail_0761_0762 tail_0762_0775)))))

end Subthree.Regular.Enclose
