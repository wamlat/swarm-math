import Subthree.PriceTail

/-! Certified tail tests on the half-open index interval [1108,1144). -/
namespace Subthree.Regular.Enclose
set_option maxRecDepth 60000
set_option maxHeartbeats 4000000000

theorem tail_1108_1109 : Complete tail 1108 1109 :=
  of_batch [31978591755143047054111406650789148990665078914898] (by decide +kernel)

theorem tail_1109_1110 : Complete tail 1109 1110 :=
  of_batch [37982724651303784375824803133694652170313369465216] (by decide +kernel)

theorem tail_1110_1111 : Complete tail 1110 1111 :=
  of_batch [32110982983039890609057506588376615880658837661587] (by decide +kernel)

theorem tail_1111_1112 : Complete tail 1111 1112 :=
  of_batch [37887528077753299106691603212776659460321277665945] (by decide +kernel)

theorem tail_1112_1113 : Complete tail 1112 1113 :=
  of_batch [32242128523683557645477206526219673270652621967326] (by decide +kernel)

theorem tail_1113_1114 : Complete tail 1113 1114 :=
  of_batch [37756903087472956781416303318533729280331853372927] (by decide +kernel)

theorem tail_1114_1115 : Complete tail 1114 1115 :=
  of_batch [32372033444094650551671706464313854280646431385427] (by decide +kernel)

theorem tail_1115_1116 : Complete tail 1115 1116 :=
  of_batch [37656154185354718795222503398095175750339809517574] (by decide +kernel)

theorem tail_1116_1117 : Complete tail 1116 1117 :=
  of_batch [32436522230912822921260706433453745580643345374557] (by decide +kernel)

theorem tail_1117_1118 : Complete tail 1117 1118 :=
  of_batch [37553015220102699799177503477872309130347787230912] (by decide +kernel)

theorem tail_1118_1119 : Complete tail 1118 1119 :=
  of_batch [32564575528645154555770006371916437910637191643790] (by decide +kernel)

theorem tail_1119_1120 : Complete tail 1119 1120 :=
  of_batch [37447479627190701985709003557871407450355787140744] (by decide +kernel)

theorem tail_1120_1121 : Complete tail 1120 1121 :=
  of_batch [32691400490772368121759406310619484650631061948464] (by decide +kernel)

theorem tail_1121_1122 : Complete tail 1121 1122 :=
  of_batch [37339540652161510882656403638098858170363809885816] (by decide +kernel)

theorem tail_1122_1123 : Complete tail 1122 1123 :=
  of_batch [32817001882680490180501106249558730170624955873016] (by decide +kernel)

theorem tail_1123_1124 : Complete tail 1123 1124 :=
  of_batch [37303025713681242198329303664893207030366489320702] (by decide +kernel)

theorem tail_1124_1125 : Complete tail 1124 1125 :=
  of_batch [32941384387475111791510806188730101860618873010185] (by decide +kernel)

theorem tail_1125_1126 : Complete tail 1125 1126 :=
  of_batch [37303025713681242198329303664893207030366489320702] (by decide +kernel)

theorem tail_1126_1127 : Complete tail 1126 1127 :=
  of_batch [33064552607633906823823806128129607670612812960766] (by decide +kernel)

theorem tail_1127_1128 : Complete tail 1127 1128 :=
  of_batch [37375787777831710175144703611330603180361133060317] (by decide +kernel)

theorem tail_1128_1129 : Complete tail 1128 1129 :=
  of_batch [33186511066564764310761706067753333760606775333375] (by decide +kernel)

theorem tail_1129_1130 : Complete tail 1129 1130 :=
  of_batch [37482924863124544766607703531179986580353117998657] (by decide +kernel)

theorem tail_1130_1131 : Complete tail 1130 1131 :=
  of_batch [33307264210185737756929106007597442200600759744219] (by decide +kernel)

theorem tail_1131_1132 : Complete tail 1131 1132 :=
  of_batch [37553015220102699799177503477872309130347787230912] (by decide +kernel)

theorem tail_1132_1133 : Complete tail 1132 1133 :=
  of_batch [33426816408359290933548305947658168800594765816879] (by decide +kernel)

theorem tail_1133_1134 : Complete tail 1133 1134 :=
  of_batch [37690002396538993788345603371551035330337155103532] (by decide +kernel)

theorem tail_1134_1135 : Complete tail 1134 1135 :=
  of_batch [33545171956417179427182305887931820950588793182094] (by decide +kernel)

theorem tail_1135_1136 : Complete tail 1135 1136 :=
  of_batch [37789956037349241860673503292060107710329206010770] (by decide +kernel)

theorem tail_1136_1137 : Complete tail 1136 1137 :=
  of_batch [33662335076529640788505405828414775590582841477558] (by decide +kernel)

theorem tail_1137_1138 : Complete tail 1137 1138 :=
  of_batch [37919523912009938519863303186393903420318639390341] (by decide +kernel)

theorem tail_1138_1139 : Complete tail 1138 1139 :=
  of_batch [33720470775860379291351905798733627670579873362766] (by decide +kernel)

theorem tail_1139_1140 : Complete tail 1139 1140 :=
  of_batch [37951256029690937733028103160033307680316003330767] (by decide +kernel)

theorem tail_1140_1141 : Complete tail 1140 1141 :=
  of_batch [33835853013949043405898105739523890090573952389008] (by decide +kernel)

theorem tail_1141_1142 : Complete tail 1141 1142 :=
  of_batch [38075551711840850391041203054808143690305480814368] (by decide +kernel)

theorem tail_1142_1143 : Complete tail 1142 1143 :=
  of_batch [33950053068355452958442305680514688790568051468878] (by decide +kernel)

theorem tail_1143_1144 : Complete tail 1143 1144 :=
  of_batch [38166015036377676690307102976111284410297611128440] (by decide +kernel)

theorem tail_1108_1144 : Complete tail 1108 1144 :=
  (Complete.join (Complete.join (Complete.join (Complete.join (Complete.join tail_1108_1109 tail_1109_1110) (Complete.join tail_1110_1111 tail_1111_1112)) (Complete.join (Complete.join tail_1112_1113 tail_1113_1114) (Complete.join tail_1114_1115 (Complete.join tail_1115_1116 tail_1116_1117)))) (Complete.join (Complete.join (Complete.join tail_1117_1118 tail_1118_1119) (Complete.join tail_1119_1120 tail_1120_1121)) (Complete.join (Complete.join tail_1121_1122 tail_1122_1123) (Complete.join tail_1123_1124 (Complete.join tail_1124_1125 tail_1125_1126))))) (Complete.join (Complete.join (Complete.join (Complete.join tail_1126_1127 tail_1127_1128) (Complete.join tail_1128_1129 tail_1129_1130)) (Complete.join (Complete.join tail_1130_1131 tail_1131_1132) (Complete.join tail_1132_1133 (Complete.join tail_1133_1134 tail_1134_1135)))) (Complete.join (Complete.join (Complete.join tail_1135_1136 tail_1136_1137) (Complete.join tail_1137_1138 tail_1138_1139)) (Complete.join (Complete.join tail_1139_1140 tail_1140_1141) (Complete.join tail_1141_1142 (Complete.join tail_1142_1143 tail_1143_1144))))))

end Subthree.Regular.Enclose
