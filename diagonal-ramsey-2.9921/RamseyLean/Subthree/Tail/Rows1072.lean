import Subthree.PriceTail

/-! Certified tail tests on the half-open index interval [1072,1108). -/
namespace Subthree.Regular.Enclose
set_option maxRecDepth 60000
set_option maxHeartbeats 4000000000

theorem tail_1072_1073 : Complete tail 1072 1073 :=
  of_batch [30802217766498096449091307192286979690719228697968] (by decide +kernel)

theorem tail_1073_1074 : Complete tail 1073 1074 :=
  of_batch [34395108891170960287216305446416838800544641683879] (by decide +kernel)

theorem tail_1074_1075 : Complete tail 1074 1075 :=
  of_batch [30802217766498096449091307192286979690719228697968] (by decide +kernel)

theorem tail_1075_1076 : Complete tail 1075 1076 :=
  of_batch [34976724817089169951473905129304392110512930439210] (by decide +kernel)

theorem tail_1076_1077 : Complete tail 1076 1077 :=
  of_batch [30802217766498096449091307192286979690719228697968] (by decide +kernel)

theorem tail_1077_1078 : Complete tail 1077 1078 :=
  of_batch [35426833064791415340598504873645937030487364593702] (by decide +kernel)

theorem tail_1078_1079 : Complete tail 1078 1079 :=
  of_batch [30873978436391382442905107159859572140715985957213] (by decide +kernel)

theorem tail_1079_1080 : Complete tail 1079 1080 :=
  of_batch [35807724615896816823066804649043154430464904315442] (by decide +kernel)

theorem tail_1080_1081 : Complete tail 1080 1081 :=
  of_batch [30873978436391382442905107159859572140715985957213] (by decide +kernel)

theorem tail_1081_1082 : Complete tail 1081 1082 :=
  of_batch [36170741863526549465240804426761718570442676171856] (by decide +kernel)

theorem tail_1082_1083 : Complete tail 1082 1083 :=
  of_batch [30873978436391382442905107159859572140715985957213] (by decide +kernel)

theorem tail_1083_1084 : Complete tail 1083 1084 :=
  of_batch [36516064248168812311358504206646470290420664647028] (by decide +kernel)

theorem tail_1084_1085 : Complete tail 1084 1085 :=
  of_batch [30873978436391382442905107159859572140715985957213] (by decide +kernel)

theorem tail_1085_1086 : Complete tail 1085 1086 :=
  of_batch [36803837884472479008832404015707228070401570722806] (by decide +kernel)

theorem tail_1086_1087 : Complete tail 1086 1087 :=
  of_batch [30945415208329650806611207127507278990712750727898] (by decide +kernel)

theorem tail_1087_1088 : Complete tail 1087 1088 :=
  of_batch [37078297161010515429977903826221021380382622102137] (by decide +kernel)

theorem tail_1088_1089 : Complete tail 1088 1089 :=
  of_batch [30945415208329650806611207127507278990712750727898] (by decide +kernel)

theorem tail_1089_1090 : Complete tail 1089 1090 :=
  of_batch [37303025713681242198329303664893207030366489320702] (by decide +kernel)

theorem tail_1090_1091 : Complete tail 1090 1091 :=
  of_batch [31016528830055085076189307095229415980709522941597] (by decide +kernel)

theorem tail_1091_1092 : Complete tail 1091 1092 :=
  of_batch [37518103310704830853742003504513699330350451369932] (by decide +kernel)

theorem tail_1092_1093 : Complete tail 1092 1093 :=
  of_batch [31016528830055085076189307095229415980709522941597] (by decide +kernel)

theorem tail_1093_1094 : Complete tail 1093 1094 :=
  of_batch [37723585285170443892629603345030629380334503062937] (by decide +kernel)

theorem tail_1094_1095 : Complete tail 1094 1095 :=
  of_batch [31087320042484706119682807063025306670706302530666] (by decide +kernel)

theorem tail_1095_1096 : Complete tail 1095 1096 :=
  of_batch [37855268304222460705920603239181797030323918179702] (by decide +kernel)

theorem tail_1096_1097 : Complete tail 1096 1097 :=
  of_batch [31157789579815351482915607030894282300703089428229] (by decide +kernel)

theorem tail_1097_1098 : Complete tail 1097 1098 :=
  of_batch [37951256029690937733028103160033307680316003330767] (by decide +kernel)

theorem tail_1098_1099 : Complete tail 1098 1099 :=
  of_batch [31297766532674696124658106966848851060696684885105] (by decide +kernel)

theorem tail_1099_1100 : Complete tail 1099 1100 :=
  of_batch [38044872277336375042263103081082287380308108228737] (by decide +kernel)

theorem tail_1100_1101 : Complete tail 1100 1101 :=
  of_batch [31436465430500392070288506903087921170690308792116] (by decide +kernel)

theorem tail_1101_1102 : Complete tail 1101 1102 :=
  of_batch [38136122882798678422362703002322856080300232285607] (by decide +kernel)

theorem tail_1102_1103 : Complete tail 1102 1103 :=
  of_batch [31573891912268505121156106839606406730683960640672] (by decide +kernel)

theorem tail_1103_1104 : Complete tail 1103 1104 :=
  of_batch [38225013506669620126861202923749223930292374922392] (by decide +kernel)

theorem tail_1104_1105 : Complete tail 1104 1105 :=
  of_batch [31710051516362511433510506776399333360677639933335] (by decide +kernel)

theorem tail_1105_1106 : Complete tail 1105 1106 :=
  of_batch [38311549637164153123849502845355687790284535568778] (by decide +kernel)

theorem tail_1106_1107 : Complete tail 1106 1107 :=
  of_batch [31844949682739053089128606713461834700671346183469] (by decide +kernel)

theorem tail_1107_1108 : Complete tail 1107 1108 :=
  of_batch [38105968510446021222109503028555071400302855507139] (by decide +kernel)

theorem tail_1072_1108 : Complete tail 1072 1108 :=
  (Complete.join (Complete.join (Complete.join (Complete.join (Complete.join tail_1072_1073 tail_1073_1074) (Complete.join tail_1074_1075 tail_1075_1076)) (Complete.join (Complete.join tail_1076_1077 tail_1077_1078) (Complete.join tail_1078_1079 (Complete.join tail_1079_1080 tail_1080_1081)))) (Complete.join (Complete.join (Complete.join tail_1081_1082 tail_1082_1083) (Complete.join tail_1083_1084 tail_1084_1085)) (Complete.join (Complete.join tail_1085_1086 tail_1086_1087) (Complete.join tail_1087_1088 (Complete.join tail_1088_1089 tail_1089_1090))))) (Complete.join (Complete.join (Complete.join (Complete.join tail_1090_1091 tail_1091_1092) (Complete.join tail_1092_1093 tail_1093_1094)) (Complete.join (Complete.join tail_1094_1095 tail_1095_1096) (Complete.join tail_1096_1097 (Complete.join tail_1097_1098 tail_1098_1099)))) (Complete.join (Complete.join (Complete.join tail_1099_1100 tail_1100_1101) (Complete.join tail_1101_1102 tail_1102_1103)) (Complete.join (Complete.join tail_1103_1104 tail_1104_1105) (Complete.join tail_1105_1106 (Complete.join tail_1106_1107 tail_1107_1108))))))

end Subthree.Regular.Enclose
