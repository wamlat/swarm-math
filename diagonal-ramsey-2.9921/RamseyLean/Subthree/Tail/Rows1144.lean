import Subthree.PriceTail

/-! Certified tail tests on the half-open index interval [1144,1180). -/
namespace Subthree.Regular.Enclose
set_option maxRecDepth 60000
set_option maxHeartbeats 4000000000

theorem tail_1144_1145 : Complete tail 1144 1145 :=
  of_batch [34063074915773402371176005621702628950562170262894] (by decide +kernel)

theorem tail_1145_1146 : Complete tail 1145 1146 :=
  of_batch [38195645176591347314227702949920144090294992014408] (by decide +kernel)

theorem tail_1146_1147 : Complete tail 1146 1147 :=
  of_batch [34174922465567118110135005563084376920556308437691] (by decide +kernel)

theorem tail_1147_1148 : Complete tail 1147 1148 :=
  of_batch [38282965538939811306401002871467204420287146720441] (by decide +kernel)

theorem tail_1148_1149 : Complete tail 1148 1149 :=
  of_batch [34230407082428249219867805533846903370553384690336] (by decide +kernel)

theorem tail_1149_1150 : Complete tail 1149 1150 :=
  of_batch [38339872717319811462663402819263556750281926355674] (by decide +kernel)

theorem tail_1150_1151 : Complete tail 1150 1151 :=
  of_batch [34340500371699680987813005475513242010547551324200] (by decide +kernel)

theorem tail_1151_1152 : Complete tail 1151 1152 :=
  of_batch [38395736592667537730723102767136627870276713662786] (by decide +kernel)

theorem tail_1152_1153 : Complete tail 1152 1153 :=
  of_batch [34449428850314129090832205417365310790541736531078] (by decide +kernel)

theorem tail_1153_1154 : Complete tail 1153 1154 :=
  of_batch [38395736592667537730723102767136627870276713662786] (by decide +kernel)

theorem tail_1154_1155 : Complete tail 1154 1155 :=
  of_batch [34557196201430554519920205359399977050535939997704] (by decide +kernel)

theorem tail_1155_1156 : Complete tail 1155 1156 :=
  of_batch [38504340473602010125325402663106391810266310639180] (by decide +kernel)

theorem tail_1156_1157 : Complete tail 1156 1157 :=
  of_batch [34663806046161754057599905301614162020530161416201] (by decide +kernel)

theorem tail_1157_1158 : Complete tail 1157 1158 :=
  of_batch [38608788936187775671326602559363576500255936357649] (by decide +kernel)

theorem tail_1158_1159 : Complete tail 1158 1159 :=
  of_batch [34769261944517353123604705244004839420524400483941] (by decide +kernel)

theorem tail_1159_1160 : Complete tail 1159 1160 :=
  of_batch [38684405071773463489326702481737443150248173744314] (by decide +kernel)

theorem tail_1160_1161 : Complete tail 1160 1161 :=
  of_batch [34873567396516115851304805186569034000518656903399] (by decide +kernel)

theorem tail_1161_1162 : Complete tail 1161 1162 :=
  of_batch [38757694675351838485959802404260569490240426056948] (by decide +kernel)

theorem tail_1162_1163 : Complete tail 1162 1163 :=
  of_batch [34925289782716520869747605157915284090515791528408] (by decide +kernel)

theorem tail_1163_1164 : Complete tail 1163 1164 :=
  of_batch [38805264072301222447116402352689668890235268966888] (by decide +kernel)

theorem tail_1164_1165 : Complete tail 1164 1165 :=
  of_batch [35027875998872918043943405100734284150510073428414] (by decide +kernel)

theorem tail_1165_1166 : Complete tail 1165 1166 :=
  of_batch [38874685822556684139311402275450023700227545002369] (by decide +kernel)

theorem tail_1166_1167 : Complete tail 1166 1167 :=
  of_batch [35129320262692782411517805043719577670504371957766] (by decide +kernel)

theorem tail_1167_1168 : Complete tail 1167 1168 :=
  of_batch [38919680548920695548924602224032526270222403252626] (by decide +kernel)

theorem tail_1168_1169 : Complete tail 1168 1169 :=
  of_batch [35229625871879113119138004986868357520498686835751] (by decide +kernel)

theorem tail_1169_1170 : Complete tail 1169 1170 :=
  of_batch [38919680548920695548924602224032526270222403252626] (by decide +kernel)

theorem tail_1170_1171 : Complete tail 1170 1171 :=
  of_batch [35328796068476462523536604930177861740493017786173] (by decide +kernel)

theorem tail_1171_1172 : Complete tail 1171 1172 :=
  of_batch [39006587880960868313507502121372239600212137223959] (by decide +kernel)

theorem tail_1172_1173 : Complete tail 1172 1173 :=
  of_batch [35426834039721137424817404873645372370487364537236] (by decide +kernel)

theorem tail_1173_1174 : Complete tail 1173 1174 :=
  of_batch [39048502776529495675620602070126490000207012648999] (by decide +kernel)

theorem tail_1174_1175 : Complete tail 1174 1175 :=
  of_batch [35475429422078584352727204845437542470484543754246] (by decide +kernel)

theorem tail_1175_1176 : Complete tail 1175 1176 :=
  of_batch [39069076018099607551142302044524071380204452407137] (by decide +kernel)

theorem tail_1176_1177 : Complete tail 1176 1177 :=
  of_batch [35571774913602227527478104789137059950478913705994] (by decide +kernel)

theorem tail_1177_1178 : Complete tail 1177 1178 :=
  of_batch [39129260530776730172432501967796457800196779645779] (by decide +kernel)

theorem tail_1178_1179 : Complete tail 1178 1179 :=
  of_batch [35666995913773444062832504732987973900473298797389] (by decide +kernel)

theorem tail_1179_1180 : Complete tail 1179 1180 :=
  of_batch [39187144962287018372974301891184517970189118451796] (by decide +kernel)

theorem tail_1144_1180 : Complete tail 1144 1180 :=
  (Complete.join (Complete.join (Complete.join (Complete.join (Complete.join tail_1144_1145 tail_1145_1146) (Complete.join tail_1146_1147 tail_1147_1148)) (Complete.join (Complete.join tail_1148_1149 tail_1149_1150) (Complete.join tail_1150_1151 (Complete.join tail_1151_1152 tail_1152_1153)))) (Complete.join (Complete.join (Complete.join tail_1153_1154 tail_1154_1155) (Complete.join tail_1155_1156 tail_1156_1157)) (Complete.join (Complete.join tail_1157_1158 tail_1158_1159) (Complete.join tail_1159_1160 (Complete.join tail_1160_1161 tail_1161_1162))))) (Complete.join (Complete.join (Complete.join (Complete.join tail_1162_1163 tail_1163_1164) (Complete.join tail_1164_1165 tail_1165_1166)) (Complete.join (Complete.join tail_1166_1167 tail_1167_1168) (Complete.join tail_1168_1169 (Complete.join tail_1169_1170 tail_1170_1171)))) (Complete.join (Complete.join (Complete.join tail_1171_1172 tail_1172_1173) (Complete.join tail_1173_1174 tail_1174_1175)) (Complete.join (Complete.join tail_1175_1176 tail_1176_1177) (Complete.join tail_1177_1178 (Complete.join tail_1178_1179 tail_1179_1180))))))

end Subthree.Regular.Enclose
