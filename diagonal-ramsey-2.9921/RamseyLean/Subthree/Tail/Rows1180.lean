import Subthree.PriceTail

/-! Certified tail tests on the half-open index interval [1180,1216). -/
namespace Subthree.Regular.Enclose
set_option maxRecDepth 60000
set_option maxHeartbeats 4000000000

theorem tail_1180_1181 : Complete tail 1180 1181 :=
  of_batch [35761095424708488553388704676987711460467698771145] (by decide +kernel)

theorem tail_1181_1182 : Complete tail 1181 1182 :=
  of_batch [39205929235059169478232201865672073480186567207347] (by decide +kernel)

theorem tail_1182_1183 : Complete tail 1182 1183 :=
  of_batch [35854076397492584274052204621133738800462113373879] (by decide +kernel)

theorem tail_1183_1184 : Complete tail 1183 1184 :=
  of_batch [39242732710259462580707901814683420160181468342015] (by decide +kernel)

theorem tail_1184_1185 : Complete tail 1184 1185 :=
  of_batch [35945941732881348477737304565423560150456542356014] (by decide +kernel)

theorem tail_1185_1186 : Complete tail 1185 1186 :=
  of_batch [39313282691210402958425401712846113740171284611373] (by decide +kernel)

theorem tail_1186_1187 : Complete tail 1186 1187 :=
  of_batch [35991456929487332636616904537621623800453762162379] (by decide +kernel)

theorem tail_1187_1188 : Complete tail 1187 1188 :=
  of_batch [39363523916171451378034601636585116430163658511642] (by decide +kernel)

theorem tail_1188_1189 : Complete tail 1188 1189 :=
  of_batch [36081654139568167930177704482122537370448212253736] (by decide +kernel)

theorem tail_1189_1190 : Complete tail 1189 1190 :=
  of_batch [39379762763719964308116901611186139100161118613909] (by decide +kernel)

theorem tail_1190_1191 : Complete tail 1190 1191 :=
  of_batch [36170742749066047052189804426761165520442676116551] (by decide +kernel)

theorem tail_1191_1192 : Complete tail 1191 1192 :=
  of_batch [39426956090700380450008701535050857470153505085746] (by decide +kernel)

theorem tail_1192_1193 : Complete tail 1192 1193 :=
  of_batch [36258725488484949331941004371535138070437153513806] (by decide +kernel)

theorem tail_1193_1194 : Complete tail 1193 1194 :=
  of_batch [39457149971219407929688601484343664040148434366403] (by decide +kernel)

theorem tail_1194_1195 : Complete tail 1194 1195 :=
  of_batch [36345605041304080539805204316442118650431644211864] (by decide +kernel)

theorem tail_1195_1196 : Complete tail 1195 1196 :=
  of_batch [39486330091506073891197801433674607890143367460788] (by decide +kernel)

theorem tail_1196_1197 : Complete tail 1196 1197 :=
  of_batch [36388631948612573273863004288944765880428894476587] (by decide +kernel)

theorem tail_1197_1198 : Complete tail 1197 1198 :=
  of_batch [39500540226740580750876201408353957190140835395718] (by decide +kernel)

theorem tail_1198_1199 : Complete tail 1198 1199 :=
  of_batch [36473861651719072269646704234046949720423404694971] (by decide +kernel)

theorem tail_1199_1200 : Complete tail 1199 1200 :=
  of_batch [39541652021028692632374401332445489060133244548905] (by decide +kernel)

theorem tail_1200_1201 : Complete tail 1200 1201 :=
  of_batch [36557994675318671243610504179276443110417927644310] (by decide +kernel)

theorem tail_1201_1202 : Complete tail 1201 1202 :=
  of_batch [39541652021028692632374401332445489060133244548905] (by decide +kernel)

theorem tail_1202_1203 : Complete tail 1202 1203 :=
  of_batch [36641033543325840418284804124631021450412463102144] (by decide +kernel)

theorem tail_1203_1204 : Complete tail 1203 1204 :=
  of_batch [39580487723075685159547601256613721260125661372125] (by decide +kernel)

theorem tail_1204_1205 : Complete tail 1204 1205 :=
  of_batch [36722980735438258958644104070108490290407010849028] (by decide +kernel)

theorem tail_1205_1206 : Complete tail 1205 1206 :=
  of_batch [39605114803860989832223301206099593740120609959373] (by decide +kernel)

theorem tail_1206_1207 : Complete tail 1206 1207 :=
  of_batch [36803838687774105956788704015706684540401570668453] (by decide +kernel)

theorem tail_1207_1208 : Complete tail 1207 1208 :=
  of_batch [39640161915221648778111101130385658770113038565876] (by decide +kernel)

theorem tail_1208_1209 : Complete tail 1208 1209 :=
  of_batch [36843859948521989868934003988550384960398855038495] (by decide +kernel)

theorem tail_1209_1210 : Complete tail 1209 1210 :=
  of_batch [39662265184407857206818301079945946280107994594627] (by decide +kernel)

theorem tail_1210_1211 : Complete tail 1210 1211 :=
  of_batch [36923088514940594561910303934325670230393432567022] (by decide +kernel)

theorem tail_1211_1212 : Complete tail 1211 1212 :=
  of_batch [39693529286521599027736301004337457100100433745709] (by decide +kernel)

theorem tail_1212_1213 : Complete tail 1212 1213 :=
  of_batch [37001233744902082437892303880216391870388021639186] (by decide +kernel)

theorem tail_1213_1214 : Complete tail 1213 1214 :=
  of_batch [39713112259106954635733700953963942430095396394242] (by decide +kernel)

theorem tail_1214_1215 : Complete tail 1214 1215 :=
  of_batch [37078297926397824753391003826220481880382622048187] (by decide +kernel)

theorem tail_1215_1216 : Complete tail 1215 1216 :=
  of_batch [39731688005517799702972300903614623040090361462303] (by decide +kernel)

theorem tail_1180_1216 : Complete tail 1180 1216 :=
  (Complete.join (Complete.join (Complete.join (Complete.join (Complete.join tail_1180_1181 tail_1181_1182) (Complete.join tail_1182_1183 tail_1183_1184)) (Complete.join (Complete.join tail_1184_1185 tail_1185_1186) (Complete.join tail_1186_1187 (Complete.join tail_1187_1188 tail_1188_1189)))) (Complete.join (Complete.join (Complete.join tail_1189_1190 tail_1190_1191) (Complete.join tail_1191_1192 tail_1192_1193)) (Complete.join (Complete.join tail_1193_1194 tail_1194_1195) (Complete.join tail_1195_1196 (Complete.join tail_1196_1197 tail_1197_1198))))) (Complete.join (Complete.join (Complete.join (Complete.join tail_1198_1199 tail_1199_1200) (Complete.join tail_1200_1201 tail_1201_1202)) (Complete.join (Complete.join tail_1202_1203 tail_1203_1204) (Complete.join tail_1204_1205 (Complete.join tail_1205_1206 tail_1206_1207)))) (Complete.join (Complete.join (Complete.join tail_1207_1208 tail_1208_1209) (Complete.join tail_1209_1210 tail_1210_1211)) (Complete.join (Complete.join tail_1211_1212 tail_1212_1213) (Complete.join tail_1213_1214 (Complete.join tail_1214_1215 tail_1215_1216))))))

end Subthree.Regular.Enclose
