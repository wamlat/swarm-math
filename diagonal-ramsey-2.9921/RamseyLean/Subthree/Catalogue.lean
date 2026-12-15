import Subthree.Joint.Outer004
import Subthree.Joint.Outer024
import Subthree.Joint.Outer044
import Subthree.Joint.Outer064
import Subthree.Joint.Outer084
import Subthree.Joint.Outer104
import Subthree.Joint.Outer124
import Subthree.Joint.Outer144
import Subthree.Joint.Outer164
import Subthree.Joint.Outer184
import Subthree.Joint.Cases072
import Subthree.Joint.Cases084
import Subthree.Joint.Cases091
import Subthree.Joint.Cases100
import Subthree.Joint.Cases104
import Subthree.Joint.Cases113
import Subthree.Joint.Cases121
import Subthree.Joint.Cases124
import Subthree.Joint.Cases132
import Subthree.Joint.Cases139
import Subthree.Joint.Cases144
import Subthree.Joint.Cases152
import Subthree.Joint.Cases160
import Subthree.Joint.Cases164
import Subthree.Joint.Cases171
import Subthree.Joint.Cases178
import Subthree.Joint.Cases184
import Subthree.Joint.Cases190
import Subthree.Joint.Cases196
import Subthree.Exhibit

/-! Each entry carries its own kernel proof. Projection onto the
underlying plans recovers the previously checked list definitionally. -/
namespace Subthree.Numeric
open Grid Grid.Table Data
set_option maxRecDepth 60000
set_option maxHeartbeats 200000000

def record (b : Grid.Block) (w : OuterData) (u : Option OuterData) (xs : List Joint)
    (h : w.ok b.red = true) (hj : checkJoints (spans b) xs = true)
    (he : (match b.lane,u with
      | .low _,none => true
      | .high a _,some t => t.ok a
      | _,_ => false) = true) : Entry :=
  ⟨b,⟨w,u,xs⟩,Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨h,hj⟩,he⟩⟩

def entries : List Entry :=
  [record block4 front4 none [] frontOk4 rfl rfl,
   record block5 front5 none [] frontOk5 rfl rfl,
   record block6 front6 none [] frontOk6 rfl rfl,
   record block7 front7 none [] frontOk7 rfl rfl,
   record block8 front8 none [] frontOk8 rfl rfl,
   record block9 front9 none [] frontOk9 rfl rfl,
   record block10 front10 none [] frontOk10 rfl rfl,
   record block11 front11 none [] frontOk11 rfl rfl,
   record block12 front12 none [] frontOk12 rfl rfl,
   record block13 front13 none [] frontOk13 rfl rfl,
   record block14 front14 none [] frontOk14 rfl rfl,
   record block15 front15 none [] frontOk15 rfl rfl,
   record block16 front16 none [] frontOk16 rfl rfl,
   record block17 front17 none [] frontOk17 rfl rfl,
   record block18 front18 none [] frontOk18 rfl rfl,
   record block19 front19 none [] frontOk19 rfl rfl,
   record block20 front20 none [] frontOk20 rfl rfl,
   record block21 front21 none [] frontOk21 rfl rfl,
   record block22 front22 none [] frontOk22 rfl rfl,
   record block23 front23 none [] frontOk23 rfl rfl,
   record block24 front24 none [] frontOk24 rfl rfl,
   record block25 front25 none [] frontOk25 rfl rfl,
   record block26 front26 none [] frontOk26 rfl rfl,
   record block27 front27 none [] frontOk27 rfl rfl,
   record block28 front28 none [] frontOk28 rfl rfl,
   record block29 front29 none [] frontOk29 rfl rfl,
   record block30 front30 none [] frontOk30 rfl rfl,
   record block31 front31 none [] frontOk31 rfl rfl,
   record block32 front32 none [] frontOk32 rfl rfl,
   record block33 front33 none [] frontOk33 rfl rfl,
   record block34 front34 none [] frontOk34 rfl rfl,
   record block35 front35 none [] frontOk35 rfl rfl,
   record block36 front36 none [] frontOk36 rfl rfl,
   record block37 front37 none [] frontOk37 rfl rfl,
   record block38 front38 none [] frontOk38 rfl rfl,
   record block39 front39 none [] frontOk39 rfl rfl,
   record block40 front40 none [] frontOk40 rfl rfl,
   record block41 front41 none [] frontOk41 rfl rfl,
   record block42 front42 none [] frontOk42 rfl rfl,
   record block43 front43 none [] frontOk43 rfl rfl,
   record block44 front44 none [] frontOk44 rfl rfl,
   record block45 front45 none [] frontOk45 rfl rfl,
   record block46 front46 none [] frontOk46 rfl rfl,
   record block47 front47 none [] frontOk47 rfl rfl,
   record block48 front48 none [] frontOk48 rfl rfl,
   record block49 front49 none [] frontOk49 rfl rfl,
   record block50 front50 none [] frontOk50 rfl rfl,
   record block51 front51 none [] frontOk51 rfl rfl,
   record block52 front52 none [] frontOk52 rfl rfl,
   record block53 front53 none [] frontOk53 rfl rfl,
   record block54 front54 none [] frontOk54 rfl rfl,
   record block55 front55 none [] frontOk55 rfl rfl,
   record block56 front56 none [] frontOk56 rfl rfl,
   record block57 front57 none [] frontOk57 rfl rfl,
   record block58 front58 none [] frontOk58 rfl rfl,
   record block59 front59 none [] frontOk59 rfl rfl,
   record block60 front60 none [] frontOk60 rfl rfl,
   record block61 front61 none [] frontOk61 rfl rfl,
   record block62 front62 none [] frontOk62 rfl rfl,
   record block63 front63 none [] frontOk63 rfl rfl,
   record block64 front64 none [] frontOk64 rfl rfl,
   record block65 front65 none [] frontOk65 rfl rfl,
   record block66 front66 none [] frontOk66 rfl rfl,
   record block67 front67 none [] frontOk67 rfl rfl,
   record block68 front68 none [] frontOk68 rfl rfl,
   record block69 front69 none [] frontOk69 rfl rfl,
   record block70 front70 none [] frontOk70 rfl rfl,
   record block71 front71 none [] frontOk71 rfl rfl,
   record block72 front72 (some rear72) joints72 frontOk72 price72 rearOk72,
   record block73 front73 (some rear73) joints73 frontOk73 price73 rearOk73,
   record block74 front74 (some rear74) joints74 frontOk74 price74 rearOk74,
   record block75 front75 (some rear75) joints75 frontOk75 price75 rearOk75,
   record block76 front76 (some rear76) joints76 frontOk76 price76 rearOk76,
   record block77 front77 (some rear77) joints77 frontOk77 price77 rearOk77,
   record block78 front78 (some rear78) joints78 frontOk78 price78 rearOk78,
   record block79 front79 (some rear79) joints79 frontOk79 price79 rearOk79,
   record block80 front80 (some rear80) joints80 frontOk80 price80 rearOk80,
   record block81 front81 (some rear81) joints81 frontOk81 price81 rearOk81,
   record block82 front82 (some rear82) joints82 frontOk82 price82 rearOk82,
   record block83 front83 (some rear83) joints83 frontOk83 price83 rearOk83,
   record block84 front84 (some rear84) joints84 frontOk84 price84 rearOk84,
   record block85 front85 (some rear85) joints85 frontOk85 price85 rearOk85,
   record block86 front86 (some rear86) joints86 frontOk86 price86 rearOk86,
   record block87 front87 (some rear87) joints87 frontOk87 price87 rearOk87,
   record block88 front88 (some rear88) joints88 frontOk88 price88 rearOk88,
   record block89 front89 (some rear89) joints89 frontOk89 price89 rearOk89,
   record block90 front90 (some rear90) joints90 frontOk90 price90 rearOk90,
   record block91 front91 (some rear91) joints91 frontOk91 price91 rearOk91,
   record block92 front92 (some rear92) joints92 frontOk92 price92 rearOk92,
   record block93 front93 (some rear93) joints93 frontOk93 price93 rearOk93,
   record block94 front94 (some rear94) joints94 frontOk94 price94 rearOk94,
   record block95 front95 (some rear95) joints95 frontOk95 price95 rearOk95,
   record block96 front96 (some rear96) joints96 frontOk96 price96 rearOk96,
   record block97 front97 (some rear97) joints97 frontOk97 price97 rearOk97,
   record block98 front98 (some rear98) joints98 frontOk98 price98 rearOk98,
   record block99 front99 (some rear99) joints99 frontOk99 price99 rearOk99,
   record block100 front100 (some rear100) joints100 frontOk100 price100 rearOk100,
   record block101 front101 (some rear101) joints101 frontOk101 price101 rearOk101,
   record block102 front102 (some rear102) joints102 frontOk102 price102 rearOk102,
   record block103 front103 (some rear103) joints103 frontOk103 price103 rearOk103,
   record block104 front104 (some rear104) joints104 frontOk104 price104 rearOk104,
   record block105 front105 (some rear105) joints105 frontOk105 price105 rearOk105,
   record block106 front106 (some rear106) joints106 frontOk106 price106 rearOk106,
   record block107 front107 (some rear107) joints107 frontOk107 price107 rearOk107,
   record block108 front108 (some rear108) joints108 frontOk108 price108 rearOk108,
   record block109 front109 (some rear109) joints109 frontOk109 price109 rearOk109,
   record block110 front110 (some rear110) joints110 frontOk110 price110 rearOk110,
   record block111 front111 (some rear111) joints111 frontOk111 price111 rearOk111,
   record block112 front112 (some rear112) joints112 frontOk112 price112 rearOk112,
   record block113 front113 (some rear113) joints113 frontOk113 price113 rearOk113,
   record block114 front114 (some rear114) joints114 frontOk114 price114 rearOk114,
   record block115 front115 (some rear115) joints115 frontOk115 price115 rearOk115,
   record block116 front116 (some rear116) joints116 frontOk116 price116 rearOk116,
   record block117 front117 (some rear117) joints117 frontOk117 price117 rearOk117,
   record block118 front118 (some rear118) joints118 frontOk118 price118 rearOk118,
   record block119 front119 (some rear119) joints119 frontOk119 price119 rearOk119,
   record block120 front120 (some rear120) joints120 frontOk120 price120 rearOk120,
   record block121 front121 (some rear121) joints121 frontOk121 price121 rearOk121,
   record block122 front122 (some rear122) joints122 frontOk122 price122 rearOk122,
   record block123 front123 (some rear123) joints123 frontOk123 price123 rearOk123,
   record block124 front124 (some rear124) joints124 frontOk124 price124 rearOk124,
   record block125 front125 (some rear125) joints125 frontOk125 price125 rearOk125,
   record block126 front126 (some rear126) joints126 frontOk126 price126 rearOk126,
   record block127 front127 (some rear127) joints127 frontOk127 price127 rearOk127,
   record block128 front128 (some rear128) joints128 frontOk128 price128 rearOk128,
   record block129 front129 (some rear129) joints129 frontOk129 price129 rearOk129,
   record block130 front130 (some rear130) joints130 frontOk130 price130 rearOk130,
   record block131 front131 (some rear131) joints131 frontOk131 price131 rearOk131,
   record block132 front132 (some rear132) joints132 frontOk132 price132 rearOk132,
   record block133 front133 (some rear133) joints133 frontOk133 price133 rearOk133,
   record block134 front134 (some rear134) joints134 frontOk134 price134 rearOk134,
   record block135 front135 (some rear135) joints135 frontOk135 price135 rearOk135,
   record block136 front136 (some rear136) joints136 frontOk136 price136 rearOk136,
   record block137 front137 (some rear137) joints137 frontOk137 price137 rearOk137,
   record block138 front138 (some rear138) joints138 frontOk138 price138 rearOk138,
   record block139 front139 (some rear139) joints139 frontOk139 price139 rearOk139,
   record block140 front140 (some rear140) joints140 frontOk140 price140 rearOk140,
   record block141 front141 (some rear141) joints141 frontOk141 price141 rearOk141,
   record block142 front142 (some rear142) joints142 frontOk142 price142 rearOk142,
   record block143 front143 (some rear143) joints143 frontOk143 price143 rearOk143,
   record block144 front144 (some rear144) joints144 frontOk144 price144 rearOk144,
   record block145 front145 (some rear145) joints145 frontOk145 price145 rearOk145,
   record block146 front146 (some rear146) joints146 frontOk146 price146 rearOk146,
   record block147 front147 (some rear147) joints147 frontOk147 price147 rearOk147,
   record block148 front148 (some rear148) joints148 frontOk148 price148 rearOk148,
   record block149 front149 (some rear149) joints149 frontOk149 price149 rearOk149,
   record block150 front150 (some rear150) joints150 frontOk150 price150 rearOk150,
   record block151 front151 (some rear151) joints151 frontOk151 price151 rearOk151,
   record block152 front152 (some rear152) joints152 frontOk152 price152 rearOk152,
   record block153 front153 (some rear153) joints153 frontOk153 price153 rearOk153,
   record block154 front154 (some rear154) joints154 frontOk154 price154 rearOk154,
   record block155 front155 (some rear155) joints155 frontOk155 price155 rearOk155,
   record block156 front156 (some rear156) joints156 frontOk156 price156 rearOk156,
   record block157 front157 (some rear157) joints157 frontOk157 price157 rearOk157,
   record block158 front158 (some rear158) joints158 frontOk158 price158 rearOk158,
   record block159 front159 (some rear159) joints159 frontOk159 price159 rearOk159,
   record block160 front160 (some rear160) joints160 frontOk160 price160 rearOk160,
   record block161 front161 (some rear161) joints161 frontOk161 price161 rearOk161,
   record block162 front162 (some rear162) joints162 frontOk162 price162 rearOk162,
   record block163 front163 (some rear163) joints163 frontOk163 price163 rearOk163,
   record block164 front164 (some rear164) joints164 frontOk164 price164 rearOk164,
   record block165 front165 (some rear165) joints165 frontOk165 price165 rearOk165,
   record block166 front166 (some rear166) joints166 frontOk166 price166 rearOk166,
   record block167 front167 (some rear167) joints167 frontOk167 price167 rearOk167,
   record block168 front168 (some rear168) joints168 frontOk168 price168 rearOk168,
   record block169 front169 (some rear169) joints169 frontOk169 price169 rearOk169,
   record block170 front170 (some rear170) joints170 frontOk170 price170 rearOk170,
   record block171 front171 (some rear171) joints171 frontOk171 price171 rearOk171,
   record block172 front172 (some rear172) joints172 frontOk172 price172 rearOk172,
   record block173 front173 (some rear173) joints173 frontOk173 price173 rearOk173,
   record block174 front174 (some rear174) joints174 frontOk174 price174 rearOk174,
   record block175 front175 (some rear175) joints175 frontOk175 price175 rearOk175,
   record block176 front176 (some rear176) joints176 frontOk176 price176 rearOk176,
   record block177 front177 (some rear177) joints177 frontOk177 price177 rearOk177,
   record block178 front178 (some rear178) joints178 frontOk178 price178 rearOk178,
   record block179 front179 (some rear179) joints179 frontOk179 price179 rearOk179,
   record block180 front180 (some rear180) joints180 frontOk180 price180 rearOk180,
   record block181 front181 (some rear181) joints181 frontOk181 price181 rearOk181,
   record block182 front182 (some rear182) joints182 frontOk182 price182 rearOk182,
   record block183 front183 (some rear183) joints183 frontOk183 price183 rearOk183,
   record block184 front184 (some rear184) joints184 frontOk184 price184 rearOk184,
   record block185 front185 (some rear185) joints185 frontOk185 price185 rearOk185,
   record block186 front186 (some rear186) joints186 frontOk186 price186 rearOk186,
   record block187 front187 (some rear187) joints187 frontOk187 price187 rearOk187,
   record block188 front188 (some rear188) joints188 frontOk188 price188 rearOk188,
   record block189 front189 (some rear189) joints189 frontOk189 price189 rearOk189,
   record block190 front190 (some rear190) joints190 frontOk190 price190 rearOk190,
   record block191 front191 (some rear191) joints191 frontOk191 price191 rearOk191,
   record block192 front192 (some rear192) joints192 frontOk192 price192 rearOk192,
   record block193 front193 (some rear193) joints193 frontOk193 price193 rearOk193,
   record block194 front194 (some rear194) joints194 frontOk194 price194 rearOk194,
   record block195 front195 (some rear195) joints195 frontOk195 price195 rearOk195,
   record block196 front196 (some rear196) joints196 frontOk196 price196 rearOk196,
   record block197 front197 (some rear197) joints197 frontOk197 price197 rearOk197,
   record block198 front198 (some rear198) joints198 frontOk198 price198 rearOk198,
   record block199 front199 (some rear199) joints199 frontOk199 price199 rearOk199]

theorem same : entries.map Entry.block = Grid.Table.rows := by rfl

theorem located {b : Grid.Block} (h : b ∈ Grid.Table.rows) :
    ∃ e : Entry, e ∈ entries ∧ e.block = b := by
  rw [← same] at h
  exact List.mem_map.mp h

/-- Only the regular fees remain on the arithmetic side. Each
entry already has a proof of all the other scalar tests. -/
def Fees (F : Cost) : Prop := ∀ e ∈ entries, e.needs F

end Subthree.Numeric
