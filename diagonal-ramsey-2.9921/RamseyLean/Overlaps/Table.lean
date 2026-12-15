module

public import Overlaps.Table.Rows004
public import Overlaps.Table.Rows024
public import Overlaps.Table.Rows044
public import Overlaps.Table.Rows064
public import Overlaps.Table.Rows084
public import Overlaps.Table.Rows104
public import Overlaps.Table.Rows124
public import Overlaps.Table.Rows144
public import Overlaps.Table.Rows164
public import Overlaps.Table.Rows184

@[expose] public section
namespace Overlaps.Cert.Table

def rows : List Block := [block4, block5, block6, block7, block8, block9, block10, block11, block12, block13, block14, block15, block16, block17, block18, block19, block20, block21, block22, block23, block24, block25, block26, block27, block28, block29, block30, block31, block32, block33, block34, block35, block36, block37, block38, block39, block40, block41, block42, block43, block44, block45, block46, block47, block48, block49, block50, block51, block52, block53, block54, block55, block56, block57, block58, block59, block60, block61, block62, block63, block64, block65, block66, block67, block68, block69, block70, block71, block72, block73, block74, block75, block76, block77, block78, block79, block80, block81, block82, block83, block84, block85, block86, block87, block88, block89, block90, block91, block92, block93, block94, block95, block96, block97, block98, block99, block100, block101, block102, block103, block104, block105, block106, block107, block108, block109, block110, block111, block112, block113, block114, block115, block116, block117, block118, block119, block120, block121, block122, block123, block124, block125, block126, block127, block128, block129, block130, block131, block132, block133, block134, block135, block136, block137, block138, block139, block140, block141, block142, block143, block144, block145, block146, block147, block148, block149, block150, block151, block152, block153, block154, block155, block156, block157, block158, block159, block160, block161, block162, block163, block164, block165, block166, block167, block168, block169, block170, block171, block172, block173, block174, block175, block176, block177, block178, block179, block180, block181, block182, block183, block184, block185, block186, block187, block188, block189, block190, block191, block192, block193, block194, block195, block196, block197, block198, block199]

set_option maxRecDepth 4096 in
theorem ordered : rows.map Block.i = List.range' 4 196 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem certified : rows.all Block.ok = true := by
  simp only [rows, List.all_cons, List.all_nil, Bool.and_true,
    ok4, ok5, ok6, ok7, ok8, ok9, ok10, ok11, ok12, ok13, ok14, ok15, ok16, ok17, ok18, ok19, ok20, ok21, ok22, ok23, ok24, ok25, ok26, ok27, ok28, ok29, ok30, ok31, ok32, ok33, ok34, ok35, ok36, ok37, ok38, ok39, ok40, ok41, ok42, ok43, ok44, ok45, ok46, ok47, ok48, ok49, ok50, ok51, ok52, ok53, ok54, ok55, ok56, ok57, ok58, ok59, ok60, ok61, ok62, ok63, ok64, ok65, ok66, ok67, ok68, ok69, ok70, ok71, ok72, ok73, ok74, ok75, ok76, ok77, ok78, ok79, ok80, ok81, ok82, ok83, ok84, ok85, ok86, ok87, ok88, ok89, ok90, ok91, ok92, ok93, ok94, ok95, ok96, ok97, ok98, ok99, ok100, ok101, ok102, ok103, ok104, ok105, ok106, ok107, ok108, ok109, ok110, ok111, ok112, ok113, ok114, ok115, ok116, ok117, ok118, ok119, ok120, ok121, ok122, ok123, ok124, ok125, ok126, ok127, ok128, ok129, ok130, ok131, ok132, ok133, ok134, ok135, ok136, ok137, ok138, ok139, ok140, ok141, ok142, ok143, ok144, ok145, ok146, ok147, ok148, ok149, ok150, ok151, ok152, ok153, ok154, ok155, ok156, ok157, ok158, ok159, ok160, ok161, ok162, ok163, ok164, ok165, ok166, ok167, ok168, ok169, ok170, ok171, ok172, ok173, ok174, ok175, ok176, ok177, ok178, ok179, ok180, ok181, ok182, ok183, ok184, ok185, ok186, ok187, ok188, ok189, ok190, ok191, ok192, ok193, ok194, ok195, ok196, ok197, ok198, ok199]

theorem lookup {i : ℕ} (h : 4 ≤ i) (h' : i < 200) :
    ∃ b : Block, b.i = i ∧ b.ok = true := by
  have hmem : i ∈ rows.map Block.i := by
    rw [ordered]
    exact List.mem_range'.mpr ⟨i-4, by omega, by omega⟩
  obtain ⟨b,hb,e⟩ := List.mem_map.mp hmem
  exact ⟨b,e,List.all_eq_true.mp certified b hb⟩

end Overlaps.Cert.Table
