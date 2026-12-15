import Subthree.PriceTail

/-! Certified tail tests on the half-open index interval [1000,1036). -/
namespace Subthree.Regular.Enclose
set_option maxRecDepth 60000
set_option maxHeartbeats 4000000000

theorem tail_1000_1001 : Complete tail 1000 1001 :=
  of_batch [6597453741675738571393218971282902891897128290288] (by decide +kernel)

theorem tail_1001_1002 : Complete tail 1001 1002 :=
  of_batch [6560113826019746823885719001177323801900117732379] (by decide +kernel)

theorem tail_1002_1003 : Complete tail 1002 1003 :=
  of_batch [6692741279917758508793118895545002661889554500265] (by decide +kernel)

theorem tail_1003_1004 : Complete tail 1003 1004 :=
  of_batch [7115720256351393310668618568388167411856838816740] (by decide +kernel)

theorem tail_1004_1005 : Complete tail 1004 1005 :=
  of_batch [7639912825362101070927318181559118871818155911886] (by decide +kernel)

theorem tail_1005_1006 : Complete tail 1005 1006 :=
  of_batch [8196336884741405444100817790695993681779069599367] (by decide +kernel)

theorem tail_1006_1007 : Complete tail 1006 1007 :=
  of_batch [8765634766831825308583117409151136131740915113612] (by decide +kernel)

theorem tail_1007_1008 : Complete tail 1007 1008 :=
  of_batch [9344340599849738860057817037962179681703796217967] (by decide +kernel)

theorem tail_1008_1009 : Complete tail 1008 1009 :=
  of_batch [9925397156579473262262516680136757451668013675744] (by decide +kernel)

theorem tail_1009_1010 : Complete tail 1009 1010 :=
  of_batch [10496230969357218903940616341452905791634145290578] (by decide +kernel)

theorem tail_1010_1011 : Complete tail 1010 1011 :=
  of_batch [11058532120338003402102116018922468001601892246799] (by decide +kernel)

theorem tail_1011_1012 : Complete tail 1011 1012 :=
  of_batch [11604954417891853112192615714958102811571495810280] (by decide +kernel)

theorem tail_1012_1013 : Complete tail 1012 1013 :=
  of_batch [12143687604044698155162715423502564381542350256437] (by decide +kernel)

theorem tail_1013_1014 : Complete tail 1013 1014 :=
  of_batch [12668209182978306177476515146854535101514685453509] (by decide +kernel)

theorem tail_1014_1015 : Complete tail 1014 1015 :=
  of_batch [13177553247411504178144314884332583381488433258337] (by decide +kernel)

theorem tail_1015_1016 : Complete tail 1015 1016 :=
  of_batch [13676975227260300901378714632278524941463227852493] (by decide +kernel)

theorem tail_1016_1017 : Complete tail 1016 1017 :=
  of_batch [14164342321890777385194214390996840941439099684093] (by decide +kernel)

theorem tail_1017_1018 : Complete tail 1017 1018 :=
  of_batch [14639557733435587505375314159833008711415983300870] (by decide +kernel)

theorem tail_1018_1019 : Complete tail 1018 1019 :=
  of_batch [15105046581104243134467513937020873421393702087341] (by decide +kernel)

theorem tail_1019_1020 : Complete tail 1019 1020 :=
  of_batch [15560101755356065087397213722402082061372240208205] (by decide +kernel)

theorem tail_1020_1021 : Complete tail 1020 1021 :=
  of_batch [16004287386782266807824813515731609991351573160998] (by decide +kernel)

theorem tail_1021_1022 : Complete tail 1021 1022 :=
  of_batch [16439774574684734096463513315614707951331561470794] (by decide +kernel)

theorem tail_1022_1023 : Complete tail 1022 1023 :=
  of_batch [16866104567063623624880113121933483891312193348388] (by decide +kernel)

theorem tail_1023_1024 : Complete tail 1023 1024 :=
  of_batch [17279283156735831585432612936176979731293617697972] (by decide +kernel)

theorem tail_1024_1025 : Complete tail 1024 1025 :=
  of_batch [17688544087711301330354212753936250661275393625065] (by decide +kernel)

theorem tail_1025_1026 : Complete tail 1025 1026 :=
  of_batch [18251440316911025689807112505899842841250589984283] (by decide +kernel)

theorem tail_1026_1027 : Complete tail 1026 1027 :=
  of_batch [18777155285928410149138412276731374441227673137443] (by decide +kernel)

theorem tail_1027_1028 : Complete tail 1027 1028 :=
  of_batch [19271874550684214206067912063041879241206304187923] (by decide +kernel)

theorem tail_1028_1029 : Complete tail 1028 1029 :=
  of_batch [19740199152171565803960411862331390311186233139030] (by decide +kernel)

theorem tail_1029_1030 : Complete tail 1029 1030 :=
  of_batch [20185633961299757031376911672707410261167270741025] (by decide +kernel)

theorem tail_1030_1031 : Complete tail 1030 1031 :=
  of_batch [20610921743326046314402611492697992821149269799281] (by decide +kernel)

theorem tail_1031_1032 : Complete tail 1031 1032 :=
  of_batch [21018252956915998787325211321134255561132113425555] (by decide +kernel)

theorem tail_1032_1033 : Complete tail 1032 1033 :=
  of_batch [21409399886497362229034611157074707691115707470768] (by decide +kernel)

theorem tail_1033_1034 : Complete tail 1033 1034 :=
  of_batch [21785838846332765081095110999740799421099974079941] (by decide +kernel)

theorem tail_1034_1035 : Complete tail 1034 1035 :=
  of_batch [22148803509657943986727210848485381611084848538160] (by decide +kernel)

theorem tail_1035_1036 : Complete tail 1035 1036 :=
  of_batch [22445049468026722905645110725311898371072531189836] (by decide +kernel)

theorem tail_1000_1036 : Complete tail 1000 1036 :=
  (Complete.join (Complete.join (Complete.join (Complete.join (Complete.join tail_1000_1001 tail_1001_1002) (Complete.join tail_1002_1003 tail_1003_1004)) (Complete.join (Complete.join tail_1004_1005 tail_1005_1006) (Complete.join tail_1006_1007 (Complete.join tail_1007_1008 tail_1008_1009)))) (Complete.join (Complete.join (Complete.join tail_1009_1010 tail_1010_1011) (Complete.join tail_1011_1012 tail_1012_1013)) (Complete.join (Complete.join tail_1013_1014 tail_1014_1015) (Complete.join tail_1015_1016 (Complete.join tail_1016_1017 tail_1017_1018))))) (Complete.join (Complete.join (Complete.join (Complete.join tail_1018_1019 tail_1019_1020) (Complete.join tail_1020_1021 tail_1021_1022)) (Complete.join (Complete.join tail_1022_1023 tail_1023_1024) (Complete.join tail_1024_1025 (Complete.join tail_1025_1026 tail_1026_1027)))) (Complete.join (Complete.join (Complete.join tail_1027_1028 tail_1028_1029) (Complete.join tail_1029_1030 tail_1030_1031)) (Complete.join (Complete.join tail_1031_1032 tail_1032_1033) (Complete.join tail_1033_1034 (Complete.join tail_1034_1035 tail_1035_1036))))))

end Subthree.Regular.Enclose
