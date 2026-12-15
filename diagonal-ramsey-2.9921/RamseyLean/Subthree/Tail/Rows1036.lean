import Subthree.PriceTail

/-! Certified tail tests on the half-open index interval [1036,1072). -/
namespace Subthree.Regular.Enclose
set_option maxRecDepth 60000
set_option maxHeartbeats 4000000000

theorem tail_1036_1037 : Complete tail 1036 1037 :=
  of_batch [22817381846757807599929510570799833261057079983325] (by decide +kernel)

theorem tail_1037_1038 : Complete tail 1037 1038 :=
  of_batch [23173702557007861966326110423181160231042318116022] (by decide +kernel)

theorem tail_1038_1039 : Complete tail 1038 1039 :=
  of_batch [23515249889678593344691810281853049171028185304916] (by decide +kernel)

theorem tail_1039_1040 : Complete tail 1039 1040 :=
  of_batch [23843164934887073775200510146270862371014627086236] (by decide +kernel)

theorem tail_1040_1041 : Complete tail 1040 1041 :=
  of_batch [24156782278076724245573610016650861861001665086185] (by decide +kernel)

theorem tail_1041_1042 : Complete tail 1041 1042 :=
  of_batch [24463462135956214976606709889903839570988990383956] (by decide +kernel)

theorem tail_1042_1043 : Complete tail 1042 1043 :=
  of_batch [24764019619734291990522609765652818520976565281851] (by decide +kernel)

theorem tail_1043_1044 : Complete tail 1043 1044 :=
  of_batch [25058352446814197137781209643904290470964390429046] (by decide +kernel)

theorem tail_1044_1045 : Complete tail 1044 1045 :=
  of_batch [25350144351489595583491009523100633980952310063397] (by decide +kernel)

theorem tail_1045_1046 : Complete tail 1045 1046 :=
  of_batch [25606309410400087468982609416930182620941693018261] (by decide +kernel)

theorem tail_1046_1047 : Complete tail 1046 1047 :=
  of_batch [25899327034726566339574409295317828150929531782814] (by decide +kernel)

theorem tail_1047_1048 : Complete tail 1047 1048 :=
  of_batch [26182122006600090180805309177743089620917774308961] (by decide +kernel)

theorem tail_1048_1049 : Complete tail 1048 1049 :=
  of_batch [26458055765065160290491209062791789110906279178910] (by decide +kernel)

theorem tail_1049_1050 : Complete tail 1049 1050 :=
  of_batch [26726705049748720648440308950624538040895062453803] (by decide +kernel)

theorem tail_1050_1051 : Complete tail 1050 1051 :=
  of_batch [26995530885230787574977008838103000640883810300063] (by decide +kernel)

theorem tail_1051_1052 : Complete tail 1051 1052 :=
  of_batch [27259491510007242675971008727312072200872731207219] (by decide +kernel)

theorem tail_1052_1053 : Complete tail 1052 1053 :=
  of_batch [27514976881831617052622108619758494010861975849400] (by decide +kernel)

theorem tail_1053_1054 : Complete tail 1053 1054 :=
  of_batch [27739401535521970200984508524996330700852499633069] (by decide +kernel)

theorem tail_1054_1055 : Complete tail 1054 1055 :=
  of_batch [27995141185812540492167208416658324360841665832435] (by decide +kernel)

theorem tail_1055_1056 : Complete tail 1055 1056 :=
  of_batch [28241909873311608629608408311734023310831173402330] (by decide +kernel)

theorem tail_1056_1057 : Complete tail 1056 1057 :=
  of_batch [28483638382086954877928208208554345560820855434555] (by decide +kernel)

theorem tail_1057_1058 : Complete tail 1057 1058 :=
  of_batch [28718864258946257301147508107742653630810774265362] (by decide +kernel)

theorem tail_1058_1059 : Complete tail 1058 1059 :=
  of_batch [28953891035855292428237408006585444660800658544465] (by decide +kernel)

theorem tail_1059_1060 : Complete tail 1059 1060 :=
  of_batch [29176804836097866396608407910216357410791021635740] (by decide +kernel)

theorem tail_1060_1061 : Complete tail 1060 1061 :=
  of_batch [29381096318724094083181707821510948630782151094862] (by decide +kernel)

theorem tail_1061_1062 : Complete tail 1061 1062 :=
  of_batch [29600477381107799645479507725815993720772581599371] (by decide +kernel)

theorem tail_1062_1063 : Complete tail 1062 1063 :=
  of_batch [29825759830341688975870307627046726420762704672641] (by decide +kernel)

theorem tail_1063_1064 : Complete tail 1063 1064 :=
  of_batch [30043239976963847897395407531188170260753118817025] (by decide +kernel)

theorem tail_1064_1065 : Complete tail 1064 1065 :=
  of_batch [30255576725582143333988607437084519270743708451926] (by decide +kernel)

theorem tail_1065_1066 : Complete tail 1065 1066 :=
  of_batch [30465899276315799932077407343345983630734334598362] (by decide +kernel)

theorem tail_1066_1067 : Complete tail 1066 1067 :=
  of_batch [30663649855970711632511707254705280080725470528007] (by decide +kernel)

theorem tail_1067_1068 : Complete tail 1067 1068 :=
  of_batch [30867403936052504425747707162833440310716283344030] (by decide +kernel)

theorem tail_1068_1069 : Complete tail 1068 1069 :=
  of_batch [30802217766498096449091307192286979690719228697968] (by decide +kernel)

theorem tail_1069_1070 : Complete tail 1069 1070 :=
  of_batch [32817000632522995116624806249559339730624955933972] (by decide +kernel)

theorem tail_1070_1071 : Complete tail 1070 1071 :=
  of_batch [30802217766498096449091307192286979690719228697968] (by decide +kernel)

theorem tail_1071_1072 : Complete tail 1071 1072 :=
  of_batch [33720469615881962020979105798734220900579873422089] (by decide +kernel)

theorem tail_1036_1072 : Complete tail 1036 1072 :=
  (Complete.join (Complete.join (Complete.join (Complete.join (Complete.join tail_1036_1037 tail_1037_1038) (Complete.join tail_1038_1039 tail_1039_1040)) (Complete.join (Complete.join tail_1040_1041 tail_1041_1042) (Complete.join tail_1042_1043 (Complete.join tail_1043_1044 tail_1044_1045)))) (Complete.join (Complete.join (Complete.join tail_1045_1046 tail_1046_1047) (Complete.join tail_1047_1048 tail_1048_1049)) (Complete.join (Complete.join tail_1049_1050 tail_1050_1051) (Complete.join tail_1051_1052 (Complete.join tail_1052_1053 tail_1053_1054))))) (Complete.join (Complete.join (Complete.join (Complete.join tail_1054_1055 tail_1055_1056) (Complete.join tail_1056_1057 tail_1057_1058)) (Complete.join (Complete.join tail_1058_1059 tail_1059_1060) (Complete.join tail_1060_1061 (Complete.join tail_1061_1062 tail_1062_1063)))) (Complete.join (Complete.join (Complete.join tail_1063_1064 tail_1064_1065) (Complete.join tail_1065_1066 tail_1066_1067)) (Complete.join (Complete.join tail_1067_1068 tail_1068_1069) (Complete.join tail_1069_1070 (Complete.join tail_1070_1071 tail_1071_1072))))))

end Subthree.Regular.Enclose
