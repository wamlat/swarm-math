import Subthree.Tail.Rows0000
import Subthree.Tail.Rows0235
import Subthree.Tail.Rows0265
import Subthree.Tail.Rows0295
import Subthree.Tail.Rows0325
import Subthree.Tail.Rows0355
import Subthree.Tail.Rows0385
import Subthree.Tail.Rows0415
import Subthree.Tail.Rows0445
import Subthree.Tail.Rows0475
import Subthree.Tail.Rows0505
import Subthree.Tail.Rows0535
import Subthree.Tail.Rows0565
import Subthree.Tail.Rows0595
import Subthree.Tail.Rows0625
import Subthree.Tail.Rows0655
import Subthree.Tail.Rows0685
import Subthree.Tail.Rows0715
import Subthree.Tail.Rows0745
import Subthree.Tail.Rows0775
import Subthree.Tail.Rows1000
import Subthree.Tail.Rows1036
import Subthree.Tail.Rows1072
import Subthree.Tail.Rows1108
import Subthree.Tail.Rows1144
import Subthree.Tail.Rows1180
import Subthree.Tail.Rows1216
import Subthree.Tail.Rows1252
import Subthree.Tail.Rows1288

namespace Subthree.Regular.Enclose

theorem tail_all : Complete tail 0 1324 :=
  (Complete.join (Complete.join (Complete.join (Complete.join tail_0000_0235 (Complete.join tail_0235_0265 tail_0265_0295)) (Complete.join (Complete.join tail_0295_0325 tail_0325_0355) (Complete.join tail_0355_0385 tail_0385_0415))) (Complete.join (Complete.join tail_0415_0445 (Complete.join tail_0445_0475 tail_0475_0505)) (Complete.join (Complete.join tail_0505_0535 tail_0535_0565) (Complete.join tail_0565_0595 tail_0595_0625)))) (Complete.join (Complete.join (Complete.join tail_0625_0655 (Complete.join tail_0655_0685 tail_0685_0715)) (Complete.join (Complete.join tail_0715_0745 tail_0745_0775) (Complete.join tail_0775_1000 tail_1000_1036))) (Complete.join (Complete.join (Complete.join tail_1036_1072 tail_1072_1108) (Complete.join tail_1108_1144 tail_1144_1180)) (Complete.join (Complete.join tail_1180_1216 tail_1216_1252) (Complete.join tail_1252_1288 tail_1288_1324)))))

end Subthree.Regular.Enclose
