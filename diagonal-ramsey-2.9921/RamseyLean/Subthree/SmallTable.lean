import Subthree.Small.Rows0000
import Subthree.Small.Rows0235
import Subthree.Small.Rows0265
import Subthree.Small.Rows0295
import Subthree.Small.Rows0325
import Subthree.Small.Rows0355
import Subthree.Small.Rows0385
import Subthree.Small.Rows0415
import Subthree.Small.Rows0445
import Subthree.Small.Rows0475
import Subthree.Small.Rows0505
import Subthree.Small.Rows0535
import Subthree.Small.Rows0565
import Subthree.Small.Rows0595
import Subthree.Small.Rows0625
import Subthree.Small.Rows0655
import Subthree.Small.Rows0685
import Subthree.Small.Rows0715
import Subthree.Small.Rows0745
import Subthree.Small.Rows0775
import Subthree.Small.Rows1000
import Subthree.Small.Rows1036
import Subthree.Small.Rows1072
import Subthree.Small.Rows1108
import Subthree.Small.Rows1144
import Subthree.Small.Rows1180
import Subthree.Small.Rows1216
import Subthree.Small.Rows1252
import Subthree.Small.Rows1288

namespace Subthree.Regular.Enclose

theorem small_all : Complete small 0 1324 :=
  (Complete.join (Complete.join (Complete.join (Complete.join small_0000_0235 (Complete.join small_0235_0265 small_0265_0295)) (Complete.join (Complete.join small_0295_0325 small_0325_0355) (Complete.join small_0355_0385 small_0385_0415))) (Complete.join (Complete.join small_0415_0445 (Complete.join small_0445_0475 small_0475_0505)) (Complete.join (Complete.join small_0505_0535 small_0535_0565) (Complete.join small_0565_0595 small_0595_0625)))) (Complete.join (Complete.join (Complete.join small_0625_0655 (Complete.join small_0655_0685 small_0685_0715)) (Complete.join (Complete.join small_0715_0745 small_0745_0775) (Complete.join small_0775_1000 small_1000_1036))) (Complete.join (Complete.join (Complete.join small_1036_1072 small_1072_1108) (Complete.join small_1108_1144 small_1144_1180)) (Complete.join (Complete.join small_1180_1216 small_1216_1252) (Complete.join small_1252_1288 small_1288_1324)))))

end Subthree.Regular.Enclose
