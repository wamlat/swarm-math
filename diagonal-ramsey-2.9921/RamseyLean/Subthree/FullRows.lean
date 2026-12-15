import Subthree.RowBridge
import Subthree.Routes.Row000
import Subthree.Routes.Row001
import Subthree.Routes.Row002
import Subthree.Routes.Row003
import Subthree.Routes.Row004
import Subthree.Routes.Row005
import Subthree.Routes.Row006
import Subthree.Routes.Row007
import Subthree.Routes.Row008
import Subthree.Routes.Row009
import Subthree.Routes.Row010
import Subthree.Routes.Row011
import Subthree.Routes.Row012
import Subthree.Routes.Row013
import Subthree.Routes.Row014
import Subthree.Routes.Row015
import Subthree.Routes.Row016
import Subthree.Routes.Row017
import Subthree.Routes.Row018
import Subthree.Routes.Row019
import Subthree.Routes.Row020
import Subthree.Routes.Row021
import Subthree.Routes.Row022
import Subthree.Routes.Row023
import Subthree.Routes.Row024
import Subthree.Routes.Row025
import Subthree.Routes.Row026
import Subthree.Routes.Row027
import Subthree.Routes.Row028
import Subthree.Routes.Row029
import Subthree.Routes.Row030
import Subthree.Routes.Row031
import Subthree.Routes.Row032
import Subthree.Routes.Row033
import Subthree.Routes.Row034
import Subthree.Routes.Row035
import Subthree.Routes.Row036
import Subthree.Routes.Row037
import Subthree.Routes.Row038
import Subthree.Routes.Row039
import Subthree.Routes.Row040
import Subthree.Routes.Row041
import Subthree.Routes.Row042
import Subthree.Routes.Row043
import Subthree.Routes.Row044
import Subthree.Routes.Row045
import Subthree.Routes.Row046
import Subthree.Routes.Row047
import Subthree.Routes.Row048
import Subthree.Routes.Row049
import Subthree.Routes.Row050
import Subthree.Routes.Row051
import Subthree.Routes.Row052
import Subthree.Routes.Row053
import Subthree.Routes.Row054
import Subthree.Routes.Row055
import Subthree.Routes.Row056
import Subthree.Routes.Row057
import Subthree.Routes.Row058
import Subthree.Routes.Row059
import Subthree.Routes.Row060
import Subthree.Routes.Row061
import Subthree.Routes.Row062
import Subthree.Routes.Row063
import Subthree.Routes.Row064
import Subthree.Routes.Row065
import Subthree.Routes.Row066
import Subthree.Routes.Row067
import Subthree.Routes.Row068

/-! Every row of both lists carries a checked bound for the
independent expectation. List coverage is proved directly, in
the order of the original statements. -/
noncomputable section
namespace Subthree.Marginal
open Extreme.Sampling.Cells.Values.Series.Vertex.Cache

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem checked_pairs : ∀ w ∈ pairs, w.Valid := by
  refine List.forall_mem_cons.mpr ⟨pair_of_cover (Rows.R007.proved Rows.R007.member),?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_of_cover (Rows.R008.proved Rows.R008.member),?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_of_cover (Rows.R009.proved Rows.R009.member),?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_of_cover (Rows.R010.proved Rows.R010.member),?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_of_cover (Rows.R011.proved Rows.R011.member),?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_of_cover (Rows.R012.proved Rows.R012.member),?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_of_cover (Rows.R013.proved Rows.R013.member),?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_of_cover (Rows.R014.proved Rows.R014.member),?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_of_cover (Rows.R015.proved Rows.R015.member),?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_of_cover (Rows.R016.proved Rows.R016.member),?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_of_cover (Rows.R017.proved Rows.R017.member),?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_of_cover (Rows.R018.proved Rows.R018.member),?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_of_cover (Rows.R019.proved Rows.R019.member),?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_of_cover (Rows.R020.proved Rows.R020.member),?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_of_cover (Rows.R021.proved Rows.R021.member),?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_of_cover (Rows.R022.proved Rows.R022.member),?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_of_cover (Rows.R023.proved Rows.R023.member),?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_of_cover (Rows.R024.proved Rows.R024.member),?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_of_cover (Rows.R025.proved Rows.R025.member),?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_of_cover (Rows.R026.proved Rows.R026.member),?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_of_cover (Rows.R027.proved Rows.R027.member),?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_of_cover (Rows.R028.proved Rows.R028.member),?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_of_cover (Rows.R029.proved Rows.R029.member),?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_of_cover (Rows.R030.proved Rows.R030.member),?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_of_cover (Rows.R031.proved Rows.R031.member),?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_of_cover (Rows.R032.proved Rows.R032.member),?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_of_cover (Rows.R033.proved Rows.R033.member),?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_of_cover (Rows.R034.proved Rows.R034.member),?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_of_cover (Rows.R035.proved Rows.R035.member),?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_of_cover (Rows.R036.proved Rows.R036.member),?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_of_cover (Rows.R037.proved Rows.R037.member),?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_of_cover (Rows.R038.proved Rows.R038.member),?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_of_cover (Rows.R039.proved Rows.R039.member),?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_of_cover (Rows.R040.proved Rows.R040.member),?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_of_cover (Rows.R041.proved Rows.R041.member),?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_of_cover (Rows.R042.proved Rows.R042.member),?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_of_cover (Rows.R043.proved Rows.R043.member),?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_of_cover (Rows.R044.proved Rows.R044.member),?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_of_cover (Rows.R045.proved Rows.R045.member),?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_of_cover (Rows.R046.proved Rows.R046.member),?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_of_cover (Rows.R047.proved Rows.R047.member),?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_of_cover (Rows.R048.proved Rows.R048.member),?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_of_cover (Rows.R049.proved Rows.R049.member),?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_of_cover (Rows.R050.proved Rows.R050.member),?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_of_cover (Rows.R051.proved Rows.R051.member),?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_of_cover (Rows.R052.proved Rows.R052.member),?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_of_cover (Rows.R053.proved Rows.R053.member),?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_of_cover (Rows.R054.proved Rows.R054.member),?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_of_cover (Rows.R055.proved Rows.R055.member),?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_of_cover (Rows.R056.proved Rows.R056.member),?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_of_cover (Rows.R057.proved Rows.R057.member),?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_of_cover (Rows.R058.proved Rows.R058.member),?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_of_cover (Rows.R059.proved Rows.R059.member),?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_of_cover (Rows.R060.proved Rows.R060.member),?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_of_cover (Rows.R061.proved Rows.R061.member),?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_of_cover (Rows.R062.proved Rows.R062.member),?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_of_cover (Rows.R063.proved Rows.R063.member),?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_of_cover (Rows.R064.proved Rows.R064.member),?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_of_cover (Rows.R065.proved Rows.R065.member),?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_of_cover (Rows.R066.proved Rows.R066.member),?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_of_cover (Rows.R067.proved Rows.R067.member),?_⟩
  refine List.forall_mem_cons.mpr ⟨pair_of_cover (Rows.R068.proved Rows.R068.member),?_⟩
  exact List.forall_mem_nil _

theorem checked_solo : ∀ w ∈ solo, w.Valid := by
  refine List.forall_mem_cons.mpr ⟨single_of_cover (Rows.R000.proved Rows.R000.member),?_⟩
  refine List.forall_mem_cons.mpr ⟨single_of_cover (Rows.R001.proved Rows.R001.member),?_⟩
  refine List.forall_mem_cons.mpr ⟨single_of_cover (Rows.R002.proved Rows.R002.member),?_⟩
  refine List.forall_mem_cons.mpr ⟨single_of_cover (Rows.R003.proved Rows.R003.member),?_⟩
  refine List.forall_mem_cons.mpr ⟨single_of_cover (Rows.R004.proved Rows.R004.member),?_⟩
  refine List.forall_mem_cons.mpr ⟨single_of_cover (Rows.R005.proved Rows.R005.member),?_⟩
  refine List.forall_mem_cons.mpr ⟨single_of_cover (Rows.R006.proved Rows.R006.member),?_⟩
  exact List.forall_mem_nil _

theorem checked_fourier : FourierBounds := ⟨checked_pairs,checked_solo⟩

end Subthree.Marginal

namespace Subthree
open Regular Numeric Marginal Marginal.Extreme

theorem of_checked_rows
    (build : ∀ {s : Setting} (P : Plan s), Listed P → ∀ r : Run P, Lift r)
    (represent : ∀ {s : Setting} (P : Plan s) (hp : Listed P) (r : Run P),
      (build P hp r).Represented)
    (uses : ∀ {s : Setting} (P : Plan s) (hp : Listed P) (r : Run P),
      Uses (build P hp r) cost) : Conclusion :=
  of_fourier checked_fourier build represent uses

end Subthree
