import Subthree.TailTable
import Subthree.TailSound

/-! The entire range of inverse square roots below one eighth, including the endpoint. -/
namespace Subthree.Regular
open Real Finset Numeric

namespace Enclose

theorem tail_ranks : Covered (fun p => p.Tail normalBell) :=
  tail_sound tail_all

end Enclose
end Subthree.Regular
