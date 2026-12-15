import Subthree.SmallTable
import Subthree.SmallSound

/-! The complete set of small ranks. -/
namespace Subthree.Regular
open Real Finset Numeric

namespace Enclose

theorem small_ranks : Covered (fun p => p.Small gammaFamily) :=
  small_sound small_all

end Enclose
end Subthree.Regular
