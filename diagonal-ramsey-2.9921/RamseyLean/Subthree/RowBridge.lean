import Subthree.RowCertificate

/-! Discharge the first completed comparison and isolate the
remaining rows from the graph limit. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Sampling
open scoped FourierTransform ComplexConjugate

namespace Cells
open Kernel

namespace Values

namespace Series

namespace Vertex

namespace Cache
open Tables

open Kernel Tables

structure Remaining : Prop where
  pair : ∀ w, ∀ h : w ∈ pairs, w ≠ Rows.R038.row →
    Packed.Proved (valid_wide w.band) (valid_narrow w.band)
      (pairForm w h) 92 359 w.intermediate
  single : ∀ w, ∀ h : w ∈ solo,
    Packed.Proved valid_unit valid_null (soloForm w h) 145 1599 w.intermediate

theorem Remaining.fourier (r : Remaining) : FourierBounds := by
  constructor
  · intro w h
    by_cases he : w = Rows.R038.row
    · subst w
      exact Rows.R038.valid
    exact pair_of_cover (r.pair w h he)
  exact fun w h => single_of_cover (r.single w h)

end Cache

end Vertex

end Series

end Values

end Cells

end Sampling

end Subthree.Marginal.Extreme

namespace Subthree
open Regular Numeric Marginal Marginal.Extreme

theorem of_remaining (rows : Sampling.Cells.Values.Series.Vertex.Cache.Remaining)
    (build : ∀ {s : Setting} (P : Plan s), Listed P → ∀ r : Run P, Lift r)
    (represent : ∀ {s : Setting} (P : Plan s) (hp : Listed P) (r : Run P),
      (build P hp r).Represented)
    (uses : ∀ {s : Setting} (P : Plan s) (hp : Listed P) (r : Run P),
      Uses (build P hp r) cost) : Conclusion :=
  of_fourier rows.fourier build represent uses

end Subthree
