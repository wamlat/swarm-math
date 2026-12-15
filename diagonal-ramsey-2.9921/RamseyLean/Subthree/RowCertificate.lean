import Subthree.Routes.Row038
import Subthree.SegmentBridge

/-! A verified subdivision implies the original independent-law
bound on one row, including the contour and spectral arguments. -/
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

open Kernel Tables Arithmetic

theorem pair_of_cover {w : PairRow} {h : w ∈ pairs}
    (hp : Packed.Proved (valid_wide w.band) (valid_narrow w.band)
      (pairForm w h) 92 359 w.intermediate) : w.Valid := by
  have g : GridFloor (wide w.band) (narrow w.band) (pairForm w h)
      pairStep 359 w.intermediate := by
    simpa only [Packed.step,Nat.cast_ofNat,pairStep] using hp.floor (by decide) (by decide)
  have hf := g.floor le_rfl (cap_high w.band)
    (valid_wide w.band).total (valid_narrow w.band).total
    pair_mem (by decide) (V := 5) (by cases w.band <;> norm_num [narrow,Band.U])
    (pair_slack w h)
  intro ν η _ _ d e h₁ h₂ h₃ h₄ hd he
  have hv : Extreme.Valid (wide w.band) d := ⟨⟨h₁,h₂⟩,hd⟩
  have hw : Extreme.Valid (narrow w.band) e := ⟨⟨h₃,h₄⟩,he⟩
  have hh := spectral_floor le_rfl (cap_high w.band)
    (Inverse.signs.pair w h) (Inverse.signs.reverse w h) hv hw hf
  rw [lintegral_congr (pair_score w h),expectation_nn _ d e hd
    (fun i => (he i).trans (cap_high w.band))]
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by unfold PairRow.bound; positivity)).mpr hh

theorem single_of_cover {w : SoloRow} {h : w ∈ solo}
    (hp : Packed.Proved valid_unit valid_null (soloForm w h) 145 1599 w.intermediate) :
    w.Valid := by
  have g : GridFloor unitRange nullRange (soloForm w h) soloStep 1599 w.intermediate := by
    simpa only [Packed.step,Nat.cast_ofNat,soloStep] using hp.floor (by decide) (by decide)
  have hf := g.floor le_rfl zero_le_one zero_le_one le_rfl solo_mem
    (by decide) (V := 0) le_rfl (solo_slack w h)
  intro ν _ d h₁ hd
  have hv : Extreme.Valid unitRange d := ⟨⟨V_nonneg ν,h₁⟩,hd⟩
  have hh := spectral_floor le_rfl zero_le_one (Inverse.signs.single w h)
    (no_pattern_needed _ _) hv point_valid hf
  rw [solo_identity w h,expectation_nn _ d Kernel.point hd (fun _ => zero_le_one)]
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by unfold SoloRow.bound; positivity)).mpr hh

namespace Rows.R038

theorem valid : row.Valid := pair_of_cover (proved member)

end Rows.R038

end Cache

end Vertex

end Series

end Values

end Cells

end Sampling

end Subthree.Marginal.Extreme
