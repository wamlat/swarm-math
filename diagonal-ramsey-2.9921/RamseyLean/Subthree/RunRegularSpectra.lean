import Subthree.LoebSquareProjection

/-! On the joint graph sample, one pair of square approximations is enough for the two regular spectra. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} {R : Run P}
open MeasureTheory Cells Loeb
open Tensor.Rooted
open scoped ENNReal Classical
attribute [local instance] row_exists
variable {G : Bool → R.Scores} {m : Ramsey.Mode} {i n : ℕ} {M : ℝ}
  {p : ℕ → Level R.Row} {L : Level R.Row}
open Approximation
variable {E F Z : Projector R.Row}
open ProbabilityTheory Compare
variable {d : JointSample R}

theorem ThreePieces.regular_lp (h : R.ThreePieces E F Z) (d : JointSample R) :
    ∀ᵐ u ∂d.ρ, ∀ j, MemLp (d.gauss j) 2 (d.law E Z u) ∧
      MemLp (d.quad j) 2 (d.law E Z u) := by
  apply ae_all_iff.mpr
  intro j
  have hg := d.grams E Z
  have hq := h.quadratics d
  filter_upwards [hg.mixed_int d.levels hg j j,hq.mixed_int d.levels hq j j] with u h1 h2
  rw [memLp_two_iff_integrable_sq (d.gauss_meas j).aestronglyMeasurable,
    memLp_two_iff_integrable_sq (d.quad_meas j).aestronglyMeasurable]
  simpa only [sq] using And.intro h1 h2

theorem ThreePieces.regular_spectra (h : R.ThreePieces E F Z) (l : Marks d)
    (hq : ∀ᵐ u ∂d.ρ, QuadraticApprox (d.law E Z u) d.gauss d.quad) :
    ∀ᵐ u ∂d.ρ, Nonempty (Marginal.Laws l.model (d.law E Z u)) := by
  filter_upwards [hq,h.regular_lp d,h.conditional_means d] with u hu hi hm
  refine ⟨fun j => Classical.choice ?_⟩
  have he : l.model.regular j = d.gauss j + d.quad j := by
    funext ω
    exact (add_sub_cancel (d.gauss j ω) (ω.1.2.2 j)).symm
  unfold Marginal.marginal
  rw [he]
  refine hu.spectrum j ((d.gauss_meas j).add (d.quad_meas j))
    ((hi j).1.add (hi j).2) ?_
  simp only [Pi.add_apply]
  rw [integral_add ((hi j).1.integrable (by norm_num)) ((hi j).2.integrable (by norm_num)),
    (hm j).2.1,(hm j).2.2,zero_add]

end Subthree.Run
