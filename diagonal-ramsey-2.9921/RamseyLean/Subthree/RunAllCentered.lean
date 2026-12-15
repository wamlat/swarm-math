import Subthree.LoebRectMean

/-! Conditional centring of all three components by the variance estimate on every projected piece. -/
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

open Tensor

theorem part_diffuse (R : Run P) (E : Projector R.Row) (j : Bool) :
    Diffuse R.rowWeights (R.pieceVectors E j) := by
  intro z
  have hs := (tendsto_natCast_atTop_atTop.comp R.pwr_limit).const_div_atTop (Weighted.cost (s.price j) R.δ R.c)
  have hm := R.piece_moments j E
  have hh := le_of_tendsto_of_tendsto (hm.second_limit z)
    (hs.mul ((image_norm z).pow 2)) ((R.piece_prior j).mono fun i hi => by
      change (R.rowWeights i).mean (fun w => ⟪z.val i,R.pieceVectors E j i w⟫^2) ≤
        Weighted.cost (s.price j) R.δ R.c/(R.pwr i:ℝ)*‖z.val i‖^2
      simpa only [real_inner_comm (z.val i)] using (hi E).1.variance (z.val i))
  rw [zero_mul] at hh
  exact le_antisymm hh (hm.second_nonneg z)

theorem ThreePieces.conditional_means (h : R.ThreePieces E F Z) (d : JointSample R) :
    ∀ᵐ u ∂d.ρ, ∀ j,
      (∫ ω, d.countPart j ω ∂d.law E Z u) = 0 ∧
      (∫ ω, d.quad j ω ∂d.law E Z u) = 0 ∧
      (∫ ω, d.gauss j ω ∂d.law E Z u) = 0 := by
  apply ae_all_iff.mpr
  intro j
  filter_upwards [(d.counts E Z).mean_zero d.nested j (R.part_diffuse E j),
    (h.quadratics d).mean_zero d.nested j (R.part_diffuse F j),
    (d.grams E Z).mean_zero d.nested j (R.part_diffuse Z j)] with u he hf hz
  exact ⟨he.2,hf.2,hz.2⟩

end Subthree.Run
