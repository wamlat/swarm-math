import Subthree.RunEntryRectangle

/-! The Gaussian remainder and every selected square-root entry have zero conditional cross moment on one common full set. -/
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
variable {r : Recipes R F} {H : r.Index → d.Ω → ℝ}

theorem Recipes.orthogonal (hr : Reads r.left r.right (d.sample E Z) H) :
    ∀ᵐ u ∂d.ρ, ∀ j i, (∫ ω, d.gauss j ω * H i ω ∂d.law E Z u) = 0 := by
  apply ae_all_iff.mpr
  intro j
  apply ae_all_iff.mpr
  intro a
  have hm : Measurable (fun ω => d.gauss j ω * H a ω) :=
    (d.gauss_meas j).mul (hr.2 a).1
  have hj := (d.grams E Z).join hr
  have hz := rect_zero d.nested hr.1 hm (hj.mixed hj (.inl j) (.inr a))
    (mixed_square _ _ _ _ _ _)
  refine (hz ?_).mono fun _ hu => hu.2
  intro A B
  simp only [join_single_l,join_single_r]
  change Tendsto (fun i => (draws R.rowWeights i).mean
    (masked (box A B) (fun i w => R.readPiece Z j i w * Loeb.single r.left r.right a i w) i)) U (𝓝 0)
  rw [R.readPiece_eq]
  exact entry_rectangle (R := R) (I := R.quadIndex) (x := (r.D a.1 a.2.1).x a.2.2)
    (y := (r.D a.1 a.2.1).y a.2.2) (R.part Z j) ((r.D a.1 a.2.1).hx a.2.2)
    ((r.D a.1 a.2.1).hy a.2.2) A B

end Subthree.Run
