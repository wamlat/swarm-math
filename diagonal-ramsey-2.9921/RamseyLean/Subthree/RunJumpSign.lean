import Subthree.RemovalSign

/-! Graph tests involving a single group suffice for both jumps, even though the count approximation has signed coefficients. -/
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
open Frob.Prefix
variable {D : Series R.rowWeights R.pwr} {V : Paths d.Ω}
variable {r : Recipes R F} {H : r.Index → d.Ω → ℝ}
  {b : Bool → Prefix.Space → ℝ}
variable {A : Type} [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
  {X : Point (Pair R.Row) → A}
variable (C : CountChoice R E)

def CountChoice.SignTests (V : Paths d.Ω) (Z : Projector R.Row) :=
  ∀ j r m, ∀ᵐ u ∂d.ρ, 0 ≤ ∫ ω,
    V.number r (below (C.data.value m j)) ω * (d.model C.data.jump_meas).totalScore j ω
      ∂d.law E Z u

def CountChoice.Nonnegative (V : Paths d.Ω) (Z : Projector R.Row) :=
  ∀ᵐ u ∂d.ρ, ∀ j, ∀ᵐ y ∂V.intensity (d.law E Z u), 0 ≤ C.data.jump j y

variable {C}

theorem CountChoice.Realized.sign (hc : C.Realized (d := d) V Z) (h : R.ThreePieces E F Z)
    (hs : C.SignTests (d := d) V Z) : C.Nonnegative (d := d) V Z := by
  apply ae_all_iff.mpr
  intro j
  have hn := ae_all_iff.mpr fun r => ae_all_iff.mpr (hs j r)
  filter_upwards [hc.1,hc.2,h.ordered_center d C.data.jump_meas j 0,hn] with u hl hi ht he
  exact hl.1.sign hi (fun j => (hl.2 j).1) ht (fun m => C.data.value_meas m j)
    (hl.2 j).2 he

end Subthree.Run
