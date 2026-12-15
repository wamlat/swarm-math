import Subthree.RunFramePair

/-! The conditional cross moment of the two projected entries has mean equal to the limiting graph pairing. -/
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
variable {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
  {a : Ramsey.Model Ω Y} {out : Point (Pair R.Row) → Ω}
variable {φ : Ω → Outcome} {b : Bool → Y → ℝ}
variable {E F Z : Projector R.Row}
variable [StandardBorelSpace Ω] [Nonempty Ω] {γ : Bool → Ω → ℝ}

def cross (R : Run P) (p : ℕ → Level R.Row) (out : Point (Pair R.Row) → Ω)
    (γ : Bool → Ω → ℝ) (u : Types p) :=
  ∫ ω, γ true ω * γ false ω ∂Loeb.kernel R.rowWeights p out u

theorem cross_pair (p : ℕ → Level R.Row) (G : Bool → R.Scores)
    (h : Reads (R.side Z) (R.side Z) out γ) :
    Integrable (R.cross p out γ) (typesLaw R.rowWeights p) ∧
    Tendsto (fun i => (R.frameFactors G Z i).pair) U
      (𝓝 (∫ u, R.cross p out γ u ∂typesLaw R.rowWeights p)) := by
  let f (ω : Ω) := γ true ω * γ false ω
  have hf : Measurable f := (h.2 true).1.mul (h.2 false).1
  have hl : Converges (draws R.rowWeights) (R.pairProduct Z) (fun x => f (out x)) := by
    filter_upwards [(h.2 true).2,(h.2 false).2] with x h₁ h₂
    exact h₁.mul h₂
  have hs := R.pair_square Z
  have hi := hl.integrable hs.first.choose_spec
  refine ⟨(conditional_int p h.1 hf hi).1,?_⟩
  have he : (∫ u, R.cross p out γ u ∂typesLaw R.rowWeights p) =
      ∫ x, f (out x) ∂pairLaw R.rowWeights := by
    simpa only [setIntegral_univ,Set.preimage_univ] using!
      (conditional_on h.1 hf hi (p := p) MeasurableSet.univ)
  rw [he]
  exact (hl.integral hs).congr' (Eventually.of_forall fun i => (R.frame_pair G Z i).symm)

theorem cross_nonneg (p : ℕ → Level R.Row) (G : Bool → R.Scores)
    (h : Reads (R.side Z) (R.side Z) out γ) :
    0 ≤ ∫ u, R.cross p out γ u ∂typesLaw R.rowWeights p :=
  ge_of_tendsto' (cross_pair p G h).2 fun i => (R.frameFactors G Z i).sign

end Subthree.Run
