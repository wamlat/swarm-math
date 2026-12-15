import Subthree.RunDisintegrateReadings

/-! Identify the graph reward and mass with the two required integrals on the conditional joint measures. -/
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
variable {C : CountChoice R E} {J : JumpData d E Z}
variable {q k : ℕ} {j : Bool} {M t : ℝ} {B : Set (Fin k → Prefix.Space)}
variable {A : Set d.X}

theorem JumpData.prediction_hit (J : JumpData d E Z) {n : ℕ}
    (ha : A ∈ d.C.sets) (hb : MeasurableSet B)
    (hi : J.FiniteReading j t (n+1) q B .hit) :
    ENNReal.ofReal (J.prediction j t (n+1) q A B .hit) =
      ∫⁻ u in A, (J.model.ordered j t k).seen J.model.colour (J.measure k q) n B u ∂d.ρ := by
  rw [J.prediction_nn ha hb hi (Reading.window_hit_nonneg J.paths J.model j t n q _ _)]
  exact lintegral_congr fun u => Reading.window_hit J.paths J.model j t n q
    (J.cover.measurable q) hb (d.law E Z u)

theorem JumpData.prediction_mass (J : JumpData d E Z)
    (ha : A ∈ d.C.sets) (hb : MeasurableSet B) (hi : J.FiniteReading j t M q B .mass) :
    ENNReal.ofReal (J.prediction j t M q A B .mass) =
      ∫⁻ u in A, J.measure k q u (Prod.snd ⁻¹' B) ∂d.ρ := by
  rw [J.prediction_nn ha hb hi (Reading.window_mass_nonneg J.paths J.model j t M q _ _)]
  exact lintegral_congr fun u => Reading.window_mass J.paths J.model j t M q
    (J.cover.measurable q) hb (d.law E Z u)

end Subthree.Run
