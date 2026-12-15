import Subthree.RunPathJumps

/-! Separate the independence, point removal and graph estimates needed for each bounded window. -/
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
variable {b : Bool → Space → ℝ}
variable (J : JumpData d E Z)

def JumpData.Free :=
  ∀ᵐ u ∂d.ρ, ∀ hp : J.paths.Law (d.law E Z u), ∀ n,
    Poisson.Free (hp.window n (J.cover.measurable n)) (d.law E Z u) J.model

def JumpData.Removes :=
  ∀ (j : Bool) (t : Ramsey.Ratio) k n, ∀ᵐ u ∂d.ρ,
    J.paths.Removes (d.law E Z u) J.model n (J.cover.keep n) j t.val k

def JumpData.measure (k l : ℕ) (u : d.X) :=
  J.paths.joint l (J.cover.keep l) k (d.law E Z u)

def JumpData.Tests :=
  ∀ (j : Bool) (t : Ramsey.Ratio) (k l n : ℕ) (A : Set d.X), A ∈ d.C.sets →
    ∀ B ∈ (tupleCodes k).sets, ∃ b c : ℝ,
    ENNReal.ofReal b = (∫⁻ u in A, (J.model.ordered j t.val k).seen J.model.colour
      (J.measure k l) n B u ∂d.ρ) ∧
    ENNReal.ofReal c = (∫⁻ u in A, (J.measure k l u) (Prod.snd ⁻¹' B) ∂d.ρ) ∧
    R.DeletedLimit (R.regularScore E) j t.val (n+1) b c

theorem JumpData.limits (h : R.ThreePieces E F Z) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hr : J.Removes) (ht : J.Tests) :
    Nonempty (R.MarkedLimits (R.regularScore E) d.C d.ρ (d.law E Z)
      (J.marks φ).model (J.marks φ).Λ (J.marks φ).w (J.marks φ).W) := by
  refine ⟨⟨fun j t k l => J.paths.trialWindow J.cover φ l J.law
    (h.ordered_center d J.meas j t.val) (hr j t k (φ l)),?_,
    J.paths.lists_grow J.cover hφ.monotone,J.paths.tallies J.cover φ⟩⟩
  exact fun j t k l => ht j t k (φ l)

end Subthree.Run
