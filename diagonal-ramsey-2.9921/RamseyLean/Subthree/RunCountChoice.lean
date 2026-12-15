import Subthree.RunCountActive

/-! The graph supplies this sequence of lists before choosing the joint sample or any extra row information. -/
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

structure CountChoice (R : Run P) (E : Projector R.Row) where
  data : Series R.rowWeights R.pwr
  approx : R.CountApproximation E data
  off : s.u = 0 → ∀ y, data.jump false y = 0

theorem ThreePieces.count_choice (h : R.ThreePieces E F Z) : Nonempty (CountChoice R E) := by
  obtain ⟨D,hd⟩ := h.count_series
  exact ⟨⟨activeSeries D,hd.active,active_off D⟩⟩

variable (C : CountChoice R E)

abbrev CountChoice.lists := C.data.source R.pwr_limit

def CountChoice.Visible (p : ℕ → Level R.Row) := Prefix.Ready C.lists p ∧ C.data.Seen p

abbrev CountChoice.Requirements := Tests ⊕ (C.data.Index × ℕ)

lemma CountChoice.levels :
    ∃ q : C.Requirements → Level R.Row, ∀ p : ℕ → Level R.Row,
      (∀ k, ∀ᶠ m in atTop, q k ≤ p m) → C.Visible p :=
  C.data.levels R.pwr_limit

def CountChoice.Signed (V : Paths d.Ω) (Z : Projector R.Row) :=
  ∀ᵐ u ∂d.ρ, V.Law (d.law E Z u) ∧ ∀ j,
    Represents V (d.law E Z u) (d.countPart j) (C.data.jump j) ∧
    ∀ᵐ y ∂V.intensity (d.law E Z u),
      Tendsto (fun m => C.data.value m j y) atTop (𝓝 (C.data.jump j y))

end Subthree.Run
