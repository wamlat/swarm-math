import Subthree.LossCornerBound

/-! The uniform orthogonality of the regular overlap against lists implies vanishing against every signed pair of row factors. -/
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
open Labels
variable {A : ℕ → Type} [∀ i, Fintype (A i)] {T S : Lists R.Row A R.pwr}
  {b : Bool → Prefix.Space → ℝ} {j : Bool}
variable {a b : ∀ i, A i → Finset (R.Col i)}
  {K : ∀ i, A i → R.Row i → R.Row i → ℝ}
variable {X Y : ℕ → R.Positions A} {H : R.Positions A}

lemma countTest_eq (D : RowOp R.Row R.pwr) (i : ℕ) (u v : R.Row i → A i → ℝ) :
    R.countTest D i u v = onHits (R.rowWeights i) u v (fun _ => R.kernel D i) := by
  rw [countTest,onHits_plain,Wick.squared_mean (R.rowWeights i)
    (fun w z => matchesAt u v w z * R.kernel D i w z)]

lemma NoCounts.weak {D : RowOp R.Row R.pwr} (hd : R.NoCounts D)
    (h : T.μ = R.rowWeights) (g : S.μ = R.rowWeights) :
    R.WeakHits T S (fun _ i _ => R.kernel D i) := by
  intro ε he
  apply Eventually.of_forall
  intro k
  filter_upwards [T.valid,S.valid,hd T.k S.k T.C S.C (show 0 < ε/4 by positivity)]
    with i hu hv hi
  rw [h] at hu
  rw [g] at hv
  refine (bound_from_rows (d := ε/4) ?_).weaken (by linarith)
  intro p q
  rw [← countTest_eq (A := A)]
  exact hi _ _ (Padded.dominated hu (takeRow_le hu.nonneg p))
    (Padded.dominated hv (takeRow_le hv.nonneg q))

theorem ThreePieces.regular_weak (hs : R.ThreePieces E F Z)
    (h : T.μ = R.rowWeights) (g : S.μ = R.rowWeights) (j : Bool) :
    R.WeakHits T S (fun _ i _ => R.regularScore E j i) :=
  (hs.orthogonal j).1.weak h g

end Subthree.Run
