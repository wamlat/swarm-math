import Subthree.RunRegularPosition

/-! A fixed pair of lists and its conditional forecast have bounded second moments when summed at matches. -/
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
variable {B : Prefix.Input R.rowWeights R.pwr} {q t : ℕ}

lemma hit_count {I : ℕ → Type} [∀ i, Fintype (I i)] (D D' : Lists R.Row I R.pwr)
    (h : T.μ = R.rowWeights) (g : S.μ = R.rowWeights)
    (u : D.μ = R.rowWeights) (v : D'.μ = D.μ) :
    R.HitSquare T S (fun _ i _ => D.matchKernel D' i) := by
  have hp := D.count_powers D' v 2
  rw [u] at hp
  exact HitSquare.dominated h g hp (Eventually.of_forall fun _ _ _ _ => le_rfl)

lemma hit_term (D : CountTerm R.rowWeights R.pwr)
    (h : T.μ = R.rowWeights) (g : S.μ = R.rowWeights) :
    R.HitSquare T S (fun _ i _ => D.raw i) :=
  HitSquare.sub (hit_count D.left D.right h g (D.data.law true) D.same)
    (hit_count (D.left.conditioned D.part) (D.right.conditioned D.part) h g
      (D.data.law true) D.same)

end Subthree.Run
