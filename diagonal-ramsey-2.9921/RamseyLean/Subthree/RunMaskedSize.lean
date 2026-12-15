import Subthree.RunMaskedBox

/-! A uniform lower bound on all deleted scores used in small rectangles. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} (R : Run P)
open Residual Residual.Pivot Tensor
open _root_.Matrix
variable {R} {j : Bool} {S : R.Scores}
open Observe Cells
variable {k : ℕ}
variable {T : R.Scores} {b c d M : ℝ}
  {A : R.Factor true} {B : R.Factor false}
  {v : ∀ i, R.Tuple k i} {K : R.Scores}
  {σ : ∀ i, Weights (R.Tuple k i)} {D t : ℝ}
open Averaging
variable {H : ∀ k i, R.Tuple k i → Prop}

variable {q : Option Bool} {m : Ramsey.Mode} {G : Bool → R.Scores}

open Approximation
variable {L : Filter ℕ}

variable {i : ℕ} {F ε a : ℝ}


def maskBound (R : Run P) (i : ℕ) := (2*(2/R.c)^2) * R.pwr i

lemma maskBound_nn (R : Run P) (i : ℕ) : 0 ≤ R.maskBound i := by
  unfold maskBound
  positivity

lemma masked_size (R : Run P) (j : Bool) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∀ᶠ i in U, ∀ T : R.Keeps i, ∀ u v,
      |R.maskedScore j t i T u v| ≤ R.maskBound i := by
  filter_upwards [R.matrix_input j,R.matrix_input (!j)] with i hi hi' T u v
  rw [maskedScore,maskBound,two_mul,add_mul]
  apply (abs_add_le _ _).trans
  refine add_le_add (hi.masked_size (T j) u v) ?_
  rw [abs_mul,abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans (hi'.masked_size (T (!j)) u v)

lemma masked_lower {T : R.Keeps i} {B : Ramsey.Box (R.graph G i)}
    (hs : B.score = (R.graph G i).value (.deleted j t) (R.kept G i T))
    (h : ∀ u v, |R.maskedScore j t i T u v| ≤ R.maskBound i) :
    ∀ u v, -R.maskBound i ≤ B.score u v := by
  intro u v
  erw [hs,masked_value G j t i T u v]
  exact (abs_le.mp (h _ _)).1

end Subthree.Run
