import Subthree.RunDeletionTest

/-! Section 33. Uniform unnormalized bounds for every rectangle and every admissible deletion in the same graph. -/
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

variable {Y : R.Keeps i} {Q : Ramsey.Box (R.graph G i)}


def MaskedBox (R : Run P) (G : Bool → R.Scores) (j : Bool) (t M : ℝ) (i : ℕ)
    (Q : Ramsey.Box (R.graph G i)) :=
  ∃ Y : R.Keeps i, R.SmallDeletion i Y M ∧
    Q.score = (R.graph G i).value (.deleted j t) (R.kept G i Y)

theorem DeletionPrice.quotes (h : R.DeletionPrice j t F D)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hf : 1 ≤ F) (hd : 0 ≤ D)
    (G : Bool → R.Scores) (k : ℕ) (M : ℝ) (he : 0 < ε) :
    ∀ᶠ i in U, ∀ Q : Ramsey.Box (R.graph G i), R.MaskedBox G j t M i Q →
      Ramsey.Quote Q F D (.deleted j t) (F*ε) (R.tiny F k i) := by
  filter_upwards [h k M ε he,R.masked_size j ht,R.threshold_atoms k] with i hi hs ha
  rintro Q ⟨Y,hy,hq⟩
  have hn (v : Fin (R.graph G i).n) : (R.graph G i).p v ≤ R.threshold k i :=
    ha ((R.x i).rows v)
  have hp := R.threshold_pos k i
  exact Ramsey.Quote.deletion (R.kept G i Y) hq (zero_lt_one.trans_le hf) hp.le hn hp
    (R.maskBound_nn i) (masked_lower hq (hs Y)) hd he.le ((hi Y hy).local_bound hq)

end Subthree.Run
