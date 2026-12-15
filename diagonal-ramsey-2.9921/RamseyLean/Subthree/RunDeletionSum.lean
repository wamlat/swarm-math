import Subthree.RunDeletionQuote

/-! Summing the deleted estimates over polynomially many rectangles preserves the requested accuracy. -/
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


def Fits (R : Run P) (G : Bool → R.Scores) (j : Bool) (t M : ℝ) (k i : ℕ)
    (B : Ramsey.Batch (R.graph G i)) :=
  B.size ≤ (R.pwr i)^k ∧ ∀ l, R.MaskedBox G j t M i (B.box l)

lemma rare_tiny (R : Run P) (hf : 0 ≤ F) (k : ℕ) (he : 0 < ε) :
    ∀ᶠ i in U, ∀ m : ℕ, m ≤ (R.pwr i)^k → |(m:ℝ) * R.tiny F k i| ≤ ε := by
  filter_upwards [(R.tiny_limit F k).eventually (ge_mem_nhds he)] with i hi m hm
  have ht := R.tiny_nn hf k i
  rw [abs_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hm : (m:ℝ) ≤ (R.pwr i:ℝ)^k) ht).trans hi

theorem DeletionPrice.sum (h : R.DeletionPrice j t F D)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hf : 1 ≤ F) (hd : 0 ≤ D)
    (G : Bool → R.Scores) (k : ℕ) (M : ℝ) (he : 0 < ε) :
    ∀ᶠ i in U, ∀ B : Ramsey.Batch (R.graph G i), R.Fits G j t M k i B →
      (∀ l, Ramsey.Quote (B.box l) F D (.deleted j t) ε (R.tiny F k i)) ∧
      |B.size * R.tiny F k i| ≤ ε := by
  have hp := zero_lt_one.trans_le hf
  filter_upwards [h.quotes ht hf hd G k M (div_pos he hp),R.rare_tiny hp.le k he]
    with i hi ha B hb
  rw [mul_div_cancel₀ _ hp.ne'] at hi
  exact ⟨fun l => hi _ (hb.2 l),ha _ hb.1⟩

end Subthree.Run
