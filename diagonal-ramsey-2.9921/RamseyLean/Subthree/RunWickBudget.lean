import Subthree.RunWickTruncation

/-! Allocate a positive error tolerance to every term, including the case of a linear truncation with empty tail. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Residual Residual.Pivot Residual.Retain Tensor
open _root_.Matrix
variable {s : Setting} {P : Plan s} {R : Run P}
variable {i m : ℕ} {j : Bool} {b t ε : ℝ} {S : R.Scores} {C : ℕ → ℝ}
open Cells
variable {E F Z : Projector R.Row}
  {y : ∀ i, R.Row i → Vec (R.quadIndex i)}
open Localize (productRows product_kernel)
variable {T : Event R.Row}
variable {δ : ℝ} {L : ℕ → Level R.Row}

variable {D H : Level R.Row}
variable {k l : ℕ} {α : ℝ} {M : Level R.Row} (G : R.MixedHierarchy E Z j α M)
variable {A : Type} [Fintype A] {p q : ℕ}
open Retain.Chaos
variable (h : H.Finer D) (B : R.CellCharts Z j y δ H i)

def higherCost (t : ℝ) (m : ℕ) :=
  (∑ d ∈ higher m, (higherWeight t d)^2) * (higher m).card

def higherTolerance (t ε : ℝ) (m : ℕ) := ε / 16 / (higherCost t m + 1)

lemma higherCost_nn (t : ℝ) (m : ℕ) : 0 ≤ higherCost t m := by
  unfold higherCost
  positivity

lemma higherTolerance_pos (t : ℝ) (m : ℕ) (he : 0 < ε) : 0 < higherTolerance t ε m := by
  have hc := higherCost_nn t m
  unfold higherTolerance
  positivity

lemma higherTolerance_le (t : ℝ) (m : ℕ) (he : 0 < ε) :
    (∑ d ∈ higher m, (higherWeight t d)^2) *
      (∑ _ ∈ higher m, higherTolerance t ε m) ≤ ε/16 := by
  rw [sum_const,nsmul_eq_mul,← mul_assoc]
  have hc := higherCost_nn t m
  apply (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (higherTolerance_pos t m he).le).trans_eq
  exact mul_div_cancel₀ _ (by change higherCost t m + 1 ≠ 0; positivity)

lemma likelihood_cut (ht : t ∈ Set.Icc (0:ℝ) 1) (he : 0 < ε)
    (hg : linearLoss h B ≤ ε/16)
    (hi : ∀ d ∈ higher m, Residual.Retain.Top
      (R.code j i (higherWick h B d)) ((R.pwr i:ℝ)^2) (higherTolerance t ε m)) :
    Residual.Retain.Top ((projectedTrial B.proj t (likelihoodTrial h B t (m+1))).error j)
      ((R.pwr i:ℝ)^2) (ε/4) := by
  rw [likelihood_decomposition]
  exact trial_sum_cut ht hg hi (higherTolerance_le t m he)

end Subthree.Run
