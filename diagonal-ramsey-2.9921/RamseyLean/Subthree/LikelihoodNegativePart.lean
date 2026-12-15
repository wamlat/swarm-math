import Subthree.RunTypicalGaps

/-! The squared negative spectral part is bounded by squared distance to every positive semidefinite matrix. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Classical Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
namespace Chaos
variable {A B : Type} [Fintype A] [Fintype B] {s t L : ℝ} {u τ : ℕ → ℝ} {m n p q : ℕ}
variable {f g : ScalarTest}
open MeasureTheory ProbabilityTheory Regular Regular.Frame
variable {ε δ b c M r : ℝ} {p₁ p₂ e e' h : ScalarTest}
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] {v : Vec J} {T : Matrix I I ℝ}
  {φ : ℝ → ℝ}
open Quad (vectorize flatten)
open Ent.Normal (pair_inner)
variable {P : Matrix I I ℝ} {S : Vec (I × I)}
open Ent.Normal (positive_pair axes_pair axes_positive)
variable {d : ℝ} (X : Sample)

def Sample.negative := ∑ i, (max 0 (-X.a i))^2

lemma Sample.negative_nn : 0 ≤ X.negative :=
  sum_nonneg (fun _ _ => sq_nonneg _)

lemma Sample.negative_bound {P : Matrix X.I X.I ℝ} (hp : P.PosSemidef) :
    X.negative ≤ ‖X.matrix - P‖^2 := by
  let a := fun i => max 0 (-X.a i)
  let Y := X.q.mat a
  have hy : Y.PosSemidef := axes_positive _ (fun _ => le_max_left _ _)
  have he : X.negative = ‖Y‖^2 := (X.q.norm_sq a).symm
  have ht : ⟪X.matrix,Y⟫ = -X.negative := by
    rw [Sample.matrix,axes_pair,Sample.negative,← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold a
    rcases le_total 0 (-X.a i) with h|h
    · rw [max_eq_right h]
      ring
    rw [max_eq_left h]
    ring
  have hh := real_inner_le_norm (P-X.matrix) Y
  rw [inner_sub_left,ht,he,norm_sub_rev] at hh
  rw [he]
  nlinarith only [hh,positive_pair hp hy,sq_nonneg (‖Y‖ - ‖X.matrix-P‖)]

end Chaos

end Subthree.Frob.Residual.Retain
