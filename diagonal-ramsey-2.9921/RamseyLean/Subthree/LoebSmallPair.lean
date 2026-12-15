import Subthree.RunRecipeSample

/-! A row operator of norm O(1/n) has vanishing pairing with any two generator arrays of mean squared lengths O(√n). -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open Tensor Tensor.Rooted
variable {p : ℕ → Level W} {P : Level W} {n m : ℕ}
open scoped RealInnerProductSpace Matrix.Norms.Frobenius
variable [∀ i, Fintype (W i)] {μ : ∀ i, Weights (W i)}
  {I : ℕ → Type} [∀ i, Fintype (I i)] {N : ℕ → ℕ}
open Ent.Normal (pairVec pair_inner)
variable {L : ℕ → Type} [∀ i, Fintype (L i)] {J K : Type}
  {X Z : Side μ I J} {X' Z' : Side μ L K} {b : ℝ}
open Residual (analysis analysis_norm)
open Residual.Retain (encode_pair)
variable {x y : ∀ i, W i → Vec (I i)}

theorem small_pair {T S : Type} [Fintype T] [Fintype S] {ρ : Weights T}
    {u v : T → Vec S} {D : T → T → ℝ} {k l n : ℕ} {C B M : ℝ}
    (hx : Quad.SG ρ u n k C) (hy : Quad.SG ρ v n l B) (hm : 0 ≤ M)
    (ho : Op (encode ρ ρ D) (M/(n:ℝ))) :
    |ρ.avg (fun w z => D w z * ⟪u w,v z⟫)| ≤ M*(C+B) / √(n:ℝ) := by
  have hu : ‖analysis ρ u‖^2 ≤ C*√(n:ℝ) := by
    rw [analysis_norm]; exact ρ.mean_le hx.length
  have hv : ‖analysis ρ v‖^2 ≤ B*√(n:ℝ) := by
    rw [analysis_norm]; exact ρ.mean_le hy.length
  have he : ‖analysis ρ u‖ * ‖analysis ρ v‖ ≤ (C+B)*√(n:ℝ) := by
    nlinarith [sq_nonneg (‖analysis ρ u‖ - ‖analysis ρ v‖)]
  have hn : 0 < (n:ℝ) := by exact_mod_cast hx.power
  rw [Weights.avg_rows,← encode_inner ρ ρ D (fun w z => ⟪u w,v z⟫),encode_pair,
    real_inner_comm,move_right,Matrix.transpose_transpose,← Real.norm_eq_abs]
  apply (norm_inner_le_norm _ _).trans
  apply (mul_le_mul_of_nonneg_left (ho _) (norm_nonneg _)).trans
  rw [mul_left_comm]
  apply (mul_le_mul_of_nonneg_left he (show 0 ≤ M/(n:ℝ) by positivity)).trans_eq
  rw [div_mul_eq_mul_div,div_eq_div_iff (ne_of_gt hn) (by positivity)]
  rw [← mul_assoc M (C+B),mul_assoc (M*(C+B)),Real.mul_self_sqrt hn.le]

end Subthree.Frob.Loeb
