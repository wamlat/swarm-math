import Subthree.RootedTableBounds

/-! Cauchy–Schwarz for finite tests with an arbitrary bounded table of multipliers. -/
noncomputable section
namespace Subthree.Frob.Tensor.Rooted
open Real Filter Finset _root_.Matrix Ultra Overlaps
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
variable {I J : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  {A B C D E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
variable {K : ℕ → Type} [∀ i, Fintype (K i)] {W : ℕ → Type} [∀ i, Fintype (W i)]
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)} {y : ∀ i, W i → Vec (J i)}
open Cells
variable {P Q L : Level W} {t : Q.Label → P.Label} {a b c d M N ε : ℝ}
variable {H F G : Table W}

variable {V : P.Label → P.Label → ℝ}

lemma weighted_test (hv : ∀ i j, |V i j| ≤ 1)
    (R S : P.Label → P.Label → ℝ) :
    (test μ P V (fun i j => R i j * S i j))^2 ≤ square μ P R * square μ P S := by
  have ht := Variation.cs (Wick.squared (P.law μ))
    (fun a => V a.1 a.2 * R a.1 a.2) (fun a => S a.1 a.2)
  have he : (P.law μ).avg (fun i j => (V i j * R i j)^2) ≤ square μ P R := by
    apply (P.law μ).avg_mono
    intro i j
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (by
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (hv i j))
  rw [test,← Wick.squared_mean]
  simp only [← mul_assoc]
  rw [← Wick.squared_mean] at he
  refine ht.trans (mul_le_mul he ?_ ?_ ?_)
  · exact (Wick.squared_mean _ (fun i j => S i j ^ 2)).le
  · exact (Wick.squared (P.law μ)).mean_nonneg fun _ => sq_nonneg _
  exact square_nn _ _ _

end Subthree.Frob.Tensor.Rooted
