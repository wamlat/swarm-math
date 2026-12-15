import Subthree.ListDifferences

/-! Estimate each homogeneous matrix coefficient by the cost on its complement times the product of the block bounds. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

namespace Slots
open scoped Classical

variable {A : Type} [DecidableEq A]
  {B C S U V : Finset A} {P Q R : Finset (Finset A)}
  {a b : ℝ} {f g β γ : Finset A → ℝ}

open Tensor Coupling Overlaps Observe

variable {I J K W V : Type} {x y : A → I}

variable [Fintype A] [Nonempty I]

variable [Fintype I] [Fintype K] {E : ∀ B : Finset A, Matrix (Key B I) K ℝ}
  {w : Finset A → ℝ} {D : Finset A} {i j : A}

variable {t : W → Table A I} {z : W → Vec K} {n : ℕ}

variable [Fintype J] {Z : Matrix J (A → I) ℝ}

namespace Lift
variable (L : Lift D i E w)

variable [Fintype W] {μ : Weights W}

lemma piece_square (h : ∀ B ∈ cuts univ, 0 ≤ w B) (Z : Matrix J (A → I) ℝ)
    (m : Move D i) (u : Table A I) :
    ‖L.piece Z m u‖^2 ≤ (∏ B ∈ m.blocks, w B)^2 *
      ‖slice Z (covered m.blocks)ᶜ * expand u (covered m.blocks)ᶜ‖^2 := by
  have hp := prod_nonneg (s := m.blocks) (fun B hb => h B (m.proper hb))
  have ht := Op.right (L.bound m) hp (remaining Z (covered m.blocks)ᶜ
    (expand u (covered m.blocks)ᶜ))
  have he := pow_le_pow_left₀ (norm_nonneg _) ht 2
  rw [mul_pow,remaining_norm] at he
  rw [piece,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  exact (mul_le_of_le_one_left (sq_nonneg _) (by norm_num : (-1/2 : ℝ)^2 ≤ 1)).trans he

lemma piece_bound (h : Encodes t z E w) (Z : Matrix J (A → I) ℝ)
    (m : Move D i) (μ : Weights W) (n : ℕ) :
    (draws n μ).mean (fun l => ‖L.piece Z m (total t l)‖^2) ≤
      (∏ B ∈ m.blocks, w B)^2 * multiple μ t Z (covered m.blocks)ᶜ n := by
  apply ((draws n μ).mean_mono (fun l => L.piece_square h.weight Z m (total t l))).trans_eq
  rw [Weights.mean_scale]
  rfl

end Lift

end Slots

end Subthree.Frob
