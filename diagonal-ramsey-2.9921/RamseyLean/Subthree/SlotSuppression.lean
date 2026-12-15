import Subthree.SlotScaling

/-! The slot criterion with real growth exponents. The exponent here
is twice the growth exponent of the corresponding Lᵖ norm. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}
namespace Tensor

variable {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C]

open Overlaps
variable {W : ℕ → Type} [∀ i, Fintype (W i)]
  (μ : ∀ i, Weights (W i)) (T : ∀ i, W i → Vec (I i))
variable (X : ∀ i, W i → A → Vec (I i))

variable {μ X} [Nonempty A] {b : A → ℝ}

lemma mixed_growth (h : ∀ a, HasMoments μ (component X a))
    (hg : ∀ a, Growth μ (component X a) (b a)) :
    Growth μ (tensors X) (∑ a, b a) := by
  choose R hR ht using fun a => (hg a).scaled (Fintype.card_pos (α := A))
  refine ⟨(∏ a, R a) * Fintype.card A,
    mul_nonneg (prod_nonneg fun a _ => (hR a).le) (Nat.cast_nonneg _),?_⟩
  filter_upwards [eventually_gt_atTop 0,eventually_all.mpr ht] with s hs hu
  let m (a : A) := (R a * (s:ℝ)^(b a))^s
  have hm (a : A) : 0 < m a :=
    pow_pos (mul_pos (hR a) (by positivity)) _
  apply (mixed_limit h m hm s).trans
  apply le_trans _ (scale_product R b hR hs)
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun a _ => (hm a).le)
  calc
    _ ≤ ∑ _a : A, (1:ℝ) := by
      exact sum_le_sum fun a _ => (div_le_one (pow_pos (hm a) _)).mpr (hu a)
    _ = _ := by simp

theorem slot_suppression (h : ∀ a, HasMoments μ (component X a))
    (hg : ∀ a, Growth μ (component X a) (b a))
    (hb : ∑ a, b a < 2 * ((Fintype.card A:ℝ) - 1)) : Vanish μ X := by
  apply suppress (mixed_bounded h) (mixed_growth h hg)
  rw [Nat.cast_mul,Nat.cast_sub Fintype.card_pos,Nat.cast_one,Nat.cast_ofNat]
  exact hb

end Tensor
end Subthree.Frob
