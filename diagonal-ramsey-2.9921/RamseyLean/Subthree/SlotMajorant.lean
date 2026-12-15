import Subthree.PrimitiveVanish

/-! A scaled maximum bounds a product by a sum of powers. The
extra factor of the slot count will be harmless after taking roots. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
namespace Tensor

variable {A B C D I : Type}

open Overlaps
variable [Fintype A] [Nonempty A]

lemma product_sum (x : A → ℝ) (hx : ∀ a, 0 ≤ x a) :
    ∏ a, x a ≤ ∑ a, x a ^ Fintype.card A := by
  obtain ⟨b,hb,h⟩ := univ.exists_max_image x univ_nonempty
  have hl := prod_le_prod₀ (g := fun _ => x b) (fun a _ => hx a) h
  rw [prod_const,card_univ] at hl
  exact hl.trans (single_le_sum (f := fun a => x a ^ Fintype.card A)
    (fun a _ => pow_nonneg (hx a) _) hb)

lemma scaled_product (x m : A → ℝ) (hm : ∀ a, 0 < m a) (s : ℕ) :
    (∏ a, x a) ^ (2*s) ≤ (∏ a, m a) *
      ∑ a, x a ^ (2*(s*Fintype.card A)) / m a ^ Fintype.card A := by
  have h := product_sum (fun a => x a ^ (2*s) / m a) fun a =>
    div_nonneg (by rw [pow_mul]; positivity) (hm a).le
  rw [← div_le_iff₀' (prod_pos fun a _ => hm a)]
  simp only [prod_div_distrib,prod_pow,div_pow,← pow_mul, mul_assoc] at h
  exact h

omit [Nonempty A] in
lemma avg_sum_div {W : Type} [Fintype W] (μ : Weights W) (f : A → W → W → ℝ) (b : A → ℝ) :
    μ.avg (fun i j => ∑ a, f a i j / b a) = ∑ a, μ.avg (f a) / b a := by
  simp only [Weights.avg,mul_sum,sum_div,← mul_div_assoc]
  rw [sum_comm (s := (univ : Finset A))]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]

end Tensor
end Subthree.Frob
