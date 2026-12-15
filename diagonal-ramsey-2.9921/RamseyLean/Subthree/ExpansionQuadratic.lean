import Subthree.ExpansionOuter

/-! Represent the quadratic part by ordered pairs of distinct indices. The bound is uniform over all choices of the mask. -/
noncomputable section
namespace Subthree
open Real Finset

namespace Expansion
variable {A : Type} [DecidableEq A] {S : Finset A} {x : A → ℝ}
  {k : ℕ} {B u M b : ℝ}

omit [DecidableEq A] in
lemma sum_bound (hs : S.card ≤ k) (hu : 0 ≤ u) (hx : ∀ r, |x r| ≤ u) :
    |∑ r ∈ S, x r| ≤ k*u := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (s := S) (fun r _ => hx r)).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) hu

lemma quad_bound (hs : S.card ≤ k) (hu : 0 ≤ u) (hx : ∀ r, |x r| ≤ u) :
    |quad S x| ≤ k*(u*(k*u)) := by
  apply grow (f := fun T => quad T x) (by simp [quad]) (by positivity) hs
  intro T ht r hr
  rw [quad_step hr,abs_mul]
  exact mul_le_mul (hx r) (sum_bound ht hu hx) (abs_nonneg _) hu

lemma quad_pairs (S : Finset A) (x : A → ℝ) :
    quad S x = (∑ r ∈ S, ∑ t ∈ S, if r = t then 0 else x r*x t)/2 := by
  rw [quad,pow_two,sum_mul,← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro r hr
  rw [mul_sum,← sum_ite_eq_of_mem S r (fun t => (x t)^2) hr,← sum_sub_distrib]
  apply sum_congr rfl
  intro t _
  by_cases he : r = t
  · simp [he,pow_two]
  simp [he]


end Expansion

end Subthree
