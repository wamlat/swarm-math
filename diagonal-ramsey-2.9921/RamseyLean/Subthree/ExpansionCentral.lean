import Subthree.ExpansionProduct

/-! On central columns the remainder begins in degree three. -/
noncomputable section
namespace Subthree
open Real Finset

namespace Expansion
variable {A : Type} [DecidableEq A] {S : Finset A} {x : A → ℝ}
  {k : ℕ} {B u M b : ℝ}

lemma second_error (hs : S.card ≤ k) (hu : u ∈ Set.Icc (0:ℝ) 1) (hk : k*u ≤ 1)
    (hx : ∀ r, |x r| ≤ u) :
    |second S x| ≤ k*(u*(k*(u*exp 1))) := by
  have hn := hu.1
  apply grow (f := fun T => second T x) (by simp [second,full]) (by positivity) hs
  intro T ht r hr
  rw [second_step hr,abs_mul]
  exact mul_le_mul (hx r) (product_error ht hu hk hx) (abs_nonneg _) hn

lemma central (hs : S.card ≤ k) (hu : u ∈ Set.Icc (0:ℝ) 1) (hk : k*u ≤ 1)
    (hx : ∀ r, |x r| ≤ u) {p : Prop} (hp : p) (hm : M ∈ Set.Icc (0:ℝ) 1) :
    |M*rest S x p| ≤ exp 1 * k^3 * u^3 := by
  have hn := hu.1
  rw [rest,Sampling.hit_one hp,one_mul,abs_mul,abs_of_nonneg hm.1]
  apply (mul_le_of_le_one_left (abs_nonneg _) hm.2).trans
  rw [show exp 1 * (k:ℝ)^3 * u^3 = k*(u*(k*(u*(k*(u*exp 1))))) by ring]
  apply grow (f := fun T => third T x) (by simp [third,second,full,quad]) (by positivity) hs
  intro T ht r hr
  rw [third_step hr,abs_mul]
  exact mul_le_mul (hx r) (second_error ht hu hk hx) (abs_nonneg _) hn


end Expansion

end Subthree
