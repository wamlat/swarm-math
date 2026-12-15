import Subthree.ExpansionTails

/-! An upper cap suffices to bound the full product. Absolute control gives a first-order error, including for products with one factor omitted. -/
noncomputable section
namespace Subthree
open Real Finset

namespace Expansion
variable {A : Type} [DecidableEq A] {S : Finset A} {x : A → ℝ}
  {k : ℕ} {B u M b : ℝ}

omit [DecidableEq A] in
lemma full_le (hs : S.card ≤ k) (hu : 0 ≤ u) (hk : k*u ≤ 1)
    (hx : ∀ r, -1 ≤ x r ∧ x r ≤ u) :
    full S x ∈ Set.Icc (0:ℝ) (exp 1) := by
  have hn (r : A) (_ : r ∈ S) : 0 ≤ 1+x r := by linarith only [(hx r).1]
  refine ⟨prod_nonneg hn,?_⟩
  have hr (r : A) (_ : r ∈ S) : 1+x r ≤ exp u := by
    linarith only [(hx r).2,add_one_le_exp u]
  apply (prod_le_prod₀ hn hr).trans
  rw [prod_const,← Real.exp_nat_mul,exp_le_exp]
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hs : (S.card:ℝ) ≤ k) hu).trans hk

omit [DecidableEq A] in
lemma small_range (hu : u ≤ 1) (hx : ∀ r, |x r| ≤ u) (r : A) :
    -1 ≤ x r ∧ x r ≤ u :=
  ⟨(neg_le_neg hu).trans (abs_le.mp (hx r)).1,(abs_le.mp (hx r)).2⟩

lemma product_error (hs : S.card ≤ k) (hu : u ∈ Set.Icc (0:ℝ) 1) (hk : k*u ≤ 1)
    (hx : ∀ r, |x r| ≤ u) :
    |full S x - 1| ≤ k*(u*exp 1) := by
  apply grow (f := fun T => full T x - 1) (by simp [full]) (mul_nonneg hu.1 (exp_pos _).le) hs
  intro T ht r hr
  have hh := full_le ht hu.1 hk (small_range hu.2 hx)
  rw [full_step hr,show (1+x r)*full T x-1-(full T x-1) = x r*full T x by ring,
    abs_mul,abs_of_nonneg hh.1]
  exact mul_le_mul (hx r) hh.2 hh.1 hu.1


end Expansion

end Subthree
