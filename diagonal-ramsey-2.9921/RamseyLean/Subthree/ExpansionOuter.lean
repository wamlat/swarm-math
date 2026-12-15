import Subthree.ExpansionOneSided

/-! Off the central set, the negative part of the base enters with coefficient exactly the number of factors. -/
noncomputable section
namespace Subthree
open Real Finset

namespace Expansion
variable {A : Type} [DecidableEq A] {S : Finset A} {x : A → ℝ}
  {k : ℕ} {B u M b : ℝ}

lemma outer (hs : S.card = k) (hu : u ∈ Set.Icc (0:ℝ) 1) (hk : k*u ≤ 1)
    (hx : ∀ r, -1 ≤ x r ∧ x r ≤ u) {p : Prop} (hp : ¬p) (hm : M ∈ Set.Icc (0:ℝ) 1)
    (hb : ∀ r, b-u ≤ M*x r) :
    |M*rest S x p| ≤ k * max (-b) 0 + k*(exp 1+1)*u := by
  obtain ⟨hl,hh⟩ := one_sided hs.le hu hk hx
  rw [rest,Sampling.hit_zero hp,zero_mul,sub_zero,abs_le]
  have hn := hu.1
  have hm' := hm.1
  have hh' := mul_le_mul_of_nonneg_left hh hm'
  have ht := (sum_le_sum (s := S) (fun r _ => hb r))
  rw [sum_const,nsmul_eq_mul,hs,← mul_sum] at ht
  constructor
  · have ha := mul_le_of_le_one_left (show 0 ≤ k*u by positivity) hm.2
    have hc : 0 ≤ (k:ℝ)*max (-b) 0 := mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)
    linarith only [hc,ha,mul_le_mul_of_nonneg_left hl hm',
      show 0 ≤ (k:ℝ)*exp 1*u by positivity]
  · have ha := mul_le_of_le_one_left (show 0 ≤ (k:ℝ)*(u*exp 1) by positivity) hm.2
    unfold second
    linarith only [hh'.trans ha,ht,mul_le_mul_of_nonneg_left (le_max_left (-b) 0)
      (Nat.cast_nonneg k)]


end Expansion

end Subthree
