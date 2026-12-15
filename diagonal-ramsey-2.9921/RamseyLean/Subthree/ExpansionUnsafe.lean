import Subthree.ExpansionRough

/-! A deterministic bound even when none of the exceptional-event tests pass. -/
noncomputable section
namespace Subthree
open Real Finset

namespace Expansion
variable {A : Type} [DecidableEq A] {S : Finset A} {x : A → ℝ}
  {k : ℕ} {B u M b : ℝ}

def extreme (k : ℕ) (B : ℝ) := coarse k (1+B) (exp (B*k))

omit [DecidableEq A] in
lemma full_exp (hs : S.card ≤ k) (hb : 0 ≤ B) (hx : ∀ r, 1+x r ∈ Set.Icc (0:ℝ) B) :
    |full S x| ≤ exp (B*k) := by
  have hn : 0 ≤ full S x := prod_nonneg fun r _ => (hx r).1
  rw [abs_of_nonneg hn]
  have ht : full S x ≤ ∏ _r ∈ S, exp B := prod_le_prod₀ (fun r _ => (hx r).1)
    (fun r _ => (hx r).2.trans (by linarith only [Real.add_one_le_exp B]))
  apply ht.trans
  rw [prod_const,← exp_nat_mul,mul_comm B,exp_le_exp]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) hb

lemma extreme_bound (hs : S.card ≤ k) (hb : 0 ≤ B) (hx : ∀ r, 1+x r ∈ Set.Icc (0:ℝ) B)
    (p : Prop) : |rest S x p| ≤ extreme k B := by
  have he (r) : |x r| ≤ 1+B :=
    abs_le.mpr ⟨by linarith only [(hx r).1,hb],by linarith only [(hx r).2]⟩
  exact rough hs (by positivity) he (full_exp hs hb hx) p


end Expansion

end Subthree
