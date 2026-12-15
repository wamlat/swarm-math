import Subthree.ExpansionQuadratic

/-! A quadratic allowance suffices on excluded columns whenever the one-sided cap holds. -/
noncomputable section
namespace Subthree
open Real Finset

namespace Expansion
variable {A : Type} [DecidableEq A] {S : Finset A} {x : A → ℝ}
  {k : ℕ} {B u M b : ℝ}

def coarse (k : ℕ) (u B : ℝ) := B + 1 + k*u + k*(u*(k*u))

lemma rough (hs : S.card ≤ k) (hu : 0 ≤ u) (hx : ∀ r, |x r| ≤ u)
    (hf : |full S x| ≤ B) (p : Prop) :
    |rest S x p| ≤ coarse k u B := by
  have hq : |Sampling.hit p * quad S x| ≤ k*(u*(k*u)) := by
    rw [abs_mul,abs_of_nonneg (Sampling.hit_mem p).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Sampling.hit_mem p).2).trans (quad_bound hs hu hx)
  have hh : |full S x - 1| ≤ B+1 := (abs_sub _ _).trans (add_le_add hf (abs_one.le))
  have ht : |second S x| ≤ B+1+k*u :=
    (abs_sub _ _).trans (add_le_add hh (sum_bound hs hu hx))
  exact (abs_sub _ _).trans (add_le_add ht hq)

lemma bad (hs : S.card ≤ k) (hu : u ∈ Set.Icc (0:ℝ) 1) (hk : k*u ≤ 1)
    (hx : ∀ r, -1 ≤ x r ∧ x r ≤ u) (p : Prop) (hm : M ∈ Set.Icc (0:ℝ) 1) :
    |M*rest S x p| ≤ coarse k 1 (exp 1) := by
  have hh := full_le hs hu.1 hk hx
  rw [abs_mul,abs_of_nonneg hm.1]
  apply (mul_le_of_le_one_left (abs_nonneg _) hm.2).trans
  exact rough hs zero_le_one (fun r => abs_le.mpr ⟨(hx r).1,(hx r).2.trans hu.2⟩)
    ((abs_of_nonneg hh.1).trans_le hh.2) p


end Expansion

end Subthree
