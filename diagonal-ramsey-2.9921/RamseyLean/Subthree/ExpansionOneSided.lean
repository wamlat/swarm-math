import Subthree.ExpansionCentral

/-! When negative increments can be large, retain the exact linear deficit. Positive increments cost at most a constant times their total cap. -/
noncomputable section
namespace Subthree
open Real Finset

namespace Expansion
variable {A : Type} [DecidableEq A] {S : Finset A} {x : A → ℝ}
  {k : ℕ} {B u M b : ℝ}

lemma full_below (S : Finset A) (hu : 0 ≤ u) (hx : ∀ r, -1 ≤ x r ∧ x r ≤ u) :
    1 + ∑ r ∈ S, (x r-u) ≤ full S x := by
  induction S using Finset.induction_on with
  | empty => simp [full]
  | @insert r T hr ih =>
    rw [sum_insert hr,full_step hr]
    rcases le_total (x r) 0 with he|he
    · have hle : ∑ t ∈ T, (x t-u) ≤ 0 := sum_nonpos fun t _ => sub_nonpos.mpr (hx t).2
      have hh := mul_le_mul_of_nonneg_left ih (by linarith only [(hx r).1] : 0 ≤ 1+x r)
      linarith only [hu,hh,mul_nonneg_of_nonpos_of_nonpos he hle]
    · have hp : 0 ≤ full T x := prod_nonneg fun t _ => by linarith only [(hx t).1]
      linarith only [ih,(hx r).2,mul_nonneg he hp]

lemma one_sided (hs : S.card ≤ k) (hu : u ∈ Set.Icc (0:ℝ) 1) (hk : k*u ≤ 1)
    (hx : ∀ r, -1 ≤ x r ∧ x r ≤ u) :
    -(k*u) ≤ second S x ∧ full S x - 1 ≤ k*(u*exp 1) := by
  constructor
  · have hh := full_below S hu.1 hx
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at hh
    unfold second
    linarith only [hh,mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) hu.1]
  · have hh : full S x ≤ full S (fun _ => u) :=
      prod_le_prod₀ (fun r _ => by linarith only [(hx r).1])
        (fun r _ => add_le_add le_rfl (hx r).2)
    exact (sub_le_sub hh le_rfl).trans (le_of_abs_le
      (product_error hs hu hk (fun _ => (abs_of_nonneg hu.1).le)))


end Expansion

end Subthree
