import Subthree.PatternLower

/-! Partial products and the next two tails of the elementary symmetric expansion. -/
noncomputable section
namespace Subthree
open Real Finset

namespace Expansion
variable {A : Type} [DecidableEq A] {S : Finset A} {x : A → ℝ}
  {k : ℕ} {B u M b : ℝ}

def full (S : Finset A) (x : A → ℝ) := ∏ r ∈ S, (1 + x r)
def quad (S : Finset A) (x : A → ℝ) := ((∑ r ∈ S, x r)^2 - ∑ r ∈ S, (x r)^2)/2
def second (S : Finset A) (x : A → ℝ) := full S x - 1 - ∑ r ∈ S, x r
def third (S : Finset A) (x : A → ℝ) := second S x - quad S x
def rest (S : Finset A) (x : A → ℝ) (p : Prop) := second S x - Sampling.hit p * quad S x

lemma full_step {r : A} (hr : r ∉ S) (x : A → ℝ) :
    full (insert r S) x = (1+x r)*full S x := prod_insert hr

lemma quad_step {r : A} (hr : r ∉ S) (x : A → ℝ) :
    quad (insert r S) x - quad S x = x r * ∑ t ∈ S, x t := by
  rw [quad,quad,sum_insert hr,sum_insert hr]
  ring

lemma second_step {r : A} (hr : r ∉ S) (x : A → ℝ) :
    second (insert r S) x - second S x = x r * (full S x - 1) := by
  rw [second,second,full_step hr,sum_insert hr]
  ring

lemma third_step {r : A} (hr : r ∉ S) (x : A → ℝ) :
    third (insert r S) x - third S x = x r * second S x := by
  rw [third,third,sub_sub_sub_comm,second_step hr,quad_step hr,second]
  ring

lemma grow {f : Finset A → ℝ} (h₀ : f ∅ = 0) (hB : 0 ≤ B) (hs : S.card ≤ k)
    (h : ∀ T : Finset A, T.card ≤ k → ∀ r ∉ T, |f (insert r T) - f T| ≤ B) :
    |f S| ≤ k * B := by
  suffices |f S| ≤ S.card * B from this.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hB)
  induction S using Finset.induction_on with
  | empty => simp [h₀]
  | @insert r T hr ih =>
    have ht : T.card ≤ k := (card_le_card (subset_insert r T)).trans hs
    rw [card_insert_of_notMem hr,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    simpa only [sub_add_cancel] using (abs_add_le _ _).trans (add_le_add (h T ht r hr) (ih ht))


end Expansion

end Subthree
