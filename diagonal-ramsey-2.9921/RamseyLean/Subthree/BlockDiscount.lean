import Subthree.MoveNorm

/-! A product involving a nonsingleton has an extra factor of the inverse scale in squared norm. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

namespace Slots
open scoped Classical

variable {A : Type} [DecidableEq A]
  {B C S U V : Finset A} {P Q R : Finset (Finset A)}
  {a b : ℝ} {f g β γ : Finset A → ℝ}

variable {w : Finset A → ℝ} {L₀ : ℝ}

def discount (L₀ : ℝ) (B : Finset A) :=
  if B.card = 1 then (1:ℝ) else (√L₀)⁻¹

omit [DecidableEq A] in
lemma discount_nonneg (L₀ : ℝ) (B : Finset A) : 0 ≤ discount L₀ B := by
  unfold discount
  split <;> positivity

omit [DecidableEq A] in
lemma discount_le (hl : 1 ≤ L₀) (B : Finset A) : discount L₀ B ≤ 1 := by
  unfold discount
  split
  · exact le_rfl
  · exact inv_le_one_of_one_le₀ (by simpa using Real.sqrt_le_sqrt hl)

omit [DecidableEq A] in
lemma prod_bound (hl : 1 ≤ L₀) (R : Finset (Finset A)) :
    (∏ B ∈ R, discount L₀ B)^2 ≤ 1 := by
  have hu := Finset.prod_le_one₀ (s := R) (fun B _ => discount_nonneg L₀ B)
    (fun B _ => discount_le hl B)
  simpa only [one_pow] using pow_le_pow_left₀
    (prod_nonneg fun B _ => discount_nonneg L₀ B) hu 2

lemma prod_discount (hl : 1 ≤ L₀) (hb : B ∈ R) (hn : B.card ≠ 1) :
    (∏ C ∈ R, discount L₀ C)^2 ≤ 1/L₀ := by
  have h₀ := zero_le_one.trans hl
  rw [← mul_prod_erase R _ hb,mul_pow,discount,ite_eq_right hn,inv_pow,
    Real.sq_sqrt h₀,one_div]
  exact mul_le_of_le_one_right (by positivity) (prod_bound hl _)

end Slots

end Subthree.Frob
