import Subthree.MomentBox

/-! Expose the support functional corresponding to a maximizing
moment vector. The transformed coefficients are the original moments. -/
noncomputable section
namespace Subthree.Regular
open Real MeasureTheory Filter Finset Numeric

open Set
namespace Box
variable {n : ℕ} {t x a d : ℝ} {y : Fin n → ℝ}

def offer (t x a : ℝ) := t^2*a*x - t*a + log (1+t*a)
def arg (t x : ℝ) := x/(1-t*x)
def dual (t : ℝ) (y a : Fin n → ℝ) := (∑ i, offer t (y i) (a i))/2
def coeff (t : ℝ) (y : Fin n → ℝ) (i : Fin n) := arg t (y i)

lemma offer_le (ht : 0 ≤ t) (ha : 0 ≤ a) (hx : t*x < 1) :
    offer t x a ≤ f (t*x) := by
  have h₁ : 0 < 1-t*x := sub_pos.mpr hx
  have h₂ : 0 < 1+t*a := by positivity
  have h := log_le_sub_one_of_pos (mul_pos h₁ h₂)
  rw [log_mul h₁.ne' h₂.ne'] at h
  unfold offer f
  linarith only [h]

lemma arg_eq (hx : t*x < 1) : 1+t*arg t x = (1-t*x)⁻¹ := by
  have h₁ : 0 < 1-t*x := sub_pos.mpr hx
  unfold arg
  field_simp
  ring

lemma touch (hx : t*x < 1) : offer t x (arg t x) = f (t*x) := by
  rw [offer,arg_eq hx,log_inv,f]
  have h₁ : 0 < 1-t*x := sub_pos.mpr hx
  unfold arg
  field_simp
  ring

lemma tilt (hx : t*x < 1) : arg t x / (1+t*arg t x) = x := by
  rw [arg_eq hx,arg,div_inv_eq_mul,div_mul_cancel₀ _ (sub_pos.mpr hx).ne']

lemma below (hd : 0 < d) (ht : t ∈ Ioo (0:ℝ) 1)
    (hy : y ∈ feasible n d) (i : Fin n) : t*y i < 1 :=
  (mul_le_of_le_one_right ht.1.le ((box n hd hy).2 i)).trans_lt ht.2

def Best (d t : ℝ) (y a : Fin n → ℝ) :=
  y ∈ feasible n d ∧ (∀ i, 0 ≤ a i) ∧
    ∀ z ∈ feasible n d, ∀ b : Fin n → ℝ, (∀ i, 0 ≤ b i) → dual t z b ≤ dual t y a

theorem best (hd : 0 < d) (ht : t ∈ Ioo (0:ℝ) 1) (h : Maximum d t y) :
    Best d t y (coeff t y) := by
  refine ⟨h.1,fun i => div_nonneg ((box n hd h.1).1 i)
    (sub_nonneg.mpr (below hd ht h.1 i).le),?_⟩
  intro z hz b hb
  have hl : dual t z b ≤ value t z :=
    div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ =>
      offer_le ht.1.le (hb i) (below hd ht hz i)) (by norm_num)
  exact (hl.trans (h.2 hz)).trans_eq (congrArg (· / (2:ℝ))
    (Finset.sum_congr rfl fun i _ => (touch (below hd ht h.1 i)).symm))

end Box
end Subthree.Regular
