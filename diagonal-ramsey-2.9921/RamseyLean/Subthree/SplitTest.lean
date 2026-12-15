import Subthree.Expense

/-! A comparison of products and a scalar exponential estimate.
The increment may have support anywhere, with no cancellation
between different colour events. -/
noncomputable section
namespace Subthree.Poisson
open Real Finset

variable {M : Type}

lemma prod_shift {ι : Type} (s : Finset ι) {x y u : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, x i ≤ y i) (hu : ∀ i, 0 ≤ u i) :
    (∏ i ∈ s, (x i + u i)) - (∏ i ∈ s, x i) ≤
      (∏ i ∈ s, (y i + u i)) - (∏ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    have h2 := prod_le_prod₀ (s := s) (f := x) (g := fun j => x j + u j) (fun i _ => hx i)
      (fun i _ => le_add_of_nonneg_right (hu i))
    have h3 := prod_le_prod₀ (s := s) (f := fun j => x j+u j) (g := fun j => y j+u j)
      (fun i _ => add_nonneg (hx i) (hu i)) (fun i _ => add_le_add (hy i) le_rfl)
    linarith only [mul_le_mul_of_nonneg_left h3 (hu i),mul_le_mul_of_nonneg_left ih
      ((hx i).trans (hy i)),mul_le_mul_of_nonneg_right (hy i) (sub_nonneg.mpr h2)]

lemma split_shift (p : Points M) {B b H A U : M → ℝ}
    (hu : ∀ i, 0 ≤ U i)
    (h₁ : ∀ i, exp (H i-b i) ≤ 1+A i)
    (h₂ : ∀ i, exp (B i-b i) ≤ exp (H i-b i) + U i) :
    exp (p.total B) ≤ exp (p.total H) +
      exp (p.total b)*(p.grow (fun i => A i+U i)-p.grow A) := by
  have e (f : M → ℝ) :
      exp (p.total f) / exp (p.total b) = ∏ i, exp (f (p.y i)-b (p.y i)) := by
    rw [← exp_sub,← exp_sum,Points.total,Points.total,sum_sub_distrib]
  have hh := prod_shift univ (x := fun i => exp (H (p.y i)-b (p.y i)))
    (y := fun i => 1+A (p.y i)) (u := fun i => U (p.y i))
    (fun _ => (exp_pos _).le) (fun i => h₁ _) (fun i => hu _)
  rw [← sub_le_iff_le_add',← div_le_iff₀' (exp_pos _),sub_div,e,e]
  unfold Points.grow
  simp only [← add_assoc]
  apply le_trans _ hh
  exact sub_le_sub (prod_le_prod₀ (fun _ _ => (exp_pos _).le) (fun _ _ => h₂ _)) le_rfl

lemma power_chord {C z : ℝ} (hc : 0 ≤ C) :
    1+(1+C)*(exp z-1) ≤ exp ((1+C)*z) := by
  have hp : 0 < 1+C := by positivity
  have hv := convexOn_exp.2 (Set.mem_univ ((1+C)*z)) (Set.mem_univ 0)
    (one_div_pos.mpr hp).le (div_nonneg hc hp.le) (by field_simp)
  simp only [smul_eq_mul,one_div,inv_mul_cancel_left₀ hp.ne',mul_zero,add_zero,
    Real.exp_zero,mul_one] at hv
  field_simp at hv
  linarith only [hv]

lemma combine {R S M D C Z : ℝ} (hr : 0 ≤ R) (hc : 0 ≤ C) (hz : 0 ≤ Z)
    (he : S*exp D ≤ R*exp M*(1+C)) :
    R*exp M + S*exp D*(exp Z-1) ≤ R*exp (M+(1+C)*Z) := by
  have h1 := mul_le_mul_of_nonneg_right he (sub_nonneg.mpr (one_le_exp_iff.mpr hz))
  have h2 := mul_le_mul_of_nonneg_left (power_chord (z := Z) hc)
    (mul_nonneg hr (exp_pos M).le)
  rw [exp_add]
  linarith only [h1,h2]

end Subthree.Poisson

