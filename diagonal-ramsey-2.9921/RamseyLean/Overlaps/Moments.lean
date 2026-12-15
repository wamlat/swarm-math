module

public import Overlaps.Gram
public import Overlaps.Powers

/-! Moment estimates uniform in dimension, truncation and distribution. -/

@[expose] public section
noncomputable section
open Real
namespace Overlaps
open Param

/-- Bernoulli's inequality on seven blocks of the odd exponent. -/
lemma seventh_le {m : ℕ} (hm : 7 ≤ m) {x : ℝ} (hx : 0 ≤ x) :
    x^7 ≤ 28^7 * D m (4*s*x) := by
  let k := L m / 7
  have hk : k*7 ≤ L m := by unfold k L; omega
  have hn : (L m:ℝ) ≤ 14 * (k:ℝ) := by
    exact_mod_cast (show L m ≤ 14 * k by unfold k L; omega)
  have hs : 1/2 ≤ 4*s := by linarith [s_bounds.1, t_pos]
  have hz : 0 ≤ 4*s*x/(L m:ℝ) := div_nonneg
    (mul_nonneg (by linarith) hx) (L_pos _).le
  have hb : 1 ≤ 1 + 4*s*x/(L m:ℝ) := by linarith
  have ha : x ≤ 28 * (1 + 4*s*x/(L m:ℝ))^k := by
    have a : x ≤ 28 * ((k:ℝ) * (4*s*x/(L m:ℝ))) := by
      rw [← mul_div_assoc, ← mul_div_assoc, le_div_iff₀ (L_pos _)]
      have h1 := mul_le_mul_of_nonneg_left hn hx
      have h2 := mul_le_mul_of_nonneg_left hs (show 0 ≤ (k:ℝ)*x by positivity)
      linarith only [h1,h2]
    have b := one_add_mul_le_pow (show -2 ≤ 4*s*x/(L m:ℝ) by linarith) k
    linarith only [a,b]
  have h7 := pow_le_pow_left₀ hx ha 7
  rw [mul_pow, ← pow_mul] at h7
  unfold D
  rw [max_eq_left (by linarith : 0 ≤ 1 + 4*s*x/(L m:ℝ))]
  exact h7.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb hk) (by positivity))

def K : ℝ := 2*28^7
lemma K_pos : 0 < K := by unfold K; positivity

/-- The extra odd moment has nonnegative mean. Pointwise it neutralizes
the entire large negative tail of the sixth moment. -/
lemma sixth_seventh {m : ℕ} (hm : 7 ≤ m) (x : ℝ) :
    x^6 + x^7 ≤ 1 + K * D m (4*s*x) := by
  rcases le_total x 0 with hx | hx
  · have h := mul_nonneg K_pos.le (D_nonneg m (4*s*x))
    rcases le_total x (-1) with h1 | h1
    · have a := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ x^6 by positivity)
        (show 1+x ≤ 0 by linarith)
      linarith only [a, h]
    · have a := pow_le_pow_left₀ (neg_nonneg.mpr hx) (show -x ≤ 1 by linarith) 6
      have b := (show Odd 7 from ⟨3, rfl⟩).pow_nonpos hx
      linarith only [a, b, h]
  · have a : x^6 ≤ 1+x^7 := by
      rcases le_total x 1 with hh | hh
      · have aux := pow_le_pow_left₀ hx hh 6
        linarith [show 0 ≤ x^7 by positivity]
      · linarith [pow_le_pow_right₀ hh (show 6 ≤ (7:ℕ) by decide)]
    unfold K
    linarith only [a, seventh_le hm hx]

lemma square_comparison (m : ℕ) (x y : ℝ) :
    (P m x y)^2 + (P m x y)^2 * (2*s*(x+y)/(L m:ℝ)) ≤
      D m (4*s*x) + D m (4*s*y) := by
  have he : (P m x y)^2 + (P m x y)^2 * (2*s*(x+y)/(L m:ℝ)) =
      (1 + 2*s*(x+y)/(L m:ℝ)) ^ L m := by
    unfold P L
    rw [pow_succ _ (2*m), Nat.mul_comm 2 m, pow_mul]
    ring
  rw [he]
  have bound : (1 + 2*s*(x+y)/(L m:ℝ)) ^ L m ≤ D m (4*s*max x y) := by
    apply (L_odd _).pow_le_pow.mpr
    apply le_max_of_le_left
    apply add_le_add_right
    apply div_le_div_of_nonneg_right _ (L_pos m).le
    have ha := mul_le_mul_of_nonneg_left (le_max_left x y) s_pos.le
    have hb := mul_le_mul_of_nonneg_left (le_max_right x y) s_pos.le
    linarith only [ha,hb]
  rcases max_choice x y with h | h <;> rw [h] at bound
  · exact bound.trans (le_add_of_nonneg_right (D_nonneg _ _))
  · exact bound.trans (le_add_of_nonneg_left (D_nonneg _ _))

variable {ι : Type*} [Fintype ι] {X Y : ι → ι → ℝ} (μ : Weights ι)

lemma avg_sixth (hx : Gram X) {m : ℕ} (hm : 7 ≤ m) :
    μ.avg (fun i j => (X i j)^6) ≤ 1 + K * μ.avg (fun i j => D m (4*s*X i j)) := by
  have H := μ.avg_mono (fun i j => sixth_seventh hm (X i j))
  rw [Weights.avg_add, Weights.avg_add, Weights.avg_const, Weights.avg_scale] at H
  exact le_trans (le_add_of_nonneg_right ((hx.pow 7).avg_nonneg μ)) H

lemma gram_P (hx : Gram X) (hy : Gram Y) (m : ℕ) :
    Gram (fun i j => P m (X i j) (Y i j)) :=
  ((hx.add hy).shift (mul_nonneg (by norm_num) s_pos.le) (L m)).pow m

lemma avg_square (hx : Gram X) (hy : Gram Y) (m : ℕ) :
    μ.avg (fun i j => (P m (X i j) (Y i j))^2) ≤
      μ.avg (fun i j => D m (4*s*X i j) + D m (4*s*Y i j)) := by
  have H := μ.avg_mono (fun i j => square_comparison m (X i j) (Y i j))
  rw [Weights.avg_add] at H
  refine le_trans (le_add_of_nonneg_right (Gram.avg_nonneg μ ?_)) H
  apply ((gram_P hx hy m).pow 2).mul
  simp only [div_eq_mul_inv, mul_right_comm (2*s) _ (L m:ℝ)⁻¹]
  exact (hx.add hy).scale (mul_nonneg (mul_nonneg (by norm_num) s_pos.le) (by positivity))

lemma avg_U (q : Profile) (hx : Gram X) (hy : Gram Y) (m : ℕ) :
    1 ≤ μ.avg (fun i j => q.U m (X i j) (Y i j)) := by
  have hp := ((hx.mul hy).mul (gram_P hx hy m)).avg_nonneg μ
  simp only [Profile.U, div_eq_inv_mul, mul_assoc] at hp ⊢
  rw [Weights.avg_add, Weights.avg_const, Weights.avg_scale, Weights.avg_add,
      Weights.avg_add, Weights.avg_scale]
  exact le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr q.height_pos.le)
    (add_nonneg (add_nonneg (hx.avg_nonneg μ) (hy.avg_nonneg μ)) (mul_nonneg q.coeff_nonneg hp)))

def budget (C : ℝ) := 3 + (K+1)*C

lemma budget_pos {C : ℝ} (hC : 0 ≤ C) : 0 < budget C := by
  have := K_pos
  unfold budget
  positivity

lemma avg_J (hx : Gram X) (hy : Gram Y) {m : ℕ} (hm : 7 ≤ m) {C : ℝ}
    (hc : μ.avg (fun i j => D m (4*s*X i j) + D m (4*s*Y i j)) ≤ C) :
    μ.avg (fun i j => J m (X i j) (Y i j)) ≤ budget C := by
  have hp := (avg_square μ hx hy m).trans hc
  rw [Weights.avg_add] at hc
  unfold J budget
  rw [Weights.avg_add, Weights.avg_add, Weights.avg_add, Weights.avg_const]
  linarith only [avg_sixth μ hx hm, avg_sixth μ hy hm, hp,
    mul_le_mul_of_nonneg_left hc K_pos.le]

end Overlaps
