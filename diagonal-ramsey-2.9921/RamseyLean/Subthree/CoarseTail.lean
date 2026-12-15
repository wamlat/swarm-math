import Subthree.CoarseTruncation

/-! The high moment budget pays for the rescaling of the tail at every step. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
variable {I J K A W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype A]
  [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V}
  {n r ε δ C t b : ℝ} {X Y : Matrix I J ℝ}
namespace Sections
open Ent (action)
variable {p q : ℕ} {D H a : ℝ} {L : W → V → ℝ} {f g : V → ℝ}

lemma tail_power (p : ℕ) (x : ℝ) : (factor p)^2 * weight p (tail x) ≤ weight p x := by
  unfold tail
  split
  · rw [weight,zero_pow (by decide : 2 ≠ 0),zero_pow (by have := order_two p; omega : order p ≠ 0),
      add_zero,mul_zero]
    exact weight_nn _ _
  next h =>
    have he : 1 ≤ |x/2| := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
                              linarith
    have ht := pow_le_pow_right₀ he (order_two p)
    rw [sq_abs,(order_even p).pow_abs] at ht
    have hx : (factor p)^2 * ((x/2)^(order p)) = x^(order p)/4 := by
      rw [div_pow,order_scale]
      have := factor_pos p
      field_simp
    rw [weight,weight,mul_add,hx]
    have hu := (order_even p).pow_nonneg x
    linarith only [hu,hx,mul_le_mul_of_nonneg_left ht (sq_nonneg (factor p)),sq_nonneg x]

lemma tail_level {k : ℕ} {x : ℝ} (h : |x| ≤ 2^(k+1)) : |tail x| ≤ 2^k := by
  unfold tail
  split
  · rw [abs_zero]; positivity
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  rwa [← pow_succ]

def scale (ν : Weights V) (p : ℕ) (f : V → ℝ) := √(ν.mean fun v => weight p (f v))

lemma scale_tail (ν : Weights V) (p : ℕ) (f : V → ℝ) :
    factor p * scale ν p (fun v => tail (f v)) ≤ scale ν p f := by
  have hn := ν.mean_nonneg (fun v => weight_nn p (tail (f v)))
  rw [scale,scale]
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow,Real.sq_sqrt hn,← Weights.mean_scale]
  exact ν.mean_mono fun _ => tail_power _ _

end Sections

end Subthree.Frob.Residual.Retain
