import Subthree.SignalSchwarz

/-! The total contribution from pairs of responses with opposite signs tends to zero, uniformly in the mask. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Finset Ent Weighted Coins Filter
open scoped Topology Classical
variable {W V I : Type} [Fintype W] [Fintype V] [Fintype I]
  {μ : Weights W} {ν : Weights V} {L : W → V → ℝ} {f g : W → I → ℝ}
  {a : V → I → ℝ} {b B δ C D : ℝ} {n k m : ℕ}

lemma masked_loss {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (x y : ℝ) :
    -(t * (x * y)) ≤ max (-x) 0 * |y| + |x| * max (-y) 0 := by
  rcases ht with ⟨h0,h1⟩
  rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy
  · exact le_trans (neg_nonpos.mpr (by positivity)) (by positivity)
  · rw [max_eq_right (neg_nonpos.mpr hx),zero_mul,zero_add,abs_of_nonneg hx,
      max_eq_left (neg_nonneg.mpr hy),mul_neg,neg_le_neg_iff]
    exact le_mul_of_le_one_left (mul_nonpos_of_nonneg_of_nonpos hx hy) h1
  · rw [max_eq_right (neg_nonpos.mpr hy),mul_zero,add_zero,abs_of_nonneg hy,
      max_eq_left (neg_nonneg.mpr hx),neg_mul,neg_le_neg_iff]
    exact le_mul_of_le_one_left (mul_nonpos_of_nonpos_of_nonneg hx hy) h1
  · exact le_trans (neg_nonpos.mpr (mul_nonneg h0 (mul_nonneg_of_nonpos_of_nonpos hx hy)))
      (by positivity)

def signCost (n k m : ℕ) (b B C D : ℝ) :=
  √((n:ℝ)⁻¹ * (k * negCost b C n)) * √(B*m) +
    √(B*k) * √((n:ℝ)⁻¹ * (m * negCost b D n))

lemma signCost_nn (n k m : ℕ) (b B C D : ℝ) : 0 ≤ signCost n k m b B C D := by
  unfold signCost
  positivity

lemma signCost_limit (k m : ℕ) (b B C D : ℝ) :
    Tendsto (fun n => signCost n k m b B C D) atTop (𝓝 0) := by
  simpa only [signCost,Real.sqrt_zero,zero_mul,mul_zero,add_zero] using
    (((negative_limit k b C).sqrt).mul_const √(B*m)).add
      (((negative_limit m b D).sqrt).const_mul √(B*k))

end Subthree.Labels
