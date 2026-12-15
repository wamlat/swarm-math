import Subthree.FlatTruncation

/-! Split a fourth power into its variance part and a bounded multiple of the exceptional event. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Residual
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : W → Vec J}
  {R S : W → W → ℝ} {T : W → V → ℝ} {s n r u η c a b C : ℝ}

namespace Flat
open Labels
variable {u₁ : J → Vec I} {m k : ℕ} {q ε δ d B : ℝ}

variable [DecidableEq I] {P Q : Matrix I I ℝ}

omit [Fintype W] [DecidableEq I] in
lemma Truncated.split {y : W → Vec I} (h : Truncated P x y B) (ε : ℝ) (i j : W) :
    kernel y i j ^ 4 ≤ (ε*B)^2*⟪y i,x j⟫^2 + B^8*exceed x (ε*B) (y i) j := by
  rw [kernel,exceed]
  split
  · rw [mul_one,← Even.pow_abs (show Even 4 by decide)]
    apply (pow_le_pow_left₀ (abs_nonneg _) (h.cap i j) 4).trans
    rw [← pow_mul,show 2*4 = 8 by rfl]
    exact le_add_of_nonneg_left (by positivity)
  · next hl =>
      rw [mul_zero,add_zero]
      rcases h.pair i j with hc|hc
      · rw [hc,zero_pow (by decide : (4:ℕ) ≠ 0)]
        positivity
      rw [hc,show (4:ℕ) = 2+2 by rfl,pow_add]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (le_of_not_ge hl) _

def fourthCost (ε B b : ℝ) := (ε*B)^2*(b*B^2) + B^8*(2*ε)

lemma Good.fourth_row {y : W → Vec I} (h : Good μ x n ε δ P) (hx : Prior μ x n d b a C)
    (he : 0 < ε) (hb : 0 < B) (hy : Truncated P x y B) (i : W) :
    n*μ.mean (fun j => kernel y i j ^ 4) ≤ fourthCost ε B b := by
  have hn := hx.power
  have hv := hx.variance (y i)
  simp only [real_inner_comm (y i)] at hv
  have ha : n*μ.mean (fun j => ⟪y i,x j⟫^2) ≤ b*B^2 := by
    apply (mul_le_mul_of_nonneg_left hv hn.le).trans
    rw [← mul_assoc,mul_div_cancel₀ _ hn.ne']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hy.size i) _) hx.cost.le
  have ht := h.ball hn.le he hb (hy.size i) (hy.range i)
  apply (mul_le_mul_of_nonneg_left (μ.mean_mono (hy.split ε i)) hn.le).trans
  rw [Weights.mean_add,Weights.mean_scale,Weights.mean_scale,mul_add,
    mul_left_comm n,mul_left_comm n (B^8)]
  exact add_le_add (mul_le_mul_of_nonneg_left ha (sq_nonneg _))
    (mul_le_mul_of_nonneg_left ht.le (by positivity))

end Flat

end Residual

end Subthree.Frob
