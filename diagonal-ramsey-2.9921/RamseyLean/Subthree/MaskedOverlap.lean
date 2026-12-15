import Subthree.RunLimitRepresented

/-! Section 33. Overlaps restricted to a fixed set of columns and a bound valid for every restriction. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset
open scoped Topology

namespace Weighted
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {L : W → V → ℝ} {n r u δ c : ℝ}

def masked (ν : Weights V) (L : W → V → ℝ) (r : ℝ) (T : Finset V) (i v : W) :=
  (∑ y ∈ T, ν.mass y * L i y * L v y) / r

omit [Fintype W] in
lemma masked_mean [DecidableEq V] (ν : Weights V) (L : W → V → ℝ)
    (r : ℝ) (T : Finset V) (i v : W) :
    masked ν L r T i v =
      ν.mean (fun y => if y ∈ T then L i y * L v y else 0) / r := by
  simp [masked,Weights.mean,mul_ite,mul_assoc]

lemma Input.masked_size (h : Input μ ν L n r u δ c) (T : Finset V) (i v : W) :
    |masked ν L r T i v| ≤ (2/c)^2*n := by
  have hn := h.power
  have hc := h.tests.param
  have hr := hn.trans_le h.low
  rw [masked,abs_div,abs_of_pos hr,div_le_iff₀ hr]
  calc
    _ ≤ ∑ y ∈ T, ν.mass y * ((2/c*n)*(2/c*n)) := by
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro y _
      rw [mul_assoc,abs_mul,abs_of_nonneg (ν.nonneg y),abs_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (h.size i y) (h.size v y)
        (abs_nonneg _) (by positivity)) (ν.nonneg y)
    _ ≤ 1 * ((2/c*n)*(2/c*n)) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (ES.mass_le ν T) (by positivity)
    _ = (2/c)^2*n*n := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h.low (by positivity)


end Weighted

end Subthree
