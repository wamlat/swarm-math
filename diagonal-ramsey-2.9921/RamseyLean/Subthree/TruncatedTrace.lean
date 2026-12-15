import Subthree.TruncateGain

/-! Translate the error into the trace norm of the graph test after the last multiplication. -/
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

variable [DecidableEq I] [DecidableEq W]

namespace Band
variable (D : Band μ x)
variable {F : Matrix I I ℝ} {t d : ℝ}

theorem truncated_trace (h : Weighted.Input μ ν T n r u η c)
    (hx : kernel x = Weighted.gram ν T r) (hp : Prior μ x n d b a C) (ht : 1 ≤ t) :
    ∃ H : W → W → ℝ, (∀ i j, |H i j| ≤ t^3) ∧
      t^3 * nuclear (encode μ ν (Weighted.comp μ H T) - encode μ ν (D.q₀ n T)) ≤
        replacementCost u η c a C * (2/c*n) := by
  obtain ⟨H,hh,he⟩ := D.truncate_gain h hx hp ht
  refine ⟨H,hh,?_⟩
  rw [q₀,encode_comp,encode_comp,← Matrix.sub_mul]
  have ht' := zero_lt_one.trans_le ht
  have hn := h.power
  have hc := h.tests.param
  apply (mul_le_mul_of_nonneg_left (nuclear_product _ _) (by positivity : 0 ≤ t^3)).trans
  rw [← mul_assoc,norm_sub_rev]
  exact mul_le_mul he (encode_length μ ν (by positivity : 0 ≤ 2/c*n) h.size)
    (norm_nonneg _) ((by positivity : 0 ≤ t^3 * ‖encode μ μ (D.gain n (kernel x)) -
      encode μ μ H‖).trans he)


end Band

end Residual

end Subthree.Frob
