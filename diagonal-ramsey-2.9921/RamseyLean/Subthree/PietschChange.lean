import Subthree.PietschKernel

/-! The same column law survives a bounded density change of the row law. Its price is linear in the original log density limit. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Tensor Residual
open scoped Topology Matrix.Norms.Frobenius RealInnerProductSpace

namespace Pietsch
open _root_.Matrix
variable {I V W : Type} [Fintype I] [Fintype V] [Fintype W]
  {ν : Weights V} {μ σ : Weights W} {L : W → V → ℝ}
  {K B C D R t : ℝ} {z : V → Vec I} {x u : Vec I} {Z : Matrix I I ℝ}

variable {γ : Weights V} {p δ c h : ℝ}

lemma Control.change (H : Control μ ν γ L B) (d : Ent.Density σ μ h) :
    Control σ ν γ L (√(exp h)*B) := by
  have hp := H.pos
  refine ⟨by positivity,H.ac,H.half,fun f => ?_⟩
  rw [mul_pow,Real.sq_sqrt (exp_pos _).le,mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (H.test f) (exp_pos _).le)
  unfold Weighted.energy Weights.mean
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [← mul_assoc (exp h)]
  exact mul_le_mul_of_nonneg_right (d.bound i) (sq_nonneg _)

lemma price_slow {f : ℕ → ℝ} (hf : Rates.Slow f) (p δ c : ℝ) :
    Rates.Slow (fun n => price p δ c (f n)) := by
  unfold price budget
  simp only [div_eq_mul_inv]
  exact (Rates.Slow.constant _).mul (((((Rates.Slow.constant _).mul hf).add
    (Rates.Slow.constant _)).mul (Rates.Slow.constant _)).mul (Rates.Slow.constant _))


end Pietsch

end Subthree
