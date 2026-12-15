import Subthree.SlotInterpolation

/-! Every contraction decreases the signed exponential average of a Gram kernel. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

namespace Slots
open Tensor Overlaps Coupling

variable {I J K L W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : V → Vec J}
  {Z : Matrix L K ℝ} {a b c d : ℝ} {e : I × J ≃ K}

open Residual
variable {u v : W → Vec I} {G H : ℕ → ℝ} {p : ℕ} {N M L₀ : ℝ}

lemma exp_series (μ : Weights W) (x : W → Vec I) (a : ℝ) :
    HasSum (fun p => (a^p/(p.factorial:ℝ))*gramMoment μ x p)
      (μ.avg fun i j => exp (a*kernel x i j)) := by
  simp only [gramMoment,← Weights.avg_scale]
  refine average_series (f := fun i j (p : ℕ) =>
    a^p/(p.factorial:ℝ)*kernel x i j ^ p) μ (fun i j => ?_)
  simp only [div_mul_eq_mul_div,← mul_pow,Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp _

lemma exp_avg_pos (μ : Weights W) (f : W → W → ℝ) :
    0 < μ.avg (fun i j => exp (f i j)) := by
  rw [Weights.avg_rows]
  exact (moment_pos μ (fun i => μ.mean (f i))).trans_le
    (μ.mean_mono fun i => Observe.exp_mean μ (f i))

lemma source_map (h : Source μ x N a b) {F : Matrix J I ℝ} (hf : Op F 1) :
    Source μ (fun i => F*x i) N a b := by
  refine ⟨h.rate,(contracted_energy hf μ _).trans h.length,?_,h.cost⟩
  apply le_trans _ h.moment
  apply Real.log_le_log (exp_avg_pos μ (fun i j => a*kernel (fun w => F*x w) i j))
  refine hasSum_le (fun p => ?_) (exp_series _ _ _) (exp_series _ _ _)
  have ha := h.rate
  exact mul_le_mul_of_nonneg_left (compressed_moments hf μ x p) (by positivity)

end Slots

end Subthree.Frob
