import Subthree.FlatFourth

/-! Uniform fourth moment estimate for all truncations inside the chosen complement. -/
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

theorem Good.fourth {y : W → Vec I} (h : Good μ x n ε δ P) (hx : Prior μ x n d b a C)
    (he : 0 < ε) (hb : 0 < B) (hy : Truncated P x y B) :
    n*gramMoment μ y 4 ≤ fourthCost ε B b := by
  rw [gramMoment,Weights.avg_rows,← Weights.mean_scale]
  exact μ.mean_le (h.fourth_row hx he hb hy)

lemma fourthCost_limit {L : Filter ℕ} {e : ℕ → ℝ} (he : Tendsto e L (𝓝 0)) (B b : ℝ) :
    Tendsto (fun i => fourthCost (e i) B b) L (𝓝 0) := by
  have hc : Continuous (fun ε => fourthCost ε B b) := by
    unfold fourthCost
    fun_prop
  have ht := (hc.tendsto 0).comp he
  simpa only [Function.comp_def,fourthCost,zero_mul,zero_pow (by decide : (2:ℕ) ≠ 0),
    mul_zero,add_zero] using ht

end Flat

end Residual

end Subthree.Frob
