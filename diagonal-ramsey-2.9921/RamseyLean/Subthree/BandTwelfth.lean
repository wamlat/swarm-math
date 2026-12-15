import Subthree.ApproximateProduct

/-! Bound the input to the three truncations by the original exponential overlap constants. -/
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

lemma N_twelfth :
    μ.mean (fun i => μ.mean fun j => |D.N i j|^12) ≤
      gramMoment μ x 24 + gramMoment μ x 48 := by
  rw [← Weights.avg_rows]
  apply le_trans _ (add_le_add le_rfl (D.moments 24))
  rw [gramMoment,← Weights.avg_add]
  apply μ.avg_mono
  intro i j
  rw [N,Even.pow_abs (show Even 12 by decide),mul_pow]
  have he := sq_nonneg ((kernel x i j)^12 - (kernel D.z i j)^12)
  nlinarith only [he,sq_nonneg (kernel x i j ^ 12),sq_nonneg (kernel D.z i j ^ 12)]

lemma gain_factor (n : ℝ) (hx : kernel x = Weighted.gram ν T r) :
    D.gain n (kernel x) = fun w j => (n/r) *
      Weighted.comp ν (Weighted.comp μ D.N T) (Weighted.flip T) w j := by
  funext w j
  change n * μ.mean (fun i => D.N w i * kernel x i j) = _
  rw [hx]
  simp only [Weighted.gram,Weighted.comp,← Weights.mean_right,← Weights.mean_scale]
  rw [Weights.mean_comm]
  apply congrArg ν.mean
  funext y
  apply congrArg μ.mean
  funext i
  ring


end Band

end Residual

end Subthree.Frob
