import Subthree.PivotJointError

/-! Convert matrix operator control back to weighted action on arbitrary scalar tests. -/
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

namespace Pivot
open Retain
variable {H G : Type} [Fintype H] [Fintype G]
  {d q B M ξ ε δ η₁ D : ℝ}
  {X : Matrix K W ℝ} {e : I × J ≃ L}

open Observe
variable {m k : ℕ}

def scalar (ν : Weights V) (t : V → ℝ) : Vec V :=
  Tensor.vec fun v => √(ν.mass v)*t v

lemma scalar_sq (ν : Weights V) (t : V → ℝ) :
    ‖scalar ν t‖^2 = Weighted.energy ν t := by
  simp only [scalar,squares,Tensor.vec,Matrix.of_apply,mul_pow,Real.sq_sqrt (ν.nonneg _),
    Weighted.energy,Weights.mean]

lemma scalar_action (μ : Weights W) (ν : Weights V) (T : W → V → ℝ) (t : V → ℝ) :
    encode μ ν T * scalar ν t = scalar μ (Ent.action ν T t) := by
  ext w _
  simp only [scalar,Tensor.vec,encode,Matrix.of_apply,Matrix.mul_apply,Ent.action,Weights.mean,
    mul_sum]
  refine sum_congr rfl fun v _ => ?_
  conv_rhs => rw [← Real.mul_self_sqrt (ν.nonneg v)]
  ring

lemma op_of_encode (h : Op (encode μ ν T) b) : Weighted.Op μ ν T (b^2) := by
  intro t
  have he := pow_le_pow_left₀ (norm_nonneg _) (h (scalar ν t)) 2
  rwa [mul_pow,scalar_action,scalar_sq,scalar_sq] at he

omit [Fintype W] in
lemma test_centered (ν : Weights V) (T : W → V → ℝ) (t : V → ℝ) (w : W) :
    Ent.action ν (fun w y => T w y - 1) t w =
      ν.mean (fun y => T w y*t y) - ν.mean t := by
  simp only [Ent.action,sub_mul,one_mul,Weights.mean_sub]

lemma flip_encode (μ : Weights W) (ν : Weights V) (T : W → V → ℝ) :
    encode ν μ (Weighted.flip T) = (encode μ ν T)ᵀ := by
  ext
  simp [encode,Weighted.flip,mul_comm]


end Pivot

end Residual

end Subthree.Frob
