import Subthree.MomentPairing

/-! A bounded scalar weight can be placed in a single input with uniform control of its energy and every Gram moment. -/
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

namespace Grouping
open Slots Coupling
open scoped Classical
variable {A B C₀ D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C₀] [DecidableEq C₀] [Fintype D] [DecidableEq D]
  {f : W → ℝ} {F G : ℕ → ℝ} {H M d r₀ ε δ : ℝ}

def weightedCost (F : ℕ → ℝ) (M : ℝ) (p : ℕ) := (M*M)^p * (1 + F (2*p))

lemma weight_moment (hx : Envelope μ x F) (hf : ∀ i, |f i| ≤ M) :
    Envelope μ (fun i => f i • x i) (weightedCost F M) := by
  intro p
  rw [weightedCost,gramMoment]
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add_right (hx (2*p)) 1)
    (pow_nonneg (mul_self_nonneg M) p))
  rw [gramMoment,← Weights.avg_const μ 1,← Weights.avg_add,← Weights.avg_scale]
  apply μ.avg_mono
  intro i j
  rw [kernel,real_inner_smul_left,real_inner_smul_right,← mul_assoc]
  apply (le_abs_self _).trans
  rw [abs_pow,abs_mul,abs_mul,mul_pow]
  refine mul_le_mul (pow_le_pow_left₀ (by positivity)
    (mul_le_mul (hf i) (hf j) (abs_nonneg _) ((abs_nonneg _).trans (hf i))) _)
    ?_ (by positivity) (pow_nonneg (mul_self_nonneg _) _)
  have hh := Slots.power_double |kernel x i j| p
  rw [pow_mul,sq_abs,← pow_mul] at hh
  exact hh

lemma weight_size (hx : energy μ x ≤ d*n) (hf : ∀ i, |f i| ≤ M) :
    energy μ (fun i => f i • x i) ≤ M^2*d*n := by
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left hx (sq_nonneg _))
  rw [energy,energy,← Weights.mean_scale]
  apply μ.mean_mono
  intro i
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr ((hf i).trans (le_abs_self _))) (sq_nonneg _)

end Grouping

end Residual

end Subthree.Frob
