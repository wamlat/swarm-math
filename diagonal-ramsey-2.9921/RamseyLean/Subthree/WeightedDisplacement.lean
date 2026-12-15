import Subthree.PayoffComparison

/-! Interpolation of a nonnegative cost under a fourth moment weight. -/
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

lemma weighted_displacement_entry {w Y M : ℝ} (hn : 0 < n) (hy : 0 ≤ Y) (hm : 0 < M) :
    w*Y ≤ M*Y + (n*(w^4) + n⁻¹*Y^2)/M := by
  rw [← sub_le_iff_le_add',le_div_iff₀ hm]
  have he : (w-M)*M ≤ w^2 := by nlinarith only [sq_nonneg (w-M),sq_nonneg w,sq_nonneg M]
  have hf : w^2*Y ≤ n*w^4+n⁻¹*Y^2 := by
    apply le_of_mul_le_mul_left _ hn
    rw [mul_add n,← mul_assoc n n⁻¹,mul_inv_cancel₀ hn.ne']
    nlinarith only [sq_nonneg (n*w^2-Y),mul_nonneg (mul_nonneg hn.le (sq_nonneg w)) hy]
  linarith only [(mul_le_mul_of_nonneg_right he hy).trans hf]

lemma weighted_displacement {w Y : W → V → ℝ} {M : ℝ}
    (hn : 0 < n) (hy : ∀ i j, 0 ≤ Y i j) (hm : 0 < M) (μ : Weights W) (ν : Weights V) :
    μ.mean (fun i => ν.mean fun j => w i j*Y i j) ≤
      M*μ.mean (fun i => ν.mean (Y i)) +
        (n*μ.mean (fun i => ν.mean fun j => w i j ^ 4) +
        n⁻¹*μ.mean (fun i => ν.mean fun j => Y i j ^ 2))/M := by
  have he := μ.mean_mono fun i => ν.mean_mono fun j =>
    weighted_displacement_entry (w := w i j) hn (hy i j) hm
  simpa only [div_eq_mul_inv,Weights.mean_add,Weights.mean_right,Weights.mean_scale] using he

end Residual

end Subthree.Frob
