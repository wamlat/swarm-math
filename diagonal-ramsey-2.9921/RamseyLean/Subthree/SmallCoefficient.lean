import Subthree.PredictedProduct

/-! Bound the predictable term against a matrix supported on low singular directions. -/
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

namespace Localize
variable {d q B M ξ ε δ η₁ D : ℝ}
  {P : Matrix I I ℝ} {Q : Matrix J J ℝ}

variable {K₁ : ℝ} {z : W → Vec K} {w : W → Vec I}

variable {A : K → Matrix J I ℝ}

open Ent.Normal
variable {τ : ℝ}

open Quad (vectorize vectorize_norm)
variable {U : Matrix J J ℝ} {X Y : Matrix I I ℝ}

variable {F : Matrix I I ℝ} {G : Matrix J J ℝ}

variable {m : ℕ} {L₁ : Fin m → Matrix I I ℝ} {L₂ : Fin m → Matrix J J ℝ}

variable {v v' : Fin m → W → Vec I} {e e' : Fin m → W → Vec J}

variable {y' : W → Vec J}

variable {H : ℝ} {N : Matrix W W ℝ} {Z : Matrix W I ℝ}

open Quad.Partition Observe
variable [DecidableEq W] {t : W → W} {l : ℕ}

variable {T₀ : Matrix (J × K) I ℝ}

omit [DecidableEq W] in
lemma product_size (μ : Weights W) (hy : ∀ i, ‖y i‖ ≤ B) (hz : ∀ i, ‖z i‖ ≤ B) :
    μ.mean (fun i => ‖prodVec (y i) (z i)‖^2) ≤ B^4 := by
  apply μ.mean_le
  intro i
  rw [prodVec,box_norm,show 4 = 2*2 by rfl,pow_mul,sq B]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul (hy i) (hz i) (norm_nonneg _) ((norm_nonneg _).trans (hy i))) 2

omit [DecidableEq W] in
lemma coefficient_estimate (ho : Op T₀ (√(K₁/n))) (hk : 0 < K₁) (hn : 0 < n)
    (hx : μ.mean (fun i => ‖x i‖^2) ≤ M)
    (hy : ∀ i, ‖y i‖ ≤ B) (hz : ∀ i, ‖z i‖ ≤ B) :
    ⟪T₀,regressor μ n x y z⟫ ≤ n * √((K₁/n*M)*B^4) := by
  have hu : μ.mean (fun i => ‖T₀*x i‖^2) ≤ K₁/n*M := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hx (show 0 ≤ K₁/n by positivity))
    rw [← Weights.mean_scale]
    apply μ.mean_mono
    intro i
    exact (pow_le_pow_left₀ (norm_nonneg _) (ho (x i)) 2).trans_eq
      (by rw [mul_pow,Real.sq_sqrt (by positivity)])
  rw [regressor_test]
  apply mul_le_mul_of_nonneg_left _ hn.le
  apply Real.le_sqrt_of_sq_le
  apply (mean_cs μ (projectRows T₀ x) (productRows y z)).trans
  exact mul_le_mul hu (product_size μ hy hz)
    (μ.mean_nonneg fun _ => sq_nonneg _) ((μ.mean_nonneg fun _ => sq_nonneg _).trans hu)


end Localize

end Residual

end Subthree.Frob
