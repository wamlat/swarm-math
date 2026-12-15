import Subthree.ForecastTrace

/-! Test a regressor against a fixed matrix and replace predictable terms by their conditional means. -/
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
lemma regressor_test (μ : Weights W) (n : ℝ) (x : W → Vec I) (y : W → Vec J)
    (z : W → Vec K) (T₀ : Matrix (J × K) I ℝ) :
    ⟪T₀,regressor μ n x y z⟫ =
      n*μ.mean (fun i => ⟪T₀*x i,prodVec (y i) (z i)⟫) := by
  rw [regressor_eq,real_inner_smul_right,real_inner_comm,move_right,
    ← inner_transpose,Matrix.transpose_transpose,Matrix.transpose_mul,Matrix.transpose_transpose,
    ← analysis_map,real_inner_comm,← mean_inner]
  rfl

lemma known_test (μ : Weights W) (t : W → W) (x : W → Vec I) (hy : Known t y)
    (hz : Known t z) (T₀ : Matrix (J × K) I ℝ) :
    μ.mean (fun i => ⟪T₀*x i,prodVec (y i) (z i)⟫) =
      μ.mean (fun i => ⟪T₀*guess μ t x i,prodVec (y i) (z i)⟫) := by
  have hu : Known t (productRows y z) := by
    intro i j hij
    rw [productRows,productRows,hy _ _ hij,hz _ _ hij]
  have he := test_guess μ t hu (projectRows T₀ x)
  rw [guess_map] at he
  simpa only [real_inner_comm (prodVec _ _) (T₀ * _),projectRows,productRows] using he.symm

end Localize

end Residual

end Subthree.Frob
