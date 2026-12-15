import Subthree.NoiseRegular

/-! Telescope the product into one predictable term and two partition errors. -/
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

omit [Fintype J] [Fintype K] in
lemma prod_telescope (a b : Vec J) (c d : Vec K) :
    prodVec a c = prodVec b d + prodVec (a-b) c + prodVec b (c-d) := by
  ext ⟨i,j⟩ u
  cases u
  change a i () * c j () = b i () * d j () + (a i () - b i ()) * c j () +
    b i () * (c j () - d j ())
  ring

lemma regression_split (μ : Weights W) (n : ℝ) (x : W → Vec I) (y : W → Vec J)
    (z : W → Vec K) (t : W → W) (T₀ : Matrix (J × K) I ℝ) :
    ⟪T₀,regressor μ n x y z⟫ =
      ⟪T₀,regressor μ n (guess μ t x) (guess μ t y) (guess μ t z)⟫ +
      ⟪T₀,regressor μ n x (noise μ t y) z⟫ +
      ⟪T₀,regressor μ n x (guess μ t y) (noise μ t z)⟫ := by
  simp only [regressor_test]
  rw [← known_test μ t x (known μ t y) (known μ t z),← mul_add,← mul_add,
    ← Weights.mean_add,← Weights.mean_add]
  apply congrArg (n*·)
  apply congrArg μ.mean
  funext i
  rw [prod_telescope (y i) (guess μ t y i) (z i) (guess μ t z i),inner_add_right,
    inner_add_right]
  rfl


end Localize

end Residual

end Subthree.Frob
