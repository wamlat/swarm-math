import Subthree.BlockDual

/-! Testing a regression restricted on both the input and output sides. -/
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


variable {H : ℝ} {F : Matrix I I ℝ} {G : Matrix J J ℝ}
namespace Middle
open Quad (kron kron_transpose)
variable {A : Matrix (I × J) K ℝ} {R₀ S₀ : Matrix K K ℝ}
  {P' : Matrix I I ℝ} {Q' : Matrix J J ℝ}
  {h κ σ ζ : ℝ} {t : Finset L} {k m : ℕ}

def Restricted (μ : Weights W) (n : ℝ) (z : W → Vec K) (x : W → Vec I) (y : W → Vec J)
    (A : Matrix (I × J) K ℝ) : Prop :=
  ∃ E : Matrix K K ℝ, IsProj E ∧ A = regressor μ n z x y * E

lemma two_projections (hp : IsProj P) (hs : IsProj S₀) (T₀ : Matrix I K ℝ) :
    ‖P*(T₀*S₀)‖^2 = ⟪P*(T₀*S₀),T₀⟫ := by
  rw [block_energy hp,← Matrix.mul_assoc P,move_right,hs.symm,Matrix.mul_assoc,hs.square,
    real_inner_comm]

lemma Restricted.test (h : Restricted μ n z x y A)
    {E : Matrix (I × J) (I × J) ℝ} (he : IsProj E) :
    ‖E*A‖^2 = n*μ.mean (fun i => ⟪E*(A*z i),prodVec (x i) (y i)⟫) := by
  obtain ⟨S,hs,rfl⟩ := h
  rw [two_projections he hs,regressor_test]
  simp only [Matrix.mul_assoc]

variable {p : L → Matrix I I ℝ} {l : L → Matrix J J ℝ}

lemma Restricted.block_test (h : Restricted μ n z x y A)
    (hp : Blocks p d) (hl : Blocks l d) :
    ∑ j, ‖kron (p j) (l j)*A‖^2 =
      n*μ.mean (fun i => ∑ j, ⟪kron (p j) (l j)*(A*z i),prodVec (x i) (y i)⟫) := by
  rw [← Flat.sum_mean μ (fun i j => ⟪kron (p j) (l j)*(A*z i),prodVec (x i) (y i)⟫),
    mul_sum]
  exact sum_congr rfl (fun j _ => h.test ((hp.prod hl).proj j))


end Middle

end Localize

end Residual

end Subthree.Frob
