import Subthree.HighSupport

/-! Removing a subprojection preserves the original range and adds its trace to the dimension loss. -/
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

variable {F : Matrix I I ℝ}

lemma reverse_support (hp : IsProj P) (hf : IsProj F) (h : P*F = F) : F*P = F := by
  have hh := congrArg Matrix.transpose h
  rwa [Matrix.transpose_mul,hp.symm,hf.symm] at hh

lemma difference_proj (hp : IsProj P) (hf : IsProj F) (h : P*F = F) : IsProj (P-F) := by
  refine ⟨by rw [Matrix.transpose_sub,hp.symm,hf.symm],?_⟩
  rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,hp.square,h,hf.square,
    reverse_support hp hf h,sub_self,sub_zero]

lemma remainder_support (hp : IsProj P) (h : P*F = F) : P*(P-F) = P-F := by
  rw [Matrix.mul_sub,hp.square,h]

lemma trace_loss [DecidableEq I] (P F : Matrix I I ℝ) :
    (1-(P-F)).trace = (1-P).trace + F.trace := by
  rw [show (1 : Matrix I I ℝ)-(P-F) = (1-P)+F by abel,Matrix.trace_add]

end Localize

end Residual

end Subthree.Frob
