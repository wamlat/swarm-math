import Subthree.CutEstimates

/-! Carry prescribed subspace restrictions through both positive maps and the final cut. -/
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

lemma LowerCut.support {F : Matrix I I ℝ} (hc : LowerCut X P Y δ b)
    (hd : 0 < δ) (hf : IsProj F) (hs : F*X = X) : F*P = P := by
  have hu := positive_support hf (hc.proj.pos.smul hd.le) hc.large hs
  rw [Matrix.mul_smul] at hu
  exact smul_right_injective _ hd.ne' hu

lemma transfer_support {G : Matrix J J ℝ} (hs : ∀ k, G*A k = A k) (X : Matrix I I ℝ) :
    G*transfer A X = transfer A X := by
  rw [transfer,Matrix.mul_sum]
  exact sum_congr rfl fun k _ => by rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hs]

lemma output_support {G : Matrix J J ℝ} (hs : ∀ k, G*A k = A k) (v : Vec I) :
    G*output A v = output A v := by
  have he : transfer A (v*vᵀ) = output A v := by
    apply_fun vectorize
    · rw [transfer_vec,output_vec]
      rw [← box_flat (Equiv.refl (I × I)) v v]
      rfl
    · exact fun _ _ h => congrArg Quad.flatten h
  rw [← he,transfer_support hs]

lemma Selected.supported {G : Matrix J J ℝ} (hu : Selected μ w y A U n τ r ξ)
    (hg : IsProj G) (hs : ∀ k, G*A k = A k) : G*U = U := by
  obtain ⟨v,hv⟩ := hu.support
  exact positive_support hg hu.pos hv (output_support hs v)


end Localize

end Residual

end Subthree.Frob
