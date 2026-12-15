import Subthree.QuadraticCompression

/-! A weighted two-slot moment is a signed covariance matrix.
Its bilinear form is the expectation of two directional evaluations. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Quad
open Overlaps Tensor

variable {V W : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {x y : W → Vec I} {n m k : ℕ} {K₁ K₂ C D : ℝ}

def cov (μ : Weights W) (x : W → Vec I) (f : W → ℝ) : Matrix I I ℝ :=
  ∑ w, μ.mass w • f w • (x w * (x w)ᵀ)

omit [Fintype I] in
lemma cov_entry (f : W → ℝ) (a b : I) :
    cov μ x f a b = μ.mean (fun w => f w * (x w a () * x w b ())) := by
  simp [cov,Weights.mean,Matrix.sum_apply,Matrix.mul_apply]

omit [Fintype I] in
lemma cov_symm (f : W → ℝ) : (cov μ x f)ᵀ = cov μ x f := by
  ext a b
  simp only [Matrix.transpose_apply,cov_entry,mul_comm (x _ a ()) (x _ b ())]

omit [Fintype I] in
lemma cov_supported (h : Occupies x n k) (f : W → ℝ) (r : ℝ) :
    Supported (r • cov μ x f) n k := by
  obtain ⟨S,hS,hs⟩ := h
  refine ⟨S,hS,fun i hi j => ?_⟩
  simp [cov_entry,hs _ i hi,Weights.mean_const]

lemma dyad_inner (x y u v : Vec I) :
    ⟪x*yᵀ,u*vᵀ⟫ = ⟪x,u⟫ * ⟪y,v⟫ := by
  rw [← box_flat (Equiv.refl _),← box_flat (Equiv.refl _),flat_inner,box_inner]

lemma cov_form (μ : Weights W) (x : W → Vec I) (f : W → ℝ) (v u : Vec I) :
    ⟪cov μ x f * v,u⟫ = μ.mean (fun w => f w * (⟪x w,u⟫ * ⟪x w,v⟫)) := by
  rw [move_right]
  simp only [cov,sum_inner,real_inner_smul_left,dyad_inner,Weights.mean]

end Quad
end Subthree.Frob
