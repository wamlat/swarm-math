import Subthree.CoordinateSlot

/-! A list represented on a larger coordinate space. The bound
on the number of labels applies to the occupied slots. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
open Overlaps Labels Observe
namespace Padded

variable {W V : Type} [Fintype W] [Fintype V] [DecidableEq J]
  {μ : Weights W} {n k m : ℕ} {C D : ℝ}

def Form (μ : Weights W) (A : Matrix W J ℝ) (n k : ℕ) (C : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (e : I ↪ J) (f : W → I → ℝ),
    Family μ f n k C ∧ A = rows μ f * slot e

namespace Form
variable {A : Matrix W J ℝ}

lemma length (h : Form μ A n k C) : ‖A‖ ≤ √(k:ℝ)*√(n:ℝ) := by
  obtain ⟨I,_,e,f,hf,rfl⟩ := h
  rw [preserve]
  exact list_length hf

lemma gram (h : Form μ A n k C) : ‖Aᵀ * A‖ ≤ √(massBound k C) := by
  obtain ⟨I,_,e,f,hf,rfl⟩ := h
  classical
  rw [← gram_norm,kernel,gram_norm]
  exact gram_bound hf

lemma support (h : Form μ A n k C) :
    ∃ P : Matrix J J ℝ, Pᵀ = P ∧ A*P = A ∧ ‖P‖ ≤ √(k:ℝ)*(n:ℝ) := by
  obtain ⟨I,_,e,f,hf,rfl⟩ := h
  classical
  refine ⟨(slot e)ᵀ*slot e,?_,?_,?_⟩
  · rw [Matrix.transpose_mul,Matrix.transpose_transpose]
  · rw [← Matrix.mul_assoc,Matrix.mul_assoc (rows μ f),cancel,Matrix.mul_one]
  rw [← gram_norm,cancel]
  apply le_of_sq_le_sq _ (by positivity)
  rw [← gram_columns,Matrix.transpose_one,Matrix.one_mul,Matrix.trace_one,mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]
  exact_mod_cast hf.size

end Form
end Padded
end Subthree.Frob
