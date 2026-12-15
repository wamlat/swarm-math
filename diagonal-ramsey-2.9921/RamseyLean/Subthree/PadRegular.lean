import Subthree.UniformSquares

/-! Relocate a regular array of arbitrary linear dimension into common quadratic slots, preserving every pairwise inner product. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Quad
open Overlaps Tensor

variable {V W : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {x : W → Vec I} {n A B K ε t r : ℝ}

variable {R : W → V → ℝ} {f : V → ℝ}

open Padded

theorem Fit.relocate (h : Fit μ x n A B) {m k : ℕ}
    (hi : Fintype.card I ≤ k*m) (hj : k*m ≤ Fintype.card J) :
    ∃ y : W → Vec J, Fit μ y n A B ∧ Occupies y m k ∧
      ∀ i j, ⟪y i,y j⟫ = ⟪x i,x j⟫ := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (hi.trans hj)
  let y (w : W) := (slot e)ᵀ * x w
  have he (i j : W) : ⟪y i,y j⟫ = ⟪x i,x j⟫ := by
    rw [show y i = _ from rfl,show y j = _ from rfl,move_left,Matrix.transpose_transpose,
      ← Matrix.mul_assoc,cancel,Matrix.one_mul]
  refine ⟨y,⟨h.power,fun i => (slot_norm e (x i)).trans_le (h.length i),?_⟩,?_,he⟩
  · simpa only [he] using h.fourth
  refine ⟨univ.image e,card_image_le.trans (by simpa using hi),fun i j hj => ?_⟩
  have hu (l : I) : e l ≠ j := fun hl => hj (mem_image.mpr ⟨l,mem_univ _,hl⟩)
  simp [y,Matrix.mul_apply,slot,hu]

end Quad
end Subthree.Frob
