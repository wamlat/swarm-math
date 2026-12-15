import Subthree.NestedCuts

/-! A contraction on the complementary slots acts by right multiplication in this orientation. -/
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

namespace Trim
open Retain
open Localize.Fork (same_size same_op identity_op)
open Quad (kron flatten kron_op)

open Slots
open scoped Classical
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty I]
  {S T B C₀ D E : Finset A} {z y : Vec (A → I)}
  {d q t ε δ : ℝ}

omit [Fintype I] in
lemma cut_opposite (S : Finset A) (z : Vec (A → I)) :
    cut Sᶜ z = (cut S z)ᵀ.submatrix (Equiv.refl _) (castKeys (compl_compl S) I) := by
  apply cut_unique
  intro x
  rw [Matrix.submatrix_apply,Equiv.refl_apply,cast_pick,Matrix.transpose_apply,cut_pick]

lemma opposite_iff : Acts Sᶜ z y ↔
    ∃ P : Matrix (Key Sᶜ I) (Key Sᶜ I) ℝ, Op P 1 ∧ cut S y = cut S z * P := by
  constructor
  · rintro ⟨P,hp,he⟩
    refine ⟨Pᵀ,Op.transpose hp zero_le_one,?_⟩
    rw [cut_opposite,cut_opposite S z] at he
    ext i j
    obtain ⟨i,rfl⟩ := (castKeys (compl_compl S) I).surjective i
    have hh := congrArg (fun Z => Z j i) he
    simp only [Matrix.submatrix_apply,Equiv.refl_apply,Matrix.transpose_apply,
      Matrix.mul_apply] at hh
    rw [Matrix.mul_apply,hh]
    exact sum_congr rfl fun k _ => mul_comm _ _
  rintro ⟨P,hp,he⟩
  refine ⟨Pᵀ,Op.transpose hp zero_le_one,?_⟩
  rw [cut_opposite,cut_opposite S z,he,Matrix.transpose_mul]
  ext i j
  simp only [Matrix.submatrix_apply,Equiv.refl_apply,Matrix.mul_apply]

end Trim

end Residual

end Subthree.Frob
