import Subthree.CrossedDeletion

/-! Left contraction is stable under a change of row or column coordinates and under an extra identity factor. -/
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
variable {U H Z : Type} [Fintype U] [Fintype H] [Fintype Z] {d q t ε δ : ℝ}
  {F : Matrix (I × K) J ℝ} {G : Matrix U (L × V) ℝ} {D : Matrix L K ℝ}

def Shrink (Y X : Matrix I J ℝ) :=
  ∃ P : Matrix I I ℝ, Op P 1 ∧ Y = P*X

variable {X Y : Matrix I J ℝ}

lemma Shrink.op (h : Shrink Y X) (hx : Op X a) : Op Y a := by
  obtain ⟨P,hp,rfl⟩ := h
  intro _ _ Z
  simpa only [one_mul] using Op.trans hp zero_le_one hx Z

lemma Shrink.size (h : Shrink Y X) : ‖Y‖ ≤ ‖X‖ := by
  obtain ⟨P,hp,rfl⟩ := h
  exact (hp X).trans_eq (one_mul _)

omit [Fintype J] [Fintype L] in
lemma Shrink.reindex (e : K ≃ I) (f : L ≃ J)
    (h : Shrink (Y.submatrix e f) (X.submatrix e f)) : Shrink Y X := by
  obtain ⟨P,hp,he⟩ := h
  refine ⟨Slots.relabel P e e,Slots.relabel_op hp zero_le_one _ _,?_⟩
  ext i j
  obtain ⟨i,rfl⟩ := e.surjective i
  obtain ⟨j,rfl⟩ := f.surjective j
  have ht := congrArg (fun Z : Matrix K L ℝ => Z i j) he
  simp only [Matrix.submatrix_apply,Matrix.mul_apply] at ht
  rw [Matrix.mul_apply,← e.sum_comp]
  simpa only [Slots.relabel,Matrix.submatrix_apply,Equiv.symm_apply_apply] using ht

omit [Fintype J] in
lemma Shrink.extra {U : Type} [Fintype U] {X Y : Matrix (U × I) J ℝ}
    {P : Matrix I I ℝ} (hp : Op P 1)
    (h : ∀ u i j, Y (u,i) j = ∑ k, P i k * X (u,k) j) : Shrink Y X := by
  classical
  refine ⟨kron (1 : Matrix U U ℝ) P,?_,?_⟩
  · intro _ _ Z
    simpa only [one_mul] using kron_op (identity_op U) hp zero_le_one zero_le_one Z
  ext ⟨u,i⟩ j
  rw [thread_entry,h]

end Trim

end Residual

end Subthree.Frob
