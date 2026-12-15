import Subthree.TwoSideLimit

/-! Turn a test of the left side into one of the right with both norms unchanged or smaller. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

namespace Residual
open Overlaps Tensor
namespace Retain
variable {W : ℕ → Type} [∀ i, Fintype (W i)] 
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)}
  {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  {a b d c δ ρ ε M : ℝ}

  {E H : Type} [Fintype E] [DecidableEq E] [Fintype H] [DecidableEq H]

def reverse (g : B ⊕ C ≃ A) := (Equiv.sumComm C B).trans g

omit [∀ i, Fintype (I i)] [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C] in
lemma glued_reverse {i : ℕ} (g : B ⊕ C ≃ A) (t : C → I i) (u : B → I i) :
    glue (reverse g) (I i) (t,u) = glue g (I i) (u,t) := by
  apply (glue (reverse g) (I i)).symm.injective
  rw [Equiv.symm_apply_apply,restrict_pair]
  apply Prod.ext
  · exact funext fun j => (glue_right g u t j).symm
  exact funext fun j => (glue_left g u t j).symm

omit [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] in
lemma reverse_mat (g : B ⊕ C ≃ A) (z : Seq (Slots A I)) (i : ℕ) :
    mat (reverse g) z i = (mat g z i)ᵀ := by
  ext x y
  simp only [mat,flat,Matrix.of_apply,Matrix.transpose_apply,glued_reverse]

lemma on_left (F : ∀ i, Mats I J i) (X : Test I K) :
    ∃ P : Test J I, ∀ i, ‖(F i)ᵀ*X.val i‖ = ‖F i * (P.comp X).val i‖ := by
  choose R hr he using fun i => turn (F i)
  refine ⟨⟨fun i => (R i)ᵀ,Eventually.of_forall fun i => Op.transpose (hr i) zero_le_one⟩,?_⟩
  intro i
  have ht := he i (K i) (X.val i)ᵀ
  rw [← Matrix.frobenius_norm_transpose ((X.val i)ᵀ * F i),
    ← Matrix.frobenius_norm_transpose ((X.val i)ᵀ * R i * (F i)ᵀ)] at ht
  simp only [Matrix.transpose_mul,Matrix.transpose_transpose] at ht
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ht

end Retain

end Residual

end Subthree.Frob
