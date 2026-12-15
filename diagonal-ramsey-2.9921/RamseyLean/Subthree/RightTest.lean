import Subthree.TestSequences

/-! Move a rectangular test between tensor factors without choosing a basis in the limiting space. -/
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

variable (g : B ⊕ C ≃ A) (k : B ⊕ D ≃ E) (z : Seq (Slots A I))
  (X : Test (Arr C I) (Arr D I))

def applyRight : Seq (Slots E I) :=
  Ultra.Seq.mk (H := Slots E I)
    (fun i => fold (glue k (I i)) (mat g z i * X.val i)) (by
      obtain ⟨M,hM⟩ := z.controlled.bound
      apply Controlled.of_bound (C := M)
      filter_upwards [X.bound,hM] with i hi hm
      rw [fold_norm]
      exact (Op.right hi zero_le_one _).trans (by rwa [one_mul,mat_norm]))

lemma applied (i : ℕ) :
    mat k (applyRight g k z X) i = mat g z i * X.val i := flat_fold _ _

lemma test_norm : ‖image (applyRight g k z X)‖ ≤ ‖image z‖ := by
  apply le_of_tendsto_of_tendsto (image_norm _) (image_norm z)
  filter_upwards [X.bound] with i hi
  rw [← mat_norm k,applied,← mat_norm g z i]
  exact (Op.right hi zero_le_one _).trans_eq (one_mul _)

lemma test_adjoint (y : Seq (Slots E I)) :
    ⟪image (applyRight g k z X),image y⟫ =
      ⟪image z,image (applyRight k g y X.flip)⟫ := by
  apply tendsto_nhds_unique (mat_pair k _ _)
  apply (mat_pair g _ _).congr'
  refine Eventually.of_forall fun i => ?_
  simp only [applied,Test.flip,move_right]

end Retain

end Residual

end Subthree.Frob
