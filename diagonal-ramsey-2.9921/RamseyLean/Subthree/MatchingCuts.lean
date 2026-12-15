import Subthree.RecoverComponent

/-! For matching row and column cuts the retained matrix is the same in both orientations. -/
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

variable (g : B ⊕ C ≃ A) (z y : Seq (Slots A I))

variable {P : Test (Arr C I) (Arr C I)} {Q : Test (Arr B I) (Arr B I)}

structure Match (P : Test (Arr C I) (Arr C I)) (Q : Test (Arr B I) (Arr B I)) : Prop where
  proj : ∀ i, IsProj (P.val i)
  agree : ∀ i, Q.val i * mat g z i = mat g z i * P.val i

variable {g z}

lemma Match.left (h : Match g z P Q) (L : Test (Arr B I) (Arr B I)) :
    image (act g (applyRight g g z P) L) =
      image (applyRight (reverse g) (reverse g) z (Q.flip.comp L.flip)) := by
  apply mat_eq (reverse g)
  refine Eventually.of_forall fun i => ?_
  rw [applied,reverse_mat,reverse_mat,acted,applied,← h.agree]
  simp only [Matrix.transpose_mul,Test.comp,Test.flip,Matrix.mul_assoc]

lemma Match.right (h : Match g z P Q) (L : Test (Arr B I) (Arr B I)) :
    image (applyRight g g (act g (applyRight g g z P) L) P.flip) =
      image (act g (applyRight g g z P) L) := by
  apply mat_eq g
  refine Eventually.of_forall fun i => ?_
  rw [applied,acted,applied]
  simp only [Test.flip,(h.proj i).symm,Matrix.mul_assoc,(h.proj i).square]

lemma Match.fixed (h : Match g z P Q) :
    image (applyRight g g (applyRight g g z P) P) = image (applyRight g g z P) := by
  apply mat_eq g
  refine Eventually.of_forall fun i => ?_
  rw [applied,applied,Matrix.mul_assoc,(h.proj i).square]

end Retain

end Residual

end Subthree.Frob
