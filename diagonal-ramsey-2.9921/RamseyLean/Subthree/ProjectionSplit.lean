import Subthree.PositivePiece

/-! Complete a pair of orthogonal projections by a third one.
The three sum to the identity before passing to any limits. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

lemma IsProj.reverse {E F : Matrix I I ℝ} (he : IsProj E) (hf : IsProj F)
    (h : E*F = 0) : F*E = 0 := by
  simpa only [Matrix.transpose_mul,Matrix.transpose_zero,he.symm,hf.symm] using
    congrArg Matrix.transpose h

lemma IsProj.combine {E F : Matrix I I ℝ} (he : IsProj E) (hf : IsProj F)
    (h : E*F = 0) : IsProj (E+F) := by
  constructor
  · rw [Matrix.transpose_add,he.symm,hf.symm]
  rw [Matrix.mul_add,Matrix.add_mul,Matrix.add_mul,he.square,hf.square,h,
    he.reverse hf h,zero_add,add_zero]

end Subthree.Frob
end
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

variable [∀ i, DecidableEq (I i)]

structure IsSplit (E F R : Projector I) : Prop where
  ef : ∀ i, E.P i * F.P i = 0
  er : ∀ i, E.P i * R.P i = 0
  fr : ∀ i, F.P i * R.P i = 0
  sum : ∀ i, E.P i + F.P i + R.P i = 1

namespace IsSplit
variable {E F R : Projector I}

lemma extend (h : ∀ i, E.P i * F.P i = 0) : ∃ R : Projector I, IsSplit E F R := by
  let R : Projector I := ⟨fun i => 1-(E.P i + F.P i),
    fun i => ((E.proj i).combine (F.proj i) (h i)).compl⟩
  refine ⟨R,h,?_,?_,?_⟩
  · intro i
    change E.P i * (1-(E.P i + F.P i)) = 0
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.mul_add,(E.proj i).square,h,add_zero,sub_self]
  · intro i
    change F.P i * (1-(E.P i + F.P i)) = 0
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.mul_add,(F.proj i).square,
      (E.proj i).reverse (F.proj i) (h i),zero_add,sub_self]
  intro i
  exact add_sub_cancel _ _

lemma right_sum (h : IsSplit E F R) (v : Space (Mats J I)) :
    E.right J v + F.right J v + R.right J v = v := by
  obtain ⟨x,rfl⟩ := representative v
  simp only [Projector.right,Maps.lift_image]
  simp only [← show ∀ u v : Seq (Mats J I), image (u+v) = image u + image v from
    fun _ _ => map_add (Ultra.quotient _) _ _]
  apply congrArg Ultra.image
  apply Ultra.Seq.ext
  intro i
  change x.val i * E.P i + x.val i * F.P i + x.val i * R.P i = x.val i
  rw [← Matrix.mul_add,← Matrix.mul_add,h.sum,Matrix.mul_one]

end IsSplit
end Subthree.Frob
