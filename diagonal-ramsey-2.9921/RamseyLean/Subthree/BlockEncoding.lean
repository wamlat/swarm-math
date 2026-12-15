import Subthree.PackedProductMap

/-! An affine representation of block differences on one row passes to all sums of rows. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

namespace Slots
open scoped Classical

variable {A : Type} [DecidableEq A]
  {B C S U V : Finset A} {P Q R : Finset (Finset A)}
  {a b : ℝ} {f g β γ : Finset A → ℝ}

open Tensor Coupling Overlaps Observe

variable {I J K W V : Type} {x y : A → I}

variable [Fintype A] [Nonempty I]

variable [Fintype I] [Fintype K] {E : ∀ B : Finset A, Matrix (Key B I) K ℝ}
  {w : Finset A → ℝ} {D : Finset A} {i j : A}

variable {t : W → Table A I} {z : W → Vec K} {n : ℕ}

structure Encodes (t : W → Table A I) (z : W → Vec K)
    (E : ∀ B : Finset A, Matrix (Key B I) K ℝ) (w : Finset A → ℝ) : Prop where
  empty : ∀ u v, t u ∅ = t v ∅
  full : ∀ u v, t u univ = t v univ
  weight : ∀ B ∈ cuts univ, 0 ≤ w B
  operator : ∀ B ∈ cuts univ, Op (E B) (w B)
  delta : ∀ B ∈ cuts univ, ∀ u v, t u B-t v B = E B*(z u-z v)

omit [Nonempty I] [Fintype A] [DecidableEq A] [Fintype I] in
lemma total_entry (t : W → Table A I) (l : Fin n → W) (S : Finset A) :
    total t l S = ∑ a, t (l a) S := by
  rw [total,Finset.sum_apply]

omit [Nonempty I] [Fintype A] [DecidableEq A] [Fintype I] in
lemma total_eq (h : ∀ u v, t u S = t v S) (l r : Fin n → W) :
    total t l S = total t r S := by
  rw [total_entry,total_entry]
  exact sum_congr rfl fun _ _ => h _ _

omit [Nonempty I] in
lemma Encodes.sum (h : Encodes t z E w) (n : ℕ) :
    Encodes (fun l : Fin n → W => total t l) (sumVec z) E w := by
  refine ⟨total_eq h.empty,total_eq h.full,h.weight,h.operator,?_⟩
  intro B hb u v
  rw [total_entry,total_entry,← sum_sub_distrib,sumVec,sumVec,← sum_sub_distrib,
    Matrix.mul_sum]
  exact sum_congr rfl fun _ _ => h.delta B hb _ _

end Slots

end Subthree.Frob
