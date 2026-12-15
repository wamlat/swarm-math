import Subthree.MoveCoefficients

/-! Lift the scalar exchange identity to a polynomial representation of the full tensor difference. -/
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

variable [Fintype J] {Z : Matrix J (A → I) ℝ}

namespace Lift
variable (L : Lift D i E w)

omit [Fintype J] in
lemma applied_entry (h : Encodes t z E w) (Z : Matrix J (A → I) ℝ) (u v : W) (j : J) :
    L.applied Z (t v) (z u-z v) j () =
      ∑ x : A → I, Z j x * directed D i (atCoord (t u) x) (atCoord (t v) x) := by
  simp only [applied,piece,Matrix.sum_apply,Matrix.smul_mul,Matrix.smul_apply,
    smul_eq_mul,L.term_entry h,directed,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

omit [Fintype J] in
theorem exact_difference (h : Encodes t z E w) (Z : Matrix J (A → I) ℝ) (u v : W) :
    finish Z (t v) - finish Z (t u) =
      L.applied Z (t v) (z u-z v) - L.applied Z (t u) (z v-z u) := by
  ext j q
  cases q
  simp only [Matrix.sub_apply,finish,output_apply,expand_pick,L.applied_entry h,
    ← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  have h₀ : atCoord (t u) x ∅ = atCoord (t v) x ∅ := by
    rw [atCoord,atCoord,h.empty u v]
  have h₁ : atCoord (t u) x univ = atCoord (t v) x univ := by
    rw [atCoord,atCoord,h.full u v]
  rw [← mul_sub,← mul_sub,difference h₀ h₁ D i]

end Lift

end Slots

end Subthree.Frob
