import Subthree.CoordinateReassociation

/-! Flatten an output tensor with any subset of its inputs as column coordinates. -/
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

variable {t : W → Table A I} {n : ℕ}

variable [Fintype I] [Fintype W] {μ : Weights W}

variable [Fintype J] {Z : Matrix J (A → I) ℝ} {c d : ℝ}

def slice (Z : Matrix J (A → I) ℝ) (S : Finset A) :
    Matrix (J × Key Sᶜ I) (Key S I) ℝ :=
  Matrix.of fun p u => Z p.1 (whole S I (u,p.2))

omit [Fintype J] [Fintype I] in
lemma slice_pick (Z : Matrix J (A → I) ℝ) (S : Finset A) (x : A → I) (j : J) :
    slice Z S (j,pick Sᶜ x) (pick S x) = Z j x := by
  rw [slice,Matrix.of_apply,whole_pick]

lemma slice_norm (Z : Matrix J (A → I) ℝ) (S : Finset A) :
    ‖slice Z S‖ = ‖Z‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),norm_square,norm_square,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro j _
  rw [← (whole S I).sum_comp,Fintype.sum_prod_type,sum_comm]
  rfl

omit [Fintype J] in
lemma slice_action (Z : Matrix J (A → I) ℝ) (S : Finset A)
    (v : Vec (Key S I)) (u : Vec (Key Sᶜ I)) (j : J) :
    ∑ x, Z j x * (v (pick S x) () * u (pick Sᶜ x) ()) =
      ∑ q, (slice Z S*v) (j,q) () * u q () := by
  rw [← (whole S I).sum_comp,Fintype.sum_prod_type,sum_comm]
  apply sum_congr rfl
  intro q _
  rw [Matrix.mul_apply,sum_mul]
  simp only [slice,Matrix.of_apply,whole_left,whole_right,mul_assoc]

end Slots

end Subthree.Frob
