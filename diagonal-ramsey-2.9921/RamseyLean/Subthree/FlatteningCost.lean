import Subthree.SlotFlattening

/-! Moving an input block from the columns into the rows preserves the cost on the other inputs. -/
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

lemma front_slice (hd : Disjoint B C) (he : B ∪ C = S)
    (Z : Matrix J (A → I) ℝ) (v : Vec (Key B I)) :
    ‖front (slice Z S) (joinKeys hd he I)*v‖^2 = ‖slice Z B*v‖^2 := by
  simp only [squares,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro j _
  rw [← (joinKeys (rest_disjoint he) (rest_union hd he) I).sum_comp,
    Fintype.sum_prod_type]
  simp only [Matrix.mul_apply,front,slice,Matrix.of_apply,join_parts hd he]

lemma front_op (hd : Disjoint B C) (he : B ∪ C = S)
    (hz : Op (slice Z B) c) (hc : 0 ≤ c) :
    Op (front (slice Z S) (joinKeys hd he I)) c := by
  apply Tensor.op_of_cols hc
  intro v
  have hh := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (front_slice hd he Z v)
  exact hh.trans_le (hz v)

lemma flip_op (hd : Disjoint B C) (he : B ∪ C = S)
    (hz : Op (slice Z C) c) (hc : 0 ≤ c) :
    Op (front (slice Z S) (flipKey (joinKeys hd he I))) c := by
  rw [join_flip]
  exact front_op _ _ hz hc

end Slots

end Subthree.Frob
