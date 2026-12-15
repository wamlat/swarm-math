import Subthree.TraceApproximation

/-! The coordinate compression preserves positivity, decreases trace and contracts distance to every supported symmetric matrix. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Quad
open Overlaps Tensor

variable {V W : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {x : W → Vec I} {n A B K ε t r : ℝ}

variable {R : W → V → ℝ} {f : V → ℝ}

open Ent.Normal
variable [DecidableEq I] {P Q : Matrix I I ℝ} {v : Vec I} {c d : ℝ} {k m : ℕ}

def onSet (S : Finset I) (P : Matrix I I ℝ) := maskOn S * P * maskOn S

lemma onSet_pos (hp : P.PosSemidef) (S : Finset I) : (onSet S P).PosSemidef := by
  simpa only [onSet,maskOn,Matrix.conjTranspose_eq_transpose_of_trivial,Matrix.diagonal_transpose]
    using hp.mul_mul_conjTranspose_same (maskOn S)

lemma onSet_entry (S : Finset I) (P : Matrix I I ℝ) (i j : I) :
    onSet S P i j = if i ∈ S ∧ j ∈ S then P i j else 0 := by
  rw [onSet,maskOn,Matrix.mul_diagonal,Matrix.diagonal_mul]
  split_ifs <;> simp_all

lemma onSet_trace (hp : P.PosSemidef) (S : Finset I) : (onSet S P).trace ≤ P.trace := by
  simp only [Matrix.trace,Matrix.diag_apply,onSet_entry]
  apply sum_le_sum
  intro i _
  split
  · exact le_rfl
  exact hp.diag_nonneg

lemma onSet_error (S : Finset I) (P : Matrix I I ℝ) (hs : onSet S Q = Q) :
    ‖Q - onSet S P‖ ≤ ‖Q - P‖ := by
  have he : Q - onSet S P = onSet S (Q-P) := by
    rw [onSet,onSet,Matrix.mul_sub,Matrix.sub_mul]
    rw [show maskOn S * Q * maskOn S = Q from hs]
  rw [he,onSet]
  exact (Op.right (mask_op S) zero_le_one _).trans (by rw [one_mul]; simpa using mask_op S (Q-P))

omit [Fintype W] in
lemma onSet_answer (ν : Weights V) (R : W → V → ℝ) (S : Finset I) (y : V → Vec I)
    (hy : ∀ w j, j ∉ S → y w j () = 0) (i : W) :
    onSet S (answer ν (Weighted.flip R) y i) = answer ν (Weighted.flip R) y i := by
  ext u v
  rw [onSet_entry]
  split
  · rfl
  rename_i h
  by_cases hu : u ∈ S
  · have hv : v ∉ S := fun hv => h ⟨hu,hv⟩
    simp [answer,cov_entry,hy _ v hv,Weights.mean_const]
  simp [answer,cov_entry,hy _ u hu,Weights.mean_const]

end Quad
end Subthree.Frob
