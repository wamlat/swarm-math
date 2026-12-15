import Subthree.RemainingMatrix

/-! Transport a rectangular map through coordinate equivalences without changing its operator bound. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

namespace Slots
open Tensor Overlaps Coupling

variable {I J K L W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : V → Vec J}
  {Z : Matrix L K ℝ} {a b c d : ℝ} {e : I × J ≃ K}

def relabel (M : Matrix I J ℝ) (e : I ≃ K) (g : J ≃ L) : Matrix K L ℝ :=
  M.submatrix e.symm g.symm

omit [Fintype I] [Fintype K] in
lemma relabel_apply (M : Matrix I J ℝ) (e : I ≃ K) (g : J ≃ L) (x : Vec L) :
    Tensor.pull e (relabel M e g*x) = M*Tensor.pull g x := by
  ext i u
  cases u
  change (relabel M e g*x) (e i) () = _
  rw [Matrix.mul_apply,← g.sum_comp,Matrix.mul_apply]
  simp only [relabel,Matrix.submatrix_apply,Equiv.symm_apply_apply,Tensor.pull,Tensor.vec,
    Matrix.of_apply]

lemma relabel_op {M : Matrix I J ℝ} (h : Op M a) (ha : 0 ≤ a)
    (e : I ≃ K) (g : J ≃ L) : Op (relabel M e g) a := by
  apply Tensor.op_of_cols ha
  intro x
  rw [← Tensor.pull_norm e,relabel_apply]
  exact (h _).trans_eq (by rw [Tensor.pull_norm])

omit [Fintype I] [Fintype K] in
lemma relabel_entry (M : Matrix I J ℝ) (e : I ≃ K) (g : J ≃ L) (x : Vec L) (i : I) :
    (relabel M e g*x) (e i) () = (M*Tensor.pull g x) i () := by
  rw [← relabel_apply]
  rfl

end Slots

end Subthree.Frob
