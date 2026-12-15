import Subthree.RetentionTensorMap

/-! The operator norm of a fixed tensor power is controlled independently of both dimensions. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
variable {I J K A W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype A]
  [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V}
  {n r ε δ C t b : ℝ} {X Y : Matrix I J ℝ}
open scoped Classical
variable [DecidableEq A] {B D : Type} [Fintype B] [DecidableEq B] [Fintype D] [DecidableEq D]

lemma amplify_card (M : Matrix I J ℝ) (hm : Op M b) (hb : 0 ≤ b) (p : ℕ)
    (hp : Fintype.card A = p) : Op (amplify A M) (b^p) := by
  induction p generalizing A with
  | zero =>
    have : IsEmpty A := Fintype.card_eq_zero_iff.mp hp
    intro _ _ T
    rw [pow_zero]
    exact amplify_empty (A := A) M T
  | succ p ih =>
    obtain ⟨a⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card A by omega)
    have hc : Fintype.card (Rest a) = p := by
      have he := Fintype.card_subtype_compl (fun x => x = a)
      simpa only [hp,Fintype.card_subtype_eq,Nat.add_sub_cancel] using he
    intro _ _ T
    rw [amplify_split a,pow_succ']
    exact Frob.Slots.relabel_op (Quad.kron_op hm (ih hc) hb (pow_nonneg hb _))
      (by positivity) (Trim.expose a I) (Trim.expose a J) T

theorem amplify_op (A : Type) [Fintype A] [DecidableEq A] {M : Matrix I J ℝ}
    (hm : Op M b) (hb : 0 ≤ b) : Op (amplify A M) (b^Fintype.card A) :=
  amplify_card M hm hb _ rfl

end Subthree.Frob.Residual.Retain
