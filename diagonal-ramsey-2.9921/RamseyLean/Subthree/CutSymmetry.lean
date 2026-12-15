import Subthree.TensorCut

/-! Transport the operator estimate across a coordinate change or a reversal of the two sides. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Residual
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : W → Vec J}
  {R S : W → W → ℝ} {T : W → V → ℝ} {s n r u η c a b C : ℝ}

namespace Trim
open Retain
open Localize.Fork (same_size same_op identity_op)
open Quad (kron flatten kron_op)

open Slots
open scoped Classical
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty I]
  {S T B C₀ D E : Finset A} {z y : Vec (A → I)}
  {d q t ε δ : ℝ}

lemma op_of_cut {F : Matrix J K ℝ} (e : Key S I ≃ J) (f : Key Sᶜ I ≃ K)
    (h : ∀ x, F (e (pick S x)) (f (pick Sᶜ x)) = z x ()) (hz : Op (cut S z) a) :
    Op F a := by
  intro _ _ X
  refine same_op e f ?_ hz X
  intro u v
  have he := h (whole S I (u,v))
  rw [whole_left,whole_right] at he
  exact he

def castKeys (h : S = T) (I : Type) : Key S I ≃ Key T I := by
  subst T
  exact Equiv.refl _

omit [Fintype I] [Nonempty I] [Fintype A] [DecidableEq A] in
lemma cast_pick (h : S = T) (x : A → I) : castKeys h I (pick S x) = pick T x := by
  subst T
  rfl

lemma complement_op (ha : 0 ≤ a) (hz : Op (cut S z) a) : Op (cut Sᶜ z) a := by
  intro _ _ X
  refine cut_op (Equiv.refl _) (castKeys (compl_compl S) I) ?_ (Op.transpose hz ha) X
  intro x
  rw [cast_pick,Equiv.refl_apply,Matrix.transpose_apply,cut_pick]

lemma complement_back (ha : 0 ≤ a) (hz : Op (cut Sᶜ z) a) : Op (cut S z) a := by
  intro _ _ X
  have hh : Op (cut (Sᶜ)ᶜ z) a := complement_op ha hz
  rw [compl_compl] at hh
  exact hh X

end Trim

end Residual

end Subthree.Frob
