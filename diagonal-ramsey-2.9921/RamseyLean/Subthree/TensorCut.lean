import Subthree.WireOperator

/-! View the same vector as a matrix on any subset of slots and its complement. -/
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

def cut (S : Finset A) (z : Vec (A → I)) := flat (whole S I) z

omit [Fintype I] in
lemma cut_pick (S : Finset A) (z : Vec (A → I)) (t : A → I) :
    cut S z (pick S t) (pick Sᶜ t) = z t () := by
  rw [cut,flat,Matrix.of_apply,whole_pick]

omit [Fintype I] in
lemma cut_unique (S : Finset A) {F : Matrix (Key S I) (Key Sᶜ I) ℝ}
    (h : ∀ t, F (pick S t) (pick Sᶜ t) = z t ()) :
    cut S z = F := by
  ext i j
  have hh := h (whole S I (i,j))
  rw [whole_left,whole_right] at hh
  exact hh.symm

lemma cut_size (S : Finset A) (z : Vec (A → I)) : ‖cut S z‖ = ‖z‖ := flat_norm _ _

lemma cut_pair (S : Finset A) (z y : Vec (A → I)) :
    ⟪cut S z,cut S y⟫ = ⟪z,y⟫ := flat_inner _ _ _

lemma cut_op {F : Matrix J K ℝ} (e : Key S I ≃ J) (f : Key Sᶜ I ≃ K)
    (h : ∀ x, F (e (pick S x)) (f (pick Sᶜ x)) = z x ()) (hf : Op F a) :
    Op (cut S z) a := by
  intro _ _ X
  refine same_op e.symm f.symm ?_ hf X
  intro u v
  have he := h (whole S I (e.symm u,f.symm v))
  rw [whole_left,whole_right,Equiv.apply_symm_apply,Equiv.apply_symm_apply] at he
  exact he.symm

end Trim

end Residual

end Subthree.Frob
