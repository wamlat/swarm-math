import Subthree.DetectRetention

/-! Identify the subset coordinates with an explicit split of the full slot type. -/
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

def labels (S : Finset A) : ↥S ⊕ ↥(Sᶜ) ≃ A where
  toFun := Sum.elim Subtype.val Subtype.val
  invFun i := if h : i ∈ S then .inl ⟨i,h⟩ else .inr ⟨i,mem_compl.mpr h⟩
  left_inv := by
    rintro (i|i)
    · simp [i.property]
    simp [mem_compl.mp i.property]
  right_inv := by
    intro i
    dsimp only
    split <;> rfl

omit [Fintype I] in
lemma labels_glue (S : Finset A) : glue (labels S) I = whole S I := by
  apply Equiv.ext
  intro t
  apply (whole S I).symm.injective
  rw [Equiv.symm_apply_apply,whole_symm]
  exact (glue (labels S) I).symm_apply_apply t

omit [Fintype I] in
lemma cut_smul (S : Finset A) (z : Vec (A → I)) (a : ℝ) :
    cut S (a • z) = a • cut S z := rfl

lemma Small.scale (h : Small S z r ε) (ha : 0 ≤ a) : Small S (a • z) r (ε*a) := by
  intro J _ X hx hn
  rw [cut_smul,Matrix.mul_smul,norm_smul,Real.norm_of_nonneg ha,mul_comm ε]
  exact mul_le_mul_of_nonneg_left (h _ hx hn) ha

lemma Small.restrict (h : Small S z r ε) (hh : q ≤ r) : Small S z q ε :=
  fun X hx hn => h X hx (hn.trans hh)

end Trim

end Residual

end Subthree.Frob
