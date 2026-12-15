import Subthree.SpreadColumns

/-! After separating the smaller group of ordinary slots, the column tuple consists of the other ordinary slots and the original right tuple. -/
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

namespace Grouping
open Slots Coupling
open scoped Classical
variable {A B C₀ D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C₀] [DecidableEq C₀] [Fintype D] [DecidableEq D]
  {f : W → ℝ} {F G : ℕ → ℝ} {H M d r₀ ε δ : ℝ}

open Padded (slot slot_norm slot_bound)
open Localize (padRows pad_read pad_energy pad_envelope)
variable {E H₀ : Type} [Fintype E] [DecidableEq E] [Fintype H₀] [DecidableEq H₀]
  {g : B ⊕ C₀ ≃ A} {z : Vec (A → I)}

open Localize.Fork (joinInput same_size same_op identity_op)
open Quad (kron kron_op)
variable (e : D ⊕ E ≃ B)

def refineSlots (g : B ⊕ C₀ ≃ A) (e : D ⊕ E ≃ B) : D ⊕ (E ⊕ C₀) ≃ A :=
  (Equiv.sumAssoc D E C₀).symm.trans ((Equiv.sumCongr e (Equiv.refl _)).trans g)

omit [Fintype I] [Fintype A] [Fintype B] [Fintype C₀] [Fintype D] [Fintype E]
    [DecidableEq A] [DecidableEq B] [DecidableEq C₀] [DecidableEq D] [DecidableEq E] in
lemma refined_glue (g : B ⊕ C₀ ≃ A) (i : D → I) (j : E → I) (k : C₀ → I) :
    glue (refineSlots g e) I (i,joinInput E C₀ I (j,k)) =
      glue g I (glue e I (i,j),k) := by
  apply (glue (refineSlots g e) I).symm.injective
  rw [Equiv.symm_apply_apply,restrict_pair]
  apply Prod.ext
  · funext l
    change i l = glue g I (glue e I (i,j),k) (g (.inl (e (.inl l))))
    rw [glue_left,glue_left]
  funext l
  cases l with
  | inl l =>
    change j l = glue g I (glue e I (i,j),k) (g (.inl (e (.inr l))))
    rw [glue_left,glue_right]
  | inr l => exact (glue_right g _ k l).symm

omit [Fintype I] [Fintype A] [Fintype B] [Fintype C₀] [Fintype D] [Fintype E]
    [DecidableEq A] [DecidableEq B] [DecidableEq C₀] [DecidableEq D] [DecidableEq E] in
lemma refined_flat (g : B ⊕ C₀ ≃ A) (z : Vec (A → I)) :
    spread e (flat (glue g I) z) = (flat (glue (refineSlots g e) I) z).submatrix
      (Equiv.refl _) (joinInput E C₀ I) := by
  ext i ⟨j,k⟩
  exact congrArg (fun t => z t ()) (refined_glue e g i j k).symm

end Grouping

end Residual

end Subthree.Frob
