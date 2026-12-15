import Subthree.CompareSingleton

/-! Distinguish one of the ordinary inputs, obtaining a three-factor moment of the remaining power, that input and the grouped vector. -/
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
open Localize (form form_norm form_post form_entry triple gram_variance fourth_product projection_norm)
open Retain (copiesOf)
variable {v : W → Vec K} {X : Matrix K L ℝ} {Q : Matrix J J ℝ} {t : ℝ}

omit [Fintype A] [DecidableEq A] [DecidableEq B] [DecidableEq C₀] [DecidableEq D]
    [DecidableEq E] [Fintype I] [Fintype C₀] in
lemma spread_form (e : D ⊕ E ≃ B) (g : B ⊕ C₀ ≃ A) (μ : Weights W) (x : W → Vec I)
    (v : W → Vec (C₀ → I)) :
    spread e (flat (glue g I) (mixed g μ x v)) =
      form μ 1 (copiesOf D x) (copiesOf E x) v := by
  ext i ⟨j,k⟩
  rw [spread,Matrix.of_apply,flat,Matrix.of_apply,Localize.form_entry,one_mul]
  simp only [mixed,meanVec,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Weights.mean]
  refine sum_congr rfl fun w _ => ?_
  rw [word_split e]
  simp only [box,Tensor.vec,Matrix.of_apply,Equiv.symm_apply_apply,mul_assoc]
  rfl

end Grouping

end Residual

end Subthree.Frob
