import Subthree.GroupedCoordinates

/-! Every cut of the grouped vector is a zero extension of the original spread matrix, with an exact norm formula for a right test. -/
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

variable {u : D ⊕ H₀ ≃ Block B} {e : D ⊕ E ≃ B} {q : Unit ⊕ E ≃ H₀}

variable [DecidableEq I]

lemma Aligned.cut (h : Aligned u e q) (g : B ⊕ C₀ ≃ A) (z : Vec (A → I)) :
    flat (glue u (Ground C₀ I)) (pack g z) =
      (slot (firstKey D C₀ I))ᵀ * spread e (flat (glue g I) z) * slot (lastKeys q C₀ I) := by
  symm
  apply extend_matrix
  · rw [flat_norm,pack_norm,spread_norm,flat_norm]
  rintro i ⟨j,k⟩
  rw [flat,Matrix.of_apply,h.read,pack_read]
  rfl

lemma Aligned.restrict (h : Aligned u e q) (g : B ⊕ C₀ ≃ A) (z : Vec (A → I))
    (X : Matrix (H₀ → Ground C₀ I) J ℝ) :
    ‖flat (glue u (Ground C₀ I)) (pack g z) * X‖ =
      ‖spread e (flat (glue g I) z) * (slot (lastKeys q C₀ I) * X)‖ := by
  rw [h.cut g z,Matrix.mul_assoc,Matrix.mul_assoc,slot_norm]

end Grouping

end Residual

end Subthree.Frob
