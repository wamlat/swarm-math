import Subthree.CompressedInput

/-! The mixed moment of the original rows and the grouped row is exactly the old moment followed by the right test. -/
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

open Retain (copiesOf general_cross reshape_moment switch_mask masked)

omit [Fintype I] [DecidableEq A] [DecidableEq B] [DecidableEq C₀] [Fintype A] [Fintype C₀] in
lemma mixed_flat (g : B ⊕ C₀ ≃ A) (μ : Weights W) (x : W → Vec I) (y : W → Vec (C₀ → I)) :
    flat (glue g I) (mixed g μ x y) = (analysis μ (copiesOf B x))ᵀ * analysis μ y := by
  have hu : (analysis μ (copiesOf B x))ᵀ = masked μ (copiesOf B x) (fun _ => 1) := by
    simp only [masked,one_smul]
  rw [hu]
  ext i j
  rw [general_cross]
  simp only [flat,Matrix.of_apply,mixed,meanVec,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul,Weights.mean,box,Tensor.vec,Equiv.symm_apply_apply,one_mul,copiesOf]

omit [DecidableEq A] [DecidableEq B] in
lemma compressed_flat (g : B ⊕ C₀ ≃ A) (μ : Weights W) (x : W → Vec I)
    (T : Matrix (C₀ → I) (C₀ → I) ℝ) (f : W → ℝ) :
    flat (glue g I) (mixed g μ x (compressed x T f)) =
      flat (glue g I) (moment μ (copiesOf A x) f) * T := by
  rw [mixed_flat,reshape_moment,switch_mask,Matrix.mul_assoc,masked,Matrix.transpose_transpose]
  have he : compressed x T f = fun i => Tᵀ * (f i • copiesOf C₀ x i) := by
    funext i
    rw [compressed,Matrix.mul_smul]
  rw [he,analysis_map,Matrix.transpose_transpose]

end Grouping

end Residual

end Subthree.Frob
