import Subthree.FaceSlices

/-! Read the fourth norm of a face from the full tensor and bound the energy of a partial evaluation. -/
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

open Coupling Observe
variable {p : A} {U₀ D₀ : Finset (Rest p)} {F : ℕ → ℝ} {X : A → W → Vec I}
  {L₀ τ H₀ : ℝ}

lemma fourth_of_cut {G : Matrix J K ℝ} (e : Key S I ≃ J) (f : Key Sᶜ I ≃ K)
    (h : ∀ t, G (e (pick S t)) (f (pick Sᶜ t)) = z t ()) :
    ‖Gᵀ*G‖ = fourth S z := by
  refine same_fourth e f ?_
  intro u v
  have he := h (whole S I (u,v))
  rw [whole_left,whole_right] at he
  exact he

lemma face_gram (S : Finset (Rest p)) (z : Vec (A → I)) :
    ‖(slice (face p z) S)ᵀ * slice (face p z) S‖ = fourth (promoted S) z := by
  have h := fourth_of_cut _ _ (face_slice S z)
  rwa [Matrix.transpose_transpose,gram_norm] at h

omit [Nonempty I] in
lemma gram_cost (G : Matrix J I ℝ) (hx : Envelope μ x F) :
    energy μ (fun w => G*x w) ≤ (F 2 + 1)*‖Gᵀ*G‖ := by
  rw [energy,← analysis_norm,analysis_map]
  refine (cross_bound _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  apply le_of_sq_le_sq _ (add_nonneg (hx.nonneg 2) zero_le_one)
  rw [Localize.covariance_norm]
  exact hx.square

lemma face_cost (S : Finset (Rest p)) (z : Vec (A → I)) (hx : ∀ i, Envelope μ (X i) F) :
    partialCost μ (face p z) (fun j => X j.val) S ≤
      (rawBudget (Rest p) F 2 + 1)*fourth (promoted S) z := by
  rw [← face_gram,partialCost]
  apply gram_cost
  apply (partial_moment (X := fun j : Rest p => X j.val) (fun j => hx j.val) S).mono
  intro k
  exact (le_abs_self _).trans
    (single_le_sum (f := fun S : Finset (Rest p) => |wordBudget F S.card k|)
      (fun _ _ => abs_nonneg _) (mem_univ S))

end Trim

end Residual

end Subthree.Frob
