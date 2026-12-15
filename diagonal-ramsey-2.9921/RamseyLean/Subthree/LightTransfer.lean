import Subthree.MatrixLight

/-! Transfer rank tests across equality in the limiting Hilbert space and between the original and refined tuple indices. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

namespace Residual
open Overlaps Tensor
namespace Retain
variable {W : ℕ → Type} [∀ i, Fintype (W i)] 
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)}
  {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  {a b d c δ ρ ε M : ℝ}

open Grouping

open Localize.Fork (same_op same_size joinInput identity_op)
open Quad (kron kron_op)
variable {E H : Type} [Fintype E] [DecidableEq E] [Fintype H] [DecidableEq H]
  {g : B ⊕ C ≃ A} {z y : Seq (Slots A I)} {r : ℕ}
  {M₀ N₀ : ∀ i, Mats I J i}

lemma MatrixLight.transfer (h : MatrixLight n r M₀)
    (he : Tendsto (fun i => ‖N₀ i - M₀ i‖) U (𝓝 0)) : MatrixLight n r N₀ := by
  intro _ _ X hx
  have ht := he.add (h X hx)
  rw [add_zero] at ht
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ ht
  filter_upwards [X.bound] with i hi
  apply (norm_le_norm_sub_add _ (M₀ i * X.val i)).trans
  rw [← Matrix.sub_mul]
  exact add_le_add ((Op.right hi zero_le_one _).trans_eq (one_mul _)) le_rfl

lemma Light.transfer (h : Light n r g z) (he : image z = image y) : Light n r g y := by
  have hu : MatrixLight n r (mat g z) := h
  apply MatrixLight.transfer hu
  apply ((image_eq _ _).mp he.symm).congr'
  filter_upwards with i
  rw [dist_eq_norm,← flat_norm (glue g (I i))]
  rfl

omit [Fintype B] [DecidableEq B] in
lemma Light.spread (e : D ⊕ E ≃ B) (h : Light n r (refineSlots g e) z) :
    MatrixLight n r (fun i => Grouping.spread e (mat g z i)) := by
  have hu : MatrixLight n r (mat (refineSlots g e) z) := h
  intro _ _ X hx
  apply (hu.relabel (fun i => Equiv.refl _) (fun i => joinInput E C (I i)) X hx).congr'
  filter_upwards with i
  rw [mat,mat,refined_flat]

end Retain

end Residual

end Subthree.Frob
