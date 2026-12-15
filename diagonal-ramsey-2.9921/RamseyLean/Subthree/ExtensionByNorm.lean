import Subthree.FiveOrders

/-! Recognize zero extension from an isometric copy of a submatrix and equality of Frobenius norms. -/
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

lemma equal_norm_inner (X Y : Matrix I J ℝ) (he : ‖Y‖ = ‖X‖)
    (hi : ⟪X,Y⟫ = ‖X‖^2) : X = Y := by
  have h : ‖X-Y‖^2 = 0 := by rw [norm_sub_sq_real,he,hi]; ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h))

lemma extend_vec [DecidableEq J] (e : I ↪ J) (x : Vec I) (v : Vec J)
    (hn : ‖v‖ = ‖x‖) (he : ∀ i, v (e i) () = x i ()) :
    (slot e)ᵀ*x = v := by
  have hv : slot e * v = x := by
    ext i
    rw [Padded.sample,he]
  refine equal_norm_inner _ _ (by rwa [slot_norm]) ?_
  rw [move_left,Matrix.transpose_transpose,hv,real_inner_self_eq_norm_sq,slot_norm]

lemma extend_matrix [DecidableEq K] [DecidableEq L] (e : I ↪ K) (d : J ↪ L)
    (X : Matrix I J ℝ) (Y : Matrix K L ℝ) (hn : ‖Y‖ = ‖X‖)
    (he : ∀ i j, Y (e i) (d j) = X i j) :
    (slot e)ᵀ * X * slot d = Y := by
  have hv : slot e * (Y*(slot d)ᵀ) = X := by
    ext i j
    rw [Padded.sample]
    have hs := Padded.sample d Yᵀ j (e i)
    change (Y*(slot d)ᵀ)ᵀ j (e i) = X i j
    rw [Matrix.transpose_mul,Matrix.transpose_transpose,hs,
      Matrix.transpose_apply,he]
  refine equal_norm_inner _ _ (by rwa [Padded.preserve,slot_norm]) ?_
  rw [move_right,move_left,Matrix.transpose_transpose,hv,real_inner_self_eq_norm_sq,
    Padded.preserve,slot_norm]

end Grouping

end Residual

end Subthree.Frob
