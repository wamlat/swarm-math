import Subthree.RunRegularCapture

/-! The three perfect pairings on four slots. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
variable {I J K A W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype A]
  [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V}
  {n r ε δ C t b : ℝ} {X Y : Matrix I J ℝ}
open Ent.Normal (pairVec pair_inner pair_norm)
open Localize (stacked stacked_kernel)
open scoped Classical
variable {P : Matrix I I ℝ} {Q : Matrix J J ℝ} {y : W → Vec I} {z : W → Vec J}
open Localize (whitening retained white_covariance whitening_op Isotropic multiplier)
open Wick (matching mate Matching)

abbrev Corners := Bool × Bool

def across : Corners ≃ Corners := Equiv.prodComm Bool Bool

def down : Corners ≃ Corners := Equiv.refl Corners

def diagonal : Corners ≃ Corners where
  toFun b := (b.1, xor b.2 (!b.1))
  invFun b := (b.1, xor b.2 (!b.1))
  left_inv := by rintro ⟨_|_,_|_⟩ <;> rfl
  right_inv := by rintro ⟨_|_,_|_⟩ <;> rfl

lemma matching_ne (e g : Corners ≃ Corners)
    (h : mate e (true,true) ≠ mate g (true,true)) :
    matching e ≠ matching g :=
  fun he => h (congrFun (congrArg Subtype.val he) (true,true))

lemma across_down : matching across ≠ matching down :=
  matching_ne _ _ (by decide)

lemma across_diagonal : matching across ≠ matching diagonal :=
  matching_ne _ _ (by decide)

lemma down_diagonal : matching down ≠ matching diagonal :=
  matching_ne _ _ (by decide)

theorem corners_list :
    (univ : Finset (Matching Corners)) = {matching across,matching down,matching diagonal} := by
  symm
  apply eq_univ_of_card
  have h := Wick.card (A := Corners) (k := 2) (by simp [Corners])
  change Fintype.card (Matching Corners) * 8 = 24 at h
  rw [card_insert_of_notMem,card_insert_of_notMem,card_singleton]
  · omega
  · simp [down_diagonal]
  · simp [across_down,across_diagonal]

end Subthree.Frob.Residual.Retain
