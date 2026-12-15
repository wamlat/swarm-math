import Subthree.RecoveryPairings

/-! Explicit evaluation of the Gaussian reference tensor at order four. -/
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

omit [Fintype I] in
lemma matching_copy {v : Vec (Bool → I)} (h : Wick.Symmetric v) (e : Corners ≃ Corners) :
    Tensor.copies (Wick.enumeration (matching e)) v = Tensor.copies e v :=
  h.same _ _ (Wick.matching_spec e)

omit [Fintype I] in
lemma four_slots [DecidableEq I] {v : Vec (Bool → I)} (h : Wick.Symmetric v) :
    Wick.gaussian Corners v = Tensor.copies across v + (Tensor.copies down v + Tensor.copies diagonal v) := by
  rw [Wick.gaussian,corners_list,sum_insert,sum_insert,sum_singleton,
    matching_copy h,matching_copy h,matching_copy h]
  · simp [down_diagonal]
  · simp [across_down,across_diagonal]

omit [Fintype I] in
lemma fourth_entry [DecidableEq I] (h : Pᵀ = P) (x : Corners → I) :
    Wick.gaussian Corners (pairTensor P) x () =
      P (x (true,true)) (x (true,false)) * P (x (false,true)) (x (false,false)) +
      (P (x (true,true)) (x (false,true)) * P (x (true,false)) (x (false,false)) +
       P (x (true,true)) (x (false,false)) * P (x (true,false)) (x (false,true))) := by
  have hs : Wick.Symmetric (pairTensor P) := fun t =>
    congrArg (fun M => M (t true) (t false)) h
  rw [four_slots hs]
  simp only [Matrix.add_apply,Tensor.copies,Tensor.vec,Matrix.of_apply,Fintype.prod_bool,pairTensor]
  rfl

end Subthree.Frob.Residual.Retain
