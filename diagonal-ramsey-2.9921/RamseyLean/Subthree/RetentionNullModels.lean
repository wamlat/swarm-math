import Subthree.RetentionMomentChange

/-! Every Gaussian moment of positive order vanishes at zero covariance. Signed tests have bounded conditional means. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
variable {I J K A W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype A]
  [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V}
  {n r ε δ C t b : ℝ} {X Y : Matrix I J ℝ}

lemma null_model (B : Type) [Fintype B] [DecidableEq B] [Nonempty B] (I : Type) :
    Wick.gaussian B (0 : Vec (Bool → I)) = 0 := by
  apply sum_eq_zero
  intro m _
  obtain ⟨v⟩ := ‹Nonempty B›
  let e := Wick.enumeration m
  ext j w
  cases w
  change (∏ _ : Wick.Idx B, (0:ℝ)) = 0
  exact Finset.prod_eq_zero (mem_univ (e.symm v).2) rfl

lemma signed_mean (μ : Weights W) {w : W → ℝ} (hw : ∀ i, |w i| ≤ 1) :
    |μ.mean w| ≤ 1 := by
  apply abs_le.mpr
  exact ⟨(Weights.mean_const μ (-1)).symm.le.trans
    (μ.mean_mono fun i => (abs_le.mp (hw i)).1),μ.mean_le fun i => (abs_le.mp (hw i)).2⟩

lemma norm_error_sum (u v : Vec K) :
    ‖u-v‖^2 ≤ 2*‖u‖^2 + 2*‖v‖^2 := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le u v) 2).trans
  linarith only [sq_nonneg (‖u‖-‖v‖)]

end Subthree.Frob.Residual.Retain
