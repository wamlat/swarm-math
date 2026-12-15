import Subthree.PivotSmallOperator

/-! Column moments remain bounded under sums, differences and independent products. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

namespace Residual
open Overlaps Tensor
namespace Pivot
open Retain
variable {W V : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (V i)]
  {μ : ∀ i, Weights (W i)} {ν : ∀ i, Weights (V i)}
  {x z : ∀ i, W i → Vec (I i)} {y : ∀ i, W i → Vec (J i)}
  {X Y : ∀ i, Matrix (I i) (J i) ℝ} {Z : ∀ i, Matrix (J i) (K i) ℝ}
  {B C M ε δ a b : ℝ}

def AllMoments (μ : ∀ i, Weights (W i)) (x : ∀ i, W i → Vec (I i)) :=
  ∀ p : ℕ, MomentBound μ x p

lemma MomentBound.of_majorant {p : ℕ} {f : ℕ → ℝ} (hf : Bounded f)
    (hu : ∀ᶠ i in U, (μ i).mean (fun w => ‖x i w‖^p) ≤ f i) :
    MomentBound μ x p := by
  apply hf.mono
  filter_upwards [hu] with i hi
  exact (abs_of_nonneg ((μ i).mean_nonneg fun w => pow_nonneg (norm_nonneg (x i w)) p)).le.trans hi

lemma AllMoments.uniform (h : ∀ᶠ i in U, ∀ w, ‖x i w‖ ≤ B) (μ : ∀ i, Weights (W i)) :
    AllMoments μ x := by
  intro p
  apply MomentBound.of_majorant (of_limit (tendsto_const_nhds (x := B^p)))
  filter_upwards [h] with i hi
  exact (μ i).mean_le fun w => pow_le_pow_left₀ (norm_nonneg _) (hi w) p

lemma AllMoments.add (hx : AllMoments μ x) (hz : AllMoments μ z) :
    AllMoments μ (fun i w => x i w + z i w) := by
  intro p
  have hb := Bounded.add (hx (2*p)) (hz (2*p))
  have hu := Bounded.add (of_limit (tendsto_const_nhds (x := (1:ℝ)) (f := U)))
    (Bounded.mul (of_limit (tendsto_const_nhds (x := (2:ℝ)^(2*p)))) hb)
  apply MomentBound.of_majorant hu
  filter_upwards with i
  have h := (μ i).mean_mono fun w =>
    (Slots.power_double ‖x i w + z i w‖ p).trans
      (add_le_add le_rfl ((pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) (2*p)).trans
        (Slots.even_add _ _ p)))
  simpa only [Weights.mean_add,Weights.mean_scale,Weights.mean_const] using h

lemma AllMoments.neg (hx : AllMoments μ x) : AllMoments μ (fun i w => -x i w) := by
  simpa only [AllMoments,MomentBound,norm_neg] using hx

lemma AllMoments.sub (hx : AllMoments μ x) (hz : AllMoments μ z) :
    AllMoments μ (fun i w => x i w - z i w) := by
  simpa only [sub_eq_add_neg] using hx.add hz.neg

lemma AllMoments.pair (hx : AllMoments μ x) (hy : AllMoments μ y)
    (e : ∀ i, I i × J i ≃ L i) : AllMoments μ (fun i => paired (e i) (x i) (y i)) := by
  intro p
  apply MomentBound.of_majorant (Bounded.add (hx (2*p)) (hy (2*p)))
  filter_upwards with i
  rw [← Weights.mean_add]
  refine (μ i).mean_mono fun w => ?_
  rw [paired,box_norm,mul_pow,Nat.mul_comm 2 p,pow_mul,pow_mul]
  nlinarith only [sq_nonneg (‖x i w‖^p - ‖y i w‖^p),sq_nonneg (‖x i w‖^p),sq_nonneg (‖y i w‖^p)]


end Pivot

end Residual

end Subthree.Frob
