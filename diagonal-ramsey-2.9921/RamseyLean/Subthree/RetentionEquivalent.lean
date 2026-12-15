import Subthree.RetentionCovariance

/-! Uniformity of weighted moment prediction survives replacement of every cell tensor by an equivalent sequence. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor Cells
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
open _root_.Matrix
variable {I J K W V : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (W i)] [∀ i, Fintype (V i)]
  {μ : ∀ i, Weights (W i)} {ν : ∀ i, Weights (V i)}
  {p q i : ℕ} {n : ℕ → ℕ} {C b ε δ : ℝ}
  {x : ∀ i, W i → Vec (K i)} {Z : Event W → Seq (Cols K)} {L : ℕ → Level W}

open Level
theorem equivalent_prediction (h : HasMoments μ x) (ha : Accurate μ x L Z)
    {Z' : Event W → Seq (Cols K)} (hm : model Z = model Z') :
    Accurate μ x L Z' := by
  intro ε he
  filter_upwards [ha _ (half_pos he)] with l hl
  apply (L l).graph_uniform h
  intro f hf
  rw [← hm]
  apply lt_of_le_of_lt _ (half_lt_self he)
  apply le_of_tendsto ((L l).graph_lim h Z hf)
  filter_upwards [hl,eventually_all.mpr hf] with i hi hi'
  exact (hi (fun a => (f a).f i) hi').le

lemma sumPairs_congr (A : Type) [Fintype A] [DecidableEq A]
    {u v : Seq (Slots Bool K)} (he : Ultra.image u = Ultra.image v) :
    Ultra.image (Wick.sumPairs A u) = Ultra.image (Wick.sumPairs A v) := by
  have ht := Wick.sum_bound A (le_refl ‖Ultra.image u‖) (congrArg norm he.symm).le
  rw [he,sub_self,norm_zero,mul_zero] at ht
  exact sub_eq_zero.mp (norm_le_zero_iff.mp ht)

end Subthree.Frob.Residual.Retain
