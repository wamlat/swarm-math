import Subthree.RetentionIndependent

/-! The prior for the Gaussian remainder is already at the scale needed for the common partition. No preliminary spectral truncation is needed here. -/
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
open Localize (stacked stacked_kernel)
open Ent.Normal (pairVec pair_inner pair_norm)
variable {y : ∀ i, W i → Vec (I i)} {z : ∀ i, W i → Vec (J i)}

variable {a c d : ℝ} [∀ i, DecidableEq (J i)] [∀ i, DecidableEq (W i)]

lemma separated_family (hy : Quad.Family μ n y) (hz : Regime μ z n d b a c) :
    Separated μ y z := by
  obtain ⟨k,M,hM⟩ := hy
  refine ⟨fun i => b / n i, hz.prior.mono fun i hi =>
    ⟨div_nonneg hi.cost.le hi.power.le,hi.variance⟩,?_⟩
  have ht := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hz.grows)
  apply squeeze_zero' _ _ (ht.const_div_atTop (b*M))
  · filter_upwards [hz.prior] with i hi
    exact mul_nonneg (div_nonneg hi.cost.le hi.power.le) ((μ i).mean_nonneg fun _ => sq_nonneg _)
  filter_upwards [hz.prior,hM] with i hi hm
  apply (mul_le_mul_of_nonneg_left ((μ i).mean_le hm.length)
    (div_nonneg hi.cost.le hi.power.le)).trans_eq
  change b/(n i:ℝ) * (M * √(n i:ℝ)) = b*M / √(n i:ℝ)
  have hp := hi.power
  have hs := Real.sqrt_pos.mpr hp
  rw [eq_div_iff hs.ne',mul_assoc, mul_assoc,Real.mul_self_sqrt hp.le]
  field_simp

end Subthree.Frob.Residual.Retain
