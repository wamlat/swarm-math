import Subthree.RecoveryDensity

/-! On cells of positive limiting mass the squared normalization in a cross moment is harmless. -/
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
variable {T : Event W} {y : ∀ i, W i → Vec (I i)} {z : ∀ i, W i → Vec (J i)}
open Localize (productRows product_kernel)

theorem conditional_cross (hp : 0 < prob μ T)
    (h : Tendsto (fun i =>
      ‖cross (μ i) (x i) (fun w => mark T i w • y i w)‖^2) U (𝓝 0)) :
    Tendsto (fun i => ‖cross (condition μ T i) (x i) (y i)‖^2) U (𝓝 0) := by
  have hd := h.div ((prob_lim μ T).pow 2) (pow_pos hp _).ne'
  rw [zero_div] at hd
  apply hd.congr'
  filter_upwards [(prob_lim μ T).eventually (lt_mem_nhds hp)] with i hi
  change ‖cross (μ i) (x i) (fun w => mark T i w • y i w)‖^2 /
    ((μ i).mean (mark T i))^2 = _
  rw [cross_density (condition_density μ T i),norm_smul,Real.norm_eq_abs,
    mul_pow,sq_abs,mul_div_cancel_left₀ _ (pow_pos hi _).ne']

theorem conditional_offset (hp : 0 < prob μ T) (hn : Tendsto n U atTop)
    (hv : ∀ᶠ i in U, 0 < b/(n i:ℝ) ∧ Variance (μ i) (x i) (b/(n i:ℝ))) :
    Tendsto (fun i => ‖offset (condition μ T i) (x i)‖^2) U (𝓝 0) := by
  unfold offset
  apply conditional_cross hp
  have ht := (tendsto_const_nhds (x := b)).div_atTop (tendsto_natCast_atTop_atTop.comp hn)
  apply squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _) _ ht
  filter_upwards [hv] with i hi
  exact cross_constant hi.1.le hi.2 fun w => by
    rw [abs_of_nonneg (mark_nn _ _ _)]
    exact mark_le _ _ _

end Subthree.Frob.Residual.Retain
