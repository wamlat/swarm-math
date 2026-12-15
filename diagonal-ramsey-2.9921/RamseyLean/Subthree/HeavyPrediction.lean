import Subthree.HeavyTV

/-! The squared mean errors of all separated words vanish together, for every fixed arity. -/
noncomputable section
namespace Subthree.Frob.Lists
open Overlaps Real Filter Finset Observe Ultra Weighted Labels
open scoped Topology Classical
variable {W L : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (L i)]
  {n : ℕ → ℕ} {d : ℕ} {R : Lists W L n}

variable [∀ i, DecidableEq (W i)]

lemma Observation.light_error (Z : Observation R) (hn : Tendsto n U atTop) (d : ℕ) :
    Tendsto (fun i => 2 * barrier (n i) d * totalError (R.μ i) (Z.z i) (R.f i) d)
      U (𝓝 0) := by
  have hu := (((Rates.normalized_error R.k d) (2*(d-1))).comp hn).const_mul 2
  rw [mul_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [R.valid] with i hf
    exact mul_nonneg (mul_nonneg (by norm_num) (barrier_pos hf.power d).le)
      (sum_nonneg fun _ _ => Weights.mean_nonneg _ fun _ => abs_nonneg _)
  filter_upwards [R.valid,Z.accurate] with i hf ha
  apply (mul_le_mul_of_nonneg_left (ha.errors d)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (barrier_pos hf.power d).le)).trans
  apply le_of_eq
  dsimp only [barrier,Function.comp_def]
  ring

theorem Observation.separated_error (Z : Observation R) (hn : Tendsto n U atTop)
    (hd : 2 ≤ d) :
    Tendsto (fun i => tvSquare (R.μ i) (Z.z i) (R.f i) (n i) d) U (𝓝 0) := by
  have hu := (Z.light_error hn d).add
    (((R.separated_limit hn hd).add (Z.forecast_limit hn hd)).const_mul 4)
  rw [add_zero,mul_zero,add_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · exact Eventually.of_forall fun _ => tvSquare_pos _ _ _ _ _
  filter_upwards [R.valid] with i hf
  exact hf.tv_bound (Z.z i) d

end Subthree.Frob.Lists
