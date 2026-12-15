import Subthree.PivotPower

/-! Bound the expansion errors after all rows, including the testing row, have been conditioned. -/
noncomputable section
namespace Subthree.Weighted
open Overlaps Real Filter Finset Ent Observe Frob.Coupling
open scoped Topology
namespace Pivot
variable {W V U : Type} [Fintype W] [Fintype V] [Fintype U]
  {μ σ : Weights W} {ν : Weights V} {L : W → V → ℝ}
  {n r u δ c t D a b : ℝ} {k : ℕ} {w : V → ℝ}

def noise (u δ c t D : ℝ) (k : ℕ) (r : ℝ) :=
  exp D ^ k * (accum (grow (oneCost u δ c t)) k / r^2) +
  exp D ^ k * (exp D * (accum (accum (grow (twoCost u δ c t))) k / r))

theorem noise_bound (h : Input μ ν L n r u δ c) (ht : |t| ≤ c/4)
    (d : Density σ μ D) (k : ℕ) :
    (draws k σ).mean (fun x => (ν.mean (tilt L r t x)-1)^2 + energy σ (gap ν L r t x)) ≤
      noise u δ c t D k r := by
  rw [Weights.mean_add,noise]
  apply add_le_add
  · exact (transfer_list d (fun _ => sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (mass_error h ht k) (by positivity))
  apply (transfer_list d (fun _ => energy_nn _ _)).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply ((draws k μ).mean_mono (fun x => transfer d (f := fun i => gap ν L r t x i ^ 2)
    (fun _ => sq_nonneg _))).trans
  rw [Weights.mean_scale]
  exact mul_le_mul_of_nonneg_left (gap_error h ht k) (exp_pos _).le

theorem noise_small (u δ c t D : ℝ) (k : ℕ) :
    Tendsto (noise u δ c t D k) atTop (𝓝 0) := by
  have he : Tendsto (fun r : ℝ => r^2) atTop atTop := tendsto_pow_atTop (by decide)
  unfold noise
  have ha := tendsto_const_nhds.div_atTop (a := accum (grow (oneCost u δ c t)) k) he
  have hb := tendsto_const_nhds.div_atTop
    (a := accum (accum (grow (twoCost u δ c t))) k) (show Tendsto (fun r : ℝ => r) atTop atTop from tendsto_id)
  simpa only [mul_zero,zero_add] using
    (ha.const_mul (exp D ^ k)).add ((hb.const_mul (exp D)).const_mul (exp D ^ k))

end Pivot
end Subthree.Weighted

