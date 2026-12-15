import Subthree.PivotLinear

/-! The squared error of the complete expansion is bounded by a list-dependent constant divided by the scale. -/
noncomputable section
namespace Subthree.Weighted
open Overlaps Real Filter Finset Ent Observe Frob.Coupling
open scoped Topology
namespace Pivot
variable {W V U : Type} [Fintype W] [Fintype V] [Fintype U]
  {μ σ : Weights W} {ν : Weights V} {L : W → V → ℝ}
  {n r u δ c t D a b : ℝ} {k : ℕ} {w : V → ℝ}

theorem gap_error (h : Input μ ν L n r u δ c) (ht : |t| ≤ c/4) (k : ℕ) :
    (draws k μ).mean (fun x => energy μ (gap ν L r t x)) ≤
      accum (accum (grow (twoCost u δ c t))) k / r := by
  induction k with
  | zero =>
    simp only [energy,gap,action,tilt,linear]
    simp [h.tests.centred,Weights.mean_const,accum]
  | succ k ih =>
    have he (x : Fin k → W) (v : W) : gap ν L r t (Observe.cons v x) =
        fun i => gap ν L r t x i + increment ν L r t x v i :=
      funext (gap_cons ν L r t x v)
    rw [draws_cons_mean,accum,mul_div_assoc,add_div]
    simp_rw [he]
    apply ((draws k μ).mean_mono (fun x => μ.mean_mono
      (fun v => energy_add μ (gap ν L r t x) (increment ν L r t x v)))).trans
    simp only [Weights.mean_scale,Weights.mean_add,Weights.mean_const]
    exact mul_le_mul_of_nonneg_left (add_le_add ih (increment_error h ht k)) (by norm_num)

end Pivot
end Subthree.Weighted

