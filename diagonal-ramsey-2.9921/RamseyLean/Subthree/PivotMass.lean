import Subthree.PivotInduction

/-! For each fixed list length the squared normalization error is of order at most the inverse scale squared. -/
noncomputable section
namespace Subthree.Weighted
open Overlaps Real Filter Finset Ent Observe Frob.Coupling
open scoped Topology
namespace Pivot
variable {W V U : Type} [Fintype W] [Fintype V] [Fintype U]
  {μ σ : Weights W} {ν : Weights V} {L : W → V → ℝ}
  {n r u δ c t D a b : ℝ} {k : ℕ} {w : V → ℝ}

theorem mass_error (h : Input μ ν L n r u δ c) (ht : |t| ≤ c/4) (k : ℕ) :
    (draws k μ).mean (fun x => (ν.mean (tilt L r t x) - 1)^2) ≤
      accum (grow (oneCost u δ c t)) k / r^2 := by
  apply list_estimate μ (fun _ x => (ν.mean (tilt L r t x) - 1)^2)
  · intro x
    rw [show tilt L r t x = fun _ => 1 by funext y; simp [tilt],Weights.mean_const]
    norm_num
  intro d x
  let g := fun v => ν.mean fun y => tilt L r t x y * bump L r t v y
  have he (v) : ν.mean (tilt L r t (Observe.cons v x)) - 1 =
      (ν.mean (tilt L r t x) - 1) + g v := by
    rw [show tilt L r t (Observe.cons v x) = _ from funext (tilt_cons L r t x v),
      Weights.mean_add,add_sub_right_comm]
  simp_rw [he]
  apply (μ.mean_mono (fun v => twice_sq (ν.mean (tilt L r t x) - 1) (g v))).trans
  rw [Weights.mean_scale,Weights.mean_add,Weights.mean_const]
  exact mul_le_mul_of_nonneg_left
    (add_le_add_right (fresh_one h (tilt_abs h ht x) t) _) (by norm_num)

end Pivot
end Subthree.Weighted

