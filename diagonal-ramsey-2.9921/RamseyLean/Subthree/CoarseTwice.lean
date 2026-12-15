import Subthree.CoarsePowerTest

/-! Apply the scalar graph estimate in both variables of a kernel. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
variable {I J K A W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype A]
  [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V}
  {n r ε δ C t b : ℝ} {X Y : Matrix I J ℝ}
namespace Sections
open Ent (action)
variable {p q : ℕ} {D H a : ℝ} {L : W → V → ℝ} {f g : V → ℝ}

def twice (ν : Weights V) (L : W → V → ℝ) (F : V → V → ℝ) (i j : W) :=
  action ν L (fun v => action ν L (F v) j) i

def doubleCost (a b H : ℝ) (p : ℕ) (D : ℝ) :=
  transferCost a b H p * (1 + transferCost a b H (order p) * (1+D))

theorem twice_bound (ht : Weighted.Tests μ ν L a H) (ho : Weighted.Op μ ν L b)
    (ha : 0 < a) (hb : 0 ≤ b) (hp : 1 ≤ p) (he : Even p) (F : V → V → ℝ)
    (hf : ν.avg (fun i j => F i j ^ order (order p)) ≤ D) :
    μ.avg (fun i j => twice ν L F i j ^ p) ≤ doubleCost a b H p D := by
  rw [Weights.avg_columns]
  apply (μ.mean_mono (fun j => transfer ht ho ha hb hp he (fun v =>
    action ν L (F v) j))).trans
  rw [Weights.mean_scale,Weights.mean_add,Weights.mean_const,Weights.mean_comm]
  apply mul_le_mul_of_nonneg_left _ transfer_nn
  apply add_le_add_right
  apply (ν.mean_mono (fun v => transfer ht ho ha hb (by have := order_two p; omega)
    (order_even p) (F v))).trans
  rw [Weights.mean_scale,Weights.mean_add,Weights.mean_const,← Weights.avg_rows]
  exact mul_le_mul_of_nonneg_left (add_le_add_right hf _) transfer_nn

end Sections

end Subthree.Frob.Residual.Retain
