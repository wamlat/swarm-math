import Subthree.PivotWeakTest

/-! Section 31. The product mass converges to one and the centered score term tends to zero in mean square. -/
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

open Observe
variable {k : ℕ} {f : Fin k → ∀ i, W i → V i → ℝ}
  {a₀ b₀ : Fin k → ∀ i, V i → Vec (W i)}

variable (hf : ∀ a, Expansion ν n (fun i => column (μ i) (f a i))
    (fun i => base (μ i)) (a₀ a))
include hf

theorem joint_weight (hn : Tendsto n U atTop) {t : ∀ i, V i → ℝ}
    (ht : Bounded (fun i => Weighted.energy (ν i) (t i))) :
    Tendsto (fun i => (draws k (μ i)).mean fun w =>
      ((ν i).mean (fun y => product (fun a => f a i) w y * t i y) - (ν i).mean (t i))^2)
      U (𝓝 0) := by
  have he := (joint_op hf hn).scalar_test ht
  simpa only [Weighted.energy,test_centered] using he

theorem joint_mass (hn : Tendsto n U atTop) :
    Tendsto (fun i => (draws k (μ i)).mean fun w =>
      ((ν i).mean (product (fun a => f a i) w) - 1)^2) U (𝓝 0) := by
  have ht : Bounded (fun i => Weighted.energy (ν i) (fun _ => 1)) := by
    simp only [Weighted.energy,one_pow,Weights.mean_const]
    exact of_limit tendsto_const_nhds
  simpa only [mul_one,Weights.mean_const] using joint_weight hf hn ht

theorem joint_score (hn : Tendsto n U atTop) {t : ∀ i, V i → ℝ}
    (ht : Bounded (fun i => Weighted.energy (ν i) (t i)))
    (hz : ∀ i, (ν i).mean (t i) = 0) :
    Tendsto (fun i => (draws k (μ i)).mean fun w =>
      ((ν i).mean (fun y => t i y * product (fun a => f a i) w y))^2) U (𝓝 0) := by
  simpa only [hz,sub_zero,mul_comm (t _ _)] using joint_weight hf hn ht


end Pivot

end Residual

end Subthree.Frob
