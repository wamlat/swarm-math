import Subthree.PivotActionIdentity

/-! Section 31. The action on a product of pivot factors differs from the sum of actions by a term vanishing in mean square. -/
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

theorem linear_action {ρ : ∀ i, Weights (I i)} {T : ∀ i, I i → V i → ℝ}
    (hz : ∀ i v, (ν i).mean (T i v) = 0)
    (hb : 0 < B) (ho : ∀ᶠ i in U, Op (encode (ρ i) (ν i) (T i)) B ∧
      ‖encode (ρ i) (ν i) (T i)‖ ≤ B * n i) :
    Tendsto (fun i => (draws k (μ i)).mean (fun w => (ρ i).mean fun v =>
      (Ent.action (ν i) (T i) (product (fun a => f a i) w) v -
        ∑ a, Ent.action (ν i) (T i) (f a i (w a)) v)^2)) U (𝓝 0) := by
  have ht : ∀ᶠ i in U, Op (encode (ρ i) (ν i) (T i))ᵀ B ∧
      ‖(encode (ρ i) (ν i) (T i))ᵀ‖ ≤ B * n i := by
    filter_upwards [ho] with i hi
    rw [Matrix.frobenius_norm_transpose]
    exact ⟨Op.transpose hi.1 hb.le,hi.2⟩
  have he := ((joint_test hf).action hb ht).pow 2
  rw [zero_pow (by decide : 2 ≠ 0)] at he
  exact he.congr fun i => action_square _ _ _ _ (hz i) _


end Pivot

end Residual

end Subthree.Frob
