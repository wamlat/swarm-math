import Subthree.PivotInteraction

/-! Section 31. Entropy of the unnormalized product differs from the sum by an error tending to zero in mean square. -/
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

theorem additive (hp : ∀ a, Powers μ ν (f a)) (hn : Tendsto n U atTop) :
    Tendsto (fun i => Weighted.energy (draws k (μ i))
      (remainder (ν i) (fun a => f a i))) U (𝓝 0) := by
  induction k with
  | zero =>
    simp [Weighted.energy,remainder,rowCost,product,Ent.xlog,Weights.mean_const]
  | succ k ih =>
    let g := fun a : Fin k => f a.succ
    let z := fun a : Fin k => a₀ a.succ
    have hs : ∀ a, Powers μ ν (g a) := fun a => hp a.succ
    have hq : ∀ a, Expansion ν n (fun i => column (μ i) (g a i))
        (fun i => base (μ i)) (z a) := fun a => hf a.succ
    have ht := ih (f := g) (a₀ := z) hq hs
    have h₁ := interaction_limit (single_op (hf 0) hn) (product_powers hs)
    have h₂ := interaction_limit (joint_op hq hn) (hp 0)
    have he := ((h₁.add h₂).add ht).const_mul 3
    rw [add_zero,add_zero,mul_zero] at he
    exact squeeze_zero (fun _ => Weighted.energy_nn _ _)
      (fun i => entropy_step (μ i) (ν i) (fun a => f a i)) he


end Pivot

end Residual

end Subthree.Frob
