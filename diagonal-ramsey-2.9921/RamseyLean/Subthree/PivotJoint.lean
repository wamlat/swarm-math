import Subthree.PivotLinearDraws

/-! Section 31. The simultaneous approximation of any fixed finite product of independent pivot factors. -/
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

lemma initial (ν : ∀ i, Weights (V i)) (n : ℕ → ℕ)
    (u : ∀ i, Vec (W i)) (hu : ∀ i, ‖u i‖ = 1) :
    Expansion ν n (fun i _ => u i) u (fun _ _ => 0) := by
  refine ⟨hu,?_,?_,?_,?_⟩
  · apply AllMoments.uniform (B := 1)
    exact .of_forall fun i _ => (hu i).le
  · apply AllMoments.uniform (B := 0)
    exact .of_forall fun _ _ => norm_zero.le
  · simp [Fourth,gramMoment,kernel,Weights.avg_const]
  simp only [sub_self]
  exact Columns.zero ν n W

theorem joint (hf : ∀ a, Expansion ν n (fun i => column (μ i) (f a i))
    (fun i => base (μ i)) (a₀ a)) :
    Expansion ν n (fun i => column (draws k (μ i)) (product fun a => f a i))
      (fun i => base (draws k (μ i))) (fun i => tangent (μ i) k (fun a => a₀ a i)) := by
  induction k with
  | zero =>
    simp_rw [product_zero,tangent]
    exact initial ν n (fun i => base (draws 0 (μ i))) (fun _ => base_unit _)
  | succ k ih =>
    have ht := ih (f := fun a => f a.succ) (a₀ := fun a => a₀ a.succ)
      (fun a => hf a.succ)
    simp_rw [product_cons,base_cons,tangent]
    exact (hf 0).pair ht (fun i => consEquiv (W i) k)


end Pivot

end Residual

end Subthree.Frob
