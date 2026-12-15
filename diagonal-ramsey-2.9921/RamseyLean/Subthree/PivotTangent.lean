import Subthree.PivotJoint

/-! Discarding a single-pivot error also works after summing over the tuple positions. -/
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

lemma base_moments (μ : ∀ i, Weights (W i)) (ν : ∀ i, Weights (V i)) :
    AllMoments ν (fun i _ => base (μ i)) := by
  apply AllMoments.uniform (B := 1)
  exact .of_forall fun _ _ => (base_unit _).le

lemma tangent_moments (μ : ∀ i, Weights (W i)) (ha : ∀ a, AllMoments ν (a₀ a)) :
    AllMoments ν (fun i => tangent (μ i) k (fun a => a₀ a i)) := by
  induction k with
  | zero =>
    simp_rw [tangent]
    exact (initial ν (fun _ => 0) (fun i => base (draws 0 (μ i))) (fun _ => base_unit _)).moments
  | succ k ih =>
    have ht := ih (a₀ := fun a => a₀ a.succ) (fun a => ha a.succ)
    let e := fun i => consEquiv (W i) k
    exact ((ha 0).pair (base_moments (fun i => draws k (μ i)) ν) e).add
      ((base_moments μ ν).pair ht e)

lemma tangent_error (μ : ∀ i, Weights (W i)) (ha : ∀ a, AllMoments ν (a₀ a))
    (hb : ∀ a, AllMoments ν (b₀ a))
    (he : ∀ a, Columns ν n (fun i w => a₀ a i w - b₀ a i w)) :
    Columns ν n (fun i w => tangent (μ i) k (fun a => a₀ a i) w -
      tangent (μ i) k (fun a => b₀ a i) w) := by
  induction k with
  | zero =>
    simp only [tangent,sub_self]
    exact Columns.zero ν n (fun i => Fin 0 → W i)
  | succ k ih =>
    have ht := ih (a₀ := fun a => a₀ a.succ) (b₀ := fun a => b₀ a.succ)
      (fun a => ha a.succ) (fun a => hb a.succ) (fun a => he a.succ)
    have h₁ := tangent_moments μ (a₀ := fun a : Fin k => a₀ a.succ) (fun a => ha a.succ)
    have h₂ := tangent_moments μ (a₀ := fun a : Fin k => b₀ a.succ) (fun a => hb a.succ)
    exact Columns.linear_pair (he 0) ht (ha 0) h₁ (hb 0) h₂ (base_moments μ ν)
      (base_moments (fun i => draws k (μ i)) ν) (fun i => consEquiv (W i) k)


end Pivot

end Residual

end Subthree.Frob
