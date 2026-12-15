import Subthree.DyadicMatrices

/-! A positive matrix either has small squared norm or admits removal of one rank-one matrix with a specified trace. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Quad
open Overlaps Tensor

variable {V W : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {x : W → Vec I} {n A B K ε t r : ℝ}

variable {R : W → V → ℝ} {f : V → ℝ}

open Ent.Normal
variable [DecidableEq I] {P Q : Matrix I I ℝ} {v : Vec I} {c d : ℝ} {k m : ℕ}

lemma decrement (hp : P.PosSemidef) (t : ℝ) :
    ‖P‖^2 ≤ t * P.trace ∨ ∃ v : Vec I, (P-dyad v).PosSemidef ∧ t < (dyad v).trace := by
  obtain ⟨q,e,rfl⟩ := axes P (positive_symm hp)
  have hn : ∀ i, 0 ≤ e i := by
    have he := hp.conjTranspose_mul_mul_same q.Q
    rw [Matrix.conjTranspose_eq_transpose_of_trivial,q.diag,Matrix.posSemidef_diagonal_iff] at he
    exact he
  by_cases h : ∀ i, e i ≤ t
  · left
    rw [q.norm_sq,q.trace,mul_sum]
    exact sum_le_sum fun i _ => by rw [pow_two]; exact mul_le_mul_of_nonneg_right (h i) (hn i)
  push Not at h
  obtain ⟨j,hj⟩ := h
  right
  refine ⟨ray q e j,?_,by rwa [ray_trace q j (hn j)]⟩
  rw [ray_eq q j (hn j),← q.sub]
  refine axes_positive _ fun i => ?_
  split
  · rw [sub_self]
  rw [sub_zero]
  exact hn i

lemma zero_approximation (hp : P.PosSemidef) (h : ‖P‖^2 ≤ t * P.trace) (k : ℕ) :
    ∃ q : Fin k → Vec I, (∀ j, (P-dyad (q j)).PosSemidef) ∧
      ‖P - ∑ j, dyad (q j)‖^2 ≤ t * P.trace := by
  refine ⟨fun _ => 0,?_,?_⟩
  · simpa [dyad] using fun _ : Fin k => hp
  simpa [dyad] using h

end Quad
end Subthree.Frob
