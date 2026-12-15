import Subthree.FlatAxes

/-! Bessel and exponential bounds for coordinate sums over any subset of an orthonormal family. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Residual
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : W → Vec J}
  {R S : W → W → ℝ} {T : W → V → ℝ} {s n r u η c a b C : ℝ}

namespace Flat
open Labels
variable {u₁ : J → Vec I} {m k : ℕ} {q ε δ d B : ℝ}

lemma coordinates (u₁ : J → Vec I) (v : Vec I) :
    ∑ j, ⟪u₁ j,v⟫^2 = ‖(columns u₁)ᵀ*v‖^2 := by
  simp only [squares,entries,Matrix.mul_apply,Matrix.transpose_apply,columns,Matrix.of_apply]

lemma bessel (hu : Axial u₁) (v : Vec I) : ∑ j, ⟪u₁ j,v⟫^2 ≤ ‖v‖^2 := by
  rw [coordinates]
  apply pow_le_pow_left₀ (norm_nonneg _)
  simpa only [one_mul] using Op.transpose hu.isometry zero_le_one v

lemma axis_tail (hx : Projected μ x n q) (hu : Axial u₁) (hs : (Fintype.card J:ℝ) ≤ n) :
    μ.mean (fun i => exp (q * ∑ j, ⟪u₁ j,x i⟫^2)) ≤ exp 1 := by
  have hh : ‖(columns u₁)ᵀ‖^2 ≤ n := by
    rw [← real_inner_self_eq_norm_sq,inner_trace,Matrix.transpose_transpose,hu.trace]
    exact hs
  simp only [coordinates]
  exact hx.estimate (Op.transpose hu.isometry zero_le_one) hh

omit [Fintype J] in
lemma subset_tail [DecidableEq J] (hx : Projected μ x n q) (hu : Axial u₁)
    (S : Finset J) (hs : (S.card:ℝ) ≤ n) :
    μ.mean (fun i => exp (q * ∑ j ∈ S, ⟪u₁ j,x i⟫^2)) ≤ exp 1 := by
  have hc : (Fintype.card S:ℝ) ≤ n := by simpa using hs
  have he (i : W) : (∑ j : S, ⟪u₁ j,x i⟫^2) = ∑ j ∈ S, ⟪u₁ j,x i⟫^2 :=
    S.sum_attach (fun j => ⟪u₁ j,x i⟫^2)
  simpa only [he] using axis_tail hx (hu.restrict S) hc

end Flat

end Residual

end Subthree.Frob
