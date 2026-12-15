import Subthree.AnalysisOperator

/-! Common length, covariance and overlap estimates. The projection bound is kept separate. -/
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

variable {d q : ℝ}

structure Prior (μ : Weights W) (x : W → Vec I) (n d b a C : ℝ) : Prop where
  power : 0 < n
  cost : 0 < b
  rate : 0 < a
  size : ∀ i, ‖x i‖^2 ≤ d*n
  variance : Variance μ x (b/n)
  overlap : μ.avg (fun i j => exp (a*|kernel x i j|)) ≤ C

structure Projected (μ : Weights W) (x : W → Vec I) (n q : ℝ) : Prop where
  positive : 0 < q
  estimate : ∀ {J : Type} [Fintype J] {M : Matrix J I ℝ}, Op M 1 → ‖M‖^2 ≤ n →
    μ.mean (fun i => exp (q*‖M*x i‖^2)) ≤ exp 1

lemma Prior.moments (h : Prior μ x n d b a C) (p : ℕ) :
    μ.avg (fun i j => |kernel x i j|^p) ≤ Weighted.momentBound a C p :=
  absolute_moments h.rate h.overlap p

lemma Prior.covariance (h : Prior μ x n d b a C) : Op (Quad.cov μ x (fun _ => 1)) (b/n) :=
  h.variance.covariance (div_pos h.cost h.power).le

lemma Projected.compose (h : Projected μ x n q) {M : Matrix J I ℝ} (ho : Op M 1) :
    Projected μ (fun i => M*x i) n q := by
  refine ⟨h.positive,?_⟩
  intro K _ A ha hn
  have he : ‖A*M‖^2 ≤ n := by
    apply le_trans _ hn
    exact pow_le_pow_left₀ (norm_nonneg _) (by simpa only [one_mul] using ho.right zero_le_one A) _
  simpa only [Matrix.mul_assoc] using h.estimate (ha.compose_one ho) he

lemma full_projections (h : Weighted.Input μ ν T n r u η c) :
    Projected μ (raw ν T r) n (Signs.exponent (Signs.graphCost u η c)) := by
  have hb := (Signs.projections h h.low).1
  refine ⟨Signs.exponent_pos hb.pos,?_⟩
  intro K _ M ho hn
  exact projection_rows hb (h.power.trans_le h.low) ho (hn.trans h.low)


end Residual

end Subthree.Frob
