import Subthree.SamplingBlocks

/-! Move the auxiliary draws through a weighted row-column test. Two independent draws give the square of the mean. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Observe
open scoped Topology

namespace Sampling
variable {V : Type} [Fintype V] {k m N : ℕ} {a b c d D t ε : ℝ}
  {μ σ θ ρ : Weights V} {π₀ : Weights (Fin k → V)}
  {κ : V → Weights (Fin k → V)} {u : Fin k}

variable {W Y : Type} [Fintype W] [Fintype Y]
  {η : Weights W} {ν : Weights Y} {A : W → Y → ℝ} {T : V → W → Y → ℝ}
  {law : Weights (Fin (k*m) → V)} {r s : Fin k}

def value (η : Weights W) (ν : Weights Y) (A X : W → Y → ℝ) :=
  η.mean fun i => ν.mean fun y => A i y * X i y

def factors (T : V → W → Y → ℝ) (i : W) (y : Y) (v : V) := T v i y

lemma value_mean (η : Weights W) (ν : Weights Y) (A : W → Y → ℝ) (μ : Weights V)
    (T : V → W → Y → ℝ) :
    μ.mean (fun v => value η ν A (T v)) = value η ν A (fun i y => μ.mean (factors T i y)) := by
  unfold value
  rw [μ.mean_comm η]
  apply Ent.eq_mean
  intro i _
  rw [μ.mean_comm ν]
  unfold factors
  simp only [Weights.mean_scale]

lemma value_two (η : Weights W) (ν : Weights Y) (A : W → Y → ℝ) (μ : Weights V)
    (T : V → W → Y → ℝ) :
    μ.avg (fun v w => value η ν A (fun i y => T v i y * T w i y)) =
      value η ν A (fun i y => (μ.mean (factors T i y))^2) := by
  rw [Weights.avg_rows]
  simp_rw [value_mean]
  unfold factors
  simp only [Weights.mean_scale,Weights.mean_right,pow_two]


end Sampling

end Subthree
