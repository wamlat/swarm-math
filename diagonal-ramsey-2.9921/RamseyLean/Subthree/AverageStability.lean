import Subthree.AverageIncrement

/-! Apply the finite energy increment to the squared norm of a mean column. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Observe
open scoped Topology

namespace Averaging
variable {W V : Type} [Fintype W] [Fintype V]
  {μ ρ σ θ : Weights W} {ν : Weights V} {K : V → W → ℝ}
  {M L a b c d p ε D : ℝ} {n k : ℕ} {f g : W → ℝ}

def Range (K : V → W → ℝ) (M : ℝ) := ∀ i w, 0 ≤ K i w ∧ K i w ≤ M

def profile (K : V → W → ℝ) (μ : Weights W) (i : V) := μ.mean (K i)

def energy (ν : Weights V) (K : V → W → ℝ) (μ : Weights W) :=
  ν.mean fun i => (profile K μ i)^2

omit [Fintype V] in
lemma Range.profile (h : Range K M) (μ : Weights W) (i : V) :
    0 ≤ Averaging.profile K μ i ∧ Averaging.profile K μ i ≤ M :=
  ⟨μ.mean_nonneg fun w => (h i w).1,μ.mean_le fun w => (h i w).2⟩

lemma Range.energy (h : Range K M) (ν : Weights V) (μ : Weights W) :
    Averaging.energy ν K μ ≤ M^2 :=
  ν.mean_le fun i => pow_le_pow_left₀ (h.profile μ i).1 (h.profile μ i).2 2

def Regular (ν : Weights V) (K : V → W → ℝ) (μ : Weights W) (ε : ℝ) :=
  Stable (energy ν K) μ (ε^2)

lemma regular_law (h : Range K M) (ν : Weights V) (θ : Weights W)
    (hn : M^2 < n*ε^2) :
    ∃ μ : Weights W, (∀ w, μ.mass w ≤ 2^n * θ.mass w) ∧ Regular ν K μ ε :=
  stable_law (energy ν K) θ (ν.mean_nonneg fun _ => sq_nonneg _) (h.energy ν) hn

end Averaging

end Subthree
