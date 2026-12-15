import Subthree.SamplingValue

/-! The row-column tests commute with the slot average and the independent choice of two slots. -/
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

def blockTerm (ω : Weights (Fin m)) (T : V → W → Y → ℝ) (r : Fin k) (v : Fin (k*m) → V)
    (i : W) (y : Y) := block ω r v (factors T i y)

omit [Fintype V] in
lemma value_block (η : Weights W) (ν : Weights Y) (A : W → Y → ℝ)
    (ω : Weights (Fin m)) (T : V → W → Y → ℝ) (r : Fin k) (v : Fin (k*m) → V) :
    block ω r v (fun x => value η ν A (T x)) =
      value η ν A (blockTerm ω T r v) :=
  value_mean η ν A ω (fun a => T (v (index r a)))

omit [Fintype V] in
lemma value_pair (η : Weights W) (ν : Weights Y) (A : W → Y → ℝ)
    (ω : Weights (Fin m)) (T : V → W → Y → ℝ) (r s : Fin k) (v : Fin (k*m) → V) :
    twoBlocks ω r s v (fun x z => value η ν A (fun i y => T x i y * T z i y)) =
      value η ν A (fun i y => blockTerm ω T r v i y * blockTerm ω T s v i y) := by
  unfold twoBlocks
  simp_rw [value_mean]
  unfold blockTerm block factors
  simp only [Weights.mean_scale,Weights.mean_right]


end Sampling

end Subthree
