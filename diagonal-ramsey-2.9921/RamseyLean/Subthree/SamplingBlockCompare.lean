import Subthree.SamplingBlockTest

/-! Pass the one- and two-draw stability tests through the block averages. -/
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

lemma compare_one (hp : Process law ρ D)
    (hs : Stable ρ D (fun x => value η ν A (T x)) ε)
    (ω : Weights (Fin m)) (r : Fin k) :
    |law.mean (fun v => value η ν A (blockTerm ω T r v)) -
      value η ν A (fun i y => ρ.mean (factors T i y))| ≤ ε := by
  have h := single_block hp hs ω r
  simpa only [value_block,value_mean] using h

lemma compare_two (hp : Process law ρ D) (hrs : r ≠ s)
    (hs : ∀ x, Stable ρ D (fun z => value η ν A (fun i y => T x i y * T z i y)) ε)
    (ω : Weights (Fin m)) :
    |law.mean (fun v => value η ν A
      (fun i y => blockTerm ω T r v i y * blockTerm ω T s v i y)) -
      value η ν A (fun i y => (ρ.mean (factors T i y))^2)| ≤ 2*ε := by
  let F := fun x z => value η ν A (fun i y => T x i y * T z i y)
  have h₂ (z : V) : Stable ρ D (fun x => F x z) ε := by
    have he : (fun x => F x z) = F z := by
      funext x
      unfold F
      simp only [mul_comm (T x _ _)]
    rw [he]
    exact hs z
  have h := block_pair (F := F) hp hrs hs h₂ ω
  unfold F at h
  simpa only [value_pair,value_two] using h


end Sampling

end Subthree
