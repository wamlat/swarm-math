import Subthree.GrowthPath

/-! Apply the action estimate under the conditional law of the next exposed vertex. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset
open scoped Topology

namespace Growth
variable {W V Z : Type} [Fintype W] [Fintype V] [Fintype Z]
  {μ σ : Weights W} {ν : Weights V}
  {f : W → ℝ} {g J : V → ℝ} {X L : W → V → ℝ} {label : V → Z}
  {u δ c h P a b K t n : ℝ}

open Sampling
variable {N k : ℕ} {j : Fin k → Fin N} {r : Fin k}
  {π₀ : Weights (Fin N → W)} {D B : ℝ}

def shift (u δ c D B b : ℝ) (k : ℕ) (n : ℝ) :=
  cutoff u δ c D (B*k) b / n

def high (ν : Weights V) (g : V → ℝ) (X : W → V → ℝ) (j : Fin k → Fin N)
    (a : ℝ) (r : Fin k) (v : Fin N → W) :=
  massAt ν g X j v (before j r) ≤ 2 ∧
    massAt ν g X j v (before j r) + a < massAt ν g X j v (insert r (before j r))

theorem step_tail (H : Ent.Restricted μ ν L u δ c)
    (hp : Process π₀ μ D) (hg : Pattern.UnitTest g) (hB : 0 ≤ B)
    (hx : ∀ i y, X i y ∈ Set.Icc (0:ℝ) B)
    (hn : 0 < n) (hX : Tilt L X n) (hb : 0 ≤ b)
    (j : Fin k → Fin N) (r : Fin k) :
    π₀.mean (fun v => hit (high ν g X j (shift u δ c D B b k n) r v)) ≤
      3*exp (-b) := by
  obtain ⟨τ,ht⟩ := hp (j r)
  let f := partialColumn g X j (before j r)
  let q := fun v i => hit (ν.mean (f v) ≤ 2 ∧
    ν.mean (f v) + shift u δ c D B b k n < total ν (f v) X i)
  have he : Past (j r) q := by
    intro v w hw
    unfold q f
    rw [earlier g X j r v w hw]
  simp only [high,mass_step]
  change π₀.mean (fun v => q v (v (j r))) ≤ _
  rw [ht.replace q he,← π₀.mean_const (3*exp (-b))]
  apply π₀.mean_except
  intro v hv
  exact increment_tail H (ht.density v hv) (mul_nonneg hB (Nat.cast_nonneg k))
    (column_range hg hB hx j (before j r) v) hn hX hb


end Growth

end Subthree
