import Subthree.PatternBitsCost

/-! Isolate the main term before averaging the exceptional-column contribution. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset
open scoped Topology

namespace Pattern
variable {W V Z : Type} [Fintype W] [Fintype V] [Fintype Z]
  {μ σ : Weights W} {ν : Weights V}
  {f : W → ℝ} {g J : V → ℝ} {X L : W → V → ℝ} {label : V → Z}
  {u δ c h P a b K t : ℝ}

variable {m z r D q : ℝ}

lemma paying (hg : m ∈ Set.Icc (0:ℝ) 1) (hz : 0 ≤ z)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ D)
    (hr : r ∈ Set.Icc (0:ℝ) 1) (hq : 0 ≤ q) (t : ℝ) :
    m * ((a + b*r + D*q + t) * z) ≤
      (a+b)*z + D*(q*z) + m*(t*z) := by
  have h₁ : 0 ≤ a + b*r + D*q := by
    have := hr.1
    positivity
  have h₂ : a + b*r + D*q ≤ a + b + D*q :=
    add_le_add (add_le_add le_rfl (mul_le_of_le_one_right hb hr.2)) le_rfl
  have h₃ := (mul_le_of_le_one_left h₁ hg.2).trans h₂
  linarith only [mul_le_mul_of_nonneg_right h₃ hz]


end Pattern

end Subthree
