import Subthree.GraphSignal

/-! The cube of the selected mass has a uniform bound after multiplication by the amplitude. -/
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

variable [DecidableEq I] [DecidableEq W]

namespace Band
variable (D : Band μ x)
variable {F : Matrix I I ℝ} {t d : ℝ}

open Ent.Normal
variable {τ ε : ℝ} {v : V → Vec I} {H : W → V → ℝ}

variable {γ q K₁ : ℝ}
variable {δ B M : ℝ}

variable {d' b' a' C' : ℝ}
open Weighted (momentBound)

variable [DecidableEq V]
variable {D₀ : Band μ (raw ν T r)}

def massPrice (u η c B : ℝ) :=
  (productSize (tailRate u η c) (2*Weighted.rowBudget u η))^2 * (2/c)^2 *
    Estimates.payoff u η c B

theorem graph_price (hi : Weighted.Input μ ν T n r u η c) (hb : GraphBudget u η c B)
    (hn : 1 ≤ n) (ht : 1 ≤ t) (hl : Weighted.cost u η c*(2/c)^2 ≤ t) (hs : 1 ≤ s)
    (ha : Parameters n t δ B (s^3) ε (testRate (s^3) u η c))
    (hd : 0 ≤ δ) (hg : ∀ l, D₀.value l ≤ δ)
    (hh : ∀ l, D₀.g n l = 0 ∨ t^2 ≤ D₀.g n l) :
    s^3*D₀.mass^3 ≤ massPrice u η c B := by
  have hp := raw_prior hi
  have h₀ := D₀.signal_nn (hi.power.trans_le hi.low).le
  have hN : ‖encode μ μ D₀.N‖ ≤ productSize (tailRate u η c) (2*Weighted.rowBudget u η) :=
    D₀.N_bound hp
  have hτ := (zero_lt_one.trans_le ha.amplitude).le
  have he := graph_signal hi hb hn ht hl hs ha hd hg hh
  apply (mul_le_mul_of_nonneg_left (D₀.mass_cube hp (sq_nonneg _) hi.low) hτ).trans
  rw [mul_left_comm (s^3)]
  unfold massPrice
  exact mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hN 2)
    (sq_nonneg _)) he (mul_nonneg hτ h₀) (by positivity)

lemma price_cut {ρ M : ℝ} (hp : 0 < ρ) : ∃ s : ℝ, 1 ≤ s ∧ M < s^3*ρ^3 := by
  obtain ⟨s,hs⟩ := exists_gt (max 1 (M/ρ^3))
  obtain ⟨hu,hl⟩ := max_lt_iff.mp hs
  exact ⟨s,hu.le,(div_lt_iff₀ (by positivity : 0 < ρ^3)).mp
    (hl.trans_le (le_self_pow₀ hu.le (by decide)))⟩

end Band

end Residual

end Subthree.Frob
