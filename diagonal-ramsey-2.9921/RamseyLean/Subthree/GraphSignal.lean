import Subthree.BudgetLinear

/-! Apply the normalized test to the full row family and remove the bounded replacement. -/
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

abbrev GraphBudget (u η c B : ℝ) :=
  Budget u η c ((2/c)^2) (Weighted.cost u η c) (tailRate u η c) (2*Weighted.rowBudget u η)
    (Weighted.cost u η c*(2/c)^2) (Weighted.cost u η c ^ 2)
    (tailRate u η c / Weighted.cost u η c) (2*(2*exp 1)) B

lemma graph_budget (u η c : ℝ) : ∃ B, GraphBudget u η c B :=
  choose_budget _ _ _ _ _ _ _ _ _ _ _

theorem graph_signal (hi : Weighted.Input μ ν T n r u η c) (hb : GraphBudget u η c B)
    (hn : 1 ≤ n) (ht : 1 ≤ t) (hl : Weighted.cost u η c*(2/c)^2 ≤ t) (hs : 1 ≤ s)
    (ha : Parameters n t δ B (s^3) ε (testRate (s^3) u η c))
    (hd : 0 ≤ δ) (hg : ∀ l, D₀.value l ≤ δ)
    (hh : ∀ l, D₀.g n l = 0 ∨ t^2 ≤ D₀.g n l) :
    s^3*D₀.signal r ≤ Estimates.payoff u η c B := by
  obtain ⟨F,hf⟩ := D₀.exists_cut hi.power (zero_lt_one.trans_le ht) hh
  have hx := raw_gram ν T (hi.power.trans_le hi.low).le
  have hp := raw_prior hi
  have he := hb.estimates hf hp (response_prior hi) hn ht hd hg
  obtain ⟨R,hR,hr⟩ := hb.replace_bound hi hx hp hs D₀
  have ht' := D₀.graph_tails hf hl hi rfl ha.amplitude hR
  exact he.payoff_bound hi hx rfl ha ht' hr (hb.linear_bound hf hp ht hi)

end Band

end Residual

end Subthree.Frob
