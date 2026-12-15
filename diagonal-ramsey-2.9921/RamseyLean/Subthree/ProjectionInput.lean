import Subthree.ProjectionCosts

/-! One exponent for both orientations and for every scale at least
the power. The estimate uses no property of a prior decomposition. -/
noncomputable section
namespace Subthree.Signs
open Overlaps Real Finset Ent Coins Filter
open scoped Topology
variable {I W V : Type} [Fintype I] [Fintype W] [Fintype V]
  {μ σ : Weights W} {ν : Weights V} {L : W → V → ℝ} {b c : ℝ}
  {a v : I → ℝ} {m : ℕ}
variable {A : W → I → ℝ} {D : V → I → ℝ}
variable {s K : ℝ}

open Weighted
variable {n r u η : ℝ}

def jointCost (u η c : ℝ) := (2+Ent.C u η)/(c/2)

def graphCost (u η c : ℝ) :=
  budget (jointCost u η c) (2/c) (rate u η c) (rowBudget u η + 2*exp 1)

theorem projections (h : Input μ ν L n r u η c) (hs : n ≤ s) :
    Bounds μ ν L s (jointCost u η c) (graphCost u η c) ∧
    Bounds ν μ (Weighted.flip L) s (jointCost u η c) (graphCost u η c) := by
  have hM := div_pos (by norm_num : (0:ℝ) < 2) h.tests.param
  have hL (i : W) (y : V) := (h.size i y).trans (mul_le_mul_of_nonneg_left hs hM.le)
  have hn := h.power.le.trans hs
  have hH : 0 ≤ rowBudget u η := by unfold rowBudget; positivity
  have ht : Tests μ ν L (rate u η c) (rowBudget u η + 2*exp 1) :=
    fun _ hg => (h.tests.row_exp hg).trans (le_add_of_nonneg_right (by positivity))
  have hr : Tests ν μ (Weighted.flip L) (rate u η c) (rowBudget u η + 2*exp 1) :=
    fun _ hg => (h.tests.col_exp hg).trans (le_add_of_nonneg_left hH)
  exact ⟨of_tests (from_input h) hM.le hn hL ht h.tests.positive (by positivity),
    of_tests (from_input h).flip hM.le hn (fun y i => hL i y) hr h.tests.positive
      (by positivity)⟩

lemma exponent_pos (hk : 0 < K) : 0 < exponent K := by unfold exponent; positivity

end Subthree.Signs
