import Subthree.RunCandidates

/-! The pivot law may be changed again at a log density cost of square root order while retaining the deficit estimate. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} (R : Run P)
open Residual Residual.Pivot Tensor
open _root_.Matrix
variable {R} {j : Bool} {S : R.Scores}
open Observe Cells
variable {k : ℕ}
variable {T : R.Scores} {b c d M : ℝ}
  {A : R.Factor true} {B : R.Factor false}
  {v : ∀ i, R.Tuple k i} {K : R.Scores}
  {σ : ∀ i, Weights (R.Tuple k i)} {D t : ℝ}
open Averaging
variable {H : ∀ k i, R.Tuple k i → Prop}

variable {q : Option Bool} {m : Ramsey.Mode} {G : Bool → R.Scores}

open Approximation
variable {L : Filter ℕ}

variable {i : ℕ} {F ε a : ℝ}

open Rates
variable {f g : ℕ → ℝ}

variable {Y : R.Keeps i} {σ₀ ρ₀ : Weights (R.Row i)}

variable {ξ : ℝ}

variable {Z : ∀ i, R.Keeps i} {π₀ θ μ₁ τ : ∀ i, Weights (R.Row i)}


def pivotBudget (R : Run P) (ξ : ℝ) (k : ℕ) (g : ℕ → ℝ) (n : ℕ) :=
  g n + (R.selectCost ξ n + logRestriction k n)

lemma pivotBudget_degree (R : Run P) (ξ : ℝ) (k : ℕ) (hg : Degree g (1/2)) :
    Degree (R.pivotBudget ξ k g) (1/2) :=
  hg.add (((R.selectCost_slow ξ).add (slow_restriction k)).degree.weaken (by norm_num))

lemma Candidate.restrict {θ : Weights (R.Row i)} {k : ℕ}
    (h : R.Candidate j t F D ξ M k i Y σ₀ θ)
    (hρ : Ent.Density ρ₀ θ (g (R.pwr i))) :
    R.RestrictedPair (logRestriction k) (R.pivotBudget ξ k g) i σ₀ ρ₀ ∧
      R.Excess j t F (D/F+4*ξ) i Y σ₀ ρ₀ :=
  ⟨⟨h.2.1,joint_density hρ h.2.2.1⟩,h.2.2.2 ρ₀ (density_support hρ)⟩

theorem placement (h : ∀ᶠ i in U, R.Candidate j t F D ξ M k i (Z i) (π₀ i) (θ i))
    (ht : 0 ≤ t) (hf : 1 ≤ F) (hd : 0 ≤ D) (he : 0 < ξ) (hg : Degree g (1/2)) :
    ∀ᶠ i in U, ∀ ρ, Ent.Density ρ (θ i) (g (R.pwr i)) →
      ∃ σ, R.Placed j t F (D/F) ξ i (Z i) (π₀ i) σ ρ := by
  have hp := zero_lt_one.trans_le hf
  filter_upwards [h,R.masked_deficit j ht (slow_restriction k)
    (R.pivotBudget_degree ξ k hg) he] with i hi hx ρ hρ
  obtain ⟨ha,hb⟩ := hi.restrict (g := g) hρ
  exact high_row_choice hp (div_nonneg hd hp.le) he (hx _ _ ha _) hb

end Subthree.Run
