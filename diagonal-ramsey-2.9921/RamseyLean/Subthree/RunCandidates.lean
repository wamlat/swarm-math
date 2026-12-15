import Subthree.RunDeletionFailure

/-! Choose the candidate masks and initial laws simultaneously along a putative failure sequence. -/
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


theorem failure_candidates (h : ¬ R.DeletionPrice j t F D)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hf : 1 ≤ F) (hd : 0 ≤ D) :
    ∃ (k : ℕ) (M ξ : ℝ) (Y : ∀ i, R.Keeps i) (σ θ : ∀ i, Weights (R.Row i)),
      0 < ξ ∧ ξ < 1 ∧ ∀ᶠ i in U, R.Candidate j t F D ξ M k i (Y i) (σ i) (θ i) := by
  classical
  obtain ⟨k,M,ξ,he,hu,hg⟩ := failure_gap h
  have hp := zero_lt_one.trans_le hf
  have hex : ∀ᶠ i in U, ∃ Y σ θ, R.Candidate j t F D ξ M k i Y σ θ := by
    filter_upwards [hg,R.masked_size j ht] with i hi hs
    obtain ⟨Y,σ,ρ,hY,hr,hf'⟩ := hi
    obtain ⟨θ,hθ,ha⟩ := high_pivot_law hp (div_nonneg hd hp.le) he (hs Y) hr.2 hf'
    exact ⟨Y,σ,θ,hY,hr.1,hθ,ha⟩
  have hc (i : ℕ) : ∃ Y σ θ, (∃ Y σ θ, R.Candidate j t F D ξ M k i Y σ θ) →
      R.Candidate j t F D ξ M k i Y σ θ := by
    by_cases hi : ∃ Y σ θ, R.Candidate j t F D ξ M k i Y σ θ
    · obtain ⟨Y,σ,θ,hc⟩ := hi
      exact ⟨Y,σ,θ,fun _ => hc⟩
    exact ⟨fun _ => univ,R.rowWeights i,R.rowWeights i,fun h' => (hi h').elim⟩
  choose Y σ θ hy using hc
  exact ⟨k,M,ξ,Y,σ,θ,he,hu,hex.mono hy⟩

end Subthree.Run
