import Subthree.LikelihoodApproachLimit

/-! Introduce the reference tests after clamping the spectrum. Only bounded continuous tests will be transferred back. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Residual Residual.Pivot Residual.Retain Tensor
open _root_.Matrix
variable {s : Setting} {P : Plan s} {R : Run P}
variable {i m : ℕ} {j : Bool} {b t ε : ℝ} {S : R.Scores} {C : ℕ → ℝ}
open Cells
variable {E F Z : Projector R.Row}
  {y : ∀ i, R.Row i → Vec (R.quadIndex i)}
open Localize (productRows product_kernel)
variable {T : Event R.Row}
variable {δ : ℝ} {L : ℕ → Level R.Row}

variable {D H : Level R.Row}
variable {k l : ℕ} {α : ℝ} {M : Level R.Row} (G : R.MixedHierarchy E Z j α M)
variable {A : Type} [Fintype A] {p q : ℕ}
open Retain.Chaos
variable (h : H.Finer D) (B : R.CellCharts Z j y δ H i)
open MeasureTheory Regular
variable {f : ScalarTest}
open Regular.Frame
open Ent.Normal (pair_inner pair_norm)
variable {g : ScalarTest} {r c : ℝ} {x z : ℝ → (ℕ → ℝ) → ℝ}
variable {K D₀ : ℝ} {F₁ F₂ : Sample → ℝ}
open scoped Classical
variable {A₁ A₂ : Set Sample}
variable {φ : ℝ → ℝ} {n : ℕ} {N : ℝ}

theorem MixedHierarchy.clamp_limit : ClampLimit G.typical (2*(2/R.c)) :=
  ⟨by have := R.hc; positivity,G.typical_size,G.capped_limit⟩

theorem MixedHierarchy.carry_trial (hφ : BoundedTest φ) (he : 0 < ε)
    (ha : ∀ᶠ X in G.typical, X.capped.trial t n φ ≤ b) :
    ∀ᶠ X in G.typical, X.trial t n φ ≤ b + ε := by
  filter_upwards [ha,G.clamp_limit.trial_stable t n hφ he] with X hx hy
  linarith only [hx,(abs_le.mp hy).2]

def MixedHierarchy.CappedTrials (t b : ℝ) (C : ℕ → ℝ) (m : ℕ) (ε : ℝ) :=
  ∃ N : ℝ, 0 ≤ N ∧ ∃ n : ℕ,
    (∀ p ≤ m, ∀ᶠ X in G.typical, X.capped.trial t (n+1) (fun z => (clipped N z)^(2*p)) ≤ C p) ∧
    (∀ L : ℝ, 0 < L → ∀ᶠ X in G.typical, X.capped.trial t (n+1) (cappedError N L) ≤ ε/64) ∧
    (∀ᶠ X in G.typical, X.capped.trial t (n+1) (fun z => Ent.xlog (clipped N z)) ≤ b + ε/8)

theorem MixedHierarchy.typical_of_capped (he : 0 < ε)
    (ht : G.CappedTrials t b C m ε) : G.TypicalTrials t b C m ε := by
  obtain ⟨N,hN,n,hp,hf,hg⟩ := ht
  refine ⟨N,hN,n,fun p h => G.carry_trial (BoundedTest.energy hN p) (by norm_num)
    (hp p h),?_,?_⟩
  · intro L hL
    rw [show ε/32 = ε/64 + ε/64 by ring]
    exact G.carry_trial (BoundedTest.error N hL.le) (by positivity) (hf L hL)
  rw [show b+ε/4 = b+ε/8+ε/8 by ring]
  exact G.carry_trial (BoundedTest.entropy hN) (by positivity) hg

end Subthree.Run
