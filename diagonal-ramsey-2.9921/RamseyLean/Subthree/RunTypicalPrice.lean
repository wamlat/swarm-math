import Subthree.LikelihoodGapToPrice

/-! The clamped Gaussian reference satisfies the regular entropy price up to any fixed tolerance on typical samples. -/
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

lemma row_exists (R : Run P) (i : ℕ) : Nonempty (R.Row i) := by
  by_contra! h
  have hh := (R.rowWeights i).total
  simp at hh

lemma MixedHierarchy.typical_row :
    ∀ᶠ X in G.typical, Nonempty X.J := by
  apply G.typical_all
  intro k l hkl i B a v
  exact R.row_exists i

lemma limitingDen_le (R : Run P) (j : Bool) : R.limitingDen j ≤ 1 :=
  le_of_tendsto' (R.den_limit j) (fun i => (R.den_bounds j i).2)

theorem MixedHierarchy.typical_price (ht : 0 ≤ t) (hu : t < 1) (he : 0 < ε) :
    ∀ᶠ X in G.typical, X.capped.price t ≤ Regular.cost (R.limitingDen j) t + ε := by
  have hd := R.limitingDen_pos j
  obtain ⟨p,C,_,hc⟩ := price_criterion hd (R.limitingDen_le j) ht hu
    G.clamp_limit.nonneg he
  have hh := compact_price hd (show 0 < ε/4 by positivity) C
    (fun c => G.direction t p c (by positivity))
  filter_upwards [G.typical_row,G.typical_size,hh] with X hj hx ha
  exact hc X.capped hj X.capped_unit hx.1 (X.capped_size.trans hx.2) ha

end Subthree.Run
