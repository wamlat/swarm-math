import Subthree.LikelihoodSpectrumTest

/-! Every eigenvalue is at most one plus any fixed tolerance on typical cell and column pairs. -/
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

lemma AffineScore.even (R : Run P) (p : ℕ) : R.AffineScore (evenTest p) (evenGain p) := by
  have ht := (AffineScore.power R (2*p+1)).add ((AffineScore.trace R (2*p)).scale (-1))
  simpa only [mul_zero,add_zero] using! ht

theorem MixedHierarchy.typical_trace (p : ℕ) (he : 0 < ε) :
    ∀ᶠ X in G.typical, X.traceGap p < ε := by
  filter_upwards [G.typical_gap (AffineScore.even R p) he] with X hx
  exact (X.traceGap_le p _).trans_lt hx

theorem MixedHierarchy.typical_upper (he : 0 < ε) :
    ∀ᶠ X in G.typical, ∀ i, X.a i ≤ 1+ε := by
  obtain ⟨p,hp⟩ := spectrum_test (2*(2/R.c)) he
  filter_upwards [G.typical_negative zero_lt_one,G.typical_trace p zero_lt_one,
    G.typical_size] with X hn ht hl
  exact hp X hn ht hl.2

end Subthree.Run
