import Subthree.LikelihoodClampedDirection

/-! The finite gradients of the price give valid graph scores. Their support inequalities therefore hold on typical clamped samples. -/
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

theorem AffineScore.price (R : Run P) (t : ℝ) (p : ℕ) (c : ℝ) :
    R.AffineScore (priceTest t p c) (priceTarget t p) := by
  unfold priceTest priceTarget
  induction p with
  | zero =>
    simpa only [range_zero,sum_empty,add_zero,zero_add] using!
      (AffineScore.constant R c).add ((AffineScore.linear R).scale (t^2))
  | succ p ih =>
    have ha := ih.add ((AffineScore.power R p).scale (priceWeight t p))
    simpa only [sum_range_succ,add_assoc] using! ha

theorem MixedHierarchy.direction (t : ℝ) (p : ℕ) (c : ℝ) (he : 0 < ε) :
    ∀ᶠ X in G.typical, X.capped.priceGap (R.limitingDen j) t p c < ε :=
  G.clamp_limit.price_gap (R.limitingDen_pos j) he
    (G.typical_gap (AffineScore.price R t p c) (half_pos he))

end Subthree.Run
