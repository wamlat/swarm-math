import Subthree.RunTypicalSample

/-! A one-sided Markov bound makes each fixed support inequality valid up to arbitrarily small error on typical samples. -/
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

theorem MixedHierarchy.typical_small {F : Sample → ℝ}
    (hn : ∀ X, 0 ≤ F X) (he : 0 < ε)
    (ha : ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop, ∀ᶠ l in atTop, ∀ hkl : k ≤ l,
      ∀ᶠ i in U, ∀ B : G.Charts l i, sampleMean (G.nested hkl) B F < δ) :
    ∀ᶠ X in G.typical, F X < ε := by
  intro δ hd
  filter_upwards [ha _ (mul_pos he hd)] with k hk
  filter_upwards [hk] with l hl
  intro hkl
  filter_upwards [hl hkl] with i hi B
  apply lt_of_mul_lt_mul_left _ he.le
  rw [← sampleMean_scale]
  apply lt_of_le_of_lt _ (hi B)
  apply sampleMean_mono
  intro a v
  simp only [outside,Set.mem_ofPred_eq]
  split
  · rw [mul_zero]
    exact hn _
  · rw [mul_one]
    exact le_of_not_gt (by assumption)

theorem MixedHierarchy.typical_gap (ha : R.AffineScore f x) (he : 0 < ε) :
    ∀ᶠ X in G.typical, X.gap (R.limitingDen j) f x < ε :=
  G.typical_small (fun _ => supportGap_nn _ _ _ _ _) he (fun _ => G.gap_mean ha)

end Subthree.Run
