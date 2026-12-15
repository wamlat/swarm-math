import Subthree.RunTypicalClamp

/-! Pointwise bounds on typical references imply small averaged positive excess for uniformly bounded statistics. -/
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

theorem MixedHierarchy.typical_average {F : Sample → ℝ}
    (hu : ∀ X, F X ≤ K) (ha : ∀ᶠ X in G.typical, F X ≤ b + ε/2) (he : 0 < ε) :
    ∀ᶠ k in atTop, ∀ᶠ l in atTop, ∀ hkl : k ≤ l, ∀ᶠ i in U, ∀ B : G.Charts l i,
      sampleMean (G.nested hkl) B (fun X => max (F X-b) 0) ≤ ε := by
  let A := {X | F X ≤ b + ε/2}
  let c := |K-b| + 1
  have hc : 0 < c := by unfold c; positivity
  have hb (X : Sample) : max (F X-b) 0 ≤ ε/2 + c * outside A X := by
    unfold outside
    split
    · rename_i hX
      have hh : F X ≤ b + ε/2 := hX
      rw [mul_zero,add_zero]
      exact max_le (by linarith) (half_pos he).le
    rw [mul_one]
    apply max_le _ (by positivity)
    unfold c
    linarith only [hu X,le_abs_self (K-b),he]
  have hx : A ∈ G.typical := ha
  change ∀ δ : ℝ, 0 < δ → _ at hx
  filter_upwards [hx _ (div_pos (half_pos he) hc)] with k hk
  filter_upwards [hk] with l hl
  intro hkl
  filter_upwards [hl hkl] with i hi B
  apply le_trans (sampleMean_mono _ B (F₂ := fun X => ε/2 + c * outside A X)
    (fun _ _ => hb _))
  rw [sampleMean_add,sampleMean_const,sampleMean_scale]
  have hh := (lt_div_iff₀' hc).mp (hi B)
  linarith only [hh]

end Subthree.Run
