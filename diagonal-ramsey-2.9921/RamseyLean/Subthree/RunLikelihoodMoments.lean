import Subthree.RunLikelihoodBound

/-! Even moments of every fixed graph likelihood polynomial stay bounded in the hierarchy limits, including the fourth moment for clipping. -/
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

theorem MixedHierarchy.trial_moment (t : ℝ) (m p : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ∀ᶠ l in atTop, ∀ hkl : k ≤ l, ∀ᶠ i in U, ∀ B : G.Charts l i,
      powerAvg (R.rowWeights i) (R.columnWeights j i)
        (likelihoodTrial (G.nested hkl) B t m) p ≤ C := by
  obtain ⟨C,hC,hb⟩ := normal_bound R ((Poly.truncated t m).pow (2*p))
  refine ⟨1+C,by positivity,?_⟩
  intro k
  filter_upwards [G.likelihood_powers k m (2*p) t zero_lt_one] with l hl
  intro hkl
  filter_upwards [hl hkl] with i hi B
  let f : ScalarTest := fun s τ u => (truncation s τ u t m)^(2*p)
  have ht := hi B (fun _ _ => 1) (by simp)
  exact (B.loss_bound (R.columnWeights j i) (scalarValue (G.nested hkl) B f) _
    (hb (G.nested hkl) B)).trans (add_le_add_left ht.le C)

end Subthree.Run
