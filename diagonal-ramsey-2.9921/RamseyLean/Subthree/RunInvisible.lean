import Subthree.ChaosMixedExpansion

/-! The higher Wick coefficients of the mixed likelihood vanish against all tests at the graph scale. -/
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

def wickTerm (h : H.Finer D) (B : R.CellCharts Z j y δ H i) (p q : ℕ) :=
  higherTerm h B (B.mixed p q)

theorem MixedHierarchy.invisible (k : ℕ) (hd : 2 ≤ p+q) (he : 0 < ε) :
    ∀ᶠ l in atTop, ∀ hkl : k ≤ l, ∀ᶠ i in U, ∀ B : G.Charts l i,
      Residual.Retain.Top (R.code j i (wickTerm (G.nested hkl) B p q)) ((R.pwr i:ℝ)^2) ε := by
  obtain ⟨_,b,hb⟩ := G.regular
  have hn : 0 ≤ crossCount (Indices p q) := Nat.cast_nonneg _
  filter_upwards [G.higher_test k (degrees (A := Indices p q))
    (Chaos.cost (Indices p q) (√(b/G.δ + (2/R.c)^2/G.δ))) hd hn he] with l hl
  intro hkl
  filter_upwards [hl hkl,hb,R.piece_prior j] with i hi hy hz B
  exact hi B (B.mixed p q) (B.mixed_expansion p q hy.length (hz Z).1.size) (B.mixed_op p q)

end Subthree.Run
