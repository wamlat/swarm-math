import Subthree.LikelihoodUniformTrials

/-! The remaining regular-tilt estimate is a uniform statement for finite Gaussian likelihoods with spectrum in the unit interval. -/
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

theorem typical_of_uniform (R : Run P) (E Z : Projector R.Row) (j : Bool)
    (ht : 0 ≤ t) (hu : t < 1) (ha : UniformTrials (2*(2/R.c)) t) :
    R.TypicalLikelihoods E Z j t (Regular.cost (R.limitingDen j) t) := by
  obtain ⟨C,hC⟩ := ha
  refine ⟨C,?_⟩
  intro m ε he M G
  obtain ⟨N,hN,n,h⟩ := hC m (ε/64) (by positivity)
  apply G.typical_of_capped he
  refine ⟨N,hN,n,?_,?_,?_⟩
  · intro p hp
    filter_upwards [G.typical_size] with X hx
    exact (h X.capped X.capped_unit hx.1 (X.capped_size.trans hx.2)).1 p hp
  · intro K hK
    filter_upwards [G.typical_size] with X hx
    exact (h X.capped X.capped_unit hx.1 (X.capped_size.trans hx.2)).2.1 K hK
  filter_upwards [G.typical_size,G.typical_price ht hu (show 0 < ε/16 by positivity)] with X hx hy
  exact (h X.capped X.capped_unit hx.1 (X.capped_size.trans hx.2)).2.2.trans
    (by linarith only [he,hy])

theorem ThreePieces.tilts_of_uniform (h : R.ThreePieces E F Z) (ha : UniformGaussian) :
    R.Tilts (R.regularScore E) := by
  apply h.tilts_of_typical
  intro j r
  have ht : 0 ≤ (r.val:ℝ) := by exact_mod_cast r.property.1
  have hu : (r.val:ℝ) < 1 := by exact_mod_cast r.property.2
  have hc := R.hc
  exact R.typical_of_uniform E Z j ht hu (ha _ _ (by positivity) ht hu)

end Subthree.Run
