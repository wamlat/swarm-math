import Subthree.LikelihoodSample

/-! Average reference sample statistics using the original cell and column masses. -/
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

def cellSample (a : H.Label) (v : R.Col i) : Sample :=
  sampleOf (linBlock h B a v) _ (quadMatrix_symm h B a v)

def sampleMean (F : Sample → ℝ) :=
  (finiteSplit R.rowWeights H i).law.mean fun a => (R.columnWeights j i).mean fun v =>
    F (cellSample h B a v)

lemma sampleMean_mono (hle : ∀ a v, F₁ (cellSample h B a v) ≤ F₂ (cellSample h B a v)) :
    sampleMean h B F₁ ≤ sampleMean h B F₂ :=
  Weights.mean_mono _ fun a => Weights.mean_mono _ (hle a)

lemma sampleMean_add (F₁ F₂ : Sample → ℝ) :
    sampleMean h B (fun X => F₁ X + F₂ X) = sampleMean h B F₁ + sampleMean h B F₂ := by
  simp only [sampleMean,Weights.mean_add]

lemma sampleMean_const (c : ℝ) : sampleMean h B (fun _ => c) = c := by
  simp only [sampleMean,Weights.mean_const]

lemma sampleMean_scale (F : Sample → ℝ) (c : ℝ) :
    sampleMean h B (fun X => c*F X) = c*sampleMean h B F := by
  simp only [sampleMean,Weights.mean_scale]

lemma sample_gap (a : H.Label) (v : R.Col i) (f : ScalarTest) (x : ℝ → (ℕ → ℝ) → ℝ) :
    (cellSample h B a v).gap (R.limitingDen j) f x =
      max 0 (x (‖linBlock h B a v‖^2) (powerTrace (quadMatrix h B a v)) +
        (∫ w, normalValue h B f a v w ∂stdLaw (R.quadIndex i ⊕ R.Row i)) -
        (R.limitingDen j)⁻¹ *
        (∫ w, normalValue h B (transform (max 0) f) a v w
          ∂stdLaw (R.quadIndex i ⊕ R.Row i))) := by
  simp only [cellSample,sampleOf_gap,supportGap,gaussianMean,normalValue_eq]
  rfl

end Subthree.Run
