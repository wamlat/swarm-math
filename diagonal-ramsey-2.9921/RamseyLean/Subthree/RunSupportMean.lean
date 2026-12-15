import Subthree.RunResponseDistance

/-! Average the support inequality over cells and columns for each fixed score. -/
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

def squareScore (f : ScalarTest) : ScalarTest := fun s τ u => (f s τ u)^2

lemma sample_support (he : 0 ≤ ε) (hk : 0 ≤ K)
    (hi : ∀ w v, |R.normalized j i w v + 1 -
      R.block j i w v * (R.limitingDen j)⁻¹| ≤ ε)
    (a : H.Label) (v : R.Col i)
    (hj : (∫ w, normalValue h B (squareScore f) a v w ∂stdLaw (R.quadIndex i ⊕ R.Row i)) ≤ K)
    {u : Vec (Feature (R.quadIndex i) (R.Row i))} (hu : ‖u‖ ≤ r)
    (hx : ∀ w, ⟪B.input a w,u⟫ = scalarValue h B f a v (B.normalized a w))
    (hp : ⟪coeffColumn h B a v,u⟫ =
      x (‖linBlock h B a v‖^2) (powerTrace (quadMatrix h B a v))) :
    (cellSample h B a v).gap (R.limitingDen j) f x ≤
      r*responseDistance h B a v + sampleError h B f a v +
      (R.limitingDen j)⁻¹ * sampleError h B (transform (max 0) f) a v +
      ε*(1+K+sampleError h B (squareScore f) a v) := by
  rw [sample_gap]
  have hd := (inv_pos.mpr (R.limitingDen_pos j)).le
  exact score_support _ he hd hk hj hu hp hx
    (fun w => edge_support he hd (R.binary j i w v) (hi w v) _)

theorem support_mean (he : 0 ≤ ε) (hk : 0 ≤ K) (hr : 0 ≤ r)
    (hi : ∀ w v, |R.normalized j i w v + 1 -
      R.block j i w v * (R.limitingDen j)⁻¹| ≤ ε)
    (ht : responseLoss h B ≤ ε^2)
    (hj : ∀ a v, (∫ w, normalValue h B (squareScore f) a v w
      ∂stdLaw (R.quadIndex i ⊕ R.Row i)) ≤ K)
    (hx : ∀ a v, ∃ u : Vec (Feature (R.quadIndex i) (R.Row i)), ‖u‖ ≤ r ∧
      (∀ w, ⟪B.input a w,u⟫ = scalarValue h B f a v (B.normalized a w)) ∧
      ⟪coeffColumn h B a v,u⟫ = x (‖linBlock h B a v‖^2) (powerTrace (quadMatrix h B a v))) :
    sampleMean h B (fun X => X.gap (R.limitingDen j) f x) ≤
      r*ε + scalarLoss h B f (fun _ _ => 1) +
      (R.limitingDen j)⁻¹ * scalarLoss h B (transform (max 0) f) (fun _ _ => 1) +
      ε*(1+K+scalarLoss h B (squareScore f) (fun _ _ => 1)) := by
  have hb := (finiteSplit R.rowWeights H i).law.mean_mono fun a =>
    (R.columnWeights j i).mean_mono fun v => by
      obtain ⟨u,hu,hw,hp⟩ := hx a v
      exact sample_support h B he hk hi a v (hj a v) hu hw hp
  simp only [Weights.mean_add,Weights.mean_scale,Weights.mean_const,sampleError_eq] at hb
  apply hb.trans
  exact add_le_add_left (add_le_add_left (add_le_add_left
    (mul_le_mul_of_nonneg_left (mean_responseDistance h B he ht) hr) _) _) _

end Subthree.Run
