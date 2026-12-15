import Subthree.RunPositiveTransfer

/-! A score represented by a bounded vector on the retained features has a prescribed pairing with the coefficient column. -/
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

def AffineScore (R : Run P) (f : ScalarTest) (x : ℝ → (ℕ → ℝ) → ℝ) :=
  Poly f ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ {D H : Level R.Row} {i : ℕ} {j : Bool}
    {Z : Projector R.Row} {y : ∀ i, R.Row i → Vec (R.quadIndex i)} {δ : ℝ}
    (h : H.Finer D) (B : R.CellCharts Z j y δ H i) (a : H.Label) (v : R.Col i),
    ∃ u : Vec (Feature (R.quadIndex i) (R.Row i)), ‖u‖ ≤ C ∧
      (∀ w, ⟪B.input a w,u⟫ = scalarValue h B f a v (B.normalized a w)) ∧
      ⟪coeffColumn h B a v,u⟫ = x (‖linBlock h B a v‖^2) (powerTrace (quadMatrix h B a v))

theorem AffineScore.add (hf : R.AffineScore f x) (hg : R.AffineScore g z) :
    R.AffineScore (fun s τ u => f s τ u + g s τ u) (fun s τ => x s τ + z s τ) := by
  obtain ⟨hf,C,hC,h₁⟩ := hf
  obtain ⟨hg,D,hD,h₂⟩ := hg
  refine ⟨hf.add hg,C+D,add_nonneg hC hD,?_⟩
  intro _ _ i j Z y δ h B a v
  obtain ⟨u,hu,he,hx⟩ := h₁ h B a v
  obtain ⟨w,hw,hd,hz⟩ := h₂ h B a v
  refine ⟨u+w,(norm_add_le _ _).trans (add_le_add hu hw),?_,?_⟩
  · intro r
    rw [inner_add_right,he,hd]
    rfl
  rw [inner_add_right,hx,hz]

theorem AffineScore.scale (hf : R.AffineScore f x) (r : ℝ) :
    R.AffineScore (fun s τ u => r * f s τ u) (fun s τ => r * x s τ) := by
  obtain ⟨hf,C,hC,h₁⟩ := hf
  refine ⟨(Poly.fixed r).mul hf,|r| * C,by positivity,?_⟩
  intro D H i j Z y δ h B a v
  obtain ⟨u,hu,he,hx⟩ := h₁ h B a v
  refine ⟨r • u,?_,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hu (abs_nonneg _)
  · intro w
    rw [real_inner_smul_right,he]
    rfl
  rw [real_inner_smul_right,hx]

end Subthree.Run
