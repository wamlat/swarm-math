import Subthree.RunAffineScores

/-! Bound the feature vectors for constant terms, including traces of powers from degree two onward. -/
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

theorem AffineScore.parameter (R : Run P) (hx : Poly (fun s τ _ => x s τ))
    (hr : 0 ≤ r) (hu : ∀ s τ, parameters s τ ∈ boxSet (2*(2/R.c)) → |x s τ| ≤ r) :
    R.AffineScore (fun s τ _ => x s τ) (fun _ _ => 0) := by
  refine ⟨hx,r,hr,?_⟩
  intro D H i j Z y δ h B a v
  let c := x (‖linBlock h B a v‖^2) (powerTrace (quadMatrix h B a v))
  refine ⟨constantTest _ _ c,?_,fun w => constant_test _ _ _ _ _,?_⟩
  · have ht := hu _ _ (cell_box h B a v)
    apply le_trans _ ht
    change ‖constantTest _ _ c‖ ≤ |c|
    rw [← sq_le_sq₀ (norm_nonneg _) (abs_nonneg _),sq_abs,constantTest,pair_norm,
      ← real_inner_self_eq_norm_sq,entry_inner,norm_zero]
    exact (by ring_nf; exact le_rfl : c*c + (0:ℝ)^2 ≤ c^2)
  rw [coeff_blocks,packCoeff,constantTest,pair_inner,inner_zero_left,inner_zero_right,add_zero]

theorem AffineScore.constant (R : Run P) (c : ℝ) :
    R.AffineScore (fun _ _ _ => c) (fun _ _ => 0) :=
  AffineScore.parameter (x := fun _ _ => c) R (Poly.fixed c) (abs_nonneg c) (fun _ _ _ => le_rfl)

theorem AffineScore.trace (R : Run P) (p : ℕ) :
    R.AffineScore (fun _ τ _ => τ (p+1)) (fun _ _ => 0) := by
  have hc := R.hc
  apply AffineScore.parameter (x := fun _ τ => τ (p+1)) R (Poly.param (some p))
    (show 0 ≤ (2*(2/R.c))^(p+2) by positivity)
  intro s τ h
  exact abs_le.mpr (h (some p))

end Subthree.Run
