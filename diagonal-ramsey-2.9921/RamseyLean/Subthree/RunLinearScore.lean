import Subthree.RunConstantScores

/-! The linear reading pairs with the coefficient column to give the squared length of its linear block. -/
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

theorem AffineScore.linear (R : Run P) :
    R.AffineScore (fun _ _ u => u 0) (fun s _ => s) := by
  have hc := R.hc
  refine ⟨Poly.obs 0,2/R.c,by positivity,?_⟩
  intro D H i j Z y δ h B a v
  refine ⟨packCoeff (linBlock h B a v) 0,?_,?_,?_⟩
  · apply le_trans _ (block_sizes h B a v).1
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),pack_norm]
    simp
  · intro w
    rw [scalarValue,measured_linear,Coordinates.input,feature,packCoeff,pair_inner,
      pair_inner,smul_zero,inner_zero_right,inner_zero_right,zero_add,add_zero,
      real_inner_smul_left]
  rw [coeff_blocks,packCoeff,packCoeff,pair_inner,pair_inner,smul_zero,inner_zero_right,
    inner_zero_right,zero_add,add_zero,real_inner_self_eq_norm_sq]

end Subthree.Run
