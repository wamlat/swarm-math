import Subthree.LikelihoodPowerVector

/-! Every centered quadratic power has a bounded feature representative on the graph rows. -/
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

theorem AffineScore.power (R : Run P) (p : ℕ) :
    R.AffineScore (fun _ _ u => -u (p+1)) (fun _ τ => τ (p+1)) := by
  have hc := R.hc
  have hp : Poly (fun _ _ u => -u (p+1)) := by
    simpa only [zero_sub] using (Poly.fixed 0).sub (Poly.obs (p+1))
  refine ⟨hp,2*(2*(2/R.c))^(p+1),by positivity,?_⟩
  intro D H i j Z y δ h B a v
  refine ⟨powerVector _ (quadMatrix h B a v) p,?_,?_,?_⟩
  · exact (powerVector_bound _ _ _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (block_sizes h B a v).2 _) (by norm_num))
  · intro w
    rw [scalarValue,measured_quadratic]
    exact powerVector_input (B.p_proj a) (quadMatrix_support h B a v) _ _ _ _
  rw [coeff_blocks]
  exact powerVector_pair (quadMatrix_symm h B a v) rfl _ _

end Subthree.Run
