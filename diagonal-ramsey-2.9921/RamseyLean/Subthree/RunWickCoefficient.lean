import Subthree.WickScalarCoefficient

/-! The scalar formula on graph rows agrees exactly with the Wick term used for the projection bound. -/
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

def rowCoeff (p q : ℕ) (a : H.Label) (w : R.Row i) (v : R.Col i) :=
  likelihoodCoeff (‖linBlock h B a v‖^2) (powerTrace (quadMatrix h B a v))
    (measured h B a v (B.normalized a w)) p q

lemma centeredPower_eq (a : H.Label) (w : R.Row i) (v : R.Col i) (d : ℕ) :
    measured h B a v (B.normalized a w) (d+1) =
      centeredPower (√(√(R.pwr i:ℝ)) • B.u a w) (quadMatrix h B a v) d := by
  rw [measured_quadratic,centeredPower,rawPower,powerTrace,Matrix.mul_smul,real_inner_smul_left,
    real_inner_smul_right,← mul_assoc,Real.mul_self_sqrt (Real.sqrt_nonneg _)]

theorem rowCoeff_wick (p q : ℕ) (w : R.Row i) (v : R.Col i) :
    wickFactor p q * wickTerm h B p q w v = rowCoeff h B p q (H.tag i w) w v := by
  let a := H.tag i w
  have h₀ : measured h B a v (B.normalized a w) 0 =
      ⟪√(R.pwr i:ℝ) • B.v a w,linBlock h B a v⟫ := by
    rw [measured_linear,real_inner_smul_left]
  exact scalar_coefficient (B.p_proj a).symm (B.q_proj a).symm B.size
    (T := quadMatrix h B a v) (S' := quadBlock h B a v) rfl
    (quadMatrix_support h B a v) (quadMatrix_symm h B a v)
    (linBlock_support h B a v) h₀ (centeredPower_eq h B a w v) p q

end Subthree.Run
