import Subthree.RunPowerScore

/-! A rowwise upper bound for the product of any signed score with the normalized edge indicator. -/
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

theorem edge_normalization (R : Run P) (j : Bool) (he : 0 < ε) :
    ∀ᶠ i in U, ∀ w v, |R.normalized j i w v + 1 -
      R.block j i w v * (R.limitingDen j)⁻¹| ≤ ε := by
  have ha := ((R.den_limit j).inv₀ (R.limitingDen_pos j).ne').sub_const (R.limitingDen j)⁻¹
  have hb := (R.error_zero.mono_left Nat.hyperfilter_le_atTop).add ha.abs
  rw [sub_self,abs_zero,add_zero] at hb
  filter_upwards [hb.eventually (gt_mem_nhds he)] with i hi w v
  have hl : R.error i + |(R.den j i)⁻¹-(R.limitingDen j)⁻¹| < ε := hi
  rw [show R.normalized j i w v + 1 - R.block j i w v * (R.limitingDen j)⁻¹ =
      (R.normalized j i w v - (R.block j i w v / R.den j i - 1)) +
      R.block j i w v * ((R.den j i)⁻¹-(R.limitingDen j)⁻¹) by rw [div_eq_mul_inv]; ring]
  apply (abs_add_le _ _).trans
  apply le_trans _ hl.le
  rw [abs_mul]
  apply add_le_add (R.block_error j i w v)
  rw [abs_of_nonneg (R.block_range j i w v).1]
  exact mul_le_of_le_one_left (abs_nonneg _) (R.block_range j i w v).2

lemma edge_support {d e a : ℝ} (he : 0 ≤ ε) (hd : 0 ≤ d) (hb : e = 0 ∨ e = 1)
    (ha : |a+1-e*d| ≤ ε) (u : ℝ) :
    a*u + u ≤ d * max 0 u + ε*(1+u^2) := by
  have hh : e*d*u ≤ d * max 0 u := by
    rcases hb with rfl|rfl
    · rw [zero_mul,zero_mul]
      exact mul_nonneg hd (le_max_left _ _)
    rw [one_mul]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hd
  have hu : |u| ≤ 1+u^2 := abs_le.mpr (by constructor <;> nlinarith [sq_nonneg (u-1),sq_nonneg (u+1)])
  have ht := le_abs_self ((a+1-e*d)*u)
  rw [abs_mul] at ht
  linarith only [hh,ht.trans (mul_le_mul ha hu (abs_nonneg _) he)]

end Subthree.Run
