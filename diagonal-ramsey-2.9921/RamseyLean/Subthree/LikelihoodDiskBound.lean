import Subthree.LikelihoodDiskMoment

/-! Bound the second moment at every point of a circle of radius below one using only the size cap and radius. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Classical Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
namespace Chaos
variable {A B : Type} [Fintype A] [Fintype B] {s t L : ℝ} {u τ : ℕ → ℝ} {m n p q : ℕ}
variable {f g : ScalarTest}
open MeasureTheory ProbabilityTheory Regular Regular.Frame
variable {ε δ b c M r : ℝ} {p₁ p₂ e e' h : ScalarTest}
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] {v : Vec J} {T : Matrix I I ℝ}
  {φ : ℝ → ℝ}
open Quad (vectorize flatten)
open Ent.Normal (pair_inner)
variable {P : Matrix I I ℝ} {S : Vec (I × I)}
open Ent.Normal (positive_pair axes_pair axes_positive)
variable {d : ℝ} (X : Sample)
open Ent (HasMean)
variable {k : ℕ}
variable {l : Filter Sample} {Y : Matrix I I ℝ}
variable {p' : ℕ} {a : ℝ}
open Ent.Normal (turn turn_meas turn_pair turn_square)
open scoped ENNReal
open Ent.Normal (slide stretch slide_meas stretch_meas rent gain surplus fee)
open Regular.Rescale (weight weight_pos)
open Ent (Cost)
variable {σ x : ℝ}
open scoped NNReal
variable {z : ℂ} {R : ℝ} {r₀ : ℝ≥0}

lemma disk_weight_bound (hr : 0 ≤ R) (hu : R < 1) (ha : a ∈ Set.Icc (0:ℝ) 1) :
    -log (1-(R*a)^2) ≤ a^2 / (1-R^2) := by
  have hb := mul_nonneg hr ha.1
  have hh := pow_le_pow_left₀ hb (mul_le_of_le_one_right hr ha.2) 2
  have ht : R^2 < 1 := pow_lt_one₀ hr hu (by decide)
  have he := offset_cancel (hh.trans_lt ht)
  rw [offset,penalty,neg_div] at he
  exact le_trans (by linarith only [he] : -log (1-(R*a)^2) ≤ (R*a)^2/(1-(R*a)^2))
    (div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ hb (mul_le_of_le_one_left ha.1 hu.le) 2)
      (sub_pos.mpr ht) (sub_le_sub_left hh _))

def diskLimit (R L : ℝ) := exp (L^2 + L^2/(1-R^2)/2)

theorem Sample.disk_bound (hx : X.inUnit) (hz : ‖z‖ = R) (hu : R < 1)
    (hv : ‖X.v‖ ≤ L) (hh : ‖X.matrix‖ ≤ L) :
    Upper X.law (fun w => ‖X.extension w z‖^2) (diskLimit R L) := by
  apply Upper.of_mean (X.disk_moment hx (hz.trans_lt hu))
  rw [hz,diskLimit,Real.exp_le_exp,diskValue,← Finset.sum_div]
  have hr := (norm_nonneg _).trans_eq hz
  have ht : R^2 < 1 := pow_lt_one₀ hr hu (by decide)
  have hs := sum_le_sum (s := univ) (fun i _ => disk_weight_bound hr hu (hx i))
  rw [← Finset.sum_div,← X.q.norm_sq] at hs
  exact add_le_add ((mul_le_of_le_one_left (sq_nonneg _) ht.le).trans
    (pow_le_pow_left₀ (norm_nonneg _) hv _))
    (div_le_div_of_nonneg_right (hs.trans (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) hh 2) (sub_pos.mpr ht).le)) (by norm_num))

end Chaos

end Subthree.Frob.Residual.Retain
