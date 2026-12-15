import Subthree.Estimates

/-! The power grows along actual counterexample runs. Quantify the loss of
mass on restriction and use a common uniform error for both colours. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Ent
open scoped Topology
open Overlaps.Cert (Arm)
variable {s : Setting} {P : Plan s}

namespace State
variable (x : State P)

lemma npos : 0 < (x.K.n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt x.K.hn

lemma tolerance_pos : 0 < tolerance x.K.n := by
  have := x.npos
  unfold tolerance
  positivity

lemma lost_bound :
    1 - 8 / √(x.K.n:ℝ) ≤ x.witness.top.μ.kept x.retained := by
  apply le_trans _ (x.witness.top.retained x.tolerance_pos)
  apply sub_le_sub_left
  have hn : (100:ℝ) ≤ x.K.n := by exact_mod_cast x.big
  have hp := x.npos
  have ht : 0 < (x.K.n:ℝ)-1 := by linarith
  rw [tolerance,sq_sqrt (by positivity)]
  field_simp
  nlinarith only [hn,Real.sq_sqrt hp.le]

lemma kept_le : x.witness.top.μ.kept x.retained ≤ 1 := by
  apply sub_le_self
  exact Weights.mean_nonneg _ (by intro i; split <;> norm_num)

lemma red_lower : x.c ≤ Matrix.den x.red := by
  have h : x.c ≤ x.red.β := x.witness.left
  unfold Matrix.den
  linarith only [h,x.red.hp,x.red.bp]

lemma blue_lower : x.c ≤ Matrix.den x.blue := by
  have h : x.c ≤ x.blue.β := x.witness.right
  unfold Matrix.den
  linarith only [h,x.blue.hp,x.blue.bp]

end State

namespace Run
variable (R : Run P)

theorem power_grows : Tendsto (fun i => (R.x i).K.n) atTop atTop := by
  simp_rw [R.power]
  exact tendsto_nat_floor_atTop.comp
    (((tendsto_natCast_atTop_atTop (R := ℝ)).comp R.grows).const_mul_atTop R.hg)

theorem real_grows : Tendsto (fun i => ((R.x i).K.n:ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp R.power_grows

theorem tolerance_zero : Tendsto (fun i => tolerance (R.x i).K.n) atTop (𝓝 0) := by
  simpa only [tolerance,Real.sqrt_zero,Function.comp_apply] using
    ((Real.tendsto_sqrt_atTop.comp R.real_grows).const_div_atTop 1).sqrt

theorem retained_limit :
    Tendsto (fun i => (R.x i).witness.top.μ.kept (R.x i).retained) atTop (𝓝 1) := by
  have hl := (Real.tendsto_sqrt_atTop.comp R.real_grows).const_div_atTop 8
  have h := (tendsto_const_nhds (x := (1:ℝ))).sub hl
  rw [sub_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
    (fun i => (R.x i).lost_bound) (fun i => (R.x i).kept_le)

def error (i : ℕ) := tolerance (R.x i).K.n / R.c

theorem error_zero : Tendsto R.error atTop (𝓝 0) := by
  unfold error
  simpa only [zero_div] using R.tolerance_zero.div_const R.c

theorem uniform_red (i : ℕ) (j : Fin (R.x i).count) (y : (R.x i).V) :
    let x := R.x i
    |Matrix.L x.red x.K.n (x.label j) y / Matrix.scale x.red x.K.n -
      (x.red.H (x.label j) y / Matrix.den x.red - 1)| ≤ R.error i :=
  ((R.x i).red_error j y).trans (div_le_div_of_nonneg_left
    (R.x i).tolerance_pos.le R.hc ((R.shifts i).symm.trans_le (R.x i).red_lower))

theorem uniform_blue (i : ℕ) (j : Fin (R.x i).count) (y : (R.x i).V) :
    let x := R.x i
    |Matrix.L x.blue x.K.n (x.label j) y / Matrix.scale x.blue x.K.n -
      (x.blue.H (x.label j) y / Matrix.den x.blue - 1)| ≤ R.error i :=
  ((R.x i).blue_error j y).trans (div_le_div_of_nonneg_left
    (R.x i).tolerance_pos.le R.hc ((R.shifts i).symm.trans_le (R.x i).blue_lower))

end Run
end Subthree
