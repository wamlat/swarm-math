import Subthree.InputRun

/-! Conditional entry moments and tails, with the other index fixed
arbitrarily. These bounds are independent of the size of the row space. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Ent
open scoped Topology

namespace Weighted
variable {U V W : Type} [Fintype U] [Fintype V] [Fintype W]
  {μ : Weights W} {ν : Weights V} {ρ : Weights U}
  {L : W → V → ℝ} {M : V → U → ℝ} {b d s : ℝ}

variable {a A : ℝ} {f : W → ℝ} {X : W → W → ℝ}

def momentBound (a A : ℝ) (p : ℕ) := (p.factorial : ℝ) * A / a^p

lemma moment_of_exp (ha : 0 < a) (h : μ.mean (fun i => exp (a*|f i|)) ≤ A) (p : ℕ) :
    μ.mean (fun i => |f i|^p) ≤ momentBound a A p := by
  have hp : 0 < (p.factorial : ℝ) := by positivity
  rw [momentBound,le_div_iff₀' (by positivity),← Weights.mean_scale]
  apply le_trans _ (mul_le_mul_of_nonneg_left h hp.le)
  rw [← Weights.mean_scale]
  apply μ.mean_mono
  intro i
  rw [← mul_pow,← div_le_iff₀' hp]
  exact Real.pow_div_factorial_le_exp _ (by positivity) _

lemma probability_tail (ha : 0 < a) (h : μ.mean (fun i => exp (a*|f i|)) ≤ A) (z : ℝ) :
    μ.mean (fun i => if z ≤ |f i| then 1 else 0) ≤ A * exp (-(a*z)) := by
  rw [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _),← Weights.mean_right]
  apply le_trans _ h
  apply μ.mean_mono
  intro i
  split
  · rename_i hi
    rw [one_mul,Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left hi ha.le
  rw [zero_mul]
  exact (Real.exp_pos _).le

lemma ExpRows.moment (h : ExpRows μ X a A) (ha : 0 < a) (p : ℕ) (j : W) :
    μ.mean (fun i => |X j i|^p) ≤ momentBound a A p := moment_of_exp ha (h j) p

lemma ExpRows.avg (h : ExpRows μ X a A) (ha : 0 < a) (p : ℕ) :
    μ.avg (fun i j => |X i j|^p) ≤ momentBound a A p := by
  rw [Weights.avg_rows]
  exact μ.mean_le (h.moment ha p)

lemma ExpRows.second (h : ExpRows μ X a A) (ha : 0 < a) :
    μ.avg (fun i j => (X i j)^2) ≤ momentBound a A 2 := by
  simpa only [sq_abs] using h.avg ha 2

theorem psd (ν : Weights V) (L : W → V → ℝ) (hs : 0 < s) :
    Gram (gram ν L s) :=
  (gram_weighted ν.mass ν.nonneg L).scale (inv_pos.mpr hs).le

variable {n k : ℝ}
lemma Control.row_square (h : Control μ X n b k a A) (ha : 0 < a/k) (j : W) :
    energy μ (X j) ≤ momentBound (a/k) A 2 := by
  simpa only [energy,sq_abs] using h.tail.moment ha 2 j

lemma Control.covariance (h : Control μ X n b k a A) (ha : 0 < a/k) (j : W) :
    energy μ (fun i => μ.mean (fun y => X i y * X j y)) ≤
      (b/n)^2 * momentBound (a/k) A 2 :=
  (h.norm (X j)).trans (mul_le_mul_of_nonneg_left (h.row_square ha j) (sq_nonneg _))

end Weighted

namespace Run
open Weighted
variable {s : Setting} {P : Plan s} (R : Run P)

theorem moments (p : ℕ) : ∀ᶠ i in atTop, ∀ j,
    let x := R.x i
    let u := s.price j
    let a := rate u R.δ R.c / (2/R.c)
    (∀ v, x.law.mean (fun w => |x.X j v w|^p) ≤ momentBound a (rowBudget u R.δ) p) ∧
    (∀ y, (x.columnLaw j).mean (fun z => |x.dualX j y z|^p) ≤ momentBound a (2*exp 1) p) := by
  filter_upwards [R.overlaps] with i hi
  intro j
  obtain ⟨ha,hr,hc⟩ := hi j
  exact ⟨hr.tail.moment ha p,hc.tail.moment ha p⟩

end Run
end Subthree
