import Subthree.EntropySimultaneous

/-! Use one small scale for the large clique and all its blocks. -/
noncomputable section
namespace Subthree
open Real Filter
open scoped Topology

namespace Rates
variable {f g : ℕ → ℝ} {a b : ℝ}

def eps (n : ℕ) := (n:ℝ)^(-(1/100 : ℝ))

lemma eps_pos {n : ℕ} (hn : 0 < n) : 0 < eps n :=
  Real.rpow_pos_of_pos (by positivity) _

lemma eps_le {n : ℕ} (hn : 0 < n) : eps n ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by norm_num)

lemma eps_degree (l : ℕ) :
    Degree (fun n => eps n ^ l) (-(1/100 : ℝ)*l) := by
  simpa only [eps, Real.rpow_mul_natCast (Nat.cast_nonneg (α := ℝ) _)] using
    Degree.rpow (-(1/100 : ℝ)*l)

lemma eps_rapid (hf : Slow f) {l : ℕ} (hl : 0 < l) :
    Rapid (fun n => f n * eps n ^ l) :=
  ((eps_degree l).left hf).rapid (mul_neg_of_neg_of_pos (by norm_num) (by positivity))

lemma eps_sqrt {n : ℕ} (hn : 0 < n) : √(n:ℝ)*eps n ^ 50 = 1 := by
  have h : 0 < (n:ℝ) := by positivity
  rw [eps, ← Real.rpow_mul_natCast h.le, Real.sqrt_eq_rpow, ← Real.rpow_add h]
  norm_num

lemma eps_n {n : ℕ} (hn : 0 < n) : (n:ℝ)*eps n ^ 100 = 1 := by
  have h := congrArg (fun x : ℝ => x^2) (eps_sqrt hn)
  simpa only [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _), ← pow_mul,one_pow] using h


end Rates

end Subthree
