import Subthree.WitnessAllowanceRate

/-! The logarithm of the number of patterns plus log n leaves an exact factor of one over n in the exponential remainder. -/
noncomputable section
namespace Subthree
open Real Filter
open scoped Topology

namespace Rates
variable {f g : ℕ → ℝ} {a b : ℝ}

def bitCost (n : ℕ) := ((drawsCount n:ℝ)+1) * log 2 + log n

lemma bitCost_degree : Degree bitCost (1/20) :=
  ((draws_degree.plus (by norm_num) 1).right (Slow.constant (log 2))).add
    (slow_log.degree.weaken (by norm_num))

lemma bitCost_nn {n : ℕ} (hn : 0 < n) : 0 ≤ bitCost n :=
  add_nonneg (mul_nonneg (by positivity) (log_nonneg (by norm_num)))
    (log_nonneg (by exact_mod_cast hn))

lemma bitCost_eval {n : ℕ} (hn : 0 < n) (B : ℝ) :
    B*exp (-bitCost n) * (Fintype.card (Run.DeletionWitness.Bits (drawsCount n)):ℝ) =
      B/n := by
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have he := Real.exp_log (by norm_num : 0 < (2:ℝ))
  simp only [Run.DeletionWitness.Bits,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
  rw [exp_neg,bitCost,exp_add,add_mul,one_mul,exp_add,exp_nat_mul,he,exp_log hn']
  field_simp


end Rates

end Subthree
