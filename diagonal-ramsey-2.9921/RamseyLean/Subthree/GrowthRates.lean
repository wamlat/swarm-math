import Subthree.GrowthMassTail

/-! At the square-root tail parameter the total mass increase tends to zero rapidly. The failure probability absorbs arbitrary exponentials in the shorter length. -/
noncomputable section
namespace Subthree
open Real Filter
open scoped Topology

namespace Rates
variable {f g : ℕ → ℝ} {a b : ℝ}

def increase (f : ℕ → ℝ) (u δ c B : ℝ) (n : ℕ) :=
  rounds n * Growth.shift u δ c (f n) B (√(n:ℝ)) (rounds n) n

lemma increase_rapid (hf : Degree f (1/2)) (u δ c B : ℝ) :
    Rapid (increase f u δ c B) := by
  have ht := ((Slow.constant B).mul rounds_slow).add (Slow.constant 2)
  have hs := (hf.add (((Slow.constant (Ent.C u δ)).mul ht).degree.weaken
    (by norm_num))).add Degree.sqrt
  exact (((hs.div (c/4)).div_nat).left rounds_slow).rapid (by norm_num)

lemma root_tiny : Tiny (fun n : ℕ => exp (-√(n:ℝ))) := by
  apply Tiny.of_bound
  intro A
  have ht := ((Slow.constant A).mul rounds_slow) (1/2) (by norm_num)
  filter_upwards [ht.eventually (ge_mem_nhds zero_lt_one),eventually_gt_atTop (0:ℕ)] with n he hn
  rw [← Real.sqrt_eq_rpow,div_le_iff₀ (by positivity),one_mul] at he
  exact ⟨(exp_pos _).le,Real.exp_le_exp.mpr (neg_le_neg he)⟩

def growthRisk (n : ℕ) := rounds n * (3*exp (-√(n:ℝ)))

lemma growth_tiny : Tiny growthRisk := (root_tiny.const 3).mul_rounds


end Rates

end Subthree
