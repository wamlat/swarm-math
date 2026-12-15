import Subthree.RunPlacement

/-! Equality in the finite relative entropy inequality, including coordinates of zero mass. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset
open scoped Topology

namespace Ent
variable {V : Type} [Fintype V] {μ ν ρ σ θ : Weights V}
  {T B : ℝ} {f g : V → ℝ} {Ψ : Weights V → ℝ} {G : Weights V → V → ℝ}

lemma strict_term {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 < x → 0 < y) (hne : x ≠ y) :
    x-y < x*(log x-log y) := by
  rcases hx.eq_or_lt with hz|hp
  · subst x
    have hv := hy.lt_of_ne hne
    simpa using hv
  have hq := ha hp
  have hn : log y-log x ≠ 0 := by
    intro he
    have hh := congrArg exp (sub_eq_zero.mp he)
    rw [exp_log hp,exp_log hq] at hh
    exact hne hh.symm
  have ht := Real.add_one_lt_exp hn
  rw [exp_sub,exp_log hp,exp_log hq,lt_div_iff₀ hp] at ht
  linarith only [ht]

lemma KL_eq (h : AC μ ν) (he : KL μ ν ≤ 0) : μ = ν := by
  have hm : μ.mass = ν.mass := by
    by_contra hn
    obtain ⟨w,hw⟩ := Function.ne_iff.mp hn
    have hl : ∑ i, (μ.mass i-ν.mass i) < KL μ ν := by
      unfold KL Weights.mean
      apply sum_lt_sum
      · intro i _
        by_cases hi : μ.mass i = ν.mass i
        · simp [hi]
        exact (strict_term (μ.nonneg i) (ν.nonneg i) (h i) hi).le
      exact ⟨w,mem_univ _,strict_term (μ.nonneg w) (ν.nonneg w) (h w) hw⟩
    rw [sum_sub_distrib,μ.total,ν.total,sub_self] at hl
    exact hl.not_ge he
  cases μ
  cases ν
  congr


end Ent

end Subthree
