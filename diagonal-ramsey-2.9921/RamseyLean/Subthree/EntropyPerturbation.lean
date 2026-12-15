import Subthree.EntropyOptimizer

/-! A change of probability by a bounded centered test has entropy cost at most its second moment. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset
open scoped Topology

namespace Ent
variable {V : Type} [Fintype V] {μ ν ρ σ θ : Weights V}
  {T B : ℝ} {f g : V → ℝ} {Ψ : Weights V → ℝ} {G : Weights V → V → ℝ}

lemma perturb_kl (μ : Weights V) (hf : ∀ i, |f i| ≤ 1) (hz : μ.mean f = 0) :
    ∃ σ : Weights V, AC σ μ ∧ KL σ μ ≤ μ.mean (fun i => (f i)^2) ∧
      ∀ g, σ.mean g = μ.mean g + μ.mean (fun i => f i*g i) := by
  have hn (i) : 0 ≤ 1 + f i := by linarith only [(abs_le.mp (hf i)).1]
  have ht : μ.mean (fun i => 1+f i) = 1 := by
    rw [Weights.mean_add,Weights.mean_const,hz,add_zero]
  let σ := μ.change _ hn ht
  have ha : AC σ μ := by
    intro i hi
    exact (μ.nonneg i).lt_of_ne fun he => by simp [σ,Weights.change,← he] at hi
  have he (g : V → ℝ) : σ.mean g = μ.mean g + μ.mean (fun i => f i*g i) := by
    simp only [σ,Weights.mean,Weights.change,mul_assoc,add_mul,one_mul,mul_add,sum_add_distrib]
  refine ⟨σ,ha,?_,he⟩
  calc
    KL σ μ ≤ σ.mean f := by
      apply σ.mean_except
      intro i hi
      have hp := ha i hi
      have hq : 0 < 1+f i := pos_of_mul_pos_right hi hp.le
      change log (μ.mass i * (1+f i)) - log (μ.mass i) ≤ f i
      rw [Real.log_mul hp.ne' hq.ne']
      linarith only [Real.log_le_sub_one_of_pos hq]
    _ = _ := by simp only [he,hz,zero_add,pow_two]

lemma shrink_test (f : V → ℝ) : ∃ s : ℝ, 0 < s ∧ ∀ i, |s*f i| ≤ 1 := by
  let b := 1 + ∑ i, |f i|
  have hb : 0 < b := by unfold b; positivity
  refine ⟨b⁻¹,inv_pos.mpr hb,?_⟩
  intro i
  rw [abs_mul,abs_of_pos (inv_pos.mpr hb),inv_mul_le_iff₀ hb,mul_one]
  exact (single_le_sum (f := fun j => |f j|) (fun _ _ => abs_nonneg _) (mem_univ i)).trans
    (le_add_of_nonneg_left zero_le_one)


end Ent

end Subthree
