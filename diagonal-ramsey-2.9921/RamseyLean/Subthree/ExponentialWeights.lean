import Subthree.StrictGibbs

/-! The exponential law has the same support as the reference law and an explicit likelihood bound. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset
open scoped Topology

namespace Ent
variable {V : Type} [Fintype V] {μ ν ρ σ θ : Weights V}
  {T B : ℝ} {f g : V → ℝ} {Ψ : Weights V → ℝ} {G : Weights V → V → ℝ}

def normalizer (μ : Weights V) (f : V → ℝ) := μ.mean (fun i => exp (f i))

lemma normalizer_low (μ : Weights V) (hf : ∀ i, -B ≤ f i) :
    exp (-B) ≤ normalizer μ f :=
  (μ.mean_const _).symm.trans_le (μ.mean_mono fun i => exp_le_exp.mpr (hf i))

lemma normalizer_pos (μ : Weights V) (f : V → ℝ) : 0 < normalizer μ f := by
  have h : ∃ i, 0 < μ.mass i := by
    by_contra! hn
    have hv := sum_nonpos (s := univ) (fun i _ => hn i)
    rw [μ.total] at hv
    exact one_pos.not_ge hv
  obtain ⟨i,hi⟩ := h
  exact sum_pos' (fun j _ => mul_nonneg (μ.nonneg j) (exp_pos (f j)).le)
    ⟨i,mem_univ i,mul_pos hi (exp_pos _)⟩

def expLaw (μ : Weights V) (f : V → ℝ) : Weights V where
  mass i := μ.mass i * exp (f i) / normalizer μ f
  nonneg i := div_nonneg (mul_nonneg (μ.nonneg i) (exp_pos _).le) (normalizer_pos μ f).le
  total := by rw [← sum_div]; exact div_self (normalizer_pos μ f).ne'

lemma expLaw_ac (μ : Weights V) (f : V → ℝ) : AC (expLaw μ f) μ := by
  intro i hi
  exact lt_of_le_of_ne (μ.nonneg i) (fun he => by simp [expLaw,← he] at hi)

lemma ac_expLaw (h : AC ρ μ) (f : V → ℝ) : AC ρ (expLaw μ f) :=
  fun i hi => div_pos (mul_pos (h i hi) (exp_pos _)) (normalizer_pos _ _)

lemma expLaw_density (μ : Weights V) (hb : 0 ≤ B) (hf : ∀ i, |f i| ≤ B) :
    Density (expLaw μ f) μ (2*B) := by
  refine ⟨by positivity,fun i => ?_⟩
  have hl := normalizer_low μ (fun i => (abs_le.mp (hf i)).1)
  change μ.mass i * exp (f i) / normalizer μ f ≤ _
  rw [mul_div_assoc,mul_comm (exp _)]
  apply mul_le_mul_of_nonneg_left _ (μ.nonneg i)
  apply (div_le_div_of_nonneg_left (exp_pos _).le (exp_pos _) hl).trans
  rw [← exp_sub,exp_le_exp]
  linarith only [(abs_le.mp (hf i)).2]


end Ent

end Subthree
