import Subthree.TransferTest

/-! The row likelihood ratio under an arbitrary absolutely continuous
law, including spaces with points of mass zero. -/
noncomputable section
namespace Subthree.Ent
open Overlaps Real Finset
variable {W V Z I : Type} [Fintype W] [Fintype V] [Fintype Z] [Fintype I]
  {μ : Weights W} {ν : Weights V} {γ : Weights Z} {L : W → V → ℝ}
  {f : W → ℝ} {g : V → ℝ} {b : ℝ}
variable {σ : Weights W} {u v : Z → ℝ} {r t c : ℝ}

def likelihood (σ μ : Weights W) (i : W) := σ.mass i / μ.mass i

lemma likelihood_nn (σ μ : Weights W) (i : W) : 0 ≤ likelihood σ μ i :=
  div_nonneg (σ.nonneg i) (μ.nonneg i)

lemma AC.change_mass (h : AC σ μ) (i : W) : μ.mass i * likelihood σ μ i = σ.mass i := by
  rcases (σ.nonneg i).eq_or_lt with he|hp
  · simp only [likelihood,← he,zero_div,mul_zero]
  exact mul_div_cancel₀ _ (h i hp).ne'

lemma AC.likelihood_mean (h : AC σ μ) : μ.mean (likelihood σ μ) = 1 := by
  simp only [Weights.mean,h.change_mass,σ.total]

lemma AC.likelihood_law (h : AC σ μ) : DensityLaw μ σ (likelihood σ μ) :=
  ⟨h,fun i => by rw [h.change_mass,h.likelihood_mean,mul_one]⟩

lemma AC.change_mean (h : AC σ μ) (f : W → ℝ) :
    μ.mean (fun i => likelihood σ μ i * f i) = σ.mean f := by
  rw [h.likelihood_law.test,h.likelihood_mean,one_mul]

lemma AC.likelihood_cost (h : AC σ μ) :
    μ.mean (fun i => xlog (likelihood σ μ i)) = KL σ μ := by
  rw [h.likelihood_law.entropy,h.likelihood_mean]
  simp [xlog]

end Subthree.Ent
