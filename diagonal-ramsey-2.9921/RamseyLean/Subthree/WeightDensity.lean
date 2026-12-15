import Subthree.CountApprox

/-! Renormalization of an arbitrary finite measure and its entropy.
The change of measure identities also hold at total mass zero. -/
noncomputable section
namespace Subthree.Ent
open Overlaps Real Finset
variable {W V Z I : Type} [Fintype W] [Fintype V] [Fintype Z] [Fintype I]
  {μ : Weights W} {ν : Weights V} {γ : Weights Z} {L : W → V → ℝ}
  {f : W → ℝ} {g : V → ℝ} {b : ℝ}

def xlog (x : ℝ) := x * log x

lemma xlog_zero : xlog 0 = 0 := by simp [xlog]

lemma xlog_mul (x y : ℝ) : xlog (x*y) = xlog x*y + x*xlog y := by
  by_cases hx : x = 0
  · simp [hx,xlog_zero]
  by_cases hy : y = 0
  · simp [hy,xlog_zero]
  rw [xlog,xlog,xlog,Real.log_mul hx hy]
  ring

structure DensityLaw (μ σ : Weights W) (f : W → ℝ) : Prop where
  ac : AC σ μ
  masses : ∀ i, μ.mass i * f i = σ.mass i * μ.mean f

lemma densityLaw (μ : Weights W) (hf : ∀ i, 0 ≤ f i) :
    ∃ σ, DensityLaw μ σ f := by
  rcases (μ.mean_nonneg hf).eq_or_lt with h|h
  · refine ⟨μ,same μ,fun i => ?_⟩
    rw [← h,mul_zero]
    exact (sum_eq_zero_iff_of_nonneg (s := univ)
      (fun j _ => mul_nonneg (μ.nonneg j) (hf j))).mp h.symm i (mem_univ i)
  let σ : Weights W := ⟨fun i => μ.mass i * f i / μ.mean f,
    fun i => div_nonneg (mul_nonneg (μ.nonneg i) (hf i)) h.le, by
      rw [← sum_div]; exact div_self h.ne'⟩
  refine ⟨σ,?_,fun i => (div_mul_cancel₀ _ h.ne').symm⟩
  intro i hi
  exact lt_of_le_of_ne (μ.nonneg i) (by intro e; simp [σ,← e] at hi)

variable {σ : Weights W}

lemma DensityLaw.test (h : DensityLaw μ σ f) (q : W → ℝ) :
    μ.mean (fun i => f i * q i) = μ.mean f * σ.mean q := by
  unfold Weights.mean
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← mul_assoc,h.masses,mul_comm (σ.mass _),mul_assoc]
  rfl

lemma DensityLaw.entropy (h : DensityLaw μ σ f) :
    μ.mean (fun i => xlog (f i)) = μ.mean f * KL σ μ + xlog (μ.mean f) := by
  have hi (i : W) :
      μ.mass i * xlog (f i) =
        σ.mass i * (μ.mean f * (log (σ.mass i) - log (μ.mass i)) + xlog (μ.mean f)) := by
    have he := congrArg xlog (h.masses i)
    rw [xlog_mul,xlog_mul] at he
    conv_lhs at he =>
      enter [1]
      rw [xlog,mul_right_comm,h.masses]
    unfold xlog at he ⊢
    linarith only [he]
  rw [KL,← Weights.mean_scale,← σ.mean_const (xlog (μ.mean f)),← Weights.mean_add]
  exact sum_congr rfl (fun i _ => hi i)

end Subthree.Ent
