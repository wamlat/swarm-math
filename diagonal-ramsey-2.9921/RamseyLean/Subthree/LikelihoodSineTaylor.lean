import Subthree.LikelihoodSubstitute

/-! A polynomial approximant to sine with a global Taylor remainder estimate. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Classical Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
namespace Chaos
variable {A B : Type} [Fintype A] [Fintype B] {s t L : ℝ} {u τ : ℕ → ℝ} {m n p q : ℕ}
variable {f g : ScalarTest}
open MeasureTheory ProbabilityTheory Regular Regular.Frame
variable {ε δ b c M r : ℝ} {p₁ p₂ e e' h : ScalarTest}

def sineSum (n : ℕ) (x : ℝ) :=
  ∑ k ∈ range (n+1), ((k.factorial:ℝ)⁻¹ * x^k) * iteratedDeriv k Real.sin 0

lemma sine_deriv (n : ℕ) (x : ℝ) :
    |iteratedDeriv n Real.sin x| ≤ 1 ∧ |iteratedDeriv n Real.cos x| ≤ 1 := by
  induction n with
  | zero => simpa using And.intro (Real.abs_sin_le_one x) (Real.abs_cos_le_one x)
  | succ n ih =>
    have hc : deriv Real.cos = -Real.sin := funext fun _ => Real.deriv_cos
    rw [iteratedDeriv_succ',iteratedDeriv_succ',Real.deriv_sin,hc,iteratedDeriv_neg,abs_neg]
    exact ih.symm

lemma sineSum_error (n : ℕ) (x : ℝ) :
    |Real.sin x - sineSum n x| ≤ |x|^(n+1)/(n+1).factorial := by
  by_cases hx : 0 = x
  · subst x
    have he : sineSum n 0 = 0 := by
      unfold sineSum
      rw [sum_eq_single 0]
      · simp
      · intro k _ hk
        simp [zero_pow hk]
      simp
    simp [he]
  obtain ⟨y,_,hy⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := n) hx
    Real.contDiff_sin.contDiffOn
  have hd (k : ℕ) := iteratedDerivWithin_eq_iteratedDeriv (n := k) (uniqueDiffOn_uIcc hx)
    Real.contDiff_sin.contDiffAt Set.left_mem_uIcc
  rw [taylor_within_apply,sub_zero] at hy
  simp only [hd,smul_eq_mul] at hy
  rw [sineSum,hy,abs_div,abs_mul,abs_pow,abs_of_nonneg (by positivity : (0:ℝ) ≤ (n+1).factorial)]
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_left (by positivity) (sine_deriv _ _).1) (by positivity)

end Chaos

end Subthree.Frob.Residual.Retain
