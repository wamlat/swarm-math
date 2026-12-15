import Subthree.LoebMixedStage

/-! An exponential tail gives the exponent two growth bound for the even Gram moments. -/
noncomputable section
namespace Subthree.Frob.Lists
open Overlaps Real Filter Finset Observe Ultra Weighted Labels
open scoped Topology Classical
variable {W L : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (L i)]
  {n : ℕ → ℕ} {d : ℕ} {R : Lists W L n}
open Tensor Tensor.Rooted
open scoped RealInnerProductSpace Matrix.Norms.Frobenius
variable {μ : ∀ i, Weights (W i)} {S : Lists W L n} {K J : Type}

lemma factorial_bound {a A : ℝ} (ha : 0 < a) (hA : 1 ≤ A) (s : ℕ) (hs : 1 ≤ s) :
    momentBound a A (2*s) ≤ (A*(2/a)^2 * (s:ℝ)^(2:ℝ)) ^ s := by
  have hf : (((2*s).factorial:ℕ):ℝ) ≤ (2*(s:ℝ))^(2*s) := by
    exact_mod_cast Nat.factorial_le_pow (2*s)
  have he : A ≤ A^s := le_self_pow₀ hA (by omega)
  rw [momentBound,Real.rpow_two]
  have heq : (A*(2/a)^2 * (s:ℝ)^2)^s = ((2*(s:ℝ))^(2*s) * A^s)/a^(2*s) := by
    simp only [mul_pow,div_pow,pow_mul]
    ring
  rw [heq]
  exact div_le_div_of_nonneg_right (mul_le_mul hf he (zero_le_one.trans hA) (by positivity))
    (by positivity)

lemma cap_growth (R : Lists W L n) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ s : ℕ in atTop, momentCap R.k (2*s) R.C ≤ (M * (s:ℝ)^(2:ℝ))^s := by
  have hk := R.valid.exists.choose_spec.width
  have hc := R.constant
  have ha := speed_pos (show 0 < R.k*R.C by positivity)
  refine ⟨(1+4*(R.k:ℝ))*(2/speed (R.k*R.C))^2,by positivity,?_⟩
  exact (eventually_ge_atTop 1).mono fun s hs =>
    factorial_bound ha (le_add_of_nonneg_right (by positivity)) s hs

end Subthree.Frob.Lists
