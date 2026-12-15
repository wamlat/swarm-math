import Subthree.PatternFactors

/-! One finite exponential envelope controls arbitrary switching among column tests. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset
open scoped Topology

namespace Pattern
variable {W V Z : Type} [Fintype W] [Fintype V] [Fintype Z]
  {μ σ : Weights W} {ν : Weights V}
  {f : W → ℝ} {g J : V → ℝ} {X L : W → V → ℝ} {label : V → Z}
  {u δ c h P a b K t : ℝ}

def envelope (T : Z → V → ℝ) (P a : ℝ) (y : V) :=
  ∑ z, exp (T z y/P-a)

lemma envelope_mean {T : Z → V → ℝ} (h : ∀ z, Ent.Upper ν (T z) P a) :
    ν.mean (envelope T P a) ≤ Fintype.card Z := by
  have hi (z : Z) : ν.mean (fun y => exp (T z y/P-a)) ≤ 1 := by
    simp only [Real.exp_sub,div_eq_mul_inv,Weights.mean_right]
    rw [← div_eq_mul_inv,div_le_one (exp_pos _)]
    simpa only [div_eq_mul_inv] using (h z).exp
  unfold envelope
  rw [Labels.mean_fin]
  apply (sum_le_sum (s := univ) fun z _ => hi z).trans
  rw [sum_const,nsmul_eq_mul,mul_one,card_univ]

omit [Fintype V] in
lemma envelope_point (hp : 0 < P) (T : Z → V → ℝ) (z : Z) (y : V) (a t : ℝ) :
    T z y ≤ P*((a+t)+exp (-t)*envelope T P a y) := by
  rw [← div_le_iff₀' hp]
  have hh : exp (T z y/P-a) ≤ envelope T P a y :=
    single_le_sum (f := fun w => exp (T w y/P-a)) (fun _ _ => (exp_pos _).le) (mem_univ z)
  have ht := mul_le_mul_of_nonneg_left hh (exp_pos (-t)).le
  rw [← Real.exp_add] at ht
  linarith only [(Real.add_one_le_exp _).trans ht]


end Pattern

end Subthree
