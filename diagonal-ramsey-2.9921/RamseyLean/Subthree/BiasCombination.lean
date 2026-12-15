import Subthree.BiasRootMoment

/-! Finite linear images of the original variables, with coefficients depending on the label of each slot. -/
noncomputable section
namespace Subthree.Frob.Loeb.Bias
open Real Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Classical
variable {f g : ℝ → ℝ} {a b c : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {N Z X Y : Ω → ℝ}
  {r n m : ℕ} {v t u : ℝ}
variable {C : ℕ → ℕ → ℝ}
variable {A B J K : Type} [Fintype A] [Fintype B]
open Tensor.Rooted
variable {H : J → Ω → ℝ} [DecidableEq A] 
variable {L : Type} (c : L → B → ℝ) (j : B → J) (s : A → L)

def combine (H : J → Ω → ℝ) (l : L) := linear (c l) j H

def coeffs (v : A → B) := ∏ a, c (s a) (v a)

omit [MeasurableSpace Ω] in
lemma combine_prod (H : J → Ω → ℝ) (ω : Ω) :
    monomial (combine c j H) s ω =
      ∑ v : A → B, coeffs c s v * monomial H (j ∘ v) ω := by
  simp only [monomial,combine,linear,Fintype.prod_sum,prod_mul_distrib,coeffs,Function.comp_apply]

lemma combine_int (h : MomentLaw ν H) : Integrable (monomial (combine c j H) s) ν := by
  rw [funext (combine_prod c j s H)]
  exact integrable_finsetSum _ fun v _ => (h.integrable _).const_mul _

lemma combine_moment (h : MomentLaw ν H) :
    rawMoment ν (combine c j H) s =
      ∑ v : A → B, coeffs c s v * rawMoment ν H (j ∘ v) := by
  rw [rawMoment,funext (combine_prod c j s H),
    integral_finsetSum _ (fun v _ => (h.integrable _).const_mul _)]
  simp only [integral_const_mul,rawMoment]

end Subthree.Frob.Loeb.Bias
