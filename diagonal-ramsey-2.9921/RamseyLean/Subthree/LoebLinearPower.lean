import Subthree.LoebSecondBlock

/-! Integrating powers of a finite linear combination by expanding its labelled slots. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open Tensor.Rooted
variable {J Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {H : J → Ω → ℝ}
  [Fintype A] [DecidableEq A] [Fintype B]
variable (c : B → ℝ) (j : B → J)

def linear (H : J → Ω → ℝ) (ω : Ω) := ∑ i, c i * H (j i) ω

def coeff (s : A → B) := ∏ a, c (s a)

omit [MeasurableSpace Ω] in
lemma linear_power (H : J → Ω → ℝ) (A : Type) [Fintype A] [DecidableEq A] (ω : Ω) :
    linear c j H ω ^ Fintype.card A =
      ∑ s : A → B, coeff c s * monomial H (j ∘ s) ω := by
  have ht := Fintype.prod_sum (κ := fun _ : A => B) (fun _ i => c i * H (j i) ω)
  simpa only [linear,coeff,monomial,prod_mul_distrib,prod_const,card_univ,Function.comp_apply]
    using ht

lemma MomentLaw.linear_int (h : MomentLaw ν H) (n : ℕ) :
    Integrable (fun ω => linear c j H ω ^ n) ν := by
  have he (ω : Ω) : linear c j H ω ^ n =
      ∑ s : Fin n → B, coeff c s * monomial H (j ∘ s) ω := by
    simpa only [Fintype.card_fin] using linear_power c j H (Fin n) ω
  simp_rw [he]
  exact integrable_finsetSum _ fun s _ => (h.integrable _).const_mul _

theorem MomentLaw.linear_moment (h : MomentLaw ν H) (A : Type) [Fintype A] [DecidableEq A] :
    (∫ ω, linear c j H ω ^ Fintype.card A ∂ν) =
      ∑ s : A → B, coeff c s * rawMoment ν H (j ∘ s) := by
  simp_rw [linear_power c j H A]
  rw [integral_finsetSum _ (fun s _ => (h.integrable _).const_mul _)]
  simp only [integral_const_mul,rawMoment]

end Subthree.Frob.Loeb
