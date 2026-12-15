import Subthree.LikelihoodGaussianCount

/-! Group the slots of a monomial according to the normal coordinate they read. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open MeasureTheory ProbabilityTheory Regular
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
open _root_.Matrix
variable {I J K A W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype A]
  [Fintype W] [Fintype V] {n d k : ℕ}
open Wick
variable [DecidableEq A] [DecidableEq I] (t : A → I)

theorem normal_match_card (A : Type) [Fintype A] [DecidableEq A] :
    (∫ x : ℝ, x^(Fintype.card A) ∂gaussianReal 0 1) =
      (Fintype.card (Matching A):ℝ) := by
  rcases Nat.even_or_odd (Fintype.card A) with h|h
  · obtain ⟨k,hk⟩ := h.two_dvd
    exact normal_match hk
  have := Wick.empty_odd h
  rw [scalar_odd h,Fintype.card_eq_zero,Nat.cast_zero]

abbrev Fiber (t : A → I) (i : I) := {a // t a = i}

omit [DecidableEq A] in
lemma fiber_power (w : I → ℝ) :
    ∏ a, w (t a) = ∏ i, w i ^ Fintype.card (Fiber t i) := by
  rw [← Fintype.prod_fiberwise t (fun a => w (t a))]
  apply prod_congr rfl
  intro i _
  have he (a : Fiber t i) : t a.val = i := a.property
  simp only [he,prod_const,card_univ]

omit [DecidableEq A] in
lemma fiber_integrable :
    Integrable (fun w : I → ℝ => ∏ a, w (t a)) (Frame.stdLaw I) := by
  simp_rw [fiber_power]
  exact Integrable.fintype_prod (f := fun i (x : ℝ) => x ^ Fintype.card (Fiber t i))
    (fun _ => integrable_pow_of_mem_interior_integrableExpSet (X := id)
      (by rw [integrableExpSet_id_gaussianReal,interior_univ]; trivial) _)

lemma fiber_integral :
    (∫ w : I → ℝ, ∏ a, w (t a) ∂Frame.stdLaw I) =
      (Fintype.card (∀ i, Matching (Fiber t i)):ℝ) := by
  simp_rw [fiber_power]
  unfold Frame.stdLaw
  rw [integral_fintype_prod_eq_prod (fun i (x : ℝ) => x ^ Fintype.card (Fiber t i)),
    Fintype.card_pi,Nat.cast_prod]
  exact prod_congr rfl fun i _ => normal_match_card _

end Subthree.Frob.Residual.Retain
