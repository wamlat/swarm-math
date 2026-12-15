import Subthree.PackingInsert

/-! Expand a product of square-free factors against an arbitrary function on subsets. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

namespace Slots
open scoped Classical

variable {A : Type} [DecidableEq A]
  {B C S U V : Finset A} {P Q R : Finset (Finset A)}
  {a b : ℝ} {f g β γ : Finset A → ℝ}

def summand (β f : Finset A → ℝ) (S : Finset A) (R : Finset (Finset A)) :=
  if Fits S R then (∏ B ∈ R, β B) * f (S \ covered R) else 0

def act (β : Finset A → ℝ) (P : Finset (Finset A)) (f : Finset A → ℝ) (S : Finset A) :=
  ∑ R ∈ P.powerset, summand β f S R

def grow (B : Finset A) (a : ℝ) (f : Finset A → ℝ) (S : Finset A) :=
  f S + if B.Nonempty ∧ B ⊆ S then a * f (S \ B) else 0

lemma summand_empty (β f : Finset A → ℝ) (S : Finset A) :
    summand β f S ∅ = f S := by simp [summand,fits_empty,covered]

lemma act_empty (β f : Finset A → ℝ) : act β ∅ f = f := by
  funext S
  simp [act,summand_empty]

lemma summand_insert (hb : B ∉ R) (β f : Finset A → ℝ) (S : Finset A) :
    summand β f S (insert B R) =
      if B.Nonempty ∧ B ⊆ S then β B * summand β f (S \ B) R else 0 := by
  by_cases h : B.Nonempty ∧ B ⊆ S
  · simp [summand,fits_insert hb,h,prod_insert hb,covered_insert,remove_union,mul_assoc,
      mul_ite]
  · simp [summand,fits_insert hb,h]

lemma act_insert (hp : B ∉ P) (β f : Finset A → ℝ) :
    act β (insert B P) f = grow B (β B) (act β P f) := by
  funext S
  rw [act,sum_powerset_insert hp,grow,act]
  congr 1
  by_cases h : B.Nonempty ∧ B ⊆ S
  · rw [ite_eq_left h,act,mul_sum]
    apply sum_congr rfl
    intro R hr
    rw [summand_insert (fun hb => hp (mem_powerset.mp hr hb)),ite_eq_left h]
  · rw [ite_eq_right h]
    exact sum_eq_zero fun R hr => by
      rw [summand_insert (fun hb => hp (mem_powerset.mp hr hb)),ite_eq_right h]

end Slots

end Subthree.Frob
