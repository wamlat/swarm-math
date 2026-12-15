import Subthree.Local

/-! In the large-mass regime use the ordered price alone. The mark
function D is common to the two colours and dominates both exponents. -/
noncomputable section
namespace Subthree.Poisson
open Ramsey Real MeasureTheory Finset

variable {Ω M : Type} [MeasurableSpace Ω] [MeasurableSpace M]
  {B : Window Ω M} {a : Model Ω M} {μ : Measure Ω} {j : Bool}
  {t W P : ℝ} {D : M → ℝ}

def RationalTest (t : ℝ) := ∃ r : Ratio, t = r.val

lemma RationalTest.range (h : RationalTest t) : t ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨r,rfl⟩ := h
  exact rational_range r

lemma Available.at_test (h : Available μ B a j) (ht : RationalTest t) :
    B.Prices μ a j t := by
  obtain ⟨r,rfl⟩ := ht
  exact (h r).1

lemma direct (h : Local B a) (ha : Available μ B a j) (ht : RationalTest t)
    (hw : 0 ≤ W) (hp : W*a.cost (.deleted j t) ≤ P)
    (bd : Bdd B D) (hd : ∀ i, a.B j t i ≤ D i) :
    Bound μ (target B a D j t W) (P*exp (-moment B (a.B j t))) := by
  let _ := h.finite
  let V := fun i => D i-a.B j t i
  let g := norm V
  have bv : Bdd B V := bd.sub (h.linear _ _)
  have bg : Bdd B g := bv.normed
  have hg (x : M) : 0 ≤ g x := sub_nonneg.mpr (one_le_exp_iff.mpr (sub_nonneg.mpr (hd x)))
  have hh := (ha.at_test ht).full bg.meas hg (((h.linear j t).ex.mul bg).int)
  let z := Route.otherOffset B a D j t
  have hz : z+B.weigh (a.B j t) g = -moment B (a.B j t) := by
    have he (x : M) : exp (a.B j t x)*g x = norm D x - norm (a.B j t) x := by
      unfold g norm V
      rw [mul_sub,← exp_add,show a.B j t x+(D x-a.B j t x) = D x by ring]
      ring
    unfold z Route.otherOffset Window.weigh moment compensator mass
    simp_rw [he]
    rw [integral_sub bd.normed.int (h.linear _ _).normed.int,
      integral_sub (h.linear _ _).normed.int (h.linear _ _).int]
    ring
  apply (hh.mul (mul_nonneg hw (exp_pos z).le)).mono
  · intro w
    have hh := offset (B := B) (a := a) (D := D) (j := j) w ht.range
      (fun k => (h.bdd k).int)
    have he : (B.points w).total V = (B.points w).total D - (B.points w).total (a.B j t) :=
      by simp only [V,Points.total,sum_sub_distrib]
    unfold target branch g norm
    rw [pay_eq,Points.grow_exp,he]
    simp only [payoff,reduceCtorEq,Option.some.injEq,false_or]
    split
    · rw [mul_assoc,← exp_add,← exp_add]
      apply mul_le_mul_of_nonneg_left _ hw
      apply exp_le_exp.mpr
      unfold logWeight z
      linarith only [hh]
    · simp
  · rw [← hz, exp_add]
    linarith only [mul_le_mul_of_nonneg_right hp
      (mul_nonneg (exp_pos z).le (exp_pos (B.weigh (a.B j t) g)).le)]

end Subthree.Poisson
