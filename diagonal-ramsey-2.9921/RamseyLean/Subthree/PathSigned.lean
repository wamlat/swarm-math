import Subthree.PathPositive

/-! Campbell's first moment identity for arbitrary integrable real functions of the marks. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}
variable {S T : Set Space}
variable {f g : Space → ℝ}

lemma Paths.total_sub (D : Paths Ω) (r : ℕ) (S : Set Space) (f g : Space → ℝ) :
    D.total r S (f - g) = D.total r S f - D.total r S g := by
  ext ω
  simp only [total,Pi.sub_apply,sum_sub_distrib]

theorem Paths.first (D : Paths Ω) (P : Measure Ω) (r : ℕ) (hs : MeasurableSet S)
    (hf : Measurable f) (hi : IntegrableOn f (visible r ∩ S) (D.intensity P)) :
    Integrable (D.total r S f) P ∧
      ∫ ω, D.total r S f ω ∂P = ∫ y in visible r ∩ S, f y ∂D.intensity P := by
  let p (y : Space) := max (f y) 0
  let q (y : Space) := max (-f y) 0
  have hp : Measurable p := hf.max measurable_const
  have hq : Measurable q := hf.neg.max measurable_const
  have ip : IntegrableOn p (visible r ∩ S) (D.intensity P) := Integrable.pos_part hi
  have iq : IntegrableOn q (visible r ∩ S) (D.intensity P) :=
    Integrable.pos_part (Integrable.neg hi)
  have pp (y) : 0 ≤ p y := le_max_right _ _
  have pq (y) : 0 ≤ q y := le_max_right _ _
  have tp := (D.integrable_pos P r hs hp pp).mpr ip
  have tq := (D.integrable_pos P r hs hq pq).mpr iq
  have he : f = p - q := funext fun y => (max_zero_sub_max_neg_zero_eq_self _).symm
  rw [he,D.total_sub]
  refine ⟨tp.sub tq,?_⟩
  rw [integral_sub' tp tq,integral_sub' ip iq,D.integral_pos P r hs hp pp ip,
    D.integral_pos P r hs hq pq iq]

end Subthree.Frob.Prefix
