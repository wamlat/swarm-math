import Subthree.PathRestrictedPositive

/-! Transfer a signed integrable test by separating its positive and negative parts. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}
variable {S : Set Space} {B : Set (Fin k → Space)}
  {f : Ω × (Fin k → Space) → ℝ}

theorem Paths.realSum_integral (D : Paths Ω) (r : ℕ) (hs : MeasurableSet S)
    (hb : MeasurableSet B) (hf : Measurable f)
    (hi : IntegrableOn f (Prod.snd ⁻¹' B) (D.joint r S k P)) :
    (∫ ω, D.realSum r S B f ω ∂P) = ∫ p in Prod.snd ⁻¹' B, f p ∂D.joint r S k P := by
  let p := fun x => max (f x) 0
  let m := fun x => max (-(f x)) 0
  have he (x) : f x = p x - m x := by
    dsimp [p,m]
    cases le_total (f x) 0 with
    | inl h => rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_sub,neg_neg]
    | inr h => rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
  have hp := D.realSum_pos r hs hb (hf.max measurable_const) (fun _ => le_max_right _ _)
    (P := P) (f := p) hi.pos_part
  have hm := D.realSum_pos r hs hb (hf.neg.max measurable_const) (fun _ => le_max_right _ _)
    (P := P) (f := m) hi.neg_part
  have ht (ω : Ω) : D.realSum r S B f ω = D.realSum r S B p ω - D.realSum r S B m ω := by
    rw [realSum,realSum,realSum,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => he _
  simp_rw [ht]
  rw [integral_sub hp.1 hm.1,hp.2,hm.2,← integral_sub (f := p) (g := m) hi.pos_part hi.neg_part]
  exact integral_congr_ae (Eventually.of_forall fun x => (he x).symm)

end Subthree.Frob.Prefix
