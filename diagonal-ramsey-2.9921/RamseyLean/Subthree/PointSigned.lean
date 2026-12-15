import Subthree.PointReal

/-! Evaluate signed sums by taking positive and negative parts before summing. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}
variable {S T : Set Space}
variable {f g : Space → ℝ}
variable {F G : Ω × (Fin k → Space) → ℝ}

lemma Paths.stat_sub (D : Paths Ω) (r : ℕ) (S : Set Space)
    (F G : Ω × (Fin k → Space) → ℝ) :
    D.stat r S (F-G) = D.stat r S F - D.stat r S G := by
  ext ω
  simp only [stat,Pi.sub_apply,sum_sub_distrib]

theorem Paths.stat_integral (D : Paths Ω) (r : ℕ) (hs : MeasurableSet S) (P : Measure Ω)
    (hf : Measurable F) (hi : Integrable F (D.joint r S k P)) :
    Integrable (D.stat r S F) P ∧
      ∫ ω, D.stat r S F ω ∂P = ∫ z, F z ∂D.joint r S k P := by
  let p z := max (F z) 0
  let q z := max (-F z) 0
  have ip : Integrable p (D.joint r S k P) := hi.pos_part
  have iq : Integrable q (D.joint r S k P) := hi.neg.pos_part
  obtain ⟨tp,ep⟩ := D.stat_integral_pos r hs P (F := p) (hf.max measurable_const)
    (fun _ => le_max_right _ _) ip
  obtain ⟨tq,eq⟩ := D.stat_integral_pos r hs P (F := q) (hf.neg.max measurable_const)
    (fun _ => le_max_right _ _) iq
  have he : F = p - q := funext fun _ => (max_zero_sub_max_neg_zero_eq_self _).symm
  rw [he,D.stat_sub]
  refine ⟨tp.sub tq,?_⟩
  rw [integral_sub' tp tq,integral_sub' ip iq,ep,eq]

theorem Paths.Law.stat_marks (hp : D.Law P) (r : ℕ) (hs : MeasurableSet S)
    {g : (Fin k → Space) → ℝ} (hg : Measurable g)
    (hi : Integrable g (Measure.pi (fun _ : Fin k => (D.intensity P).restrict (visible r ∩ S)))) :
    Integrable (D.stat r S (g ∘ Prod.snd)) P ∧ ∫ ω, D.stat r S (g ∘ Prod.snd) ω ∂P =
      ∫ y, g y ∂Measure.pi (fun _ : Fin k => (D.intensity P).restrict (visible r ∩ S)) := by
  rw [← hp.marginal r k hs] at hi ⊢
  rw [integral_map measurable_snd.aemeasurable hg.aestronglyMeasurable]
  exact D.stat_integral r hs P (hg.comp measurable_snd) (hi.comp_measurable measurable_snd)

end Subthree.Frob.Prefix
