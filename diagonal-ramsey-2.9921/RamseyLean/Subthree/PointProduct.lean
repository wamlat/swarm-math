import Subthree.PointSigned

/-! The expected product test on distinct positions is the product of its mark integrals. -/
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

theorem Paths.Law.stat_product (hp : D.Law P) (r : ℕ) (hs : MeasurableSet S)
    {g : Fin k → Space → ℝ} (hg : ∀ i, Measurable (g i))
    (hi : ∀ i, IntegrableOn (g i) (visible r ∩ S) (D.intensity P)) :
    Integrable (D.stat r S (fun z => ∏ i, g i (z.2 i))) P ∧
    (∫ ω, D.stat r S (fun z => ∏ i, g i (z.2 i)) ω ∂P) =
      ∏ i, ∫ y in visible r ∩ S, g i y ∂D.intensity P := by
  have := hp.restrict_finite r S
  let μ := fun _ : Fin k => (D.intensity P).restrict (visible r ∩ S)
  have hm : Measurable (fun y : Fin k → Space => ∏ i, g i (y i)) :=
    Finset.measurable_prod _ fun i _ => (hg i).comp (measurable_pi_apply i)
  obtain ⟨ht,he⟩ := hp.stat_marks r hs hm
    (Integrable.fintype_prod (μ := μ) (f := g) hi)
  exact ⟨ht,he.trans (integral_fin_nat_prod_eq_prod (E := fun _ => Space) (μ := μ) g)⟩

def twoTest (f g : Space → ℝ) (z : Ω × (Fin 2 → Space)) := f (z.2 0) * g (z.2 1)

theorem Paths.Law.distinct (hp : D.Law P) (r : ℕ) (hs : MeasurableSet S)
    (hf : Measurable f) (hg : Measurable g)
    (hi : IntegrableOn f (visible r ∩ S) (D.intensity P))
    (hj : IntegrableOn g (visible r ∩ S) (D.intensity P)) :
    Integrable (D.stat r S (twoTest f g)) P ∧
      (∫ ω, D.stat r S (twoTest f g) ω ∂P) =
        (∫ y in visible r ∩ S, f y ∂D.intensity P) *
          ∫ y in visible r ∩ S, g y ∂D.intensity P := by
  have ht := hp.stat_product r hs (g := ![f,g])
    (by intro i; fin_cases i; exact hf; exact hg)
    (by intro i; fin_cases i; exact hi; exact hj)
  simpa only [Fin.prod_univ_two] using! ht

end Subthree.Frob.Prefix
