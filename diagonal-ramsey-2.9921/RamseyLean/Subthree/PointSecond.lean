import Subthree.PointPairs

/-! The diagonal term is the covariance of two uncentred point sums. -/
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

theorem Paths.Law.product_mean (hp : D.Law P) (r : ℕ) (hs : MeasurableSet S)
    (hf : Measurable f) (hg : Measurable g)
    (hi : IntegrableOn f (visible r ∩ S) (D.intensity P))
    (hj : IntegrableOn g (visible r ∩ S) (D.intensity P))
    (hk : IntegrableOn (fun y => f y * g y) (visible r ∩ S) (D.intensity P)) :
    Integrable (fun ω => D.total r S f ω * D.total r S g ω) P ∧
      (∫ ω, D.total r S f ω * D.total r S g ω ∂P) =
        (∫ y in visible r ∩ S, f y * g y ∂D.intensity P) +
        (∫ y in visible r ∩ S, f y ∂D.intensity P) *
          ∫ y in visible r ∩ S, g y ∂D.intensity P := by
  obtain ⟨ht,he⟩ := D.first P r hs (f := fun y => f y * g y) (hf.mul hg) hk
  obtain ⟨hu,hd⟩ := hp.distinct r hs hf hg hi hj
  simp_rw [D.total_mul]
  refine ⟨ht.add hu,?_⟩
  rw [integral_add ht hu,he,hd]

theorem Paths.Law.square_mean (hp : D.Law P) (r : ℕ) (hs : MeasurableSet S)
    (hf : Measurable f) (hi : IntegrableOn f (visible r ∩ S) (D.intensity P))
    (hk : IntegrableOn (fun y => f y ^ 2) (visible r ∩ S) (D.intensity P)) :
    Integrable (fun ω => D.total r S f ω ^ 2) P ∧
      (∫ ω, D.total r S f ω ^ 2 ∂P) =
        (∫ y in visible r ∩ S, f y ^ 2 ∂D.intensity P) +
        (∫ y in visible r ∩ S, f y ∂D.intensity P) ^ 2 := by
  simp only [sq] at hk ⊢
  exact hp.product_mean r hs hf hf hi hi hk

end Subthree.Frob.Prefix
