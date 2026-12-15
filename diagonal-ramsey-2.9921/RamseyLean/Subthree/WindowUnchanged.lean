import Subthree.WindowOutside

/-! Inserting a tuple drawn from the window changes the residual and the window sum by the same quantity. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}
variable {S T : Set Space}
variable {m : ℕ} {H : (Fin k → Space) → ℝ≥0∞}
open Compare Poisson
variable {a : Ramsey.Model Ω Space}

lemma Paths.Law.error_inserted (hp : D.Law P) (a : Ramsey.Model Ω Space) (j : Bool)
    (r : ℕ) (hs : MeasurableSet S) (z : Ω × (Fin m → Space))
    (hz : z.2 ∈ every m (visible r ∩ S)) :
    View.outError (D.intensity P) r S (a.jump j) (D.inserted (pair a) z)
      (shifted a.residual a.jump z j) = error (hp.window r hs) a j z.1 := by
  rw [View.outError,D.inserted_sum _ _ _ _ _ hz,shifted,error]
  simp only [window]
  ring

lemma Paths.Law.outside_inserted (hp : D.Law P) (a : Ramsey.Model Ω Space)
    (r : ℕ) (hs : MeasurableSet S) (z : Ω × (Fin m → Space))
    (hz : z.2 ∈ every m (visible r ∩ S)) :
    View.outside (D.intensity P) r S a.jump (D.inserted (pair a) z,shifted a.residual a.jump z) =
      rest (hp.window r hs) a z.1 := by
  simp only [View.outside,hp.error_inserted a _ r hs z hz]
  rfl

end Subthree.Frob.Prefix
