import Subthree.WindowIndependence

/-! The outside error is the recovered residual minus the compensated sum within the window. -/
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

def View.outError (Λ : Measure Space) (r : ℕ) (S : Set Space) (f : Space → ℝ)
    (x : View Plane m) (v : ℝ) :=
  v - (x.total r (S.indicator f) - ∫ y in visible r ∩ S, f y ∂Λ)

def View.outside (Λ : Measure Space) (r : ℕ) (S : Set Space) (b : Bool → Space → ℝ)
    (p : View Plane m × (Bool → ℝ)) : Plane × ℝ :=
  (p.1.reg,|p.1.outError Λ r S (b true) (p.2 true)| +
    |p.1.outError Λ r S (b false) (p.2 false)|)

lemma View.outside_meas (Λ : Measure Space) (r : ℕ) (hs : MeasurableSet S)
    {b : Bool → Space → ℝ} (hb : ∀ j, Measurable (b j)) :
    Measurable (outside (m := m) Λ r S b) := by
  have hm (j : Bool) : Measurable (fun p : View Plane m × (Bool → ℝ) =>
      |p.1.outError Λ r S (b j) (p.2 j)|) :=
    continuous_abs.measurable.comp (((measurable_pi_apply j).comp measurable_snd).sub
      (((total_meas r ((hb j).indicator hs)).comp measurable_fst).sub measurable_const))
  exact (reg_meas.comp measurable_fst).prodMk ((hm true).add (hm false))

lemma Paths.Law.outside_original (hp : D.Law P) (a : Ramsey.Model Ω Space)
    (r : ℕ) (hs : MeasurableSet S) (z : Ω × (Fin m → Space)) :
    View.outside (D.intensity P) r S a.jump (D.original (pair a) z,fun j => a.residual j z.1) =
      rest (hp.window r hs) a z.1 := by
  simp only [View.outside,View.outError,D.original_sum]
  rfl

end Subthree.Frob.Prefix
