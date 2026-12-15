import Subthree.WindowPopulation

/-! The empty-window formula for the outside variable is a consequence of joint insertion. -/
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
variable [IsProbabilityMeasure P] {a : Ramsey.Model Ω Space}

theorem Paths.Law.completeSelection (hp : D.Law P) (hi : D.Independent P (pair a))
    (hb : ∀ j, Represents D P (a.residual j) (a.jump j)) (r : ℕ) (hs : MeasurableSet S) :
    D.CompleteSelection P r S (rest (hp.window r hs) a) := by
  intro m A hA C hC
  let F := rest (hp.window r hs) a
  have hf : Measurable F := rest_meas _ _
  have he : (D.joint r S m P).map (D.record r S F 0) =
      (P.prod (D.drawOn r S m P)).map (D.record r S F m) := by
    unfold Paths.record
    simp only [Nat.cast_zero,add_zero]
    exact hp.outside_joint hi hb r m hs
  have hx := hA.prod ((measurableSet_singleton (m:ℝ≥0∞)).prod hC)
  have ht := congrArg (fun μ : Measure ((Plane × ℝ) × ℝ≥0∞ × (Fin m → Space)) =>
    μ (A ×ˢ {(m:ℝ≥0∞)} ×ˢ C)) he
  rw [Measure.map_apply (D.record_meas r m hs hf 0) hx,
    Measure.map_apply (D.record_meas r m hs hf m) hx] at ht
  have h0 := D.record_slice r S F m 0 A C
  rw [zero_add] at h0
  have := hp.drawOn_finite r m S
  have hm := D.record_slice r S F 0 m A C
  rw [add_zero] at hm
  rw [hm,h0,Measure.prod_prod] at ht
  exact ht

end Subthree.Frob.Prefix
