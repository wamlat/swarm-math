import Subthree.Integrate

/-! The two-column comparison on a finite window. -/
noncomputable section
namespace Subthree.Poisson
open Ramsey Real MeasureTheory Compare
open scoped Classical

variable {Ω M : Type} [MeasurableSpace Ω] [MeasurableSpace M]
  {B : Window Ω M} {a : Model Ω M} {μ : Measure Ω} {b : Budget}


theorem Two.paid (e : Two a b) (l : Local B a) (h : Background B a μ)
    (ha : ∀ j, Available μ B a j) (hp : b.Pass) :
    Paid B μ a b.toTest (b.P+b.Q) := by
  let _ := l.finite
  simp only [Budget.Pass,e.both,Bool.false_eq_true,↓reduceIte] at hp
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hp
  rcases le_total b.m (moment B e.D) with high|low
  · have hr := direct l (ha true) e.c.rational b.hu.le e.fullRed (Two.boundedBig l b)
      (fun i => le_max_left _ _)
    have hb := direct l (ha false) e.d.rational b.hv.le e.fullBlue (Two.boundedBig l b)
      (fun i => le_max_right _ _)
    exact common h (Two.boundedBig l b).meas
      (fun i => (e.nn l i).trans (e.chain l i).2) (Two.boundedBig l b).normed.int hr hb
      (mul_nonneg b.hP' (exp_pos _).le) (mul_nonneg b.hQ' (exp_pos _).le)
      (large b.hP' b.hQ' b.hm (moment_nn _ _) (moment_nn _ _)
        (high.trans (e.mass_bound l)) h₁ h₂)
  · obtain ⟨u,hu,hum,hr,hb⟩ := e.amounts l
    apply common h (e.bounded l).meas (e.nn l) (e.bounded l).normed.int
      ((e.redRegion l).paid e.red (ha true) low) ((e.blueRegion l).paid e.blue (ha false) low)
      (mul_nonneg b.hP (exp_pos _).le) (mul_nonneg b.hQ (exp_pos _).le)
    exact (add_le_add (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hr) b.hP)
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hb) b.hQ)).trans
      (small b.hP b.hQ hu hum low le_rfl h₃ h₄)

end Subthree.Poisson
