import Subthree.RunOrderedWeight

/-! Point removal exactly cancels the linear reading on each fibre without conditioning on the colour. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra MeasureTheory
open scoped Topology ENNReal Classical
open Frob.Prefix
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {k : ℕ}
  {S : Set Space} {B : Set (Fin k → Space)} {D : Paths Ω}
  {a : Ramsey.Model Ω Space} {j : Bool} {t M : ℝ}

lemma Reading.linear_zero [IsProbabilityMeasure P] {q : ℕ} (hp : D.Law P)
    (hs : MeasurableSet S) (hb : MeasurableSet B) (hc : Centered P a j t)
    (hr : D.Removes P a q S j t k) (M : ℝ) :
    (∫ ω, Reading.linear.window D a j t M q S B ω ∂P) = 0 := by
  have he (ω : Ω) : Reading.linear.window D a j t M q S B ω =
      M * D.realSum q S B (a.ordered j t k).reduced ω := by
    simp only [window,Paths.realSum,weight,eval,mul_sum]
  simp_rw [he]
  rw [integral_const_mul,hp.reduced_zero hs hb hc hr,mul_zero]

end Subthree.Run
