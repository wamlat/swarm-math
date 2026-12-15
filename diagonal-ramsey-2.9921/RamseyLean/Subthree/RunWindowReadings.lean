import Subthree.RunWindowPositive

/-! Integration of the unsigned readings gives the exact capped payoff and the exact counting mass on the mark event. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra MeasureTheory
open scoped Topology ENNReal Classical
open Frob.Prefix
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {k : ℕ}
  {S : Set Space} {B : Set (Fin k → Space)} {D : Paths Ω}
  {a : Ramsey.Model Ω Space} {j : Bool} {t M : ℝ}

lemma Reading.window_hit (D : Paths Ω) (a : Ramsey.Model Ω Space)
    (j : Bool) (t : ℝ) (n q : ℕ) (hs : MeasurableSet S) (hb : MeasurableSet B) (P : Measure Ω) :
    (∫⁻ ω, ENNReal.ofReal (Reading.hit.window D a j t (n+1) q S B ω) ∂P) =
      ∫⁻ p in Prod.snd ⁻¹' B, (a.ordered j t k).cut a.colour n p ∂D.joint q S k P :=
  D.realSum_lintegral q hs hb (Reading.hit.weight_meas a j t (n+1) k) (hit_nonneg a j t n k) P

lemma Reading.window_mass (D : Paths Ω) (a : Ramsey.Model Ω Space)
    (j : Bool) (t M : ℝ) (q : ℕ) (hs : MeasurableSet S) (hb : MeasurableSet B) (P : Measure Ω) :
    (∫⁻ ω, ENNReal.ofReal (Reading.mass.window D a j t M q S B ω) ∂P) =
      D.joint q S k P (Prod.snd ⁻¹' B) := by
  apply (D.realSum_lintegral q hs hb (Reading.mass.weight_meas a j t M k)
    (fun _ => zero_le_one) P).trans
  simp [weight,eval]

end Subthree.Run
