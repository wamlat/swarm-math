import Subthree.PathInsertIntegrable

/-! The three readings evaluate the same reduced score paired with the original colour. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra MeasureTheory
open scoped Topology ENNReal Classical
open Frob.Prefix
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {k : ℕ}
  {S : Set Space} {B : Set (Fin k → Space)} {D : Paths Ω}
  {a : Ramsey.Model Ω Space} {j : Bool} {t M : ℝ}

def Reading.weight (a : Ramsey.Model Ω Space) (j : Bool) (t M : ℝ)
    (k : ℕ) (z : Reading) (p : Ω × (Fin k → Space)) :=
  z.eval j M (a.colour p.1) ((a.ordered j t k).reduced p)

lemma Reading.weight_meas (a : Ramsey.Model Ω Space) (j : Bool) (t M : ℝ)
    (k : ℕ) (z : Reading) : Measurable (z.weight a j t M k) :=
  z.meas j M (a.colourMeas.comp measurable_fst) (a.ordered j t k).reducedMeas

def Reading.window (D : Paths Ω) (a : Ramsey.Model Ω Space) (j : Bool) (t M : ℝ)
    (q : ℕ) (S : Set Space) (B : Set (Fin k → Space)) (z : Reading) :=
  D.realSum q S B (z.weight a j t M k)

lemma Reading.window_meas (D : Paths Ω) (a : Ramsey.Model Ω Space) (j : Bool)
    (t M : ℝ) (q : ℕ) (hs : MeasurableSet S) (hb : MeasurableSet B) (z : Reading) :
    Measurable (z.window D a j t M q S B) :=
  D.realSum_meas q hs hb (z.weight_meas a j t M k)

end Subthree.Run
