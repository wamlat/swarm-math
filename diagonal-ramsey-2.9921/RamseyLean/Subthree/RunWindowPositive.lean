import Subthree.RunWindowLinear

/-! Nonnegativity of the two unsigned readings at every outcome. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra MeasureTheory
open scoped Topology ENNReal Classical
open Frob.Prefix
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {k : ℕ}
  {S : Set Space} {B : Set (Fin k → Space)} {D : Paths Ω}
  {a : Ramsey.Model Ω Space} {j : Bool} {t M : ℝ}

lemma Reading.hit_nonneg (a : Ramsey.Model Ω Space) (j : Bool) (t : ℝ) (n k : ℕ)
    (p : Ω × (Fin k → Space)) : 0 ≤ Reading.hit.weight a j t (n+1) k p := by
  unfold weight eval Ramsey.payoff
  apply le_min (by positivity)
  split <;> positivity

lemma Reading.window_hit_nonneg (D : Paths Ω) (a : Ramsey.Model Ω Space)
    (j : Bool) (t : ℝ) (n q : ℕ) (S : Set Space) (B : Set (Fin k → Space)) (ω : Ω) :
    0 ≤ Reading.hit.window D a j t (n+1) q S B ω :=
  D.realSum_nn q S B (hit_nonneg a j t n k) ω

lemma Reading.window_mass_nonneg (D : Paths Ω) (a : Ramsey.Model Ω Space)
    (j : Bool) (t M : ℝ) (q : ℕ) (S : Set Space) (B : Set (Fin k → Space)) (ω : Ω) :
    0 ≤ Reading.mass.window D a j t M q S B ω :=
  D.realSum_nn q S B (fun _ => zero_le_one) ω

end Subthree.Run
