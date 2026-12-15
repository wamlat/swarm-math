import Subthree.RunLoebScores

/-! The capped payoff passes to the joint limit without any continuity assumption on the colour rule. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} {R : Run P}
open MeasureTheory Cells Loeb
open Tensor.Rooted
open scoped ENNReal Classical
attribute [local instance] row_exists
variable {G : Bool → R.Scores} {m : Ramsey.Mode} {i n : ℕ} {M : ℝ}
  {p : ℕ → Level R.Row} {L : Level R.Row}
open Approximation
variable {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
  {a : Ramsey.Model Ω Y} {out : Point (Pair R.Row) → Ω}

def reward (a : Ramsey.Model Ω Y) (m : Ramsey.Mode) (n : ℕ) (ω : Ω) :=
  min ((n:ℝ) + 1) (Ramsey.payoff m.which (a.colour ω) (a.score m ω))

lemma reward_nn (a : Ramsey.Model Ω Y) (m : Ramsey.Mode) (n : ℕ) (ω : Ω) :
    0 ≤ reward a m n ω := by
  apply le_min (by positivity)
  unfold Ramsey.payoff
  split <;> positivity

lemma reward_meas (a : Ramsey.Model Ω Y) (m : Ramsey.Mode) (n : ℕ) :
    Measurable (reward a m n) := by
  have he : reward a m n = fun ω => (unmarked a m n ω).toReal := by
    funext ω
    exact (ENNReal.toReal_ofReal (reward_nn a m n ω)).symm
  rw [he]
  exact (unmarked_meas a m n).ennreal_toReal

lemma edgeHit_square (G : Bool → R.Scores) (m : Ramsey.Mode) (n : ℕ) :
    Square (draws R.rowWeights) (R.edgeHit G m (n+1)) := by
  apply square_bounded (L := n+1)
  apply Eventually.of_forall
  intro i w
  rw [edgeHit,hitScore,abs_of_nonneg]
  · exact min_le_left _ _
  apply le_min (by positivity)
  unfold Ramsey.payoff
  split <;> positivity

theorem Matches.hit (h : R.Matches G out a) (m : Ramsey.Mode) (n : ℕ) :
    Converges (draws R.rowWeights) (R.edgeHit G m (n+1)) (fun x => reward a m n (out x)) := by
  filter_upwards [h.colour,h.score m] with x hc hs
  have hf : Continuous (fun y => min ((n:ℝ)+1) (Ramsey.payoff m.which (a.colour (out x)) y)) := by
    unfold Ramsey.payoff
    split <;> fun_prop
  apply (hf.continuousAt.tendsto.comp hs).congr'
  filter_upwards [label_spec R.edgeColour x] with i hi
  change min _ (Ramsey.payoff _ (a.colour (out x)) _) =
    min _ (Ramsey.payoff _ (R.edgeColour i (x.val i)) _)
  rw [hi,hc]
  rfl

end Subthree.Run
