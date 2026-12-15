import Subthree.RunCappedDistance

/-! The capped reward, total mass, and scaled linear correction are tested on exactly the same choices. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra MeasureTheory
open scoped Topology ENNReal Classical
variable {j c : Bool} {F x y : ℝ}

inductive Reading where
  | hit
  | mass
  | linear
  deriving DecidableEq

instance : Fintype Reading :=
  ⟨{.hit,.mass,.linear},by intro p; cases p <;> simp⟩

def Reading.eval (j : Bool) (F : ℝ) (c : Bool) (x : ℝ) : Reading → ℝ
  | .hit => min F (Ramsey.payoff (some j) c x)
  | .mass => 1
  | .linear => F * x

lemma Reading.lip (hf : 1 ≤ F) (j c : Bool) (z : Reading) (x y : ℝ) :
    |z.eval j F c x - z.eval j F c y| ≤ F * |x-y| := by
  have hp := zero_lt_one.trans_le hf
  cases z with
  | hit =>
    simp only [eval,Ramsey.payoff]
    split
    · exact cap_lip hp x y
    simp only [sub_self,abs_zero]
    positivity
  | mass =>
    rw [eval,eval,sub_self,abs_zero]
    positivity
  | linear =>
    rw [eval,eval,← mul_sub,abs_mul,abs_of_pos hp]

end Subthree.Run
