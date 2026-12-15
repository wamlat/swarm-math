import Subthree.ExpansionUnsafe

/-! The deterministic cost on the joint exceptional event is absorbed by the tail estimate of Section 37. -/
noncomputable section
namespace Subthree
open Real Filter
open scoped Topology

namespace Rates
variable {f g : ℕ → ℝ} {a b : ℝ}

lemma Tiny.mul_rounds (hf : Tiny f) : Tiny (fun n => (rounds n:ℝ) * f n) := by
  apply hf.mul (B := 1)
  exact Eventually.of_forall fun n => by
    rw [abs_of_nonneg (Nat.cast_nonneg _),one_mul]
    linarith only [Real.add_one_le_exp (rounds n:ℝ)]

lemma Tiny.extreme (hf : Tiny f) (B : ℝ) :
    Tiny (fun n => Expansion.extreme (rounds n) B * f n) := by
  have he : Tiny (fun n => exp (B*rounds n)*f n) := hf.mul (B := B)
    (Eventually.of_forall fun n => (abs_of_pos (exp_pos _)).le)
  have hc := hf.const (1+B)
  convert ((he.add hf).add hc.mul_rounds).add ((hc.mul_rounds.const (1+B)).mul_rounds) using 1
  funext n
  unfold Expansion.extreme Expansion.coarse
  ring

lemma coarse_slow (B : ℝ) : Slow (fun n => Expansion.coarse (rounds n) 1 B) :=
  (((Slow.constant B).add (Slow.constant 1)).add
    (rounds_slow.mul (Slow.constant 1))).add
      (rounds_slow.mul ((Slow.constant 1).mul (rounds_slow.mul (Slow.constant 1))))


end Rates

end Subthree
