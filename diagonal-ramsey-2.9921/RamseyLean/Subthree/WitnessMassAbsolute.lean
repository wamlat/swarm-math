import Subthree.GrowthAbsolute

/-! Under the row weight both column masses approach one in mean absolute deviation, uniformly over the clique law. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


lemma tiny_envelope {f : ℕ → ℝ} (h : Tiny f) : Tiny (fun n => d.envelope n * f n) :=
  h.mul (B := d.width) (Eventually.of_forall fun _ => (abs_of_pos (exp_pos _)).le)

lemma tiny_sq {f : ℕ → ℝ} (h : Tiny f) : Tiny (fun n => d.envelope n ^ 2 * f n) := by
  simp only [pow_two,mul_assoc]
  exact d.tiny_envelope (d.tiny_envelope h)

def absLoss (l : Bool) (n : ℕ) :=
  d.rowLoss n + d.massError l n + 4*d.rise l n + 2*(d.envelope n ^ 2 * growthRisk n)

lemma absLoss_decay (l : Bool) : Rapid (d.absLoss l) :=
  ((d.rowLoss_decay.add (d.massError_decay l)).add ((d.rise_rapid l).const 4)).add
    ((d.tiny_sq growth_tiny).rapid.const 2)

lemma A_le : ∀ᶠ i in U, ∀ law, d.Ensemble i law → (experiment law).mean (d.A i) ≤ 2 := by
  filter_upwards [d.mass_A,
    (d.rowLoss_decay.zero.comp R.pwr_limit).eventually (ge_mem_nhds zero_lt_one)]
    with i ht he law hl
  change d.rowLoss (R.pwr i) ≤ 1 at he
  linarith only [(abs_le.mp (ht law hl)).2,he,(d.barM_mem i).2]

theorem mass_absolute (l : Bool) :
    ∀ᶠ i in U, ∀ law, d.Ensemble i law →
      (experiment law).mean (fun x => d.A i x * |d.Z i l x-1|) ≤ d.absLoss l (R.pwr i) := by
  filter_upwards [d.A_le,d.rise_bounds l,d.mass_A,d.mass_AZ l,d.Z_tail l]
    with i hm hr ha hz ht law hl
  exact Growth.abs_mass_mean (z := d.Z i l) (d.A_range i) (fun x => (d.Z_range i l x).2)
    hr.1 (ha law hl) (hz law hl) (hm law hl) (ht law hl)


end DeletionWitness

end Subthree.Run
