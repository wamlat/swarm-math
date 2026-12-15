import Subthree.WitnessJointDeviation

/-! The joint error estimate absorbs the squared exponential cost on the very rare exceptions. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


def waveLoss (l : Bool) (n : ℕ) :=
  d.smallProduct n ^ 2 + eps n ^ 30 +
    (exp 1+1)^2 * (eps n ^ 45 + 2*eps n ^ 30) +
    d.largeProduct n ^ 2 * (2*d.upperError l n)

lemma large_decay {f : ℕ → ℝ} (ht : Tiny f) :
    Tiny (fun n => d.largeProduct n * f n) := by
  have he : Tiny (fun n => exp (d.blockLimit * rounds n)*f n) :=
    ht.mul (B := d.blockLimit) (Eventually.of_forall fun n => (abs_of_pos (exp_pos _)).le)
  simp only [largeProduct,add_mul,one_mul]
  exact he.add ht

lemma wave_decay (l : Bool) : Rapid (d.waveLoss l) := by
  have hs : Rapid (fun n => d.smallProduct n ^ 2) := by
    have hh := (d.radius_degree.right (Slow.constant (exp 1))).left rounds_slow
    simp only [smallProduct,pow_two]
    exact (hh.mul hh).rapid (by norm_num)
  have h₃ := (eps_degree 30).rapid (by norm_num)
  have h₄ := (eps_degree 45).rapid (by norm_num)
  have hx : Rapid (fun n => d.largeProduct n ^ 2 * (2*d.upperError l n)) := by
    simp only [pow_two,mul_assoc]
    exact (d.large_decay (d.large_decay ((d.upper_tiny l).const 2))).rapid
  exact ((hs.add h₃).add ((h₄.add (h₃.const 2)).const _)).add hx


end DeletionWitness

end Subthree.Run
