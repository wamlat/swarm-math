import Subthree.WitnessCross

/-! Compute the change of square as one pivot average. Its cost decays after any fixed logarithmic rescaling. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}


lemma cross_eq (hi : d.Ready i) (l : Bool) (g : R.Col i → ℝ) (u : R.Row i)
    (hu : 0 < (d.σ i).mass u) (y : R.Col i) (x : ℝ) :
    g y * (d.mass i u * (x * d.gain i l u y ^ 2)) -
      g y * (d.mass i u * (x * d.fluct i l u y ^ 2)) =
    (d.ρ i).mean (fun v => d.crossRow i v u * (x * d.crossCol i l g v y)) := by
  rw [d.fluct_eq hi l u hu]
  trans g y * x * d.base i l y * (2*d.kept i l u y - d.mass i u * d.base i l y)
  · rw [d.kept_gain hi l u hu]
    ring
  rw [kept,Bulk.part,base,Features.expect,← Weights.mean_scale _ 2,
    ← Weights.mean_scale _ (d.mass i u),← Weights.mean_sub,← Weights.mean_scale]
  exact Ent.eq_mean _ fun v _ => by unfold crossRow crossCol base Features.expect; ring

def correction (l : Bool) (n : ℕ) :=
  2*d.price l n * (eps n ^ 4 * (1+1/R.c))

lemma correction_decay (l : Bool) : Rapid (d.correction l) := by
  unfold correction
  simp only [← mul_assoc]
  exact (eps_rapid ((Slow.constant 2).mul (d.price_slow l)) (by decide : 0 < 4)).right _

lemma change_score (hi : d.Ready i) {g : R.Col i → ℝ} (hg : d.Supported i l g)
    (h : ∀ y, g y ∈ Set.Icc (0:ℝ) 1) :
    -d.correction l (R.pwr i) ≤ Bulk.score (d.σ i) (R.columnWeights l i)
        ((R.x i).entries l) (d.mass i) g (d.gain i l) -
      Bulk.score (d.σ i) (R.columnWeights l i)
        ((R.x i).entries l) (d.mass i) g (d.fluct i l) := by
  rw [Bulk.score_diff]
  have hc := R.hc
  exact Bulk.separate_sum (d.control hi l).2 (by norm_num) (by positivity)
    (d.cross_row i) (d.cross_col hg h) fun u hu y => d.cross_eq hi l g u hu y _


end DeletionWitness

end Subthree.Run
