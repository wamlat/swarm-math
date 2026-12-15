import Subthree.WitnessPivotLog

/-! Affine entropy comparison with the deleted graph price, retaining the full strict gap. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


def logPrice := log (R.deletedPrice d.j d.t)

def benchmark (i : ℕ) := d.rowRate i + d.barM i * d.logPrice

lemma price_line (i : ℕ) :
    d.barM i - d.massLogMean i ≤
      R.deletedPrice d.j d.t / d.F - (d.logPrice - log d.F)*d.barM i := by
  have hp := R.deletedPrice_pos d.j d.t
  have hx (u) := Ent.xlog_line (d.mass_range i u).1
    (log (R.deletedPrice d.j d.t / d.F))
  have ht := (d.σ i).mean_mono hx
  rw [Weights.mean_sub,Weights.mean_sub,Weights.mean_const,Weights.mean_scale,
    Real.exp_log (div_pos hp d.F_pos),Real.log_div hp.ne' d.F_pos.ne'] at ht
  exact ht

theorem gain_lower (hi : d.Ready i) : d.benchmark i + 2*d.ξ ≤ d.gainTotal i := by
  unfold benchmark rowRate
  linarith only [d.price_line i,d.pivot_log i,d.score_mean_le hi]

lemma benchmark_lower (i : ℕ) : -(1+|d.logPrice|) ≤ d.benchmark i := by
  have h : -1 ≤ (d.ρ i).mean (d.logTest i) := by
    rw [← (d.ρ i).mean_const (-1)]
    apply (d.ρ i).mean_mono
    intro v
    rw [← (d.σ i).mean_const (-1)]
    exact (d.σ i).mean_mono fun u => (abs_le.mp (xlog_unit (d.K_range i u v))).1
  have ht := mul_le_of_le_one_left (abs_nonneg d.logPrice) (d.barM_mem i).2
  have hs := mul_le_mul_of_nonneg_left (neg_le_abs d.logPrice) (d.barM_mem i).1
  unfold benchmark rowRate
  linarith only [h,ht,hs,d.massLog_nonpos i]


end DeletionWitness

end Subthree.Run
