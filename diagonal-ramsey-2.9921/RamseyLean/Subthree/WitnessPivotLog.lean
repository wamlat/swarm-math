import Subthree.WitnessCombinedGain

/-! The capped pivot pays its own logarithmic cost, including the cap and the zero case. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


lemma pivot_log_point (i : ℕ) (u v : R.Row i) :
    Ent.xlog (d.K i u v) + d.K i u v * log d.F ≤ d.K i u v * d.score i u v := by
  rcases (d.K_range i u v).1.eq_or_lt with h|h
  · simp [← h,Ent.xlog_zero]
  have h₁ : d.K i u v ≤ exp (d.score i u v) / d.F := by
    unfold K maskedPivot score
    split
    · exact min_le_right _ _
    · exact (div_pos (exp_pos _) d.F_pos).le
  have h₂ := Real.log_le_log h h₁
  rw [Real.log_div (exp_pos _).ne' d.F_pos.ne',Real.log_exp] at h₂
  unfold Ent.xlog
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mp h₂) h.le

lemma pivot_log (i : ℕ) :
    (d.ρ i).mean (d.logTest i) + d.barM i * log d.F - d.scoreMean i ≤ d.gainTotal i := by
  unfold logTest edgeLog barM mass scoreMean
  rw [d.gain_total,(d.ρ i).mean_comm (d.σ i),← Weights.mean_right,
    ← Weights.mean_add,← Weights.mean_sub]
  apply (d.σ i).mean_mono
  intro u
  rw [← Weights.mean_right,← Weights.mean_add,← Weights.mean_sub]
  apply (d.ρ i).mean_mono
  intro v
  rw [sub_mul,one_mul]
  gcongr
  exact d.pivot_log_point i u v


end DeletionWitness

end Subthree.Run
