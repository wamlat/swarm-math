import Subthree.WitnessMarkedLog

/-! Uniform row entropy comparison for every pivot of the shorter clique. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


lemma blockLog_bound (i : ℕ) (r : Round R i) (v : Path R i) (u : R.Row i) :
    |d.blockLog i r v u| ≤ 1 :=
  (Pivot.mean_abs _ _).trans ((slots R i).mean_le fun _ => xlog_unit (d.K_range i u _))

lemma rowLog_identity (hi : d.Ready i) (law : Weights (Path R i)) (r : Round R i) :
    (experiment law).mean (d.rowLog i r) =
      law.mean fun v => (d.σ i).mean fun u =>
        d.rowProduct i v (univ.erase r) u * d.blockLog i r v u := by
  rw [experiment,joint_mean]
  apply Ent.eq_mean
  intro v _
  unfold rowLog
  rw [(choices R i).mean_comm (d.σ i)]
  exact Ent.eq_mean _ fun u hu => d.conditional_log hi v u hu r

def entropyError (n : ℕ) := d.rowLoss n + d.logError n

lemma entropy_decay : Rapid d.entropyError := d.rowLoss_decay.add d.log_decay

theorem rowLog_mean :
    ∀ᶠ i in U, ∀ law, d.Ensemble i law → ∀ r : Round R i,
      |(experiment law).mean (d.rowLog i r) - (d.ρ i).mean (d.logTest i)| ≤
        d.entropyError (R.pwr i) := by
  filter_upwards [d.ready,d.shift_rows] with i hi ht law hl r
  rw [d.rowLog_identity hi]
  have he := ht law hl (univ.erase r) (d.blockLog i r) 1 zero_le_one (d.blockLog_bound i r)
  have hx (v : Path R i) : (d.σ i).mean (d.blockLog i r v) =
      Sampling.block (slots R i) r v (d.logTest i) :=
    (d.σ i).mean_comm (slots R i) (fun u b => edgeLog (d.K i) (v (index r b)) u)
  simp_rw [hx,mul_one] at he
  exact (abs_sub_le _ _ _).trans (add_le_add he (d.compare_log hi hl r))


end DeletionWitness

end Subthree.Run
