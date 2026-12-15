import Subthree.WitnessColumnEntropy

/-! Exact entropy identity on every supported row. A zero product contributes zero throughout. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


lemma row_log_point (hi : d.Ready i) (x : Outcome R i) (u : R.Row i)
    (hu : 0 < (d.σ i).mass u) :
    Ent.xlog (d.W i x u) =
      (∑ r, d.W i x u * log (d.K i u (pick x r))) -
        ((rounds (R.pwr i):ℝ)-1) * (d.W i x u * log (d.mass i u)) := by
  by_cases hz : d.W i x u = 0
  · simp [hz,Ent.xlog_zero]
  have hx := hz
  rw [W,goodMass] at hx
  have hg : d.Good i x.1 u := by
    by_contra h
    rw [hit_zero h,zero_mul,zero_mul] at hx
    exact hx rfl
  have hm := (d.pos.trans_le (d.high hi u hu)).ne'
  have hw := prod_ne_zero_iff.mp (right_ne_zero_of_mul hx)
  have he (r : Round R i) : log (d.K i u (pick x r)) =
      log (d.mass i u) + log (d.w i (pick x r) u) := by
    rw [← d.mass_w hi _ u hu,Real.log_mul hm (hw _ (mem_univ r))]
  have hl : log (d.W i x u) = log (d.mass i u) + ∑ r, log (d.w i (pick x r) u) := by
    rw [W,goodMass,hit_one hg,one_mul,Real.log_mul hm (right_ne_zero_of_mul hx),Real.log_prod hw]
  simp only [Ent.xlog,hl,he,← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,
    Fintype.card_fin]
  ring


end DeletionWitness

end Subthree.Run
