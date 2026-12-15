import Subthree.GrowthEntropyBudget

/-! Apply the entropy test on the sampled paths. The zero active gain covers tuples discarded in full. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


def activeGain (i : ℕ) (x : Outcome R i) (u : R.Row i) :=
  hit (d.Near i x) * d.histGain i x u

def stayed (i : ℕ) (x : Outcome R i) :=
  (d.σ i).mean fun u => d.W i x u * d.keep i x u

lemma stayed_mem (i : ℕ) (x : Outcome R i) : d.stayed i x ∈ Set.Icc (0:ℝ) (d.A i x) :=
  ⟨(d.σ i).mean_nonneg fun u => mul_nonneg (d.W_range i x u).1 (hit_mem _).1,
    (d.σ i).mean_mono fun u => mul_le_of_le_one_right (d.W_range i x u).1 (hit_mem _).2⟩

lemma active_cost {x : Outcome R i} (hk : 2 ≤ (rounds (R.pwr i):ℝ))
    (hc : R.clique d.j i (pick x)) :
    R.keptMass i * (R.rowWeights i).mean (d.activeGain i x) ≤ exp (d.histCost i x) := by
  unfold activeGain
  by_cases hx : d.Near i x
  · simp only [hit_one hx,one_mul]
    exact d.history hk hx hc
  simp only [hit_zero hx,zero_mul,Weights.mean_const,mul_zero]
  exact (exp_pos _).le

lemma hist_budget {x : Outcome R i} (hi : d.Ready i) (hn : 16 ≤ (R.pwr i:ℝ))
    (hk : 2 ≤ (rounds (R.pwr i):ℝ)) (hc : R.clique d.j i (pick x)) :
    (d.σ i).mean (fun u => d.W i x u * d.earned i x u) ≤ d.rowEntropy i x + 3 +
      d.stayed i x * (d.histCost i x + d.rowCost (R.pwr i)) := by
  apply Growth.entropy_budget (g := d.activeGain i x) (f := d.W i x) (z := d.net i x) (p := d.Retain i x)
    hi.restricted.1 (fun u => (d.W_range i x u).1)
    (fun u => mul_nonneg (hit_mem (d.Near i x)).1 (d.histGain_nn i x u)) (R.x i).half
    (d.active_cost hk hc)
  intro u hr hw
  rw [activeGain,hit_one hr.1,one_mul]
  exact d.net_exp hn hk hr hw


end DeletionWitness

end Subthree.Run
