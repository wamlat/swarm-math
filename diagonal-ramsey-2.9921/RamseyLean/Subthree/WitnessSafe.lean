import Subthree.WitnessUpperParts

/-! Control both parts of the bias jointly over the clique, the row and the column. The probability budget is uniform in the selected law. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


def Safe (i : ℕ) (l : Bool) (v : Path R i) (u : R.Row i) (y : R.Col i) :=
  (∀ r, d.portion i l (d.K i u) r v y ≤ eps (R.pwr i)^2) ∧
  (∀ r, d.portion i l (fun x => 1-d.K i u x) r v y ≤ eps (R.pwr i)^2)

lemma hit_pair (p q : Prop) :
    hit (¬(p ∧ q)) ≤ hit (¬p) + hit (¬q) := by
  by_cases hp : p
  · rw [and_iff_right hp]
    exact le_add_of_nonneg_left (hit_mem _).1
  rw [hit_one hp]
  exact (hit_mem _).2.trans (le_add_of_nonneg_right (hit_mem _).1)

def jointRisk (i : ℕ) (l : Bool) (law : Weights (Path R i)) :=
  law.mean fun v => (d.σ i).mean fun u => (R.columnWeights l i).mean fun y =>
    hit (¬ d.Safe i l v u y)

theorem safe_blocks (l : Bool) : ∀ᶠ i in U, ∀ law, d.Ensemble i law →
    d.jointRisk i l law ≤ 2*d.upperError l (R.pwr i) := by
  filter_upwards [d.upper_parts l] with i ht law hl
  rw [jointRisk,law.mean_comm (d.σ i),two_mul]
  apply (d.σ i).mean_le
  intro u
  have h₁ := ht _ hl _ (d.K_range i u)
  have h₂ := ht _ hl (fun x => 1-d.K i u x) (fun x =>
    ⟨sub_nonneg.mpr (d.K_range i u x).2,sub_le_self _ (d.K_range i u x).1⟩)
  apply le_trans _ (add_le_add h₁ h₂)
  rw [risk,risk,← Weights.mean_add]
  apply law.mean_mono
  intro v
  rw [← Weights.mean_add]
  exact (R.columnWeights l i).mean_mono fun _ => hit_pair _ _


end DeletionWitness

end Subthree.Run
