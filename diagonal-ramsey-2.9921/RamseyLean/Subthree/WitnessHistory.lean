import Subthree.WitnessCommonSupport

/-! Apply the graph history inequality to the actual sampled clique and column products in both colors. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


def histRate (P : Plan s) (j : Bool) := if j then P.a/s.w else P.c/s.w

def histGain (i : ℕ) (x : Outcome R i) (u : R.Row i) :=
  R.remaining d.j i (pick x) u *
    ((R.x i).gain true (d.column i true x) u * (R.x i).gain false (d.column i false x) u)

def columnCharge (i : ℕ) (l : Bool) (x : Outcome R i) :=
  Pivot.logCost (R.columnWeights l i) (R.exponentR l i) (R.exponentX l i) (d.column i l x)

def histCost (i : ℕ) (x : Outcome R i) :=
  d.columnCharge i true x + d.columnCharge i false x - rounds (R.pwr i) * histRate P d.j

lemma histGain_nn (i : ℕ) (x : Outcome R i) (u : R.Row i) : 0 ≤ d.histGain i x u :=
  mul_nonneg (survives_mem _ _ _ _).1 (mul_nonneg (Pivot.bump_nn _ _) (Pivot.bump_nn _ _))

theorem history {x : Outcome R i} (hk : 2 ≤ (rounds (R.pwr i):ℝ)) (hx : d.Near i x)
    (hc : R.clique d.j i (pick x)) :
    R.keptMass i * (R.rowWeights i).mean (d.histGain i x) ≤ exp (d.histCost i x) := by
  have ha := fun y => (d.column_range i true x y).1
  have hb := fun y => (d.column_range i false x y).1
  have hz := d.near_pos hk hx true
  have hm := d.near_pos hk hx false
  have hf := d.column_miss i x
  unfold histGain histCost
  generalize d.j = j at hc hf ⊢
  cases j
  · have hh := (R.x i).history_budget ha hb hz hm (blue_walk hc)
      (revise_allowed (R.x i).witness.top.left _ _)
      (revise_neighbors (R.x i).witness.top.right _ _ hf)
    have he : Scale.historyPrice P 0 (rounds (R.pwr i)) =
        rounds (R.pwr i)*histRate P false := by
      simp only [Scale.historyPrice,Nat.cast_zero,mul_zero,zero_add,histRate,Bool.false_eq_true,↓reduceIte]
      ring
    simp only [he,fun w => survives_blue ((R.x i).in_domains w) (R.x i).C (R.vertices i (pick x))] at hh
    exact hh
  · have hh := (R.x i).history_budget ha hb hz hm (red_walk hc)
      (revise_neighbors (R.x i).witness.top.left _ _ hf)
      (revise_allowed (R.x i).witness.top.right _ _)
    have he : Scale.historyPrice P (rounds (R.pwr i)) 0 =
        rounds (R.pwr i)*histRate P true := by
      simp only [Scale.historyPrice,Nat.cast_zero,mul_zero,add_zero,histRate,↓reduceIte]
      ring
    simp only [he,fun w => survives_red ((R.x i).in_domains w) (R.x i).C (R.vertices i (pick x))] at hh
    exact hh


end DeletionWitness

end Subthree.Run
