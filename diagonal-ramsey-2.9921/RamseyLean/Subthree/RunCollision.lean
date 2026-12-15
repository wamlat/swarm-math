import Subthree.LossCollisionLimit

/-! At every fixed deletion threshold the maximum scaled intersection over separated matches vanishes in mean. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} {R : Run P}
open MeasureTheory Cells Loeb
open Tensor.Rooted
open scoped ENNReal Classical
attribute [local instance] row_exists
variable {G : Bool → R.Scores} {m : Ramsey.Mode} {i n : ℕ} {M : ℝ}
  {p : ℕ → Level R.Row} {L : Level R.Row}
open Approximation
variable {E F Z : Projector R.Row}
open ProbabilityTheory Compare
variable {d : JointSample R}
open Frob.Prefix
variable {D : Series R.rowWeights R.pwr} {V : Paths d.Ω}
open Labels
variable {A : ℕ → Type} [∀ i, Fintype (A i)] {T S : Lists R.Row A R.pwr}
  {b : Bool → Prefix.Space → ℝ} {j : Bool}
variable {a b : ∀ i, A i → Finset (R.Col i)}
  {K : ∀ i, A i → R.Row i → R.Row i → ℝ}
variable {X Y : ℕ → R.Positions A} {H : R.Positions A}
variable {B : Prefix.Input R.rowWeights R.pwr} {q t : ℕ}

def commonLoss (R : Run P) (T S : Lists R.Row A R.pwr) (j : Bool) (k i : ℕ) :=
  maxShared (R.columnWeights j i) (T.f i) (S.f i) (R.highSets S j k i) (R.pwr i)
    (T.distinctGroups S i)

lemma common_nn (R : Run P) (T S : Lists R.Row A R.pwr) (j : Bool) (k i : ℕ)
    (w : Pair R.Row i) : 0 ≤ R.commonLoss T S j k i w :=
  collision_nn _ _ _ _ _

theorem common_zero (h : T.μ = R.rowWeights) (g : S.μ = R.rowWeights)
    (j : Bool) (k : ℕ) :
    Tendsto (fun i => (draws R.rowWeights i).mean (R.commonLoss T S j k i)) U (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨t,ht,hc⟩ := collision_cost_limit S.k (Weighted.cost (s.price j) R.δ R.c)
    T.C S.C (Signs.graphCost (s.price j) R.δ R.c) (Ultra.allowance k) he
  filter_upwards [R.pwr_limit.eventually hc,T.valid,S.valid,R.matrix_input j] with i hi hu hv hx
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (Weights.mean_nonneg _ (R.common_nn T S j k i))]
  rw [h] at hu
  rw [g] at hv
  apply lt_of_le_of_lt _ hi
  unfold commonLoss Lists.distinctGroups Lists.larger
  rw [h]
  exact collision_cost (transfer_input hx) (Signs.projections hx le_rfl).2 hu hv
    (Ultra.allowance_pos _) ht

end Subthree.Run
