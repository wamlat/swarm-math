import Subthree.RunPivotPayment

/-! A finite payment on the support of a tuple law controls every bounded test below the surviving exponential. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} (R : Run P)
open Residual Residual.Pivot Tensor
open _root_.Matrix
variable {R} {j : Bool} {S : R.Scores}
open Observe Cells
variable {k : ℕ}
variable {T : R.Scores} {b c d M : ℝ}
  {A : R.Factor true} {B : R.Factor false}
  {v : ∀ i, R.Tuple k i} {G J : ∀ i, R.Tuple k i → R.Row i → ℝ}
  {σ : ∀ i, Weights (R.Tuple k i)} {D t : ℝ}

set_option maxHeartbeats 600000 in
theorem covered_tuples
    (ha : A.Matches S) (hb : B.Matches T) (hc : A.Affords b) (hd : B.Affords c)
    (hs : ∀ᶠ i in U, Ent.Density (σ i) (R.sample k i) D)
    (hj : ∀ i v w, 0 ≤ J i v w ∧ J i v w ≤ 1)
    (hg : ∀ᶠ i in U, ∀ v w, G i v w ≤ M)
    (hk : ∀ᶠ i in U, ∀ v w, G i v w ≤ J i v w *
      exp (R.totalScore S i v w + R.totalScore T i v w))
    (hp : ∀ᶠ i in U, ∀ v, 0 < (σ i).mass v → 0 < A.mass i v → 0 < B.mass i v →
      Paid A B t i v (J i v)) :
    AtMost (fun i => (σ i).mean fun v => (R.rowWeights i).mean (G i v)) (tuplePrice s b c t ^ k) := by
  have hh := (Typical.support σ).and ((Factor.success_dominated ha hc hs).and
    (Factor.success_dominated hb hd hs))
  let q := fun i (v : R.Tuple k i) => R.scoreEnergy S i v + R.scoreEnergy T i v
  have hq : Bounded fun i => (σ i).mean (q i) := by
    simp only [q,Weights.mean_add]
    exact (ha.dominated hs).add (hb.dominated hs)
  have hm : ∀ᶠ i in U, ∀ v, (R.rowWeights i).mean (G i v) ≤ M :=
    hg.mono fun i hi v => (R.rowWeights i).mean_le (hi v)
  apply hh.bound (q := q) (fun i v => add_nonneg (R.scoreEnergy_nn S i v)
    (R.scoreEnergy_nn T i v)) hq hm
  intro v hv hq'
  obtain ⟨hv,ha',hb'⟩ := hv
  have hx : Bounded fun i => R.scoreEnergy S i (v i) :=
    hq'.mono (.of_forall fun i => (abs_of_nonneg (R.scoreEnergy_nn S i (v i))).le.trans
      (le_add_of_nonneg_right (R.scoreEnergy_nn T i (v i))))
  have hy : Bounded fun i => R.scoreEnergy T i (v i) :=
    hq'.mono (.of_forall fun i => (abs_of_nonneg (R.scoreEnergy_nn T i (v i))).le.trans
      (le_add_of_nonneg_left (R.scoreEnergy_nn S i (v i))))
  apply covered_rows ha' hb' hx hy (fun i => hj i (v i)) (hg.mono fun i hi => hi (v i))
    (hk.mono fun i hi => hi (v i))
  apply paid_bound ha' hb'
  filter_upwards [hp,hv,ha'.mass.eventually (lt_mem_nhds zero_lt_one),
    hb'.mass.eventually (lt_mem_nhds zero_lt_one)] with i hi hw h₁ h₂
  exact hi (v i) hw h₁ h₂

end Subthree.Run
