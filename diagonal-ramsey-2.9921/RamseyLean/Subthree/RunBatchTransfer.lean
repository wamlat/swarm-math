import Subthree.RunUnionAverage

/-! Polynomial rectangle batches may be chosen separately at each tolerance, simultaneously for all readings. -/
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
variable {C : CountChoice R E} {J : JumpData d E Z}
variable {q k : ℕ} {j : Bool} {M t : ℝ} {B : Set (Fin k → Prefix.Space)}
variable {A : Set (Point (Pair R.Row))}
variable {r : ℕ} {h : q ≤ r} {T : Set (Fin k → Mark r)} {z : Reading}

def Represents (R : Run P) (G : Bool → R.Scores) (j : Bool) (t M : ℝ)
    (H : Event (Pair R.Row)) (X : R.AllReadings) :=
  ∃ (a : ℕ) (L : ℝ), ∀ᶠ i in U,
    ∃ D : Ramsey.Batch (R.graph G i), R.Fits G j t L a i D ∧
      ∀ z : Reading, D.total (z.box j M) = R.averageOn H X i z

theorem Achieves.of_stages {H : Event (Pair R.Row)} {X : R.AllReadings}
    {Y : Reading → ℝ} {V : ℕ → R.AllReadings}
    (hh : ∀ z, Tendsto (fun i => R.averageOn H X i z) U (𝓝 (Y z)))
    (hs : ∀ a, R.Represents G j t M H (V a))
    (hc : ∀ ε : ℝ, 0 < ε → ∀ᶠ a in atTop, ∀ᶠ i in U, ∀ z,
      |R.averageOn H (V a) i z - R.averageOn H X i z| ≤ ε) :
    R.Achieves G j t M Y := by
  intro ε he
  obtain ⟨a,ha⟩ := (hc _ (half_pos he)).exists
  obtain ⟨b,L,hb⟩ := hs a
  refine ⟨b,L,?_⟩
  filter_upwards [ha,hb,eventually_all.mpr fun z =>
    Metric.tendsto_nhds.mp (hh z) _ (half_pos he)] with i hi hj hu
  obtain ⟨D,hd,hz⟩ := hj
  refine ⟨D,hd,fun z => ?_⟩
  rw [hz]
  have hl := hu z
  rw [Real.dist_eq] at hl
  exact (abs_sub_le _ _ _).trans ((add_le_add (hi z) hl.le).trans_eq (add_halves _))

end Subthree.Run
