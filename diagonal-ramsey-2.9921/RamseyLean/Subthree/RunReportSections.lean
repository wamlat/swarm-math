import Subthree.PathSimultaneousSections

/-! Every measurable mark selection can be approximated in all three reported integrals by the same sequence of finite sections. -/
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

lemma Achieves.of_tendsto {Y : Reading → ℝ} {X : ℕ → Reading → ℝ}
    (h : ∀ n, R.Achieves G j t M (X n))
    (ht : ∀ z, Tendsto (fun n => X n z) atTop (𝓝 (Y z))) :
    R.Achieves G j t M Y := by
  apply Achieves.closed
  intro ε he
  obtain ⟨n,hn⟩ := (eventually_all.mpr fun z =>
    Metric.tendsto_nhds.mp (ht z) ε he).exists
  exact ⟨X n,h n,fun z => by rw [← Real.dist_eq]; exact (hn z).le⟩

theorem CountChoice.GraphJumps.sections (h : C.GraphJumps J)
    (j : Bool) (ht : t ∈ Set.Icc (0:ℝ) 1) (hm : 1 ≤ M) (q m : ℕ) (hb : MeasurableSet B)
    (ha : ∀ T ∈ Prefix.sections (Fin k) q,
      R.Achieves (R.regularScore E) j t M (C.report J j t M q m A T)) :
    R.Achieves (R.regularScore E) j t M (C.report J j t M q m A B) := by
  obtain ⟨T,hT,he⟩ := J.paths.sections_marked q hb (d.sample_meas E Z)
  apply Achieves.of_tendsto (fun n => ha _ (hT n))
  intro z
  apply tendsto_integral_of_dominated_convergence
    (fun x => bulk k (J.lengthAt q x) M (C.shiftCap j q k m) (J.baseScore j t x))
    (fun n => (h.totals_int j ht hm q m (section_meas (hT n)) z).integrableOn.aestronglyMeasurable)
    (h.bulk_int j t M (C.shiftCap j q k m) q k).integrableOn
  · exact fun n => Eventually.of_forall fun x =>
      (Real.norm_eq_abs _).trans_le (C.totals_bound J j ht hm q m (T n) z x)
  filter_upwards [ae_restrict_of_ae he] with x hx
  apply tendsto_const_nhds.congr'
  filter_upwards [hx] with n hn
  simp only [totals,JumpData.records,hn]

end Subthree.Run
