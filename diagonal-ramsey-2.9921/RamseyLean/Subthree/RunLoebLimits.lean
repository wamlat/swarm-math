import Subthree.RunLoebHit

/-! Unmasked hit and mass limits for the actual Ramsey frame and any matched joint outcome. -/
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
variable {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
  {a : Ramsey.Model Ω Y} {out : Point (Pair R.Row) → Ω}
variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem Matches.batch (h : R.Matches G out a) (hp : Monotone p) (m : Ramsey.Mode) :
    R.BatchLimits G (codes hp) (typesLaw R.rowWeights p) (Loeb.kernel R.rowWeights p out) a m := by
  intro k A hA
  change A ∈ sets p at hA
  obtain ⟨⟨l,S⟩,rfl⟩ := hA
  have ht := h.hit m k
  have hb := edgeHit_square G m k
  refine ⟨_,_,Fintype.card S,taggedBatch G m (p l) S,
    conditional_nn h.meas (reward_meas a m k) (reward_nn a m k)
      (ht.integrable hb.first.choose_spec) (region_meas S),region_mass R.rowWeights S,?_,?_,?_⟩
  · exact Eventually.of_forall fun _ => ⟨le_rfl,fun _ => rfl⟩
  · exact (region_converges R.rowWeights S ht hb).congr'
      (Eventually.of_forall fun i => (taggedBatch_hit G m _ S _ i).symm)
  · exact (prob_lim (draws R.rowWeights) (region (p l) S)).congr'
      (Eventually.of_forall fun i => (taggedBatch_mass G m _ S i).symm)

theorem Matches.unmasked (h : R.Matches G out a) (hp : Monotone p) :
    R.UnmaskedLimits G (codes hp) (typesLaw R.rowWeights p) (Loeb.kernel R.rowWeights p out) a :=
  ⟨h.batch hp _,fun _ _ => ⟨h.batch hp _,h.batch hp _⟩⟩

end Subthree.Run
