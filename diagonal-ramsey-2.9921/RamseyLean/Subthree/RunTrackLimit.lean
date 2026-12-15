import Subthree.RunSampleFull

/-! The series of local mark values converges to the specified jump at every leader in the prefix, almost surely. -/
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

lemma CountChoice.GraphJumps.on_track (h : C.GraphJumps J) (j : Bool) (l : ℕ) :
    ∀ᵐ x ∂pairLaw R.rowWeights, J.pathAt x l ≠ 0 →
      Tendsto (fun m => C.data.value m j (J.pathAt x l)) atTop (𝓝 (J.jumps j (J.pathAt x l))) := by
  let p (y : Prefix.Space) := Tendsto (fun m => C.data.value m j y) atTop (𝓝 (J.jumps j y))
  have hp : MeasurableSet {y | p y} :=
    event_convergence (f := fun m => C.data.value m j)
      (fun m => C.data.value_meas m j) (J.meas j)
  refine @JointSample.full _ _ _ d E Z (fun ω => J.paths.track l ω ≠ 0 → p (J.paths.track l ω)) ?_ ?_
  · have he : {ω | J.paths.track l ω ≠ 0 → p (J.paths.track l ω)} =
        J.paths.track l ⁻¹' ({0} ∪ {y | p y}) := by
      ext ω
      simp only [Set.mem_preimage,Set.mem_union,Set.mem_singleton_iff,Set.mem_ofPred_eq,ne_eq]
      tauto
    rw [he]
    exact (J.paths.track_meas l) ((measurableSet_singleton _).union hp)
  filter_upwards [h.limit] with u hu
  exact J.paths.each (hu j) l

theorem CountChoice.GraphJumps.tracks (h : C.GraphJumps J) (q : ℕ) (j : Bool) :
    ∀ᵐ x ∂pairLaw R.rowWeights, ∀ l < J.lengthAt q x,
      Tendsto (fun m => C.data.value m j (J.pathAt x l)) atTop (𝓝 (J.jumps j (J.pathAt x l))) := by
  filter_upwards [ae_all_iff.mpr (h.on_track j)] with x hx
  exact fun l hl => hx l (J.track_ne q x hl)

end Subthree.Run
