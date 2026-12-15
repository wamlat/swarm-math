import Subthree.RunLimitLift

/-! From regular tilts, stage approximations and the limiting distributions to the represented lift needed by the verified numerical argument. -/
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
variable {T : R.Scores} {b c M : ℝ}
  {A : R.Factor true} {B : R.Factor false}
  {v : ∀ i, R.Tuple k i} {K : R.Scores}
  {σ : ∀ i, Weights (R.Tuple k i)} {D t : ℝ}
open Averaging
variable {H : ∀ k i, R.Tuple k i → Prop}

variable {q : Option Bool} {m : Ramsey.Mode} {G : Bool → R.Scores}

open Approximation
variable {L : Filter ℕ}

open MeasureTheory Compare
open scoped ENNReal

variable (d : R.LimitData G) {φ : ℕ → ℕ}


theorem LimitData.represented (hφ : StrictMono φ)
    (hg : Tendsto (fun i => (d.gram (φ i)).pair) atTop (𝓝 (∫ u, d.z u ∂d.ρ)))
    (hi : Ramsey.Inputs (R.graph G ∘ φ) d.C d.ρ d.p d.a d.Λ d.w d.W) :
    (d.lift hφ).Represented := by
  exact ⟨⟨⟨d.calibrated hφ,hi,d.integrable,hg,d.spectra.and d.association⟩,
    d.with_noise hφ⟩,fun _ hu => hu.1⟩

include d in
theorem LimitData.realize (ht : R.Tilts G) :
    ∃ L : Lift R, L.Represented ∧ Numeric.Uses L Regular.cost := by
  obtain ⟨φ,hφ,hg,hi⟩ := d.plain.inputs d.prices ht d.marked d.measurable
    d.probability d.gram d.covariance
  exact ⟨d.lift hφ,d.represented hφ hg hi,d.uses hφ⟩

def HasLimit (R : Run P) :=
  ∃ G : Bool → R.Scores, R.Tilts G ∧ Nonempty (R.LimitData G)

theorem HasLimit.lift (h : R.HasLimit) :
    ∃ L : Lift R, L.Represented ∧ Numeric.Uses L Regular.cost := by
  obtain ⟨G,ht,⟨d⟩⟩ := h
  exact d.realize ht

end Subthree.Run
