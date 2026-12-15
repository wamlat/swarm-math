import Subthree.WickMixture

/-! Section 25. Both Gram remainders have bounded normal scale mixtures as their limiting laws. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} {R : Run P}

variable {E F Z : Projector R.Row}

open Residual Residual.Flat
open scoped Classical
namespace ThreePieces
variable (h : R.ThreePieces E F Z)
include h


open Cells Wick MeasureTheory

theorem normal_mixtures (P₀ : Level R.Row) :
    ∃ p : ℕ → Level R.Row, (∀ l, (p l).Finer P₀) ∧
      ∀ j, Gaussian (h.regime j).moments p ∧
        ∃ β : ProbabilityMeasure (Wick.Interval (R.cellRadius j)),
          Mixing R.rowWeights (R.pieceVectors Z j) β ∧
          Tendsto (fun l => varianceLaw (h := (h.regime j).moments)
            (R.cell_uniform j Z) (p l)) U (𝓝 β) ∧
          Tendsto (entryLaw R.rowWeights (R.pieceVectors Z j)) U (𝓝 (normalMix β)) := by
  obtain ⟨p,hp,hg⟩ := h.gaussian_partitions P₀
  exact ⟨p,hp,fun j => ⟨hg j,(hg j).mixture (h.regime j).diffuse (R.cell_uniform j Z)⟩⟩

theorem normal_limit (j : Bool) {ν : ProbabilityMeasure ℝ}
    (ht : Tendsto (entryLaw R.rowWeights (R.pieceVectors Z j)) atTop (𝓝 ν)) :
    ∃ β : ProbabilityMeasure (Wick.Interval (R.cellRadius j)), ν = normalMix β := by
  let P₀ : Level R.Row := { Label := Unit, tag := fun _ _ => () }
  obtain ⟨p,_,hg⟩ := h.gaussian_partitions P₀
  exact (hg j).identify (h.regime j).diffuse (R.cell_uniform j Z) ht


end ThreePieces

end Subthree.Run
