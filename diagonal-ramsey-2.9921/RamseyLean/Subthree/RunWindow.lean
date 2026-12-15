import Subthree.UniformSlice

/-! The intermediate spectral bound applies at once to all projected pieces in a graph sequence. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} (R : Run P)
open Residual Residual.Band
open scoped Classical
variable (j : Bool)

theorem piece_window {ρ : ℝ} (hp : 0 < ρ) :
    ∃ t δ : ℝ, 1 ≤ t ∧ 0 < δ ∧ ∀ᶠ i in U, ∀ E : Projector R.Row,
      (slice (R.rowWeights i) (R.pieceVectors E j i) (R.pwr i) t δ).mass < ρ := by
  obtain ⟨n₀,t,δ,_,ht,hd,hu⟩ := uniform_slice (s.price j) R.δ R.c hp
  refine ⟨t,δ,ht,hd,?_⟩
  have hh : Tendsto (fun i => (R.pwr i:ℝ)) U atTop :=
    tendsto_natCast_atTop_atTop.comp R.pwr_limit
  filter_upwards [R.matrix_input j,hh.eventually (eventually_ge_atTop n₀)] with i hi hn
  exact fun E => hu hi hn _ (R.piece_order E j i)

end Subthree.Run
