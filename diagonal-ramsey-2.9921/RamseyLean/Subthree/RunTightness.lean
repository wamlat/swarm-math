import Subthree.SpectralTightness

/-! For sufficiently large powers every ordered tail is small at all sufficiently large cutoffs. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} (R : Run P)
open Residual Residual.Band
open scoped Classical
variable (j : Bool)

theorem piece_tight {ρ : ℝ} (hp : 0 < ρ) :
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ᶠ i in U, ∀ E : Projector R.Row, ∀ H : ℝ, H₀ ≤ H →
      ∀ e : Fin (Fintype.card (R.Row i)) ≃ R.Row i,
        Antitone (frequency (R.rowWeights i) (R.pieceVectors E j i) ∘ e) →
        orderedTail (R.rowWeights i) (R.pieceVectors E j i) (R.pwr i) H e < ρ := by
  obtain ⟨n₀,H₀,_,hh,hu⟩ := spectral_tightness (s.price j) R.δ R.c hp
  refine ⟨H₀,hh,?_⟩
  have hn : Tendsto (fun i => (R.pwr i:ℝ)) U atTop :=
    tendsto_natCast_atTop_atTop.comp R.pwr_limit
  filter_upwards [R.matrix_input j,hn.eventually (eventually_ge_atTop n₀)] with i hi hk
  intro E H hH e he
  exact (ordered_le e he _ _).trans_lt (hu hi hk _ (R.piece_order E j i) H hH)

end Subthree.Run
