import Subthree.WitnessAtoms

/-! Section 37. The selected law admits growing clique samples whose conditional laws satisfy the regularity budget. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


abbrev Path (R : Run P) (i : ℕ) := R.Tuple (count R i) i

structure Ensemble (i : ℕ) (law : Weights (Path R i)) : Prop where
  process : Process law (d.ρ i) (eps (R.pwr i)^6)⁻¹
  clique : ∀ v, 0 < law.mass v → R.clique d.j i v
  supported : ∀ v, 0 < law.mass v → ∀ u, 0 < (d.ρ i).mass (v u)

theorem sample : ∀ᶠ i in U, ∃ law, d.Ensemble i law := by
  obtain ⟨a,ha⟩ := ES.density_bound (half_pos R.hc)
  filter_upwards [d.atoms ha.pos,large (R.grows.eventually ha.holds),
    R.pwr_limit.eventually (draws_close (log a⁻¹))] with i hi hh hk
  obtain ⟨law,h⟩ := clique_sample ha.pos ha.half (exp_pos _).le
    (fun μ hμ => hh (R.rowColour i) μ (R.row_bad i) hμ d.j) _ _ hi
  refine ⟨law,?_,fun v hv => (R.clique_iff d.j).mpr (h.supported v hv).1,
    fun v hv => (h.supported v hv).2⟩
  intro u
  obtain ⟨τ,hτ⟩ := h.process u
  exact ⟨τ,hτ.past,fun v hv => Averaging.greater_density (hτ.density v hv) hk,hτ.replace⟩


end DeletionWitness

end Subthree.Run
