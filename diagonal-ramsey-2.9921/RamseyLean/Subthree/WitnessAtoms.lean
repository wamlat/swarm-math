import Subthree.SamplingAtoms

/-! The selected law still meets the atom threshold for all vertices in every block. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


abbrev count (R : Run P) (i : ℕ) := drawsCount (R.pwr i)

lemma atoms {a : ℝ} (ha : 0 < a) : ∀ᶠ i in U, ∀ v,
    (d.ρ i).mass v ≤ a ^ (count R i) * exp (-(R.c/2)*(R.x i).N) := by
  have hγ := R.hg
  have hc := R.hc
  have ht := atom_reserve (R.chosenRate_degree d.ξ d.exponent)
    (by positivity : 0 < R.c/2/R.γ) (log a⁻¹)
  filter_upwards [d.ready,R.pwr_limit.eventually ht] with i hi h v
  have hh : R.c/2/R.γ * (R.pwr i:ℝ) ≤ R.c/2 * (R.x i).N := by
    apply (mul_le_mul_of_nonneg_left (R.pwr_le i) (by positivity : 0 ≤ R.c/2/R.γ)).trans_eq
    rw [← mul_assoc,div_mul_cancel₀ _ hγ.ne']
  exact (hi.restricted.2.bound v).trans ((mul_le_mul_of_nonneg_left (R.row_atom i v)
    (exp_pos _).le).trans (atom_cost ha (h.trans hh)))


end DeletionWitness

end Subthree.Run
