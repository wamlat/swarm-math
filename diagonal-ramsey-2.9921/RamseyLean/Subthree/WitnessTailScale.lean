import Subthree.WitnessClipped

/-! A common scale for the small factors, including the weighted lower bound outside the central region. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


def radius (n : ℕ) := 4/d.ξ * eps n^2

lemma radius_degree : Degree d.radius (-(1/100:ℝ)*2) := by
  have h := (eps_degree 2).scale (4/d.ξ)
  norm_num at h ⊢
  exact h

lemma radius_nn (n : ℕ) : 0 ≤ d.radius n := by
  have hp := d.pos
  unfold radius
  positivity

lemma radius_bounds (n : ℕ) :
    3*eps n^2 ≤ d.radius n ∧ 2*eps n^2/d.ξ ≤ d.radius n ∧
    4*eps n^2/d.ξ = d.radius n := by
  have hp := d.pos
  have he : (3:ℝ) ≤ 4/d.ξ := (le_div_iff₀ hp).mpr (by linarith only [d.small])
  exact ⟨mul_le_mul_of_nonneg_right he (sq_nonneg _),
    by unfold radius; rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (by linarith only [sq_nonneg (eps n)]) hp.le,
    by rw [radius,div_mul_eq_mul_div]⟩

def Narrow (n : ℕ) :=
  d.radius n ∈ Set.Icc (0:ℝ) 1 ∧ rounds n * d.radius n ≤ 1

lemma narrow : ∀ᶠ n in atTop, d.Narrow n := by
  have hu := d.radius_degree.zero (by norm_num)
  have hk := (d.radius_degree.left rounds_slow).zero (by norm_num)
  filter_upwards [hu.eventually (ge_mem_nhds zero_lt_one),hk.eventually (ge_mem_nhds zero_lt_one)]
    with n h₁ h₂
  exact ⟨⟨d.radius_nn n,h₁⟩,h₂⟩


end DeletionWitness

end Subthree.Run
