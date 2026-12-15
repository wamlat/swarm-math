import Subthree.BudgetTraces

/-! The two priors and the conditions on the eigenvalues supply all estimates for the test. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Residual
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : W → Vec J}
  {R S : W → W → ℝ} {T : W → V → ℝ} {s n r u η c a b C : ℝ}

variable [DecidableEq I] [DecidableEq W]

namespace Band
variable (D : Band μ x)
variable {F : Matrix I I ℝ} {t d : ℝ}

open Ent.Normal
variable {τ ε : ℝ} {v : V → Vec I} {H : W → V → ℝ}

variable {γ q K₁ : ℝ}
variable {δ B M : ℝ}

variable {d' b' a' C' : ℝ}
open Weighted (momentBound)

variable {D}
namespace Budget
variable (h : Budget u η c d b a C d' b' a' C' B)
include h

theorem estimates (hf : D.Cut n t F) (hx : Prior μ x n d b a C) (hv : Prior ν v n d' b' a' C')
    (hn : 1 ≤ n) (ht : 1 ≤ t) (hd : 0 ≤ δ) (hg : ∀ l, D.value l ≤ δ) :
    D.Estimates n t δ F ν v B := by
  have hm : D.mass ≤ momentBound a C 4 := D.mass_le.trans (higher_prior hx 4)
  have hi := (inv_pos.mpr hf.level).le
  have hp := hx.power
  have hb := hx.cost
  have hu := hv.cost
  obtain ⟨h₂,hₑ⟩ := h.traces hf hx hv
  refine ⟨hn,ht,h.unit,hd,hf,?_,?_,?_,?_,?_,?_,h₂,hₑ⟩
  · apply (D.point_bound hx).trans
    rw [mul_comm B]
    exact mul_le_mul_of_nonneg_left ((add_le_add le_rfl hm).trans h.point) hp.le
  · exact fun j => (hv.size j).trans (mul_le_mul_of_nonneg_right h.size hp.le)
  · exact (D.p_bound hf hx hv.size ν).trans (mul_le_mul_of_nonneg_left h.first hi)
  · apply (D.second_bound hf hx ν v).trans
    apply mul_le_mul_of_nonneg_left _ hi
    apply le_trans _ h.second
    gcongr
    exact higher_prior hv 4
  · apply (D.energy_bound hf hd hg hu.le hv.variance).trans
    apply mul_le_mul_of_nonneg_left _ hd
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hm hu.le).trans h.energy) hp.le
  · apply (D.p_second hf ht ν v).trans
    apply le_trans _ h.square
    gcongr
    · exact higher_prior hx 8
    · exact higher_prior hv 8

end Budget

end Band

end Residual

end Subthree.Frob
