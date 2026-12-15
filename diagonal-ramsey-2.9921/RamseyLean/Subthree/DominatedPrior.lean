import Subthree.PriorBounds

/-! The full set of prior bounds for every Euclidean realization of a dominated graph kernel. -/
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

def tailRate (u η c : ℝ) := Ent.rate u η c / (2/c)
def projRate (u η c : ℝ) := Signs.exponent (Signs.graphCost u η c)

theorem dominated_prior (h : Weighted.Input μ ν T n r u η c)
    (hd : (Matrix.of (Weighted.gram ν T r) - Matrix.of (kernel x)).PosSemidef) :
    Prior μ x n ((2/c)^2) (Weighted.cost u η c) (tailRate u η c) (2*Weighted.rowBudget u η) ∧
      Projected μ x n (projRate u η c) := by
  have hr := h.power.trans_le h.low
  have he := raw_gram ν T hr.le
  have hg := kernel_positive (raw ν T r)
  rw [he] at hg
  have ht := exp_compare hg (kernel_positive x) hd h.rate_pos.le h.control.1.tail
  rw [← he] at hd
  obtain ⟨M,ho,hm⟩ := contraction hd
  have hx : (fun i => M * raw ν T r i) = x := funext hm
  refine ⟨⟨h.power,h.budget,h.rate_pos,?_,?_,ht⟩,?_⟩
  · intro i
    rw [← hm i]
    apply le_trans (pow_le_pow_left₀ (norm_nonneg _) (ho _) 2)
    rw [one_mul,← real_inner_self_eq_norm_sq]
    change kernel (raw ν T r) i i ≤ _
    rw [he]
    exact h.control.1.diag i
  · have hv : Variance μ (raw ν T r) (Weighted.cost u η c / r) :=
      raw_variance h.op h.budget.le hr
    rw [← hx]
    exact (hv.compose (div_pos h.budget hr).le ho).mono
      (div_le_div_of_nonneg_left h.budget.le h.power h.low)
  rw [← hx]
  exact (full_projections h).compose ho


end Residual

end Subthree.Frob
