import Subthree.RobustThird

/-! High left singular directions lie in the original range and their count is controlled by the squared norm. -/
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

namespace Localize
variable {d q B M ξ ε δ η₁ D : ℝ}
  {P : Matrix I I ℝ} {Q : Matrix J J ℝ}

variable [DecidableEq I] [DecidableEq J]

variable {A : Matrix I J ℝ} (e : Spectrum A 1)

lemma high_size (δ : ℝ) : δ*(e.E δ).trace ≤ ‖A‖^2 := by
  have hh : ‖A‖^2 = ∑ i, e.d i := by
    rw [← e.p.trace,e.row,one_smul,← inner_trace',real_inner_self_eq_norm_sq]
  rw [hh,Spectrum.E,e.p.trace,mul_sum]
  apply sum_le_sum
  intro i _
  unfold sharp
  split
  · next h => rw [mul_one]; exact h.le
  rw [mul_zero]
  exact e.dn i

lemma high_image (hδ : 0 < δ) :
    ∃ M : Matrix J I ℝ, e.E δ = A*M := by
  let f := fun t => sharp δ t/t
  have hs (i : I) : sharp δ (e.d i) = f (e.d i)*e.d i := by
    unfold f sharp
    split
    · next hi => exact (div_mul_cancel₀ _ (hδ.trans hi).ne').symm
    simp
  refine ⟨e.q.mat (fun i => f (e.e i)) * Aᵀ,?_⟩
  rw [Spectrum.E,show (fun i => sharp δ (e.d i)) = _ from funext hs,e.transfer,
    one_smul,Matrix.mul_assoc]

lemma high_support (hδ : 0 < δ) (ha : P*A = A) : P*e.E δ = e.E δ := by
  obtain ⟨M,hm⟩ := high_image e hδ
  rw [hm,← Matrix.mul_assoc,ha]

end Localize

end Residual

end Subthree.Frob
