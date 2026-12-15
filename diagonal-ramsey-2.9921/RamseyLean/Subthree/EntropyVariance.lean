import Subthree.EntropyMean

/-! The covariance operator bound follows by testing in each direction. A finite perturbation suffices. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset
open scoped Topology

namespace Ent
variable {V : Type} [Fintype V] {μ ν ρ σ θ : Weights V}
  {T B : ℝ} {f g : V → ℝ} {Ψ : Weights V → ℝ} {G : Weights V → V → ℝ}

open Frob Tensor Residual
open scoped Matrix.Norms.Frobenius RealInnerProductSpace
variable {I : Type} [Fintype I] {z : V → Vec I} {C : ℝ}

lemma MeanStable.variance (h : MeanStable ρ z T) (ht : 0 < T) :
    Variance ρ (fun i => z i - meanVec ρ z) T⁻¹ := by
  intro v
  let f := fun i => ⟪z i - meanVec ρ z,v⟫
  have he (i : V) : f i = ⟪v,z i⟫ - ⟪v,meanVec ρ z⟫ := by
    rw [← inner_sub_right,real_inner_comm]
  have hz : ρ.mean f = 0 := by
    rw [funext he,Weights.mean_sub,Weights.mean_const,mean_test,sub_self]
  let q := ρ.mean (fun i => (f i)^2)
  have hm : ⟪v,moment ρ z f⟫ = q := by
    rw [moment_test]
    have hi (i : V) : f i * ⟪v,z i⟫ = (f i)^2 + f i * ⟪v,meanVec ρ z⟫ := by
      rw [he]; ring
    simp_rw [hi]
    rw [Weights.mean_add,Weights.mean_right,hz,zero_mul,add_zero]
  change q ≤ _
  rcases (show 0 ≤ q from ρ.mean_nonneg fun _ => sq_nonneg _).eq_or_lt with hq|hq
  · rw [← hq]; positivity
  have hv := (h.centered hz)
  have hu := pow_le_pow_left₀ hq.le (hm.symm.trans_le (Frob.inner_le v (moment ρ z f))) 2
  rw [mul_pow] at hu
  rw [le_inv_mul_iff₀ ht]
  apply le_of_mul_le_mul_right _ hq
  calc
    _ = T*q^2 := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hu ht.le).trans
      ((mul_left_comm T _ _).le.trans (mul_le_mul_of_nonneg_left hv (sq_nonneg _)))


end Ent

end Subthree
