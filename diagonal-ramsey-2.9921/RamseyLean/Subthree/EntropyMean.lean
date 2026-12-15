import Subthree.EntropyPerturbation

/-! The entropy bound for changes of the mean gives an operator estimate on every centered multiplier. -/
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

def MeanStable (ρ : Weights V) (z : V → Vec I) (T : ℝ) :=
  ∀ σ, AC σ ρ → T * ‖meanVec σ z - meanVec ρ z‖^2 ≤ KL σ ρ

lemma MeanStable.bounded (h : MeanStable ρ z T) (hf : ∀ i, |f i| ≤ 1) (hz : ρ.mean f = 0) :
    T * ‖moment ρ z f‖^2 ≤ ρ.mean (fun i => (f i)^2) := by
  obtain ⟨σ,ha,hk,hh⟩ := perturb_kl ρ hf hz
  have he : meanVec σ z - meanVec ρ z = moment ρ z f := by
    apply Localize.vec_ext
    intro v
    rw [inner_sub_right,mean_test,mean_test,moment_test,hh]
    ring
  rw [← he]
  exact (h σ ha).trans hk

lemma MeanStable.centered (h : MeanStable ρ z T) (hz : ρ.mean f = 0) :
    T * ‖moment ρ z f‖^2 ≤ ρ.mean (fun i => (f i)^2) := by
  obtain ⟨s,hs,hf⟩ := shrink_test f
  have hh := h.bounded hf (by rw [Weights.mean_scale,hz,mul_zero])
  have he : moment ρ z (fun i => s*f i) = s • moment ρ z f := by
    apply Localize.vec_ext
    intro v
    simp only [moment_test,real_inner_smul_right,mul_assoc,Weights.mean_scale]
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos hs] at hh
  simp only [mul_pow,Weights.mean_scale] at hh
  rw [mul_left_comm T] at hh
  exact le_of_mul_le_mul_left hh (sq_pos_of_pos hs)


end Ent

end Subthree
