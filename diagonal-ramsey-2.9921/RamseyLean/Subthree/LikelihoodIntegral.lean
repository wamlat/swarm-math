import Subthree.LikelihoodTransformed

/-! Extend the integral linearly from integrable observables. Only the agreement on integrable functions is used. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open MeasureTheory ProbabilityTheory Regular
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
open _root_.Matrix
variable {I J K A W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype A]
  [Fintype W] [Fintype V] {n d k : ℕ}

variable {Ω S : Type} [MeasurableSpace Ω]

def Integrates (μ : Measure Ω) (X : Ω → S) (E : (S → ℝ) →ₗ[ℝ] ℝ) : Prop :=
  ∀ f : S → ℝ, Integrable (fun w => f (X w)) μ → E f = ∫ w, f (X w) ∂μ

lemma extend_integral (μ : Measure Ω) (X : Ω → S) :
    ∃ E : (S → ℝ) →ₗ[ℝ] ℝ, Integrates μ X E := by
  let F : Submodule ℝ (S → ℝ) :=
    { carrier := {f | Integrable (fun w => f (X w)) μ}
      zero_mem' := integrable_zero _ _ _
      add_mem' := fun {_ _} hf hg => Integrable.add hf hg
      smul_mem' := fun c _ hf => Integrable.smul c hf }
  let L : F →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ w, f.val (X w) ∂μ
      map_add' := fun f g => integral_add f.property g.property
      map_smul' := fun c f => integral_smul c (fun w => f.val (X w)) }
  obtain ⟨E,h⟩ := LinearMap.exists_extend L
  exact ⟨E,fun f hf => DFunLike.congr_fun h (⟨f,hf⟩ : F)⟩

end Subthree.Frob.Residual.Retain
