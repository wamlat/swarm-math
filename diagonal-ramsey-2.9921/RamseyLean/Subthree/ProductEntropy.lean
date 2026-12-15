import Subthree.WeightDensity
import Subthree.MatrixInput

/-! The entropy bound in either direction, with unnormalized factors. -/
noncomputable section
namespace Subthree.Ent
open Overlaps Real Finset
variable {W V Z I : Type} [Fintype W] [Fintype V] [Fintype Z] [Fintype I]
  {μ : Weights W} {ν : Weights V} {γ : Weights Z} {L : W → V → ℝ}
  {f : W → ℝ} {g : V → ℝ} {b : ℝ}

structure ProductBound (μ : Weights W) (ν : Weights V) (L : W → V → ℝ) (b : ℝ) : Prop where
  pos : 0 < b
  test : ∀ {σ : Weights W} {ρ : Weights V}, AC σ μ → AC ρ ν →
    σ.mean (fun i => ρ.mean (L i)) ≤ b*(1+KL σ μ+KL ρ ν)

lemma from_input {n r u δ c : ℝ} (h : Weighted.Input μ ν L n r u δ c) :
    ProductBound μ ν L ((2+C u δ)/(c/2)) := by
  refine ⟨?_,fun hs hr => h.product hs hr⟩
  have := h.tests.param
  have := h.tests.const
  positivity

lemma ProductBound.flip (h : ProductBound μ ν L b) : ProductBound ν μ (Weighted.flip L) b := by
  refine ⟨h.pos,?_⟩
  intro ρ σ hr hs
  rw [show ρ.mean (fun y => σ.mean (Weighted.flip L y)) = σ.mean (fun i => ρ.mean (L i))
    from (σ.mean_comm ρ L).symm,add_right_comm 1]
  exact h.test hs hr

lemma DensityLaw.tensor {σ : Weights W} {ρ : Weights V}
    (hs : DensityLaw μ σ f) (hr : DensityLaw ν ρ g) (L : W → V → ℝ) :
    μ.mean (fun i => ν.mean (fun y => L i y * (f i * g y))) =
      μ.mean f * ν.mean g * σ.mean (fun i => ρ.mean (L i)) := by
  have eq (i : W) (y : V) : L i y * (f i * g y) = f i * (g y * L i y) := by ring
  simp only [eq,Weights.mean_scale,hr.test]
  rw [hs.test,Weights.mean_scale,mul_assoc]

lemma ProductBound.raw (h : ProductBound μ ν L b) (hf : ∀ i, 0 ≤ f i) (hg : ∀ y, 0 ≤ g y) :
    μ.mean (fun i => ν.mean (fun y => L i y * (f i * g y))) ≤
      b * (μ.mean f * ν.mean g + μ.mean (fun i => ν.mean (fun y => xlog (f i * g y))) -
        xlog (μ.mean f * ν.mean g)) := by
  obtain ⟨σ,hs⟩ := densityLaw μ hf
  obtain ⟨ρ,hr⟩ := densityLaw ν hg
  rw [hs.tensor hr]
  refine (mul_le_mul_of_nonneg_left (h.test hs.ac hr.ac)
    (mul_nonneg (μ.mean_nonneg hf) (ν.mean_nonneg hg))).trans_eq ?_
  simp only [xlog_mul,Weights.mean_add,Weights.mean_scale,Weights.mean_right,hs.entropy,hr.entropy]
  ring

end Subthree.Ent
