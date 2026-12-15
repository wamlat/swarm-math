import Subthree.LikelihoodSquareTransform

/-! Upper bounds on expectations that include integrability, preserved by pullback and pointwise domination. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Classical Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
namespace Chaos
variable {A B : Type} [Fintype A] [Fintype B] {s t L : ℝ} {u τ : ℕ → ℝ} {m n p q : ℕ}
variable {f g : ScalarTest}
open MeasureTheory ProbabilityTheory Regular Regular.Frame
open Ent (HasMean)
open Ent.Normal (turn turn_law turn_meas stretch slide surplus gain)
variable {I J K Ω : Type} [Fintype I] [Fintype J] [Fintype K] [MeasurableSpace Ω]
  {μ : Measure Ω} {x r d : ℝ} {a : I → ℝ}
variable {f₁ f₂ : Ω → ℝ} {M N : ℝ}

def Upper (μ : Measure Ω) (f : Ω → ℝ) (M : ℝ) :=
  Integrable f μ ∧ (∫ z, f z ∂μ) ≤ M

lemma Upper.of_mean (h : HasMean μ f₁ M) (he : M ≤ N) : Upper μ f₁ N :=
  ⟨h.finite,h.value.trans_le he⟩

lemma Upper.weaken (h : Upper μ f₁ M) (he : M ≤ N) : Upper μ f₁ N :=
  ⟨h.1,h.2.trans he⟩

lemma Upper.add (h : Upper μ f₁ M) (g : Upper μ f₂ N) :
    Upper μ (fun z => f₁ z + f₂ z) (M+N) :=
  ⟨h.1.add g.1,by rw [integral_add h.1 g.1]; exact add_le_add h.2 g.2⟩

lemma Upper.scale (h : Upper μ f₁ M) (hr : 0 ≤ r) :
    Upper μ (fun z => r * f₁ z) (r*M) :=
  ⟨h.1.const_mul _,by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left h.2 hr⟩

lemma Upper.mono (h : Upper μ f₁ M) (hm : Measurable f₂)
    (hn : ∀ z, 0 ≤ f₂ z) (he : ∀ z, f₂ z ≤ f₁ z) : Upper μ f₂ M := by
  have hi := h.1.mono_nonneg hm.aestronglyMeasurable (ae_of_all _ hn) (ae_of_all _ he)
  exact ⟨hi,(integral_mono hi h.1 he).trans h.2⟩

lemma Upper.via {Ξ : Type} [MeasurableSpace Ξ] {ν : Measure Ξ} {T : Ξ → Ω}
    (h : Upper μ f₁ M) (ht : Measurable T) (he : ν.map T = μ) :
    Upper ν (fun w => f₁ (T w)) M :=
  Upper.of_mean (HasMean.via ht he ⟨h.1,rfl⟩) h.2

end Chaos

end Subthree.Frob.Residual.Retain
