import Subthree.EntropyLine

/-! The finite auxiliary-variable inequality of section 9.
The discarded term is exactly the entropy cost of tilting the auxiliary law. -/
noncomputable section
namespace Subthree.Ent
open Overlaps Real Finset
variable {W V Z I : Type} [Fintype W] [Fintype V] [Fintype Z] [Fintype I]
  {μ : Weights W} {ν : Weights V} {γ : Weights Z} {L : W → V → ℝ}
  {f : W → ℝ} {g : V → ℝ} {b : ℝ}
variable {a : W → Z → ℝ} {d : V → Z → ℝ}

lemma xlog_jensen (μ : Weights W) (hf : ∀ i, 0 ≤ f i) :
    xlog (μ.mean f) ≤ μ.mean (fun i => xlog (f i)) := by
  obtain ⟨σ,h⟩ := densityLaw μ hf
  rw [h.entropy]
  exact le_add_of_nonneg_left (mul_nonneg (μ.mean_nonneg hf) (nonneg h.ac))

lemma average_aux (μ : Weights W) (ν : Weights V) (γ : Weights Z) (F : W → V → Z → ℝ) :
    γ.mean (fun z => μ.mean (fun i => ν.mean (fun y => F i y z))) =
      μ.mean (fun i => ν.mean (fun y => γ.mean (F i y))) := by
  rw [γ.mean_comm μ (fun z i => ν.mean (fun y => F i y z))]
  exact congrArg μ.mean (funext fun i => (ν.mean_comm γ (F i)).symm)

theorem ProductBound.joint (h : ProductBound μ ν L b) (γ : Weights Z)
    (ha : ∀ i z, 0 ≤ a i z) (hd : ∀ y z, 0 ≤ d y z) :
    let m := μ.mean (fun i => ν.mean (fun y => γ.mean (fun z => a i z * d y z)))
    μ.mean (fun i => ν.mean (fun y => L i y * γ.mean (fun z => a i z * d y z))) ≤
      b * (m + μ.mean (fun i => ν.mean (fun y => γ.mean (fun z => xlog (a i z * d y z)))) -
        xlog m) := by
  let r (z : Z) := μ.mean (fun i => a i z) * ν.mean (fun y => d y z)
  have hr (z : Z) : 0 ≤ r z := mul_nonneg (μ.mean_nonneg fun i => ha i z)
    (ν.mean_nonneg fun y => hd y z)
  have he : γ.mean r =
      μ.mean (fun i => ν.mean (fun y => γ.mean (fun z => a i z * d y z))) := by
    rw [← average_aux μ ν γ (fun i y z => a i z * d y z)]
    simp only [r,Weights.mean_scale,Weights.mean_right]
  have hb := γ.mean_mono (fun z => h.raw (fun i => ha i z) (fun y => hd y z))
  rw [Weights.mean_scale,Weights.mean_sub,Weights.mean_add,
    average_aux μ ν γ (fun i y z => L i y * (a i z * d y z)),
    average_aux μ ν γ (fun i y z => xlog (a i z * d y z))] at hb
  simp only [Weights.mean_scale] at hb
  dsimp only
  rw [← he]
  exact hb.trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (xlog_jensen γ hr) _) h.pos.le)

end Subthree.Ent
