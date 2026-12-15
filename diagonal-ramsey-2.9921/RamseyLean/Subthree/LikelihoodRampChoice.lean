import Subthree.LikelihoodRampEnds

/-! Select exactly the target mass by the intermediate value theorem. At mass one, a large fixed shift and the full selector suffice. -/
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
variable {v : I → ℝ} {b : Vec I} {T : Matrix I I ℝ}
variable [IsProbabilityMeasure μ] {ε δ C d' : ℝ} {Y : Ω → ℝ}

lemma full_score (hC : 0 < C) (x : ℝ) :
    max 0 (C+x) ≤ C+x + C⁻¹*x^2 := by
  apply max_le _ (le_add_of_nonneg_right (by positivity))
  rw [← div_eq_inv_mul,add_comm (C+x),← neg_le_iff_add_nonneg,le_div_iff₀ hC]
  nlinarith [sq_nonneg (C+x)]

theorem ramp_choice (hd : 0 < d) (hu : d ≤ 1) (he : 0 < δ) (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ C⁻¹*M ≤ δ ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (Y : Ω → ℝ), Measurable Y → Upper μ (fun w => (Y w)^2) M →
      ∃ c ∈ Set.Icc (-C) C, ∃ H : Ω → ℝ, Measurable H ∧
        (∀ w, H w ∈ Set.Icc (0:ℝ) 1) ∧ HasMean μ H d ∧
        ∀ w, max 0 (c+Y w) ≤ H w*(c+Y w) + (δ+C⁻¹*(Y w)^2) := by
  let C := max 1 (max (M/δ) (max ((1+M)/d) ((1+δ+M)/(1-d))))
  have hc : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  have hb : C⁻¹*M ≤ δ := by
    rw [← div_eq_inv_mul,div_le_iff₀ hc,mul_comm]
    exact (div_le_iff₀ he).mp ((le_max_left _ _).trans (le_max_right _ _))
  refine ⟨C,hc,hb,?_⟩
  intro Ω _ μ _ Y hY hy
  rcases hu.eq_or_lt with rfl|hl
  · refine ⟨C,⟨by linarith,le_rfl⟩,fun _ => 1,measurable_const,fun _ => ⟨zero_le_one,le_rfl⟩,
      HasMean.const _ _,fun w => ?_⟩
    rw [one_mul]
    linarith only [full_score hc (Y w),he]
  have ha : 1+M ≤ C*d := (div_le_iff₀ hd).mp
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hb' : 1+δ+M ≤ C*(1-d) := (div_le_iff₀ (sub_pos.mpr hl)).mp
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  obtain ⟨c,hm,hmass⟩ := intermediate_value_Icc (by linarith : -C ≤ C)
    (ramp_continuous μ hY he).continuousOn (ramp_bracket hY hy he hc ha hb')
  refine ⟨c,hm,fun w => ramp δ (c+Y w),by unfold ramp clipped; fun_prop,fun _ => ramp_mem δ _,
    ⟨ramp_finite hY _ _,hmass⟩,fun w => ?_⟩
  exact (ramp_score he _).trans (add_le_add_right (le_add_of_nonneg_right (by positivity)) _)

end Chaos

end Subthree.Frob.Residual.Retain
