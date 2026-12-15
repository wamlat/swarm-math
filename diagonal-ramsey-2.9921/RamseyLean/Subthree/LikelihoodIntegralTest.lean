import Subthree.LikelihoodClipContinuity

/-! An upper expectation for the exact density plus a small mean square approximation pays for each clipped test. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Classical Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
namespace Chaos
variable {A B : Type} [Fintype A] [Fintype B] {s t L : ℝ} {u τ : ℕ → ℝ} {m n p q : ℕ}
variable {f g : ScalarTest}
open MeasureTheory ProbabilityTheory Regular Regular.Frame
variable {ε δ b c M r : ℝ} {p₁ p₂ e e' h : ScalarTest}
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] {v : Vec J} {T : Matrix I I ℝ}
  {φ : ℝ → ℝ}
open Quad (vectorize flatten)
open Ent.Normal (pair_inner)
variable {P : Matrix I I ℝ} {S : Vec (I × I)}
open Ent.Normal (positive_pair axes_pair axes_positive)
variable {d : ℝ} (X : Sample)
open Ent (HasMean)
variable {k : ℕ}
variable {l : Filter Sample} {Y : Matrix I I ℝ}
variable {p' : ℕ} {a : ℝ}
open Ent.Normal (turn turn_meas turn_pair turn_square)
open scoped ENNReal
open Ent.Normal (slide stretch slide_meas stretch_meas rent gain surplus fee)
open Regular.Rescale (weight weight_pos)
open Ent (Cost)
variable {σ x : ℝ}
variable {y N K : ℝ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {F G H : Ω → ℝ}

omit [IsProbabilityMeasure μ] in
lemma mean_compared (hf : Integrable F μ) (hg : Upper μ G b) (hh : Upper μ H ε)
    (ha : ∀ w, F w ≤ G w + H w) :
    (∫ w, F w ∂μ) ≤ b + ε :=
  (integral_mono hf (hg.add hh).1 ha).trans (hg.add hh).2

theorem clip_integral (hN : 0 ≤ N) (hφ : Continuous φ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] (P D Y : Ω → ℝ) (b : ℝ),
      Integrable (fun w => φ (clipped N (P w))) μ →
      Upper μ (fun w => (P w - D w)^2) δ → Upper μ Y b →
      (∀ w, φ (clipped N (D w)) ≤ Y w) →
      (∫ w, φ (clipped N (P w)) ∂μ) ≤ b + ε := by
  obtain ⟨K,hK,h⟩ := clip_continuous_error hN hφ (half_pos he)
  let δ := ε/2/(K+1)
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hd,?_⟩
  intro Ω _ μ _ P D Y b hi hu hy ht
  have heq : δ*(K+1) = ε/2 := div_mul_cancel₀ _ (by positivity)
  have hh := (Upper.of_mean (HasMean.const μ (ε/2)) le_rfl).add (hu.scale hK)
  apply mean_compared hi hy (hh.weaken (by linarith only [heq,hd] : ε/2+K*δ ≤ ε))
  intro w
  linarith only [h (P w) (D w),ht w]

end Chaos

end Subthree.Frob.Residual.Retain
