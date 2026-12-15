import Subthree.LikelihoodDensityMoments

/-! Every continuous function of the clipped value admits a global comparison with a small constant and a multiple of squared error. -/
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

lemma clip_distance (N x y : ℝ) : |clipped N x - clipped N y| ≤ |x-y| := by
  apply (abs_max_sub_max_le_max 0 (min x N) 0 (min y N)).trans
  rw [sub_self,abs_zero,max_eq_right (abs_nonneg _)]
  apply (abs_min_sub_min_le_max _ _ _ _).trans
  rw [sub_self,abs_zero,max_eq_left (abs_nonneg _)]

theorem clip_continuous_error (hN : 0 ≤ N) (hφ : Continuous φ) (he : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x y : ℝ,
      φ (clipped N x) ≤ φ (clipped N y) + ε + K*(x-y)^2 := by
  have hs := isCompact_Icc (a := 0) (b := N)
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn hφ.continuousOn
  obtain ⟨δ,hd,h⟩ := Metric.uniformContinuousOn_iff.mp
    (hs.uniformContinuousOn_of_continuous hφ.continuousOn) ε he
  have hc := (norm_nonneg _).trans (hC _ (clipped_mem hN 0))
  refine ⟨2*C/δ^2,by positivity,?_⟩
  intro x y
  rcases lt_or_ge |x-y| δ with hx|hx
  · have hu := h _ (clipped_mem hN x) _ (clipped_mem hN y)
      (by rw [Real.dist_eq]; exact (clip_distance _ _ _).trans_lt hx)
    rw [Real.dist_eq] at hu
    apply le_add_of_le_of_nonneg _ (by positivity)
    linarith only [(abs_lt.mp hu).2]
  have hh := pow_le_pow_left₀ hd.le hx 2
  rw [sq_abs] at hh
  have ht := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2*C/δ^2)
  rw [div_mul_cancel₀ _ (by positivity)] at ht
  simp only [Real.norm_eq_abs] at hC
  linarith only [ht,he,(abs_le.mp (hC _ (clipped_mem hN x))).2,
    (abs_le.mp (hC _ (clipped_mem hN y))).1]

end Chaos

end Subthree.Frob.Residual.Retain
