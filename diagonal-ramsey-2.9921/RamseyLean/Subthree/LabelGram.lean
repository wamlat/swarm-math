import Subthree.WeightedEncode

/-! Weighted Frobenius estimates for lists and residuals. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Overlaps Labels Observe

variable {W V L : Type} [Fintype W] [Fintype V] [Fintype L]
  {μ : Weights W} {ν : Weights V} {f : W → L → ℝ} {g : V → L → ℝ}
  {n k m : ℕ} {C D τ : ℝ}

open Mixed

variable [DecidableEq L]

lemma gram_energy (hf : Family μ f n k C) : ‖(rows μ f)ᵀ * rows μ f‖^2 ≤ massBound k C := by
  rw [← gram_norm,← match_rows,encode_norm]
  have h := hf.match_square
  rw [Weights.avg_rows] at h
  exact h

lemma gram_bound (hf : Family μ f n k C) : ‖(rows μ f)ᵀ * rows μ f‖ ≤ √(massBound k C) :=
  Real.le_sqrt_of_sq_le (gram_energy hf)

lemma row_cut {H ε : ℝ} {R : L → L → ℝ} (hn : 0 < n) (he : 0 < ε)
    (hh : 0 ≤ H) (hop : Mixed.Op R H)
    (h : sumSq (fun l q => joint μ n f f l q - R l q) / (n:ℝ)^2 < ε^2) :
    ∃ A : Matrix L L ℝ, Frob.Op A (H/(n:ℝ)) ∧ ‖(rows μ f)ᵀ * rows μ f - A‖ ≤ ε := by
  refine ⟨(n:ℝ)⁻¹ • Matrix.of R,?_,?_⟩
  · rw [div_eq_inv_mul]
    have ho : Frob.Op ((n:ℝ)⁻¹ • Matrix.of R) (|(n:ℝ)⁻¹| * H) :=
      Op.smul (Op.of_mixed hh hop) _
    rw [abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)⁻¹)] at ho
    intro K _ X
    exact ho X
  apply le_of_sq_le_sq _ he.le
  rw [row_gram_error μ f R hn]
  exact h.le

variable [DecidableEq W] {z r : W → W}

omit [DecidableEq L] [Fintype L] in
lemma gram_subtract (μ : Weights W) (z : W → W) (f : W → L → ℝ) :
    (rows μ (residual μ z f))ᵀ * rows μ (residual μ z f) =
      (rows μ f)ᵀ * rows μ f - (rows μ (estimates μ z f))ᵀ * rows μ (estimates μ z f) := by
  have h : (↑(1 : ℕ) : ℝ) • ((rows μ (residual μ z f))ᵀ * rows μ (residual μ z f)) =
      (↑(1 : ℕ) : ℝ) • ((rows μ f)ᵀ * rows μ f -
        (rows μ (estimates μ z f))ᵀ * rows μ (estimates μ z f)) := by
    rw [smul_sub,row_gram,row_gram,row_gram,joint_residual]
    rfl
  simpa only [Nat.cast_one,one_smul] using h

lemma residual_bound (hf : Family μ f n k C) (z : W → W) :
    ‖(rows μ (residual μ z f))ᵀ * rows μ (residual μ z f)‖ ≤ 2*√(massBound k C) := by
  rw [gram_subtract,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (gram_bound hf) (gram_bound (predicted_family hf z)))

omit [DecidableEq W] [DecidableEq L] in
lemma length_increase (hf : Family μ f n k C) {a b : ℝ} (hab : a ≤ b) (τ : ℝ) :
    lengthBound n k C τ a ≤ lengthBound n k C τ b := by
  have hp := hf.width
  have hc := hf.constant
  have h := speed_pos (by positivity : 0 < k*C)
  unfold lengthBound
  gcongr

omit [DecidableEq L] in
lemma predicted_norm (hf : Family μ f n k C) (ha : Accurate μ f n k C τ r z)
    {b : ℝ} (hb : size r ≤ b) :
    ‖rows μ (estimates μ z f)‖^2 ≤ lengthBound n k C τ b := by
  rw [row_length]
  exact ha.length.trans (length_increase hf hb τ)

end Subthree.Frob
