import Subthree.LikelihoodPerturbation

/-! Trace differences are controlled starting at the second power, with no estimate on the uncentered first trace. -/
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

lemma trace_power_pair (T : Matrix I I ℝ) (hs : Tᵀ = T) (k : ℕ) :
    powerTrace T (k+1) = ⟪T,T^(k+1)⟫ := by
  rw [powerTrace,pow_succ' T (k+1),inner_trace,hs]

lemma trace_perturb (ht : ‖T‖ ≤ L) (hy : ‖Y‖ ≤ L) (hs : Tᵀ = T) (hz : Yᵀ = Y) (k : ℕ) :
    |powerTrace T (k+1) - powerTrace Y (k+1)| ≤
      ((k:ℝ)+2)*L^(k+1)*‖T-Y‖ := by
  have hl := (norm_nonneg _).trans ht
  rw [trace_power_pair _ hs,trace_power_pair _ hz,
    show ⟪T,T^(k+1)⟫ - ⟪Y,Y^(k+1)⟫ =
      ⟪T-Y,T^(k+1)⟫ + ⟪Y,T^(k+1)-Y^(k+1)⟫ by
      rw [inner_sub_left,inner_sub_right,sub_add_sub_cancel]]
  have ha := (frobenius_power T k).trans (pow_le_pow_left₀ (norm_nonneg _) ht _)
  apply (abs_add_le _ _).trans
  apply le_trans (add_le_add ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left ha (norm_nonneg _)))
    ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul hy (power_perturb ht hy k) (norm_nonneg _) hl)))
  exact le_of_eq (by ring)

def Sample.params : Parameters := parameters (‖X.v‖^2) (powerTrace X.matrix)

lemma ClampLimit.param_limit (h : ClampLimit l L) :
    Tendsto (fun X => X.params - X.capped.params) l (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  rintro (_|k)
  · simp only [Sample.params,parameters,Pi.sub_apply,Pi.zero_apply]
    change Tendsto (fun X : Sample => ‖X.v‖^2 - ‖X.v‖^2) _ _
    simpa only [sub_self] using (tendsto_const_nhds (x := (0:ℝ)) (f := l))
  have hh := h.distance.const_mul (((k:ℝ)+2)*L^(k+1))
  rw [mul_zero] at hh
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _ hh
  filter_upwards [h.size] with X hx
  exact trace_perturb hx.2 (X.capped_size.trans hx.2) X.symm X.capped.symm k

end Chaos

end Subthree.Frob.Residual.Retain
