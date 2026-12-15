import Subthree.LikelihoodPriceDirection

/-! The gradient support inequalities persist under clamping, for every fixed shift of the score. -/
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

lemma ClampLimit.price_gap (h : ClampLimit l L) (hd : 0 < d) (he : 0 < ε)
    (ha : ∀ᶠ X in l, X.priceGap d t p c < ε/2) :
    ∀ᶠ X in l, X.capped.priceGap d t p c < ε := by
  have hi := inv_pos.mpr hd
  let δ := ε/2/(2+d⁻¹)
  have hh : 0 < δ := by unfold δ; positivity
  have hk : δ*(2+d⁻¹) = ε/2 := div_mul_cancel₀ _ (by positivity)
  have hf := priceTest_poly t p c
  have ht := (h.coeff_limit (priceParameter_continuous t p)).eventually (Metric.ball_mem_nhds _ hh)
  filter_upwards [ha,ht,hf.expect_stable h hh,hf.positive_stable h hh] with X hx hy hz hu
  rw [Sample.priceGap_eq,max_lt_iff] at hx ⊢
  rw [Real.dist_eq,sub_zero] at hy
  refine ⟨he,?_⟩
  linarith only [hx.2,hk,(abs_lt.mp hy).1,(abs_le.mp hz).1,
    mul_le_mul_of_nonneg_left (abs_le.mp hu).2 hi.le]

end Chaos

end Subthree.Frob.Residual.Retain
