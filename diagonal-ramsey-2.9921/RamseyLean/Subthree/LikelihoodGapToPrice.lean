import Subthree.LikelihoodSelectorDirection

/-! A small support gap at the chosen threshold pays for the full price up to the slope tail and the selection error. -/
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

theorem gap_to_price (hd : 0 < d) (ht : 0 ≤ t) (hu : t < 1) (hx : X.inUnit)
    (hj : Nonempty X.J) (D : Pick X d)
    (ha : X.priceGap d t p c < ε)
    (hb : X.expect (fun s τ u => max 0 (priceTest t p c s τ u)) ≤
      (∫ w, D.H w * X.eval (priceTest t p c) w ∂X.law) + d*ε) :
    X.price t ≤ Regular.cost d t + 2*ε + priceTail t p * ‖X.matrix‖^2/2 := by
  obtain ⟨z,hz,hv⟩ := unit_coordinates X.v hj
  apply D.price_le hd ht hu hx hz
  rw [X.priceGap_eq,X.price_mean t c p hv,max_lt_iff] at ha
  rw [(D.price_cross hd t c p hv).value,← mul_add] at hb
  have hh := mul_le_mul_of_nonneg_left hb (inv_pos.mpr hd).le
  rw [inv_mul_cancel_left₀ hd.ne'] at hh
  linarith only [ha.2,hh]

theorem price_criterion (hd : 0 < d) (hd' : d ≤ 1) (ht : 0 ≤ t) (hu : t < 1)
    (hL : 0 ≤ L) (he : 0 < ε) :
    ∃ p : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ X : Sample, Nonempty X.J → X.inUnit →
      ‖X.v‖ ≤ L → ‖X.matrix‖ ≤ L →
      (∀ c ∈ Set.Icc (-C) C, X.priceGap d t p c < ε/4) →
      X.price t ≤ Regular.cost d t + ε := by
  have hh := (priceTail_zero ht hu).mul_const (L^2)
  rw [zero_mul] at hh
  obtain ⟨p,hp⟩ := (hh.eventually (gt_mem_nhds he)).exists
  obtain ⟨C,hC,hc⟩ := selector_direction hd hd' hL t p
    (show 0 < d*(ε/4) by positivity)
  refine ⟨p,C,hC,?_⟩
  intro Y hj hx hv hy ha
  obtain ⟨c,h₁,D,h₂⟩ := hc Y hv hy
  have hb := gap_to_price Y hd ht hu hx hj D (ha c h₁) h₂
  have hu' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy 2)
    (priceTail_nn ht hu p)
  linarith only [hb,hu',show priceTail t p * L^2 < ε from hp]

end Chaos

end Subthree.Frob.Residual.Retain
