import Subthree.LikelihoodShiftGap

/-! A finite cover upgrades the fixed-shift bound to simultaneous control throughout any bounded interval. -/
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

lemma Sample.price_gap_change (hd : 0 < d) (hδ : 0 < δ) (ha : |a-c| < δ)
    (hh : X.priceGap d t p c < ε/2) (he : 0 < ε)
    (hb : δ*(1+d⁻¹) = ε/2) :
    X.priceGap d t p a < ε := by
  have hu := X.mean_shift (priceTest_poly t p a) (priceTest_poly t p c)
    (δ := δ) (fun s τ u => by unfold priceTest; linarith only [(abs_lt.mp ha).2])
  have hv := X.positive_shift (priceTest_poly t p c) (priceTest_poly t p a)
    hδ.le (fun s τ u => by unfold priceTest; linarith only [(abs_lt.mp ha).1])
  rw [priceGap_eq,max_lt_iff] at hh ⊢
  refine ⟨he,?_⟩
  linarith only [hu,hh.2,hb,mul_le_mul_of_nonneg_left hv (inv_pos.mpr hd).le]

theorem compact_price (hd : 0 < d) (he : 0 < ε) (b : ℝ)
    (ha : ∀ c : ℝ, ∀ᶠ X in l, X.capped.priceGap d t p c < ε/2) :
    ∀ᶠ X in l, ∀ c ∈ Set.Icc (-b) b, X.capped.priceGap d t p c < ε := by
  let δ := ε/2/(1+d⁻¹)
  have hδ : 0 < δ := by unfold δ; positivity
  have hb : δ*(1+d⁻¹) = ε/2 := div_mul_cancel₀ _ (by positivity)
  obtain ⟨S,_,hs,hc⟩ := (isCompact_Icc (a := -b) (b := b)).finite_cover_balls hδ
  filter_upwards [(eventually_all_finite hs).mpr (fun c _ => ha c)] with X hx c h
  obtain ⟨a,ha,hu⟩ := Set.mem_iUnion₂.mp (hc h)
  rw [Metric.mem_ball,Real.dist_eq] at hu
  exact X.capped.price_gap_change hd hδ hu (hx a ha) he hb

end Chaos

end Subthree.Frob.Residual.Retain
