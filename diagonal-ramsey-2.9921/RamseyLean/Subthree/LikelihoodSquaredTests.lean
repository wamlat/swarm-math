import Subthree.LikelihoodSquaredApprox

/-! Bound the clipped moments and entropy of all sufficiently high truncations, at each fixed cutoff. -/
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

theorem SquaredApprox.powers (h : SquaredApprox L t) (ht : 0 ≤ t) (hu : t < 1)
    (hN : 0 ≤ N) (p : ℕ) :
    ∀ᶠ n in atTop, ∀ X : Sample, X.inUnit → ‖X.v‖ ≤ L → ‖X.matrix‖ ≤ L →
      X.trial t n (fun z => (clipped N z)^(2*p)) ≤ densityLimit t L (2*p) + 1 := by
  obtain ⟨δ,hd,ha⟩ := clip_integral hN (φ := fun z => z^(2*p))
    (by fun_prop) zero_lt_one
  filter_upwards [h δ hd] with n hn X hx hv hh
  apply ha X.law _ _ _ _ (X.trial_integrable (BoundedTest.energy hN p) t n)
    (hn X hx hv hh) (X.density_bound hx ht hu hv hh (2*p))
  intro w
  exact pow_le_pow_left₀ (clipped_mem hN _).1
    (max_le (X.density_pos hx ht hu w).le (min_le_left _ _)) _

theorem SquaredApprox.price (h : SquaredApprox L t) (ht : 0 ≤ t) (hu : t < 1)
    (hN : 1 ≤ N) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ X : Sample, X.inUnit → ‖X.v‖ ≤ L → ‖X.matrix‖ ≤ L →
      X.trial t n (fun z => Ent.xlog (clipped N z)) ≤ X.price t + ε := by
  have hn := zero_le_one.trans hN
  obtain ⟨δ,hd,ha⟩ := clip_integral hn (φ := Ent.xlog) Real.continuous_mul_log he
  filter_upwards [h δ hd] with n hi X hx hv hh
  apply ha X.law _ _ _ _ (X.trial_integrable (BoundedTest.entropy hn) t n)
    (hi X hx hv hh) (Upper.of_mean (X.density_cost hx ht hu).entropy le_rfl)
  exact fun w => clip_entropy hN (X.density_pos hx ht hu w).le

end Chaos

end Subthree.Frob.Residual.Retain
