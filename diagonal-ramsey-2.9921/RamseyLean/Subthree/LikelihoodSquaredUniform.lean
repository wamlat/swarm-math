import Subthree.LikelihoodSquaredTests

/-! The mean square approximation suffices for all Gaussian tests with one cutoff and degree independent of dimension. -/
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

theorem SquaredApprox.loss (h : SquaredApprox L t) (ht : 0 ≤ t) (hu : t < 1)
    (hN : 0 < N) (hb : (N^2)⁻¹*densityLimit t L 4 ≤ ε/4) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ X : Sample, X.inUnit → ‖X.v‖ ≤ L → ‖X.matrix‖ ≤ L →
      ∀ K : ℝ, 0 < K → X.trial t n (cappedError N K) ≤ ε := by
  filter_upwards [h (ε/4) (by positivity)] with n hn X hx hv hh K hK
  have ht' := (X.density_bound hx ht hu hv hh 4).scale
    (by positivity : 0 ≤ (N^2)⁻¹)
  have hu' := mean_compared (X.trial_integrable (BoundedTest.error N hK.le) t n)
    ((hn X hx hv hh).scale (by norm_num : (0:ℝ) ≤ 2))
    (ht'.scale (by norm_num : (0:ℝ) ≤ 2))
    (fun w => loss_pointwise hN (X.density_pos hx ht hu w).le K _)
  exact hu'.trans (by linarith only [hb])

theorem SquaredApprox.uniform (h : SquaredApprox L t) (ht : 0 ≤ t) (hu : t < 1) :
    UniformTrials L t := by
  refine ⟨fun p => densityLimit t L (2*p) + 1,?_⟩
  intro m ε he
  obtain ⟨N,hN,hb⟩ := cutoff_exists (densityLimit t L 4) (show 0 < ε/4 by positivity)
  have ha (p : Fin (m+1)) := h.powers ht hu (zero_le_one.trans hN) p
  have hl := h.loss ht hu (zero_lt_one.trans_le hN) hb he
  obtain ⟨n,hn,hp,hf,hg⟩ := ((eventually_ge_atTop 1).and
    ((eventually_all.mpr ha).and (hl.and (h.price ht hu hN he)))).exists
  obtain _|n := n
  · omega
  exact ⟨N,zero_le_one.trans hN,n,fun X hx hv hh =>
    ⟨fun p hm => hp ⟨p,Nat.lt_succ_of_le hm⟩ X hx hv hh,hf X hx hv hh,hg X hx hv hh⟩⟩

end Chaos

end Subthree.Frob.Residual.Retain
