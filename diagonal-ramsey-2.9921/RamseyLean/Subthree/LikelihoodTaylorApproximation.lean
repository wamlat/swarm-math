import Subthree.LikelihoodTaylorMatching

/-! The analytic estimates give uniform mean square approximation as soon as the Taylor coefficients agree. -/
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
open scoped NNReal
variable {z : ℂ} {R : ℝ} {r₀ : ℝ≥0}
open scoped ENNReal

lemma TaylorMatching.estimate (h : TaylorMatching) (X : Sample) (hx : X.inUnit)
    (hv : ‖X.v‖ ≤ L) (hh : ‖X.matrix‖ ≤ L)
    (ht : 0 ≤ t) (hr : t < r₀) (hu : (r₀:ℝ) < 1) (n : ℕ) :
    Upper X.law (fun w => (X.polynomial t n w - X.density t w)^2)
      ((tailRate (t/r₀) n)^2 * diskLimit r₀ L) := by
  have hp : 0 < r₀ := by exact_mod_cast ht.trans_lt hr
  have hz : ‖(t:ℂ)‖ = t := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht]
  have hb (θ : ℝ) := X.disk_bound hx
    ((norm_circleMap_zero r₀ θ).trans (abs_of_nonneg r₀.coe_nonneg)) hu hv hh
  have hm := ((Poly.truncated t n).eval_measurable X).sub (X.density_meas t)
  have hh := taylor_energy (Y := X.extension) hp (hz.trans_lt hr)
    (fun w => X.extension_closed w hx hu)
    (fun w => X.extension_circle w hx r₀.coe_nonneg hu)
    (X.extension_circle_meas _) hb (hm.pow_const 2) (fun _ => sq_nonneg _)
    (fun w => h.remainder X hx ht (hr.trans hu) w n)
  rw [hz] at hh
  exact hh

theorem TaylorMatching.squared (h : TaylorMatching) (L : ℝ) (ht : 0 ≤ t) (hu : t < 1) :
    SquaredApprox L t := by
  let r : ℝ≥0 := ⟨(1+t)/2,by positivity⟩
  have hr : t < (r:ℝ) := by change t < (1+t)/2; linarith
  have hl : (r:ℝ) < 1 := by change (1+t)/2 < 1; linarith
  have hh := tail_zero (div_nonneg ht r.coe_nonneg) ((div_lt_one (ht.trans_lt hr)).mpr hr)
    (diskLimit r L)
  intro ε he
  filter_upwards [hh.eventually (gt_mem_nhds he)] with n hn X hx hv hb
  exact (h.estimate X hx hv hb ht hr hl n).weaken (le_of_lt hn)

theorem TaylorMatching.uniform (h : TaylorMatching) : UniformGaussian :=
  fun L _ _ ht hu => (h.squared L ht hu).uniform ht hu

end Chaos

end Subthree.Frob.Residual.Retain
