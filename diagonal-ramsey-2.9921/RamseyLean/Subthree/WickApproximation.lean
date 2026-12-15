import Subthree.WickTruncation

/-! Pass from moment convergence and control of limiting remainders to weak convergence. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
open Ultra Overlaps Tensor
namespace Wick
variable {A B D J : Type}
variable {I W : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (W i)]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype D] [DecidableEq D]
  [Fintype J] [DecidableEq J]
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)} {h : HasMoments μ x}
  {v z : Seq (Slots Bool I)} {M c : ℝ}
open Cells

open MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {p : ℕ → Level W} {Y : Type} [MeasurableSpace Y] [MeasurableSingletonClass Y]

def Determines (a : ℕ → ℝ) (ρ : ProbabilityMeasure ℝ) : Prop :=
  ∀ t : ℝ, 0 < t →
    Tendsto (trunc a t) atTop (𝓝 (charFun (ρ : Measure ℝ) t)) ∧
    Tendsto (errorBound a t) atTop (𝓝 0)

variable {ρ : ProbabilityMeasure ℝ} {a : ℕ → ℝ}

theorem Determines.positive (hd : Determines a ρ) {ν : ℕ → ProbabilityMeasure ℝ}
    (hv : ∀ i (k : ℕ), MemLp id k (ν i : Measure ℝ))
    (hm : ∀ k, Tendsto (fun i => raw (ν i : Measure ℝ) k) atTop (𝓝 (a k))) {t : ℝ}
    (ht : 0 < t) : Tendsto (fun i => charFun (ν i : Measure ℝ) t)
      atTop (𝓝 (charFun (ρ : Measure ℝ) t)) := by
  obtain ⟨hp,hq⟩ := hd t ht
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : 0 < ε/3 := by positivity
  obtain ⟨s,hs,hp',hq'⟩ := ((eventually_gt_atTop 0).and
    ((Metric.tendsto_nhds.mp hp (ε/3) he).and (hq.eventually (gt_mem_nhds he)))).exists
  have he' := (tendsto_errorBound hm t s).eventually (gt_mem_nhds hq')
  filter_upwards [Metric.tendsto_nhds.mp (tendsto_trunc hm t s) (ε/3) he,he'] with i hi hj
  have hb := (trunc_bound (hv i) ht hs).trans_lt hj
  rw [← dist_eq_norm] at hb
  exact (dist_triangle4 _ _ _ _).trans_lt <| (add_lt_add (add_lt_add hb hi) hp').trans_eq
    (by ring)

theorem Determines.weak (hd : Determines a ρ) {ν : ℕ → ProbabilityMeasure ℝ}
    (hv : ∀ i (k : ℕ), MemLp id k (ν i : Measure ℝ))
    (hm : ∀ k, Tendsto (fun i => raw (ν i : Measure ℝ) k) atTop (𝓝 (a k))) :
    Tendsto ν atTop (𝓝 ρ) := by
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro t
  rcases lt_trichotomy t 0 with ht|ht|ht
  · have he := (Complex.continuous_conj.tendsto _).comp (hd.positive hv hm (neg_pos.mpr ht))
    simpa only [Function.comp_def,charFun_neg,starRingEnd_self_apply] using he
  · subst t
    simp
  exact hd.positive hv hm ht


end Wick

end Subthree.Frob
