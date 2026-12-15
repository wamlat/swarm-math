import Subthree.RunOverlapFourth

/-! A signed weight can be kept in the integrals when the joint product with the dominating variable has bounded second moments. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open Tensor Tensor.Rooted
variable {p : ℕ → Level W} {n m : ℕ}
open ProbabilityTheory
variable [∀ i, Fintype (W i)] [∀ i, Nonempty (W i)] {μ : ∀ i, Weights (W i)}
  {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
  {Y : Point (Pair W) → Ω} {f : Ω → ℝ} {g : Types p → ℝ}

variable {K H X : ∀ i, Pair W i → ℝ} {a b c : Ω → ℝ}
  {T : ℕ → ∀ i, Pair W i → ℝ} {F : ℕ → Ω → ℝ}

omit [StandardBorelSpace Ω] [Nonempty Ω] in
lemma Observed.mul_score (ha : Observed μ Y K a) (hb : Observed μ Y H b) :
    Observed μ Y (fun i w => K i w * H i w) (fun ω => a ω * b ω) := by
  refine ⟨ha.meas.mul hb.meas,?_⟩
  filter_upwards [ha.conv,hb.conv] with _ h1 h2
  exact h1.mul h2

theorem Observed.weighted_limit (ha : Observed μ Y K a) (ht : ∀ r, Observed μ Y (T r) (F r))
    (hb : Observed μ Y H b) (hc : Observed μ Y X c)
    (hs : Square (draws μ) (fun i w => H i w * X i w))
    (p : ℕ → Level W) (hy : AEMeasurable Y (pairLaw μ))
    (hm : ∀ r i w, 0 ≤ T r i w ∧ T r i w ≤ H i w)
    (he : ∀ᵐ x ∂pairLaw μ, ∀ᶠ r in atTop, ∀ᶠ i in U, T r i (x.val i) = K i (x.val i)) :
    ∀ᵐ z ∂typesLaw μ p, Tendsto (fun r => ∫ ω, F r ω * c ω ∂kernel μ p Y z) atTop
      (𝓝 (∫ ω, a ω * c ω ∂kernel μ p Y z)) := by
  refine stable_integral p hy (F := fun r ω => F r ω * c ω) (f := fun ω => a ω * c ω)
    (fun r => (ht r).meas.mul hc.meas) (ha.meas.mul hc.meas)
    (b := fun ω => |b ω * c ω|) (continuous_abs.measurable.comp (hb.meas.mul hc.meas))
    ((hb.mul_score hc).conv.integrable hs.first.choose_spec).abs ?_ ?_
  · intro r
    filter_upwards [(ht r).bound hb (hm r)] with _ hh
    rw [abs_mul,abs_mul]
    exact mul_le_mul_of_nonneg_right (hh.trans (le_abs_self _)) (abs_nonneg _)
  filter_upwards [ha.stable ht he] with _ hh
  exact hh.mono fun _ hi => congrArg (· * _) hi

end Subthree.Frob.Loeb
