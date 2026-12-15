import Subthree.SampleTableRead

/-! Summable squared approximation errors allow recovery by a measurable pointwise limit on the common type space. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open Tensor.Rooted Tables
variable {p : ℕ → Level W} {n m : ℕ} {M : ℝ}
variable [∀ i, Fintype (W i)] [∀ i, Nonempty (W i)] {μ : ∀ i, Weights (W i)}

theorem approx_read {K : ∀ i, W i → ℝ} {F : Point W → ℝ} {f : ℕ → Point W → ℝ}
    {J : ℕ → ∀ i, W i → ℝ} {d : ℕ → ℝ} (hs : Summable d)
    (hK : Converges μ K F) (hJ : ∀ m, Converges μ (J m) (f m))
    (he : ∀ m, ∀ᶠ i in U, (μ i).mean (fun w => (K i w - J m i w)^2) ≤ d m) :
    ∀ᵐ x ∂law μ, Tendsto (fun m => f m x) atTop (𝓝 (F x)) := by
  have hc m : Converges μ (fun i w => (K i w - J m i w)^2) (fun x => (F x - f m x)^2) :=
    (hK.and (hJ m)).mono fun x hx => (hx.1.sub hx.2).pow _
  have ha m : ∀ᶠ i in U, (μ i).mean (fun w => |(K i w - J m i w)^2|) ≤ d m := by
    simpa only [abs_of_nonneg (sq_nonneg (_ : ℝ))] using he m
  have hz := summable_error (fun m => (hc m).integrable (ha m))
    (fun _ _ => sq_nonneg _) (hs.mul_left 2) (fun m => (hc m).budget (ha m))
  filter_upwards [hz] with x hx
  have hl := squeeze_sq (f := fun m => F x - f m x) hx (Eventually.of_forall fun _ => le_rfl)
  simpa only [sub_sub_cancel,sub_zero] using hl.const_sub (F x)

end Subthree.Frob.Loeb
