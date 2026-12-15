import Subthree.LoebFatou

/-! An eventual bound on the graph first moments gives integrability of any finite sample limit. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
variable {f : ∀ i, W i → ℝ} {g : Point W → ℝ} {x : Point W} {C δ : ℝ}
variable [∀ i, Fintype (W i)] [∀ i, Nonempty (W i)] {μ : ∀ i, Weights (W i)}

def Converges (μ : ∀ i, Weights (W i)) (f : ∀ i, W i → ℝ) (g : Point W → ℝ) :=
  ∀ᵐ x ∂law μ, Tendsto (sampled f x) U (𝓝 (g x))

omit [∀ i, Nonempty (W i)] in
lemma Grid.abs_graph (D : Grid δ) {i : ℕ} (hi : (μ i).mean (fun w => |f i w|) ≤ C) :
    (μ i).mean (fun w => ‖D.decode (D.tags f i w)‖) ≤ 2 * C := by
  refine ((μ i).mean_mono (g := fun w => 2 * |f i w|) ?_).trans ?_
  · intro w
    rw [Real.norm_eq_abs]
    exact D.bound _
  rw [Weights.mean_scale]
  exact mul_le_mul_of_nonneg_left hi (by norm_num)

lemma Converges.meas (h : Converges μ f g) : AEStronglyMeasurable g (law μ) :=
  aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => (label_meas ((grid n).tags f) (grid n).decode).aestronglyMeasurable)
    (h.mono fun _ hx => grid_lim hx)

theorem Converges.integrable (h : Converges μ f g)
    (hb : ∀ᶠ i in U, (μ i).mean (fun w => |f i w|) ≤ C) :
    Integrable g (law μ) := by
  refine fatou_int (F := fun n => (grid n).round f) (C := 2*C)
    (h.mono fun _ hx => grid_lim hx) (fun n => label_int _ _ _) ?_
  intro n
  apply le_of_tendsto (label_limit μ ((grid n).tags f) fun a => ‖(grid n).decode a‖)
  exact hb.mono fun _ hi => (grid n).abs_graph hi

end Subthree.Frob.Loeb
