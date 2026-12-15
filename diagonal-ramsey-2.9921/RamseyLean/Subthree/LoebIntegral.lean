import Subthree.LoebSquare

/-! The ultralimit of graph means equals the integral of the sample limit under an eventual second moment bound. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
variable {f : ∀ i, W i → ℝ} {g : Point W → ℝ} {x : Point W} {C δ : ℝ}
variable [∀ i, Fintype (W i)] [∀ i, Nonempty (W i)] {μ : ∀ i, Weights (W i)}

lemma Converges.round_integrals (h : Converges μ f g) (hi : Integrable g (law μ)) :
    Tendsto (fun n => ∫ x, (grid n).round f x ∂law μ) atTop (𝓝 (∫ x, g x ∂law μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun x => 2 * |g x|)
    (fun n => (label_meas ((grid n).tags f) (grid n).decode).aestronglyMeasurable)
    (hi.abs.const_mul _) ?_ (h.mono fun _ hx => grid_lim hx)
  intro n
  filter_upwards [h] with x hx
  rw [Real.norm_eq_abs]
  exact (grid n).dominated hx

theorem Converges.integral (h : Converges μ f g) (hb : Square μ f) :
    Tendsto (fun i => (μ i).mean (f i)) U (𝓝 (∫ x, g x ∂law μ)) := by
  obtain ⟨C,hc⟩ := hb.bound
  have ht := h.round_integrals (h.integrable hb.first.choose_spec)
  have hd := step_lim.mul_const C
  rw [zero_mul] at hd
  rw [Metric.tendsto_nhds]
  intro ε he
  have he' : 0 < ε/3 := by positivity
  obtain ⟨n,hn,hn'⟩ := ((hd.eventually (gt_mem_nhds he')).and
    (Metric.tendsto_nhds.mp ht _ he')).exists
  have ha := label_limit μ ((grid n).tags f) (grid n).decode
  filter_upwards [hc,Metric.tendsto_nhds.mp ha _ he'] with i hi hj
  have he₁ := ((grid n).error_mean (by unfold step; positivity) hi).trans_lt hn
  exact (dist_triangle4 _ _ _ _).trans_lt
    ((add_lt_add (add_lt_add he₁ hj) hn').trans_le (by linarith))

theorem Square.integral (hb : Square μ f) :
    Tendsto (fun i => (μ i).mean (f i)) U (𝓝 (∫ x, value f x ∂law μ)) :=
  hb.converges.integral hb

end Subthree.Frob.Loeb
