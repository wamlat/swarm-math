import Subthree.LoebIntegral

/-! The same integral theorem on every internal event, including null events. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
variable {f : ∀ i, W i → ℝ} {g : Point W → ℝ} {x : Point W} {C δ : ℝ}
variable [∀ i, Fintype (W i)] [∀ i, Nonempty (W i)] {μ : ∀ i, Weights (W i)}

def masked (E : Event W) (f : ∀ i, W i → ℝ) (i : ℕ) (w : W i) := mark E i w * f i w

omit [∀ i, Nonempty (W i)] in
lemma Square.masked (h : Square μ f) (E : Event W) : Square μ (Loeb.masked E f) := by
  apply Bounded.mono h
  apply Eventually.of_forall
  intro i
  rw [abs_of_nonneg ((μ i).mean_nonneg fun _ => sq_nonneg _)]
  apply Weights.mean_mono
  intro w
  by_cases hw : w ∈ E i <;> simp [Loeb.masked,mark,hw,sq_nonneg]

lemma Converges.masked (h : Converges μ f g) (E : Event W) :
    Converges μ (Loeb.masked E f) ((lift E).indicator g) := by
  filter_upwards [h] with x hx
  by_cases he : x ∈ lift E
  · rw [Set.indicator_of_mem he]
    apply hx.congr'
    filter_upwards [(mem x E).mp he] with i hi
    simp [sampled,Loeb.masked,mark,hi]
  rw [Set.indicator_of_notMem he]
  apply tendsto_const_nhds.congr'
  filter_upwards [Ultrafilter.eventually_not.mpr (mt (mem x E).mpr he)] with i hi
  simp [sampled,Loeb.masked,mark,hi]

theorem Converges.on_event (h : Converges μ f g) (hb : Square μ f) (E : Event W) :
    Tendsto (fun i => (μ i).mean (Loeb.masked E f i)) U (𝓝 (∫ x in lift E, g x ∂law μ)) := by
  rw [← integral_indicator (measurable_lift E)]
  exact (h.masked E).integral (hb.masked E)

end Subthree.Frob.Loeb
