import Subthree.LoebFirst

/-! Tightness gives almost surely finite scalar limits. An eventual first moment bound suffices. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
variable {f : ∀ i, W i → ℝ} {g : Point W → ℝ} {x : Point W} {C δ : ℝ}
variable [∀ i, Fintype (W i)] [∀ i, Nonempty (W i)] {μ : ∀ i, Weights (W i)}

def tail (f : ∀ i, W i → ℝ) (M : ℝ) : Event W := fun i => {w | M < |f i w|}

theorem converges_tight (h : ∀ ε : ℝ, 0 < ε → ∃ M, prob μ (tail f M) < ε) :
    Converges μ f (value f) := by
  let S := {x | ¬Tendsto (sampled f x) U (𝓝 (value f x))}
  rw [Converges,ae_iff]
  apply (measureReal_eq_zero_iff (μ := law μ) (s := S)).mp
  refine le_antisymm (le_of_not_gt fun ht => ?_) measureReal_nonneg
  obtain ⟨M,hm⟩ := h _ ht
  have hs : S ⊆ lift (tail f M) := by
    intro x hx
    rw [mem]
    have hn : ¬∀ᶠ i in U, |sampled f x i| ≤ M :=
      fun hi => hx (Bounded.converges ⟨M,hi⟩)
    exact (Ultrafilter.eventually_not.mpr hn).mono fun _ hi => lt_of_not_ge hi
  have hh := measureReal_mono (μ := law μ) hs
  rw [measureReal_def (s := lift _),law_lift,ENNReal.toReal_ofReal (prob_nn μ _)] at hh
  exact hm.not_ge hh

omit [∀ i, Nonempty (W i)] in
lemma tail_le (hb : ∀ᶠ i in U, (μ i).mean (fun w => |f i w|) ≤ C) (M : ℝ) :
    M * prob μ (tail f M) ≤ C := by
  apply le_of_tendsto ((prob_lim μ (tail f M)).const_mul M)
  filter_upwards [hb] with i hi
  rw [← Weights.mean_scale]
  apply le_trans _ hi
  apply Weights.mean_mono
  intro w
  by_cases h : M < |f i w|
  · simpa [mark,tail,h] using h.le
  · simp [mark,tail,h]

theorem converges_first (hb : ∀ᶠ i in U, (μ i).mean (fun w => |f i w|) ≤ C) :
    Converges μ f (value f) := by
  apply converges_tight
  intro ε he
  obtain ⟨M,hm⟩ := exists_gt (max 0 (C / ε))
  refine ⟨M,lt_of_mul_lt_mul_left ((tail_le hb M).trans_lt ?_) (le_max_left _ _ |>.trans hm.le)⟩
  exact (div_lt_iff₀ he).mp (lt_of_le_of_lt (le_max_right _ _) hm)

end Subthree.Frob.Loeb
