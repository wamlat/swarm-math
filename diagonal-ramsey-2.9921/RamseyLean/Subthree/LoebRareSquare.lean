import Subthree.LossBinary

/-! A uniformly square-integrable bound in the finite graphs controls the mean on a sequence of rare events. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}

variable [∀ i, Fintype (W i)] {μ : ∀ i, Weights (W i)} {Z : ∀ i, W i → ℝ}
  {T : ℕ → Event W} {ε : ℝ}

lemma Square.rare (hz : Square μ Z) (ht : Tendsto (fun m => prob μ (T m)) atTop (𝓝 0))
    (he : 0 < ε) :
    ∀ᶠ m in atTop, ∀ᶠ i in U, (μ i).mean (fun w => mark (T m) i w * Z i w) ≤ ε := by
  obtain ⟨C,hc⟩ := hz
  have hh := ht.mul_const |C|
  rw [zero_mul] at hh
  filter_upwards [hh.eventually (gt_mem_nhds (sq_pos_of_pos he))] with m hm
  filter_upwards [hc,((prob_lim μ (T m)).mul_const |C|).eventually (gt_mem_nhds hm)]
    with i hi hu
  have hb := Variation.cs (μ i) (mark (T m) i) (Z i)
  have hd (w : W i) : mark (T m) i w ^ 2 = mark (T m) i w := by
    unfold mark
    split <;> norm_num
  simp_rw [hd] at hb
  have hs := hb.trans (mul_le_mul_of_nonneg_left
    (((le_abs_self _).trans hi).trans (le_abs_self _))
      ((μ i).mean_nonneg (mark_nn _ _)))
  exact (le_of_sq_le_sq (le_trans hs hu.le) he.le)

end Subthree.Frob.Loeb
