import Subthree.LoebQuantize

/-! Approximation on each sample sequence for which the scalar observable has a finite limit. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
variable {f : ∀ i, W i → ℝ} {g : Point W → ℝ} {x : Point W} {C δ : ℝ}

def sampled (f : ∀ i, W i → ℝ) (x : Point W) (i : ℕ) := f i (x.val i)

def value (f : ∀ i, W i → ℝ) (x : Point W) := Ultra.limit (sampled f x)

variable (D : Grid δ)

def Grid.tags (f : ∀ i, W i → ℝ) (i : ℕ) (w : W i) := D.encode (f i w)

def Grid.round (f : ∀ i, W i → ℝ) (x : Point W) :=
  D.decode (label (D.tags f) x)

lemma Grid.dominated {y : ℝ} (h : Tendsto (sampled f x) U (𝓝 y)) :
    |D.round f x| ≤ 2 * |y| := by
  apply ge_of_tendsto (h.abs.const_mul 2)
  filter_upwards [label_spec (D.tags f) x] with i hi
  rw [round,← hi]
  exact D.bound _

lemma Grid.approx {y : ℝ} (h : Tendsto (sampled f x) U (𝓝 y)) :
    |y - D.round f x| ≤ δ * (1 + y^2) := by
  apply le_of_tendsto_of_tendsto (h.sub_const (D.round f x)).abs
    (((h.pow 2).const_add 1).const_mul δ)
  filter_upwards [label_spec (D.tags f) x] with i hi
  rw [round,← hi]
  exact D.error _

def step (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)

def grid (n : ℕ) := Classical.choice (grid_exists (δ := step n) (by unfold step; positivity))

lemma step_lim : Tendsto step atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

lemma grid_lim {y : ℝ} (h : Tendsto (sampled f x) U (𝓝 y)) :
    Tendsto (fun n => (grid n).round f x) atTop (𝓝 y) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  have ht := step_lim.mul_const (1+y^2)
  rw [zero_mul] at ht
  filter_upwards [ht.eventually (gt_mem_nhds he)] with n hn
  rw [dist_comm,Real.dist_eq]
  exact lt_of_le_of_lt ((grid n).approx h) hn

end Subthree.Frob.Loeb
