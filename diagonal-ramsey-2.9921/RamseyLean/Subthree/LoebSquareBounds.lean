import Subthree.RunTotalsMeas

/-! Closure of the graph second moment estimate under domination and scaling. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}

variable [∀ i, Fintype (W i)] {μ : ∀ i, Weights (W i)} {f g : ∀ i, W i → ℝ}

lemma Square.dom (hf : Square μ f) (h : ∀ᶠ i in U, ∀ w, |g i w| ≤ |f i w|) :
    Square μ g := by
  apply Bounded.mono hf
  filter_upwards [h] with i hi
  rw [abs_of_nonneg (Weights.mean_nonneg _ fun _ => sq_nonneg _)]
  apply Weights.mean_mono
  intro w
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hi w) 2

lemma Square.abs (hf : Square μ f) : Square μ (fun i w => |f i w|) :=
  hf.dom (Eventually.of_forall fun _ _ => (abs_abs _).le)

lemma Square.scale (hf : Square μ f) (c : ℝ) : Square μ (fun i w => c * f i w) := by
  unfold Square
  simp only [mul_pow,Weights.mean_scale]
  exact (of_limit (tendsto_const_nhds (x := c^2))).mul hf

lemma Square.plus (hf : Square μ f) (hg : Square μ g) :
    Square μ (fun i w => f i w + g i w) := by
  apply Bounded.mono ((of_limit (tendsto_const_nhds (x := (2:ℝ)))).mul (Bounded.add hf hg))
  apply Eventually.of_forall
  intro i
  rw [abs_of_nonneg (Weights.mean_nonneg _ fun _ => sq_nonneg _),
    ← Weights.mean_add,← Weights.mean_scale]
  apply Weights.mean_mono
  intro w
  nlinarith only [sq_nonneg (f i w - g i w)]

end Subthree.Frob.Loeb
