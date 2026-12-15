import Subthree.LoebTight

/-! Bounds on mean absolute deviations for the finite approximations. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
variable {f : ∀ i, W i → ℝ} {g : Point W → ℝ} {x : Point W} {C δ : ℝ}
variable [∀ i, Fintype (W i)] [∀ i, Nonempty (W i)] {μ : ∀ i, Weights (W i)}

def Square (μ : ∀ i, Weights (W i)) (f : ∀ i, W i → ℝ) :=
  Bounded fun i => (μ i).mean (fun w => f i w ^ 2)

omit [∀ i, Nonempty (W i)] in
lemma Square.bound (h : Square μ f) :
    ∃ C : ℝ, ∀ᶠ i in U, (μ i).mean (fun w => 1 + f i w ^ 2) ≤ C := by
  obtain ⟨K,hk⟩ := h
  refine ⟨1+K,?_⟩
  filter_upwards [hk] with i hi
  rw [Weights.mean_add,Weights.mean_const]
  exact add_le_add_right ((le_abs_self _).trans hi) 1

omit [∀ i, Nonempty (W i)] in
lemma Square.first (h : Square μ f) :
    ∃ C : ℝ, ∀ᶠ i in U, (μ i).mean (fun w => |f i w|) ≤ C := by
  obtain ⟨K,hk⟩ := h.bound
  exact ⟨K,hk.mono fun i hi =>
    ((μ i).mean_mono fun w => (show |f i w| ≤ 1 + f i w ^ 2 by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (f i w - 1),sq_nonneg (f i w + 1)])).trans hi⟩

lemma Square.converges (h : Square μ f) : Converges μ f (value f) :=
  converges_first h.first.choose_spec

omit [∀ i, Nonempty (W i)] in
lemma Grid.error_mean (D : Grid δ) (hd : 0 ≤ δ) {i : ℕ}
    (h : (μ i).mean (fun w => 1 + f i w ^ 2) ≤ C) :
    dist ((μ i).mean (f i)) ((μ i).mean (fun w => D.decode (D.tags f i w))) ≤ δ*C := by
  rw [Real.dist_eq,← Weights.mean_sub]
  apply (Residual.Pivot.mean_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left h hd)
  rw [← Weights.mean_scale]
  exact (μ i).mean_mono fun w => D.error _

end Subthree.Frob.Loeb
