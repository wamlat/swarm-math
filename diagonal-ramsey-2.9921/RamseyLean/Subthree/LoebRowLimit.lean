import Subthree.LoebReadRows

/-! An arbitrary prescribed bounded row variable is visible on the type space, separately on either row. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open Tensor.Rooted
variable {p : ℕ → Level W} {n m : ℕ}
variable {r : ∀ i, W i → ℝ}

theorem Sees.recovers (h : Sees p r) (b : Bool) :
    ∃ u : Types p → ℝ, Measurable u ∧
      ∀ x : Point (Pair W), Bounded (sampled (row b r) x) →
        Tendsto (sampled (row b r) x) U (𝓝 (u (project p x))) := by
  choose u hu he using fun n => finite_read (h n) (grid n).decode b
  refine ⟨pointLimit u,Measurable.liminf hu,?_⟩
  intro x hx
  have ht : Tendsto (fun n => u n (project p x)) atTop (𝓝 (value (row b r) x)) :=
    (grid_lim hx.converges).congr' (Eventually.of_forall fun n => (he n x).symm)
  rw [pointLimit,ht.liminf_eq]
  exact hx.converges

variable [∀ i, Fintype (W i)] [∀ i, Nonempty (W i)] (μ : ∀ i, Weights (W i))

omit [∀ i, Nonempty (W i)] in
lemma row_mean (b : Bool) (r : ∀ i, W i → ℝ) (i : ℕ) :
    (draws μ i).mean (row b r i) = (μ i).mean (r i) := by
  refine (Wick.squared_mean _ (fun u v => r i (chooseRow b (u,v)))).trans ?_
  cases b
  · simp [chooseRow,Weights.avg_rows,Weights.mean_const]
  · simp [chooseRow,Weights.avg_rows,Weights.mean_const]

lemma Sees.reader {C : ℝ} (h : Sees p r) (b : Bool)
    (hb : ∀ᶠ i in U, (μ i).mean (fun w => |r i w|) ≤ C) :
    ∃ u : Types p → ℝ, Measurable u ∧
      Converges (draws μ) (row b r) (fun x => u (project p x)) := by
  obtain ⟨u,hu,he⟩ := h.recovers b
  have hl : Converges (draws μ) (row b r) (value (row b r)) := by
    apply converges_first (C := C)
    filter_upwards [hb] with i hi
    exact (row_mean μ b (fun i w => |r i w|) i).le.trans hi
  exact ⟨u,hu,hl.mono fun x hx => he x (of_limit hx)⟩

end Subthree.Frob.Loeb
