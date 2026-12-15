import Subthree.LoebCover

/-! The ultralimit of finite probabilities is well defined and additive on disjoint internal events. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
variable [∀ i, Fintype (W i)] [∀ i, Nonempty (W i)]
  (μ : ∀ i, Weights (W i))

lemma probability_eq (h : lift E = lift F) : prob μ E = prob μ F := by
  apply tendsto_nhds_unique (prob_lim μ E)
  apply (prob_lim μ F).congr'
  filter_upwards [lift_eq.mp h] with i hi
  apply congrArg (μ i).mean
  funext w
  simp [mark,hi]

def mass (S : Set (Point W)) : ℝ≥0∞ :=
  if h : S ∈ ringOf W then ENNReal.ofReal (prob μ (Classical.choose h)) else 0

lemma mass_lift (E : Event W) : mass μ (lift E) = ENNReal.ofReal (prob μ E) := by
  rw [mass,dite_eq_left (internal E),probability_eq μ (Classical.choose_spec (internal E))]

lemma pair_add (hd : Disjoint (lift E) (lift F)) :
    prob μ (fun i => E i ∪ F i) = prob μ E + prob μ F := by
  apply tendsto_nhds_unique (prob_lim μ _)
  apply ((prob_lim μ E).add (prob_lim μ F)).congr'
  filter_upwards [lift_disjoint.mp hd] with i hi
  rw [← Weights.mean_add]
  apply congrArg (μ i).mean
  funext w
  by_cases h : w ∈ E i
  · simp [mark,h,Set.disjoint_left.mp hi h]
  simp [mark,h]

end Subthree.Frob.Loeb
