import Subthree.LoebRegionSum

/-! Weighted expectations on the internal rectangles are the original finite row sums. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}

variable [∀ i, Fintype (W i)] (μ : ∀ i, Weights (W i))

def fin (E : Event W) (i : ℕ) : Finset (W i) := univ.filter (· ∈ E i)

lemma finite_box (E F : Event W) (K : ∀ i, W i → W i → ℝ) (i : ℕ) :
    (draws μ i).mean (masked (box E F) (fun i w => K i w.1 w.2) i) =
      Averaging.rect (μ i) (μ i) (K i) (fin E i) (fin F i) := by
  simp only [Weights.mean,draws,Wick.squared,Fintype.sum_prod_type,masked,mark,
    Averaging.rect,fin,sum_filter]
  apply sum_congr rfl
  intro u _
  by_cases hu : u ∈ E i
  · simp [box,hu,ite_mul,mul_ite]
  · simp [box,hu]

lemma finite_mass (E F : Event W) (i : ℕ) :
    (draws μ i).mean (mark (box E F) i) =
      ES.mass (μ i) (fin E i) * ES.mass (μ i) (fin F i) := by
  have ht := finite_box μ E F (fun _ _ _ => 1) i
  have he : masked (box E F) (fun _ _ => 1) i = mark (box E F) i := by
    funext w; simp [masked]
  rw [← he,ht,ES.mass,ES.mass,sum_mul]
  simp only [Averaging.rect,mul_one,mul_sum]

end Subthree.Frob.Loeb
