import Subthree.LoebLabelIntegral

/-! Two independent row draws and their rectangular probabilities. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}

abbrev Pair (W : ℕ → Type) (i : ℕ) := W i × W i

def box (E F : Event W) : Event (Pair W) := fun i => E i ×ˢ F i

lemma mark_box (E F : Event W) (i : ℕ) (w : Pair W i) :
    mark (box E F) i w = mark E i w.1 * mark F i w.2 := by
  by_cases h : w.1 ∈ E i <;> by_cases g : w.2 ∈ F i <;> simp [mark,box,h,g]

def links (P : Level W) : Level (Pair W) where
  Label := P.Label × P.Label
  tag i w := (P.tag i w.1,P.tag i w.2)

lemma links_event (P : Level W) (a b : P.Label) :
    (links P).event (a,b) = box (P.event a) (P.event b) := by
  funext i
  ext w
  simp [Level.event,links,box]

variable [∀ i, Fintype (W i)] (μ : ∀ i, Weights (W i))

def draws (i : ℕ) : Weights (Pair W i) := Wick.squared (μ i)

lemma box_prob (E F : Event W) :
    prob (draws μ) (box E F) = prob μ E * prob μ F := by
  have hh (i : ℕ) : (draws μ i).mean (mark (box E F) i) =
      (μ i).mean (mark E i) * (μ i).mean (mark F i) := by
    rw [show mark (box E F) i = fun w => mark E i w.1 * mark F i w.2 from
      funext (mark_box E F i),draws,Wick.squared_mean (μ i) (fun u v => mark E i u * mark F i v)]
    simp only [Weights.avg_rows,Weights.mean_scale,Weights.mean_right]
  have ht := prob_lim (draws μ) (box E F)
  simp only [hh] at ht
  exact tendsto_nhds_unique ht ((prob_lim μ E).mul (prob_lim μ F))

end Subthree.Frob.Loeb
