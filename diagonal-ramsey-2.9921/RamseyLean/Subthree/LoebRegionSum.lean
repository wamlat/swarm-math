import Subthree.LoebCylinders

/-! Disjoint decomposition of each graph type event into label rectangles, with an arbitrary weight. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}

variable (P : Level W) (S : Set (P.Label × P.Label))

def rectangle (a : P.Label × P.Label) := box (P.event a.1) (P.event a.2)

lemma region_mark (i : ℕ) (w : Pair W i) :
    mark (region P S) i w = ∑ a : S, mark (rectangle P a.val) i w := by
  have he (a : S) : mark (rectangle P a.val) i w =
      if (P.tag i w.1,P.tag i w.2) = a.val then 1 else 0 := by
    simp [mark,rectangle,box,Level.event,Prod.ext_iff]
  simp only [he]
  by_cases h : (P.tag i w.1,P.tag i w.2) ∈ S
  · rw [sum_eq_single (⟨_,h⟩ : S)]
    · simp [mark,region,links,h]
    · intro b _ hb
      exact ite_eq_right fun hh => hb (Subtype.ext hh.symm)
    · simp
  rw [sum_eq_zero]
  · simp [mark,region,links,h]
  · intro b _
    apply ite_eq_right
    intro hh
    apply h
    rw [hh]
    exact b.property

variable [∀ i, Fintype (W i)] (μ : ∀ i, Weights (W i))

theorem region_sum (F : ∀ i, Pair W i → ℝ) (i : ℕ) :
    (draws μ i).mean (masked (region P S) F i) =
      ∑ a : S, (draws μ i).mean (masked (rectangle P a.val) F i) := by
  simp only [Weights.mean,masked,region_mark,sum_mul,mul_sum]
  rw [sum_comm]

end Subthree.Frob.Loeb
