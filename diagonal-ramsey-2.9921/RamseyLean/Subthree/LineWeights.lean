import Subthree.LineYield

/-! Each coordinate of the relation can be used as a fractional prediction of that coordinate. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W L A : Type} [Fintype W] [Fintype L] [Fintype A]
  {μ : Weights W} {u : W → L → ℝ} {n k d t : ℕ} {C : ℝ}

structure Lines (w : (Fin (d+1) → L) → ℝ) : Prop where
  pos : ∀ a, 0 ≤ w a
  bound : ∀ a i, (∑ z, w (Function.update a i z)) ≤ 1

omit [Fintype L] in
lemma record_inj : Function.Injective (fun a : Fin d → L => some ∘ a) :=
  fun _ _ h => funext fun i => Option.some.inj (congrFun h i)

def prediction (w : (Fin (d+1) → L) → ℝ) (l : L) : (Fin d → Option L) → ℝ :=
  Function.extend (fun a => some ∘ a) (fun b => w (Observe.cons l b)) (fun _ => 0)

omit [Fintype L] in
lemma prediction_hit (w : (Fin (d+1) → L) → ℝ) (l : L) (b : Fin d → L) :
    prediction w l (some ∘ b) = w (Observe.cons l b) := record_inj.extend_apply _ _ _

omit [Fintype L] in
lemma prediction_null (w : (Fin (d+1) → L) → ℝ) (l : L) {a : Fin d → Option L}
    (ha : ¬ ∃ b, some ∘ b = a) : prediction w l a = 0 :=
  Function.extend_apply' _ _ a ha

variable {w : (Fin (d+1) → L) → ℝ}

lemma Lines.prediction_pos (h : Lines w) (l : L) (a : Fin d → Option L) :
    0 ≤ prediction w l a := by
  by_cases ha : ∃ b, some ∘ b = a
  · obtain ⟨b,rfl⟩ := ha
    rw [prediction_hit]
    apply h.pos
  rw [prediction_null _ _ ha]

lemma Lines.prediction_sum (h : Lines w) (a : Fin d → Option L) :
    ∑ l, prediction w l a ≤ 1 := by
  by_cases ha : ∃ b, some ∘ b = a
  · obtain ⟨b,rfl⟩ := ha
    simp only [prediction_hit]
    cases isEmpty_or_nonempty L with
    | inl he => simp
    | inr he =>
      obtain ⟨l⟩ := he
      have hu (x : L) : Function.update (Observe.cons l b) 0 x = Observe.cons x b := by
        ext j
        cases j using Fin.cases <;> simp [Observe.cons]
      simpa only [hu] using h.bound (Observe.cons l b) 0
  simp [fun l => prediction_null w l ha]

end Subthree.Labels
