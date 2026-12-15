import Subthree.LoebRestricted

/-! Every product of rectangular Gram entries has bounded second moment, by doubling all slots. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open Tensor.Rooted
open scoped RealInnerProductSpace
variable {I : ℕ → Type} [∀ i, Fintype (I i)] [Fintype A] [DecidableEq A]
  [∀ i, Fintype (W i)] {μ : ∀ i, Weights (W i)}
  (X Y : Side μ I A)

def entries (i : ℕ) (w : Pair W i) := X.entry Y i w.1 w.2

omit [DecidableEq A] in
lemma repeat_entries (i : ℕ) (u v : W i) :
    (X.take (Prod.snd : Bool × A → A)).entry (Y.take Prod.snd) i u v =
      (X.entry Y i u v)^2 := by
  simp [Side.entry,Side.take,Fintype.prod_prod_type,sq]

theorem entries_square : Square (draws μ) (entries X Y) := by
  let t : Bool × A → A := Prod.snd
  apply Bounded.mono (of_limit (actual_lim (X.take t) (Y.take t)
    (fun _ => Set.univ) (fun _ => Set.univ)))
  apply Eventually.of_forall
  intro i
  rw [abs_of_nonneg ((draws μ i).mean_nonneg fun _ => sq_nonneg _)]
  unfold entries draws
  rw [Wick.squared_mean (μ i) (fun u v => (X.entry Y i u v)^2)]
  simp [actual,mark,t,repeat_entries]

omit [DecidableEq A] in
lemma entries_mask (E F : Event W) (i : ℕ) :
    (draws μ i).mean (masked (box E F) (entries X Y) i) = actual X Y E F i := by
  rw [show masked (box E F) (entries X Y) i =
    (fun w => mark E i w.1 * mark F i w.2 * X.entry Y i w.1 w.2) from by
      funext w; rw [masked,mark_box,entries]]
  exact Wick.squared_mean _ (fun u v => mark E i u * mark F i v * X.entry Y i u v)

end Subthree.Frob.Loeb
