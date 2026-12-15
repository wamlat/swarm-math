import Subthree.LoebAllWords

/-! Recover any requested finite row observation as a measurable function of the pair of types. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open Tensor.Rooted
variable {p : ℕ → Level W} {n m : ℕ}
variable {r : ∀ i, W i → ℝ}

def chooseRow (b : Bool) {V : Type} (s : V × V) : V := if b then s.1 else s.2

def row (b : Bool) (r : ∀ i, W i → ℝ) (i : ℕ) (w : Pair W i) := r i (chooseRow b w)

lemma chosen_observation (P : Level W) (b : Bool) (x : Point (Pair W)) :
    label (fun i w => P.tag i (chooseRow b w)) x = chooseRow b (observe P x) := by
  apply pick_eq
  filter_upwards [observe_spec P x] with i hi
  rw [← hi]
  cases b <;> rfl

lemma finite_read {P : Level W} (h : ∃ n, P ≤ p n) (g : P.Label → ℝ) (b : Bool) :
    ∃ u : Types p → ℝ, Measurable u ∧
      ∀ x, u (project p x) = g (label (fun i w => P.tag i (chooseRow b w)) x) := by
  obtain ⟨n,hn⟩ := h
  obtain ⟨t,ht⟩ := (show (p n).Finer P from hn)
  let k (w : Labels p n) := g (chooseRow b (Prod.map t t w))
  refine ⟨_,read_meas k,?_⟩
  intro x
  rw [chosen_observation]
  exact congrArg (fun y => g (chooseRow b y)) (observe_follows ht x)

def rowGrid (r : ∀ i, W i → ℝ) (n : ℕ) : Level W where
  Label := (grid n).L
  tag := (grid n).tags r

def Sees (p : ℕ → Level W) (r : ∀ i, W i → ℝ) := ∀ n, ∃ m, rowGrid r n ≤ p m

end Subthree.Frob.Loeb
