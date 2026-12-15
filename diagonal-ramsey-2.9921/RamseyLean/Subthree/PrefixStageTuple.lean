import Subthree.PrefixStageRead

/-! Select an ordered tuple using the smaller active set and the larger prefix's decoded groups. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Overlaps Real Filter Finset Observe Ultra Weighted Labels Cells MeasureTheory Loeb
open scoped Topology Classical
variable {W : ℕ → Type} [∀ i, Fintype (W i)] {μ : ∀ i, Weights (W i)}
  {n : ℕ → ℕ} {r s i : ℕ}
variable {B : Input μ n} {w : Pair W i}
variable {q j l d : ℕ}
variable {k : ℕ} {h : q ≤ r} {A : Set (Fin k → Mark r)}

def inspectTuple (B : Input μ n) (h : q ≤ r) (A : Set (Fin k → Mark r))
    (a i : ℕ) (u : Fin k → Pos B q i) (v : Fin k → Patterns a) :=
  let b := embed B h i ∘ u
  let Z := fun l => decodeAt B r a i (b l) (v l)
  (∀ l, Lists.firstIn (order B r) i (b l) (Z l)) ∧ (fun l => markOf B r i (Z l)) ∈ A

def tupleCode (B : Input μ n) (h : q ≤ r) (a i : ℕ) (w : Pair W i)
    (u : Fin k → Pos B q i) :=
  codeAt B r a i w ∘ (embed B h i ∘ u)

def stageTuples (B : Input μ n) (h : q ≤ r) (A : Set (Fin k → Mark r))
    (a i : ℕ) (w : Pair W i) :=
  (choices (active B q i w) k).filter fun u =>
    inspectTuple B h A a i u (tupleCode B h a i w u)

lemma stage_card (B : Input μ n) (h : q ≤ r) (A : Set (Fin k → Mark r))
    (a i : ℕ) (w : Pair W i) :
    (stageTuples B h A a i w).card ≤ (active B q i w).card ^ k :=
  (card_filter_le _ _).trans (choices_bound _ _)

end Subthree.Frob.Prefix
