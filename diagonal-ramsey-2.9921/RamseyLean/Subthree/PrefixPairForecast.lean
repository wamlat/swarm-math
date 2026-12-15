import Subthree.PrefixOutside

/-! Reading the second-slot forecast as the forecast of the selected input pair under its own row law. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Overlaps Real Filter Finset Observe Ultra Weighted Labels Cells MeasureTheory Loeb
open scoped Topology Classical
variable {W : ℕ → Type} [∀ i, Fintype (W i)] {μ : ∀ i, Weights (W i)}
  {n : ℕ → ℕ} {r s i : ℕ}
variable {B : Input μ n} {w : Pair W i}
variable [∀ i, DecidableEq (W i)]

def ListPair.prediction (A : ListPair μ n) (P Q : Partition W n) :=
  (A.rows true).forecastKernel (A.rows false) P Q

lemma pair_prediction (B : Input μ n) (j : Fin (s+1)) (P Q : Partition W n) :
    Lists.projectedPair μ (lists B s true) (lists B s false) (coordinate B j) P Q =
      (B j.val).prediction P Q := by
  simp only [ListPair.prediction,Lists.forecastKernel,Lists.conditioned,
    ListPair.law]
  rfl

def restrictedRow (B : Input μ n) (r : ℕ) (b : Bool) (p : ∀ i, W i → Pos B r i → Prop)
    (i : ℕ) := takeRow ((lists B r b).f i) (p i)

omit [∀ i, DecidableEq (W i)] in
lemma restricted_square (B : Input μ n) (r : ℕ) (p q : ∀ i, W i → Pos B r i → Prop) :
    Square (draws μ) (fun i w =>
      matchesAt (restrictedRow B r true p i) (restrictedRow B r false q i) w.1 w.2) :=
  Lists.take_square (lists B r true) (lists B r false) rfl p q

end Subthree.Frob.Prefix
