import Subthree.PrefixRowTag

/-! Two row tags suffice to select exactly the finite-stage tuples. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Overlaps Real Filter Finset Observe Ultra Weighted Labels Cells MeasureTheory Loeb
open scoped Topology Classical
variable {W : ℕ → Type} [∀ i, Fintype (W i)] {μ : ∀ i, Weights (W i)}
  {n : ℕ → ℕ} {r s i : ℕ}
variable {B : Input μ n} {w : Pair W i}
variable {q j l d : ℕ}
variable {k : ℕ} {h : q ≤ r} {A : Set (Fin k → Mark r)}

def tupleTest (B : Input μ n) (h : q ≤ r) (A : Set (Fin k → Mark r)) (a i : ℕ) :
    TwoRow (W i) (Fin k → Pos B q i) (Alphabet k a) where
  tag := rowTag B h a i
  accept u x y := ((x.1 = true ∧ y.1 = true) ∧ Function.Injective u) ∧
    inspectTuple B h A a i u (fun l => (x.2 l,y.2 l))

lemma tupleTest_picks (B : Input μ n) (h : q ≤ r) (A : Set (Fin k → Mark r)) (a i : ℕ)
    (w : Pair W i) :
    (tupleTest B h A a i).picks w = stageTuples B h A a i w := by
  ext u
  rw [TwoRow.picks,mem_filter,and_iff_right (mem_univ _),stageTuples,mem_filter,mem_choices]
  simp only [TwoRow.passes,tupleTest,tag_active,tag_data]

end Subthree.Frob.Prefix
