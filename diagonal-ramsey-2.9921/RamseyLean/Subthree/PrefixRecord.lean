import Subthree.PrefixRestriction

/-! A finite ordered record stores every group profile with its multiplicity. Records at all prefix lengths form a standard Borel space. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Overlaps Real Filter Finset Observe Ultra Weighted Labels Cells MeasureTheory Loeb
open scoped Topology Classical
variable {W : ℕ → Type} [∀ i, Fintype (W i)] {μ : ∀ i, Weights (W i)}
  {n : ℕ → ℕ} {r s i : ℕ}
variable {B : Input μ n} {w : Pair W i}

structure Snapshot (r : ℕ) where
  size : ℕ
  tags : Fin size → Mark r

instance (r : ℕ) : Countable (Snapshot r) := by
  let f (s : Snapshot r) : Σ n, Fin n → Mark r := ⟨s.size,s.tags⟩
  apply Function.Injective.countable (f := f)
  rintro ⟨a,u⟩ ⟨b,v⟩ h
  change (⟨a,u⟩ : Σ n, Fin n → Mark r) = ⟨b,v⟩ at h
  cases h
  rfl

instance (r : ℕ) : MeasurableSpace (Snapshot r) := ⊤

instance (r : ℕ) : DiscreteMeasurableSpace (Snapshot r) := ⟨fun _ => trivial⟩

instance (r : ℕ) : Inhabited (Snapshot r) := ⟨0,Fin.elim0⟩

abbrev History := ∀ r : ℕ, Snapshot r

lemma history_borel : StandardBorelSpace History := inferInstance

def Snapshot.entry (T : Snapshot r) (k : ℕ) : Mark r :=
  if h : k < T.size then T.tags ⟨k,h⟩ else 0

lemma Snapshot.entry_val (T : Snapshot r) (j : Fin T.size) :
    T.entry j.val = T.tags j := dite_eq_left j.isLt

end Subthree.Frob.Prefix
