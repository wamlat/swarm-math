import Subthree.RunLocalPosition

/-! The value of a finite approximation can be read from any record containing all its coordinates. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Overlaps Real Filter Finset Observe Ultra Weighted Labels Cells MeasureTheory Loeb
open scoped Topology Classical
variable {W : ℕ → Type} [∀ i, Fintype (W i)] {μ : ∀ i, Weights (W i)}
  {n : ℕ → ℕ} {r s i : ℕ}
variable {B : Input μ n} {w : Pair W i}
variable [∀ i, Nonempty (W i)]
  {Ω : Type} [MeasurableSpace Ω] {Y : Point (Pair W) → Ω} {H : Ω → History}
variable {V : Paths Ω}
variable [∀ i, DecidableEq (W i)] {D : Series μ n}

def Series.onMark (D : Series μ n) (m : ℕ) (j : Bool) (h : D.depth m j ≤ s) (z : Mark s) :=
  ∑ a, (D.batch m j).c a *
    (z ⟨D.loc m j a,Nat.lt_succ_of_le ((D.loc_le m j a).trans h)⟩:ℝ)

omit [∀ i, Nonempty (W i)] in
lemma Series.on_cut (D : Series μ n) (m : ℕ) (j : Bool) (h : D.depth m j ≤ s) (y : Space) :
    D.onMark m j h (cut s y) = D.value m j y := rfl

omit [∀ i, Nonempty (W i)] in
lemma Series.on_track (D : Series μ n) (V : Paths Ω) (m : ℕ) (j : Bool) (h : D.depth m j ≤ s)
    (ω : Ω) (k : ℕ) :
    D.onMark m j h ((V.data ω s).entry k) = D.value m j (V.track k ω) := by
  rw [← V.cut_track,D.on_cut]

end Subthree.Frob.Prefix
