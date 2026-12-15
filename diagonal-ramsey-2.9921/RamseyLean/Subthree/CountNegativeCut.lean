import Subthree.PathNumberCut

/-! Negativity of a finite signed approximation only depends on the record up to its last coordinate. -/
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

variable [∀ i, DecidableEq (W i)]

def Series.lowAt (D : Series μ n) (m : ℕ) (j : Bool) (h : D.depth m j ≤ s) :
    Set (Mark s) :=
  {z | ∑ a, (D.batch m j).c a *
    (z ⟨D.loc m j a,Nat.lt_succ_of_le ((D.loc_le m j a).trans h)⟩:ℝ) < 0}

omit [∀ i, Nonempty (W i)] in
lemma Series.below_at (D : Series μ n) (m : ℕ) (j : Bool) (h : D.depth m j ≤ s) :
    below (D.value m j) = cut s ⁻¹' D.lowAt m j h := rfl

lemma Captures.negative_count (h : Captures B Y V.data) (D : Series μ n) (m : ℕ)
    (j : Bool) (hr : r ≤ s) (hd : D.depth m j ≤ s) :
    Observed μ Y ((lists B s true).localCount (lists B s false)
      (selectMark B s {z | inside hr z ∧ z ∈ D.lowAt m j hd}))
      (V.number r (below (D.value m j))) := by
  rw [D.below_at m j hd,show V.number r (cut s ⁻¹' D.lowAt m j hd) =
    fun ω => ((V.data ω s).howMany {z | inside hr z ∧ z ∈ D.lowAt m j hd}:ℝ)
      from funext (V.number_cut hr _)]
  exact h.filter s _

end Subthree.Frob.Prefix
