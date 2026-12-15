import Subthree.TileEntry

/-! Integer square root enclosures. The last arithmetic mean bounds
the root from above for any starting point. Earlier iterations
increase precision without affecting the validity of the bound. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Sampling
open scoped FourierTransform ComplexConjugate

namespace Cells
open Kernel

namespace Values

namespace Series

namespace Vertex

namespace Root

def advance (s x : ℕ) := (s + (x+1)^2)/(2*(x+1)) + 1

def hi (a b : ℕ) :=
  let s := a^2+b^2
  advance s (advance s (advance s (advance s (a+b))))

def lo (a b : ℕ) := max (max a b) ((a^2+b^2)/hi a b)

lemma advance_sq (s x : ℕ) : s ≤ (advance s x)^2 := by
  have hh := (Round.floor_bounds (s+(x+1)^2) (2*(x+1)) (by positivity)).2
  have he : (s:ℝ) + (x+1:ℝ)^2 ≤ (advance s x:ℝ)*(2*(x+1:ℝ)) := by
    rw [div_le_iff₀ (by positivity)] at hh
    unfold advance
    push_cast at hh ⊢
    exact hh
  have ht : (s:ℝ) ≤ (advance s x:ℝ)^2 := by
    nlinarith only [he,sq_nonneg ((x+1:ℝ) - advance s x)]
  exact_mod_cast ht

lemma hi_sq (a b : ℕ) : a^2+b^2 ≤ hi a b ^ 2 := advance_sq _ _

lemma lo_sq (a b : ℕ) : lo a b ^ 2 ≤ a^2+b^2 := by
  let q := (a^2+b^2)/hi a b
  have ha : 0 < hi a b := Nat.succ_pos _
  have hb : q * hi a b ≤ a^2+b^2 := Nat.div_mul_le_self _ _
  have hc : q ≤ hi a b := by
    apply (Nat.mul_le_mul_right_iff ha).mp
    rw [← sq]
    exact hb.trans (hi_sq a b)
  change max (max a b) q ^ 2 ≤ _
  rcases le_total (max a b) q with he|he
  · rw [max_eq_right he,sq]
    exact (Nat.mul_le_mul_left _ hc).trans hb
  rw [max_eq_left he]
  rcases le_total a b with he|he
  · rw [max_eq_right he]
    exact Nat.le_add_left _ _
  rw [max_eq_left he]
  exact Nat.le_add_right _ _

lemma lo_pos {a : ℕ} (h : 0 < a) (b : ℕ) : 0 < lo a b :=
  h.trans_le ((le_max_left a b).trans (le_max_left _ _))

end Root

end Vertex

end Series

end Values

end Cells

end Sampling

end Subthree.Marginal.Extreme
