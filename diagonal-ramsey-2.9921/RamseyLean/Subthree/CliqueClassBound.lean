import Subthree.CliqueReplacement

/-! The biased elementary Ramsey bound controls the weighted size of a single class. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset
open scoped Topology

namespace ES
variable {V : Type} [Fintype V] [DecidableEq V]
  {C : Colour V} {W Q S Y Z : Finset V} {μ : Weights V}
  {N k : ℕ} {j : Bool} {p a b c d t δ ε : ℝ}

def patternWeight (p : ℝ) (n : ℕ) := exp ((n:ℝ) * (2*log p))

def cardBound (p : ℝ) (N : ℕ) := exp (-(N:ℝ)*log (1-p) - log p)

omit [Fintype V] in
lemma part_bound (h : C.Bad Y N (k+1)) (hp : 0 < p) (hu : p < 1) :
    (Y.card:ℝ) * patternWeight p k ≤ cardBound p N * p ^ k := by
  have hc := Colour.elementary (sub_pos.mpr hu) (sub_lt_self (1:ℝ) hp) h
  rw [sub_sub_cancel,Nat.cast_add,Nat.cast_one] at hc
  apply (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right zero_le_one).trans hc)
    (exp_pos _).le).trans_eq
  unfold cardBound
  conv_rhs => rhs; rw [← exp_log hp,← exp_nat_mul]
  rw [← exp_add,← exp_add]
  congr 1
  ring

omit [Fintype V] in
lemma Largest.subtotal (h : Largest C W Q) (hs : S ⊆ Q) (hb : C.Avoid true W N)
    (hp : 0 < p) (hu : p < 1) :
    ∑ x ∈ W with misses C Q x = S, patternWeight p (misses C Q x).card ≤ cardBound p N * p^S.card := by
  have he : ∑ x ∈ W with misses C Q x = S, patternWeight p (misses C Q x).card =
      ∑ _x ∈ part C W Q S, patternWeight p S.card := by
    exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
  rw [he,sum_const,nsmul_eq_mul]
  exact part_bound (h.part_bad hs hb) hp hu

end ES

end Subthree
