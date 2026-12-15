import Subthree.SplitInduction

/-! Induction on the number of slots bounds each split uniformly in all coordinate dimensions. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

namespace Slots
open scoped Classical

variable {A : Type} [DecidableEq A]
  {B C S U V : Finset A} {P Q R : Finset (Finset A)}
  {a b : ℝ} {f g β γ : Finset A → ℝ}

open Tensor Coupling Overlaps Observe

variable {I J K W V : Type} {x y : A → I}

variable [Fintype A] [Nonempty I]

variable {t : W → Table A I} {n : ℕ}

variable [Fintype I] [Fintype W] {μ : Weights W}

variable [Fintype J] {Z : Matrix J (A → I) ℝ} {c d : ℝ}

namespace Prepared
variable (h : Prepared μ t Z b c d)
include h

lemma split_bound (r : ℕ) (hb : B ∈ cuts S) (hr : S.card ≤ r) (hn : n*b ≤ 1) :
    splitCost μ t S B (slice Z S) n ≤ n*splitPrice A c d r := by
  induction r generalizing B S n with
  | zero => exact False.elim (Nat.not_lt_zero _ ((cut_lt hb).trans_le hr))
  | succ r ih =>
    rw [splitPrice]
    apply h.split_step hb hn (splitPrice_nonneg _ _ _ _)
    intro C hc m hm
    have he := card_lt_card (sdiff_ssubset ((cut_sub hc).trans sdiff_subset) (cut_left hc))
    exact ih (rotated_cut hb hc) (Nat.le_of_lt_succ (he.trans_le hr))
      ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm.le) h.fee).trans hn)

lemma uniform_split (hb : B ∈ cuts S) (hn : n*b ≤ 1) :
    splitCost μ t S B (slice Z S) n ≤ n*splitPrice A c d (Fintype.card A) :=
  h.split_bound _ hb (card_le_univ S) hn

end Prepared

end Slots

end Subthree.Frob
