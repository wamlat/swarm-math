import Subthree.InteractionReduction

/-! A finite recursion in the number of slots suffices for all of the interaction bounds. -/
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

def splitPrice (A : Type) [Fintype A] (c d : ℝ) : ℕ → ℝ
  | 0 => 0
  | r+1 => (c*d)^2 + (Fintype.card (Finset A):ℝ)^2 * splitPrice A c d r

omit [DecidableEq A] in
lemma splitPrice_nonneg (A : Type) [Fintype A] (c d : ℝ) (r : ℕ) :
    0 ≤ splitPrice A c d r := by
  induction r with
  | zero => rw [splitPrice]
  | succ r ih =>
    rw [splitPrice]
    positivity

lemma count_cuts (S : Finset A) (ha : 0 ≤ a) :
    (cuts S).card^2*a ≤ (Fintype.card (Finset A):ℝ)^2*a := by
  have hh : ((cuts S).card:ℝ) ≤ Fintype.card (Finset A) := by
    exact_mod_cast Finset.card_le_univ (cuts S)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hh 2) ha

omit [Nonempty I] in
lemma increment_mono {F : Coupling.Lists W I} {g : W → Vec I}
    (h : Increment μ F g n a) (ha : a ≤ b) : Increment μ F g n b := by
  obtain ⟨H,hs,he⟩ := h
  exact ⟨H,hs,he.trans ha⟩

lemma cut_inside (hb : B ∈ cuts S) : B ∈ cuts univ :=
  mem_cuts.mpr ⟨cut_left hb,(mem_cuts.mp hb).2.trans_subset (subset_univ _)⟩

structure Prepared (μ : Weights W) (t : W → Table A I) (Z : Matrix J (A → I) ℝ)
    (b c d : ℝ) : Prop where
  centered : RowCentered μ t
  bound : 0 ≤ c
  cost : 0 ≤ d
  fee : 0 ≤ b
  operator : ∀ S, S.Nonempty → Op (slice Z S) c
  moment : ∀ S, S.Nonempty → gramMoment μ (oneRow t S) 2 ≤ d^2
  variance : ∀ S ∈ cuts univ, Residual.Variance μ (oneRow t S) b

end Slots

end Subthree.Frob
