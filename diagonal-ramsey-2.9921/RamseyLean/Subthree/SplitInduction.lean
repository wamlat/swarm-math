import Subthree.SplitConstants

/-! An interaction on a block is bounded by the independent cost and interactions on strict subsets. -/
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

lemma split_step (hb : B ∈ cuts S) (hn : n*b ≤ 1) (ha : 0 ≤ a)
    (hh : ∀ C ∈ cuts (S \ B), ∀ m < n,
      splitCost μ t (S \ C) B (slice Z (S \ C)) m ≤ m*a) :
    splitCost μ t S B (slice Z S) n ≤ n*((c*d)^2 + (Fintype.card (Finset A):ℝ)^2*a) := by
  have hu := cut_left (cut_right hb)
  have hv := cut_left hb
  have hi := load_energy (cut_sub hb) h.bound h.cost (h.operator _ hv) (h.operator _ hu)
    (h.moment _ hv) (h.moment _ hu)
  have hp := (h.centered.process hu).map (loadRow μ t Z (cut_sub hb))
  rw [split_eq μ t Z (cut_sub hb)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add hi le_rfl) (Nat.cast_nonneg n))
  apply hp.linear
  intro m hm
  apply increment_mono _ (count_cuts (S \ B) ha)
  apply h.centered.increment hu
  intro C hc
  have he := h.variance _ (cut_inside hc)
  apply (load_split hb hc Z m he).trans
  apply (mul_le_mul_of_nonneg_left (hh C hc m hm) h.fee).trans
  have hn' := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm.le) h.fee).trans hn
  rw [← mul_assoc,mul_comm b]
  exact mul_le_of_le_one_left ha hn'

end Prepared

end Slots

end Subthree.Frob
