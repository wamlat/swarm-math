import Subthree.ListRemainder

/-! Propagate the ordinary and the improved one-row estimates at the chosen list length. -/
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

variable {N L₀ H : ℝ} 

lemma Prepared.single_cost (h : Prepared μ t Z b c d) (hs : S.Nonempty) :
    single μ t Z S ≤ (c*d)*‖Z‖ :=
  (Residual.Localize.image_energy (h.operator _ hs) h.bound
    (slice_norm Z S).le h.cost (h.moment _ hs)).trans_eq (by ring)

lemma Prepared.list_cost (h : Prepared μ t Z b c d) (hs : S.Nonempty)
    (hl : 1 ≤ L₀) (hn : n*L₀ ≤ N) (hb : n*b ≤ 1) (hz : ‖Z‖ ≤ H*N) :
    multiple μ t Z S n ≤ (c*d*H + overhead A c d)*(n*N) := by
  have h₀ := zero_lt_one.trans_le hl
  have he := (le_abs_self _).trans (h.list_error hs h₀ hn hb)
  have hN := (mul_nonneg (Nat.cast_nonneg n) h₀.le).trans hn
  have hi := div_le_self (mul_nonneg (overhead_nonneg A c d)
    (mul_nonneg (Nat.cast_nonneg n) hN)) hl
  have hh := mul_le_mul_of_nonneg_left ((h.single_cost hs).trans
    (mul_le_mul_of_nonneg_left hz (mul_nonneg h.bound h.cost))) (Nat.cast_nonneg n)
  linarith only [hh,he.trans hi]

lemma Prepared.list_small (h : Prepared μ t Z b c d) (hs : S.Nonempty)
    (hl : 0 < L₀) (hn : n*L₀ ≤ N) (hb : n*b ≤ 1)
    (hz : single μ t Z S ≤ H*N/L₀) :
    multiple μ t Z S n ≤ (H + overhead A c d)*(n*N)/L₀ := by
  have he := sub_le_iff_le_add'.mp ((le_abs_self _).trans (h.list_error hs hl hn hb))
  exact (he.trans (add_le_add (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg n))
    le_rfl)).trans_eq (by ring)

end Slots

end Subthree.Frob
