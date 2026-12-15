import Subthree.ListContractions

/-! The list second moment exceeds its one-row part by a controlled nonnegative quantity. -/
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

lemma RowCentered.list_lower (h : RowCentered μ t) (Z : Matrix J (A → I) ℝ)
    (hs : S.Nonempty) (n : ℕ) : n*single μ t Z S ≤ multiple μ t Z S n := by
  unfold multiple single
  induction n with
  | zero =>
    rw [Nat.cast_zero,zero_mul]
    exact energy_nonneg _ _
  | succ n ih =>
    obtain ⟨H,hH⟩ := ((h.process hs).map (slice Z S)).step n
    rw [hH.energy_next,Nat.cast_succ,add_mul,one_mul]
    exact (add_le_add ih le_rfl).trans (le_add_of_nonneg_right
      ((draws n μ).mean_nonneg fun l => energy_nonneg μ (H l)))

theorem Prepared.list_error (h : Prepared μ t Z b c d) (hs : S.Nonempty)
    {N L₀ : ℝ} (hl : 0 < L₀) (hn : n*L₀ ≤ N) (hb : n*b ≤ 1) :
    |multiple μ t Z S n - n*single μ t Z S| ≤ overhead A c d * (n*N)/L₀ := by
  rw [abs_of_nonneg (sub_nonneg.mpr (h.centered.list_lower Z hs n))]
  have he := h.list_upper hs hb
  apply (sub_le_iff_le_add'.mpr he).trans
  rw [le_div_iff₀ hl]
  have hh := mul_le_mul_of_nonneg_left hn
    (mul_nonneg (overhead_nonneg A c d) (Nat.cast_nonneg n))
  linarith only [hh]

end Slots

end Subthree.Frob
