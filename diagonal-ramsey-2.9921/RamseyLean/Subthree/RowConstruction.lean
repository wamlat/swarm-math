import Subthree.ExchangeBudget

/-! All list requirements follow from the corrected one-row bounds, for every allowed length. -/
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

variable [Fintype I] [Fintype K] {E : ∀ B : Finset A, Matrix (Key B I) K ℝ}
  {w : Finset A → ℝ} {D : Finset A} {i j : A}

variable {t : W → Table A I} {z : W → Vec K} {n : ℕ}

variable [Fintype J] [Fintype W] {μ : Weights W} {Z : Matrix J (A → I) ℝ}
  {c d H N L₀ : ℝ}

variable {y : W → Vec J}

theorem RowModel.construct (h : RowModel μ t Z D y z E N L₀ H)
    (hi : i ∈ D) (hj : j ∉ D) (hN : 0 < N) (hl : 1 ≤ L₀) (hn : n*L₀ ≤ N) :
    Construction μ N (constructionPrice D i H) L₀ n (Fintype.card A) y := by
  obtain ⟨L⟩ := h.encodes.lift D i
  have hb : n*(L₀/N) ≤ 1 := by rwa [← mul_div_assoc,div_le_iff₀ hN,one_mul]
  have ha : (univ : Finset A).Nonempty := ⟨i,mem_univ i⟩
  have hB : H ≤ constructionPrice D i H := le_max_left _ _
  have hF : H*H*H + overhead A H H ≤ constructionPrice D i H :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hT : differencePrice D i H H H H ≤ constructionPrice D i H :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have hL := zero_le_one.trans hl
  have hi' := mul_le_mul_of_nonneg_right hB hN.le
  have hp := h.prepared.centered.output_process Z ha
  have ho := h.prepared.output_bound ha hl hn hb h.tensor
  have ht := L.budget h.prepared h.encodes hi hj hl hn hb h.tensor h.cuts
  exact hp.construct (h.error.trans (div_le_div_of_nonneg_right hi' hL))
    (h.nonneg.trans hB) (h.dimension.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB (sq_nonneg N))
        (by positivity)))
    h.centered (h.input.trans hi') (ho.trans (mul_le_mul_of_nonneg_right hF (by positivity)))
    (fun _ hq => Lift.powers_bound hq)
    (ht.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hT (by positivity)) hL)) (L.changes h.encodes Z n)

end Slots

end Subthree.Frob
