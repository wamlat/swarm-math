import Subthree.TableInduction

/-! Charge the change to the two flattenings attached to the current block and to its superset. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

namespace Slots
open scoped Classical

open Tensor Coupling Overlaps Observe Residual

variable {A W I J K : Type} [Fintype A] [DecidableEq A] [Fintype W] [Fintype I]
  [Nonempty I] [Fintype J] [Fintype K] {μ : Weights W} {t u v : W → Table A I}
  {Z : Matrix J (A → I) ℝ} {B C D S : Finset A} {R T : Finset (Finset A)}
  {a b c d H N L₀ : ℝ} {G F : ℕ → ℝ} {r : ℕ}

variable {P Q : Matrix (Key B I) (Key B I) ℝ}
  (h : Initial μ t Z N L₀ a F) (hu : Fitted μ t u Z R N L₀ d G)

include h hu

lemma revise_cost (hb : B.Nonempty) (hs : B ⊆ S)
    (hc : Correction μ (oneRow u B) Q P G a N L₀) :
    energy μ (fun i => slice Z S * Tensor.box (cutKeys hs I)
      (correction μ Q P (oneRow u B) i) (oneRow u (S \ B) i)) ≤
        changePrice a a a G G * N/L₀ := by
  have hf : Op (front (slice Z S) (cutKeys hs I)) a :=
    front_op (cut_disjoint S B) (Finset.union_sdiff_of_subset hs)
      (h.operator B hb) h.nonneg
  exact hc.cost (hu.moment _) (zero_lt_one.trans_le h.scale) h.size h.nonneg h.nonneg
    (h.operator S (hb.mono hs)) hf ((slice_norm Z S).trans_le h.tensor)

lemma revise_displacement (hb : B.Nonempty)
    (hc : Correction μ (oneRow u B) Q P G a N L₀) (hs : S.Nonempty) :
    displacement μ t (revise u B (correction μ Q P (oneRow u B))) Z S ≤
      nextBudget a d G * N/L₀ := by
  have hm {b : ℝ} (he : b ≤ nextBudget a d G) : b*N/L₀ ≤ nextBudget a d G * N/L₀ :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right he h.pos.le)
      (zero_le_one.trans h.scale)
  by_cases he : B ⊆ S
  · have hh := energy_add_div (hu.error S hs) (revise_cost h hu hb he hc)
    rw [displacement,revise_above hb he]
    simp only [add_sub_right_comm _ _ (oneRow t S _),Matrix.mul_add]
    exact hh.trans (hm ((le_max_right _ _).trans (le_max_right _ _)))
  · rw [displacement,revise_skip he]
    exact (hu.error S hs).trans (hm (next_ge a d G))

end Slots

end Subthree.Frob
