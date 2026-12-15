import Subthree.FittedRows

/-! A processed table provides the complete row model at a price independent of the scale and dimensions. -/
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

variable (h : Initial μ t Z N L₀ a F) (hu : Fitted μ t u Z (allBlocks A) N L₀ d G)

def tablePrice (A : Type) [Fintype A] [DecidableEq A] (a d : ℝ) (G : ℕ → ℝ) :=
  max (max a (G 2 + 1)) (max (2*(a+d)) (gatherPrice A d))

variable {y : W → Vec J}

include h hu in
theorem Fitted.model (hm : (univ : Finset A).Nonempty)
    (hs : SmallCuts μ t Z D N L₀ a) (hy : energy μ (fun i => y i-finish Z (t i)) ≤ a*N/L₀) :
    ∃ (K : Type) (_ : Fintype K) (z : W → Vec K) (E : ∀ B : Finset A, Matrix (Key B I) K ℝ),
      RowModel μ u Z D y z E N L₀ (tablePrice A a d G) := by
  obtain ⟨K,hK,z,E,he,hz,hd,hi⟩ := Fitted.encode h hu hm
  let M := tablePrice A a d G
  have ha : a ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hg : G 2 + 1 ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have hp : gatherPrice A d ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hw : 2*(a+d) ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hn := h.pos.le
  have hl := zero_le_one.trans h.scale
  have ht := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hw hn) hl
  refine ⟨K,hK,z,E,h.nonneg.trans ha,h.tensor.trans (mul_le_mul_of_nonneg_right ha hn),
    Fitted.prepared h hu ha hg,?_,?_,he,hz,?_,hi.trans (mul_le_mul_of_nonneg_right hp hn)⟩
  · intro S hc hf
    exact (single_change (hs S hc hf) (hu.error S (cut_left hc))).trans ht
  · have hh := (finish_change μ Z t u).trans_le (hu.error univ hm)
    have hq := (energy_add_div hy hh).trans ht
    simpa only [sub_add_sub_cancel] using hq
  · exact hd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp
      (sq_nonneg N)) (by positivity))

end Slots

end Subthree.Frob
