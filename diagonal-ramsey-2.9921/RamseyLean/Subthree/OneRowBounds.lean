import Subthree.OneRowAverage

/-! Recover separate gain, trace and cost estimates for the selected row. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Residual
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : W → Vec J}
  {R S : W → W → ℝ} {T : W → V → ℝ} {s n r u η c a b C : ℝ}

namespace Localize
variable {d q B M ξ ε δ η₁ D : ℝ}
  {P : Matrix I I ℝ} {Q : Matrix J J ℝ}

lemma row_bounds {g t f H : ℝ} (hn : 0 < n) (hξ : 0 < ξ)
    (hr : 0 < r) (hH : 0 < H) (hf : 0 ≤ f) (hg : g ≤ H*t)
    (h : n^2*ξ+r*(t^2+n^2*f) < n*g) :
    n*ξ < g ∧ t ≤ H/r*n ∧ f ≤ (H/r)^2 := by
  have he : n*ξ < g := by
    apply lt_of_mul_lt_mul_left _ hn.le
    rw [← mul_assoc,← sq]
    exact (le_add_of_nonneg_right (by positivity)).trans_lt h
  have ht : 0 < t := pos_of_mul_pos_right (((mul_pos hn hξ).trans he).trans_le hg) hH.le
  have hb := h.trans_le (mul_le_mul_of_nonneg_left hg hn.le)
  have hu : t ≤ H/r*n := by
    apply le_of_mul_le_mul_left _ (mul_pos hr ht)
    rw [show r*t*(H/r*n) = n*(H*t) by field_simp]
    linarith only [hb,mul_pos (sq_pos_of_pos hn) hξ,
      mul_nonneg hr.le (mul_nonneg (sq_nonneg n) hf)]
  refine ⟨he,hu,?_⟩
  apply le_of_mul_le_mul_left _ (mul_pos hr (sq_pos_of_pos hn))
  rw [show r*n^2*(H/r)^2 = n*(H*(H/r*n)) by field_simp]
  apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu hH.le) hn.le)
  linarith only [hb,mul_pos (sq_pos_of_pos hn) hξ,mul_nonneg hr.le (sq_nonneg t)]

lemma select_row {g t f : W → ℝ} {H : ℝ} (hn : 0 < n) (hξ : 0 < ξ)
    (hH : 0 < H) (hg : n*ξ < μ.mean g)
    (ht : μ.mean (fun i => t i^2) ≤ C*n^2) (hf : μ.mean f ≤ B)
    (hp : ∀ i, 0 ≤ f i) (hle : ∀ i, g i ≤ H*t i) :
    ∃ i, n*(ξ/2) < g i ∧ t i ≤ H/rowRate ξ C B*n ∧ f i ≤ (H/rowRate ξ C B)^2 := by
  obtain ⟨i,hi⟩ := row_average hn hξ hg ht hf
  exact ⟨i,row_bounds hn (by positivity) (rowRate_pos hξ C B) hH (hp i) (hle i) hi⟩


end Localize

end Residual

end Subthree.Frob
