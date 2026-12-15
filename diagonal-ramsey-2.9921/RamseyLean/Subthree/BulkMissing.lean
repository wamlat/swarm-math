import Subthree.WitnessBulk

/-! A zero mean and the positive tail bound control the mass excluded by the lower cutoff. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Tensor Residual
open scoped Topology Matrix.Norms.Frobenius RealInnerProductSpace

namespace Bulk
open _root_.Matrix Rates
variable {I W V : Type} [Fintype I] [Fintype W] [Fintype V]
  {μ σ ρ : Weights W} {ν : Weights V} {L : W → V → ℝ}
  {b c C D M t a h K r : ℝ} {u : W → Vec I} {q : V → Vec I}
  {f : W → ℝ} {g : V → ℝ}

variable {p δ n : ℝ} {γ : Weights V}

variable {e ξ : ℝ} {X Y E : W → V → ℝ} {d : V → ℝ}

lemma Cap.abs_mean (hd : Cap ν d n C a) (hn : 0 < n) :
    n*ν.mean (fun y => |d y|) ≤ 2*(C*(a+1)) := by
  have he := Ent.absolute hd
  simpa only [abs_mul,abs_of_pos hn,Weights.mean_scale] using he

lemma Cap.missing (hd : Cap ν d n C a) (hn : 0 < n)
    (he : 0 < e) (hb : 2*(C*(a+1)) ≤ n*e^49) (hg : ∀ y, g y ≤ 1)
    (hs : ∀ y, -e^4 ≤ d y → g y ≤ 0) :
    ν.mean g ≤ e^45 := by
  have ht (y : V) : e^4*g y ≤ |d y| := by
    rcases le_or_gt (-(e^4)) (d y) with hy|hy
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (hs y hy)).trans (abs_nonneg _)
    exact (mul_le_of_le_one_right (by positivity) (hg y)).trans
      ((le_neg.mpr hy.le).trans (neg_le_abs _))
  have ha := ν.mean_mono ht
  rw [Weights.mean_scale] at ha
  apply le_of_mul_le_mul_left _ (pow_pos he 4)
  rw [← pow_add]
  exact ha.trans (le_of_mul_le_mul_left ((hd.abs_mean hn).trans hb) hn)


end Bulk

end Subthree
