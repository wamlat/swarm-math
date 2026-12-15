import Subthree.SourceContraction

/-! Convert the existing graph prior and a fixed spectral band into the moment hypotheses for interpolation. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

namespace Slots
open Tensor Overlaps Coupling

variable {I J K L W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : V → Vec J}
  {Z : Matrix L K ℝ} {a b c d : ℝ} {e : I × J ≃ K}

open Residual
variable {u v : W → Vec I} {G H : ℕ → ℝ} {p : ℕ} {N M L₀ : ℝ}

def sourcePrice (d C : ℝ) := max |d| |C|

lemma prior_source {C : ℝ} (h : Prior μ x N d b a C) :
    Source μ x N a (sourcePrice d C) := by
  refine ⟨h.rate,?_,?_,(abs_nonneg d).trans (le_max_left _ _)⟩
  · exact (μ.mean_le h.size).trans (mul_le_mul_of_nonneg_right
      ((le_abs_self d).trans (le_max_left _ _)) h.power.le)
  · have he := exp_avg_pos μ (fun i j => a*kernel x i j)
    apply (Real.log_le_sub_one_of_pos he).trans
    apply (sub_le_self _ zero_le_one).trans
    apply le_trans _ (h.overlap.trans ((le_abs_self _).trans (le_max_right _ _)))
    exact μ.avg_mono fun i j => Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (le_abs_self _) h.rate.le)

lemma prior_envelope {C : ℝ} (h : Prior μ x N d b a C) :
    Envelope μ x (Weighted.momentBound a C) :=
  higher_prior h

lemma band_envelope {C l r : ℝ} [DecidableEq I] [DecidableEq W]
    (h : Prior μ x N d b a C) (hl : 0 < l) (hr : l < r) :
    Envelope μ (Band.fixed μ x N l r).z (fun p => Weighted.momentBound a C (2*p)) :=
  (Band.fixed_prior h hl hr).2.2

end Slots

end Subthree.Frob
