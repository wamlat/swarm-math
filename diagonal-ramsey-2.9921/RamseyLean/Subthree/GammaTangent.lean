import Subthree.GammaCurve

/-! The tangent bound at any positive argument. Numerical root finding
only chooses that argument. No error estimate for the root finder is
required. -/
noncomputable section
namespace Subthree.Regular
open Real MeasureTheory Filter Finset Numeric

open Set
namespace GammaData
variable {a : ℝ} (u : GammaData a)

theorem mono : StrictMonoOn u.P (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
  · exact fun x hx => (u.cdf x hx).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    intro x hx
    rw [(u.cdf x hx).deriv]
    exact div_pos (u.flux x hx) (mul_pos (sq_pos_of_pos u.pos) hx)

def line (p x : ℝ) := u.Q x + (u.P x - p) * (a^2*x - 1)

lemma line_deriv (p x : ℝ) (hx : 0 < x) :
    HasDerivAt (u.line p) ((u.P x-p)*a^2) x := by
  convert (u.diff x hx).add (((u.cdf x hx).sub_const p).mul
    (((hasDerivAt_id' x).const_mul (a^2)).sub_const 1)) using 1
  · rfl
  · ring

lemma minimum {p x : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (hx : 0 < x) :
    u.line p (u.y p) ≤ u.line p x := by
  have hy := u.support p hp
  have eq := u.inverse p hp
  have hc : ContinuousOn (u.line p) (Ioi 0) :=
    fun y h => (u.line_deriv _ _ h).continuousAt.continuousWithinAt
  rcases le_total (u.y p) x with h|h
  · have hm : MonotoneOn (u.line p) (Ici (u.y p)) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun y => (u.P y-p)*a^2)
        (convex_Ici _) (hc.mono (Ici_subset_Ioi.mpr hy)) ?_ ?_
      · rw [interior_Ici]
        intro y h'
        exact (u.line_deriv p y (hy.trans h')).hasDerivWithinAt
      · rw [interior_Ici]
        intro y h'
        exact mul_nonneg (sub_nonneg.mpr (eq.ge.trans
          (u.mono.monotoneOn hy (hy.trans h') (le_of_lt h')))) (sq_nonneg _)
    exact hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr h) h
  · have hm : AntitoneOn (u.line p) (Ioc 0 (u.y p)) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun y => (u.P y-p)*a^2)
        (convex_Ioc _ _) (hc.mono Ioc_subset_Ioi_self) ?_ ?_
      · rw [interior_Ioc]
        intro y h'
        exact (u.line_deriv p y h'.1).hasDerivWithinAt
      · rw [interior_Ioc]
        intro y h'
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
          ((u.mono.monotoneOn h'.1 hy h'.2.le).trans eq.le)) (sq_nonneg _)
    exact hm ⟨hx,h⟩ ⟨hy,le_rfl⟩ h

theorem tangent {p x : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (hx : 0 < x) :
    u.theta p ≤ (u.Q x + (u.P x-p)*(a^2*x-1)) / p := by
  have h := u.minimum hp hx
  simp only [line,u.inverse p hp,sub_self,zero_mul,add_zero] at h
  exact div_le_div_of_nonneg_right h hp.1.le

end GammaData
end Subthree.Regular
