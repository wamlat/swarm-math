import Subthree.ShellMaximum

/-! Equality of the coordinate means at the active maximum. -/
noncomputable section
namespace Subthree.Regular
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

open _root_.Subthree.Regular.Frame Rescale

variable {m : ℕ}
namespace Ellipsoid
variable {C : Ellipsoid m}
namespace Shell
variable (S : Shell C)

open Box
variable {d : ℝ}

lemma positive (h : S.Optimal d) (i : Fin m) : 0 < pick d S.rule i :=
  div_pos (S.deficit_pos (h.2.1.symm ▸ h.1) i) h.1

theorem moment (h : S.Optimal d) : pick d S.rule = S.w := by
  have hm : (∫ x, S.rule.K x ∂stdLaw (Fin m)) = d := h.2.1
  exact funext (dual_unique S.ht C.pos (h.2.2 S.rule hm (fun i => (S.positive h i).le)))

lemma equal_mean (h : S.Optimal d) (i : Fin m) :
    (∫ Y, Y i ∂S.level.law) = d / S.h := by
  have hd := h.1
  have hp : 0 < C.mass S.r := h.2.1.symm ▸ hd
  have hu : C.deficit S.r i / d = S.w i := congrFun (S.moment h) i
  rw [S.deficit_eq hp,div_eq_iff hd.ne',mul_assoc] at hu
  have he := mul_left_cancel₀ (S.w_pos i).ne' hu
  rw [eq_div_iff S.h_pos.ne',mul_comm]
  exact he

lemma calibration (h : S.Optimal d) : S.h * S.level.tau = d := by
  have he :
      (∫ Y, quadratic S.w Y ∂S.level.law) = S.level.z := by
    calc
      _ = ∫ _Y, S.level.z ∂S.level.law :=
        integral_congr_ae (S.level.support.mono fun _ hh => hh.2)
      _ = _ := by simp
  unfold quadratic at he
  rw [integral_finsetSum _ (fun i _ => (S.level.finite i).const_mul (S.w i))] at he
  simp only [integral_const_mul,S.equal_mean h,← Finset.sum_mul] at he
  rw [Level.tau,← he]
  have := S.level.total_pos
  have := S.h_pos
  field_simp

theorem balanced (h : S.Optimal d) : S.level.Balanced := by
  intro i
  rw [S.equal_mean h,div_eq_iff S.h_pos.ne',mul_comm,S.calibration h]

end Shell
end Ellipsoid
end Subthree.Regular
