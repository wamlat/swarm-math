import Subthree.ShellVariance

/-! The displacement bound gives the negative semidefinite
curvature matrix on the actual tilted level. -/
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

variable (v : Fin m → ℝ) {c e : ℝ}

theorem centered (h : S.Optimal d) :
    (∫ Y, (quadratic v Y)^2 ∂S.level.law) = (S.center v)^2 + 4*S.gain v := by
  have he (Y : Fin m → ℝ) :
      (quadratic v Y)^2 =
        ((S.center v)^2 - (4*S.center v)*S.shift v Y) + 4*(S.shift v Y)^2 := by
    rw [shift]
    ring
  simp_rw [he]
  have hi := (S.level.continuous_int (S.shift_cont v)).const_mul (4*S.center v)
  have hj : Integrable (fun Y => (S.center v)^2 - 4*S.center v*S.shift v Y) S.level.law :=
    (integrable_const _).sub hi
  rw [integral_add hj ((S.gain_int v).const_mul _),
    integral_sub (integrable_const _) hi,integral_const_mul,integral_const_mul,S.shift_zero v h]
  simp [gain]

theorem matrix {w : Fin m → ℝ} {τ : ℝ} (M : Surface w τ) :
    (∑ i, v i * ∑ j, M.D i j * v j) =
      (∫ Y, (quadratic v Y)^2 ∂M.μ)/τ - τ*(∑ i, v i)^2 - 2*∑ i, (v i)^2 := by
  have row (i : Fin m) :
      ∑ j, M.D i j * v j =
      (∑ j, M.E i j * v j)/τ - τ*(∑ j, v j) - 2*v i := by
    simp only [Surface.D,sub_mul,ite_mul,zero_mul,div_mul_eq_mul_div,
      Finset.sum_sub_distrib,← Finset.sum_div,← Finset.mul_sum,Finset.sum_ite_eq,
      Finset.mem_univ,↓reduceIte]
  have entry (i : Fin m) :
      v i * (∑ j, M.D i j * v j) =
        (v i * ∑ j, M.E i j * v j)/τ - τ*(∑ j, v j)*v i - 2*(v i)^2 := by
    rw [row]
    ring
  simp_rw [entry]
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,← Finset.sum_div,
    ← Finset.mul_sum,← Finset.mul_sum,(M.second v).2]
  ring

theorem negative (h : S.Optimal d) : Negative (S.level.surface (S.balanced h)).D := by
  intro a
  rw [matrix]
  change (∫ Y, (quadratic a Y)^2 ∂S.level.law)/S.level.tau -
    S.level.tau*(∑ i, a i)^2 - 2*∑ i, (a i)^2 ≤ 0
  have hu := S.gain_bound a h
  rw [S.centered a h,center,mul_pow,add_div,
    show S.level.tau^2 * (∑ i, a i)^2 / S.level.tau = S.level.tau*(∑ i, a i)^2 by
      have := S.level.tau_pos
      field_simp]
  rw [div_eq_mul_inv] at hu ⊢
  linarith only [hu]

end Shell
end Ellipsoid
end Subthree.Regular
