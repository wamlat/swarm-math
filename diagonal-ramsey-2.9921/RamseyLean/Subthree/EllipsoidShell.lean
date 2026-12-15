import Subthree.EllipsoidCut

/-! Identification of the density on a fixed ellipsoid with the
explicit tilted law used in LevelEqual. -/
noncomputable section
namespace Subthree.Regular
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

open _root_.Subthree.Regular.Frame Rescale

variable {m : ℕ}
namespace Ellipsoid
structure Shell (C : Ellipsoid m) where
  r : ℝ
  hr : 0 < r
  t : ℝ
  ht : 0 < t

variable {C : Ellipsoid m}
namespace Shell
variable (S : Shell C)

def alpha (i : Fin m) := (1+S.t*C.a i)⁻¹
def w (i : Fin m) := C.a i / (1+S.t*C.a i)
def square (p : Fin m → ℝ) (i : Fin m) := 2*S.r*p i/C.a i

lemma denom (i) : 0 < 1+S.t*C.a i := add_pos zero_lt_one (mul_pos S.ht (C.pos _))
lemma alpha_pos (i) : 0 < S.alpha i := inv_pos.mpr (S.denom i)
lemma w_pos (i) : 0 < S.w i := div_pos (C.pos _) (S.denom _)
lemma w_eq (i) : S.w i = C.a i*S.alpha i := div_eq_mul_inv _ _

def level : Level S.w := ⟨C.size,S.w_pos,2*S.r,mul_pos (by norm_num) S.hr⟩
def factor := C.normFactor / Gamma ((m:ℝ)/2) * exp (S.t*S.r) * S.r^((m:ℝ)/2-1)
def h := S.factor * (S.level.raw univ).toReal

lemma factor_pos : 0 < S.factor :=
  mul_pos (mul_pos (div_pos C.norm_pos (Gamma_pos_of_pos C.half_size))
    (exp_pos _)) (rpow_pos_of_pos S.hr _)

lemma h_pos : 0 < S.h :=
  mul_pos S.factor_pos (ENNReal.toReal_pos S.level.mass.1.ne' S.level.mass.2.ne)

lemma square_eq (x : Fin m → ℝ) (i : Fin m) :
    S.square (direction x) i = S.alpha i * S.level.point x i := by
  change 2*S.r*ratio i x/C.a i = S.alpha i*(2*S.r*ratio i x / S.w i)
  rw [S.w_eq]
  have := S.alpha_pos i
  field_simp

lemma point_eq (x : Fin m → ℝ) (i : Fin m) :
    S.level.point x i = 2*S.r * (direction x i / C.a i + S.t*direction x i) := by
  change 2*S.r*direction x i/S.w i = _
  rw [w]
  have := C.pos i
  have := S.denom i
  field_simp

lemma rho_eq : ∀ᵐ x ∂stdLaw (Fin m),
    C.rho (direction x) S.r = S.factor * S.level.weight x := by
  filter_upwards [at_pos] with x hx
  let j : Fin m := ⟨0,C.size⟩
  have he := (hx j).trans_le (energy_bound j x)
  have hd : ∑ i, direction x i = 1 := by
    simp only [direction,ratio,← Finset.sum_div,sum_at,div_self he.ne']
  have hs : ∑ i, S.level.point x i = 2*S.r*(C.rate (direction x)+S.t) := by
    simp only [S.point_eq,← Finset.mul_sum,Finset.sum_add_distrib,hd,mul_one,rate]
  rw [rho,factor,Level.weight,hs,
    show -C.rate (direction x)*S.r = S.t*S.r + -(2*S.r*(C.rate (direction x)+S.t))/2 by ring,
    exp_add]
  ring

theorem boundary {f : (Fin m → ℝ) → ℝ} (hf : Measurable f) :
    (∫ x, C.rho (direction x) S.r * f (S.level.point x) ∂stdLaw (Fin m)) =
      S.h * ∫ Y, f Y ∂S.level.law := by
  rw [S.level.integral hf,h,ENNReal.toReal_inv,← mul_assoc,mul_assoc S.factor,
    mul_inv_cancel₀ (ENNReal.toReal_pos S.level.mass.1.ne' S.level.mass.2.ne).ne',
    mul_one,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [S.rho_eq] with x hx
  rw [hx,mul_assoc]

theorem density :
    (∫ x, C.rho (direction x) S.r ∂stdLaw (Fin m)) = S.h := by
  simpa using S.boundary (f := fun _ => 1) measurable_const

theorem density_square (i : Fin m) :
    (∫ x, C.rho (direction x) S.r * S.square (direction x) i ∂stdLaw (Fin m)) =
      S.h * (S.alpha i * ∫ Y, Y i ∂S.level.law) := by
  simp_rw [S.square_eq]
  rw [S.boundary (f := fun Y => S.alpha i * Y i) (by fun_prop),integral_const_mul]

end Shell
end Ellipsoid
end Subthree.Regular
