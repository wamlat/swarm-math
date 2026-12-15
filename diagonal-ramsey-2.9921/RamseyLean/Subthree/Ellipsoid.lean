import Subthree.LevelBridge

/-! Radial coordinates adapted to an arbitrary positive quadratic form. -/
noncomputable section
namespace Subthree.Regular
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

open _root_.Subthree.Regular.Frame Rescale

variable {m : ℕ}
structure Ellipsoid (m : ℕ) where
  size : 0 < m
  a : Fin m → ℝ
  pos : ∀ i, 0 < a i

namespace Ellipsoid
variable (C : Ellipsoid m)

def axis (i : Fin m) := √(C.a i)
def normFactor := ∏ i, (C.axis i)⁻¹
def rate (p : Fin m → ℝ) := ∑ i, p i / C.a i
def rad (x : Fin m → ℝ) := energy (Rescale.diagonal C.axis x)
def dir (x : Fin m → ℝ) := direction (Rescale.diagonal C.axis x)
def pair (x : Fin m → ℝ) := (C.dir x,C.rad x)
def rho (p : Fin m → ℝ) (u : ℝ) :=
  C.normFactor / Gamma ((m:ℝ)/2) * exp (-(C.rate p)*u) * u^((m:ℝ)/2-1)
def bias (p : Fin m → ℝ) (u : ℝ) := C.normFactor * exp (-(C.rate p-1)*u)

include C in
lemma half_size : 0 < (m:ℝ)/2 := by have := C.size; positivity

lemma axis_pos (i) : 0 < C.axis i := sqrt_pos.mpr (C.pos i)

lemma axis_sq (i) : (C.axis i)^2 = C.a i := sq_sqrt (C.pos _).le

lemma norm_pos : 0 < C.normFactor :=
  Finset.prod_pos fun i _ => inv_pos.mpr (C.axis_pos i)

lemma rho_pos (p) {u : ℝ} (hu : 0 < u) : 0 < C.rho p u :=
  mul_pos (mul_pos (div_pos C.norm_pos (Gamma_pos_of_pos C.half_size))
    (exp_pos _)) (rpow_pos_of_pos hu _)

lemma rho_meas : Measurable (fun q : (Fin m → ℝ) × ℝ => C.rho q.1 q.2) := by
  unfold rho rate
  fun_prop

lemma dir_meas : Measurable C.dir := direction_meas.comp (diagonal_meas _)
lemma rad_meas : Measurable C.rad := energy_meas.comp (diagonal_meas _)
lemma pair_meas : Measurable C.pair := C.dir_meas.prodMk C.rad_meas

lemma radial (x : Fin m → ℝ) :
    C.rad x = (∑ i, C.a i * (x i)^2)/2 := by
  simp only [rad,energy,Rescale.diagonal,mul_pow,C.axis_sq]

lemma contribution (x : Fin m → ℝ) (i) :
    C.a i * (x i)^2 / 2 = energyAt i (Rescale.diagonal C.axis x) := by
  rw [energyAt,Rescale.diagonal,mul_pow,C.axis_sq]

lemma rad_nonneg (x) : 0 ≤ C.rad x := Rescale.nonneg _

lemma rad_bound (x : Fin m → ℝ) (i) :
    C.a i * (x i)^2 / 2 ≤ C.rad x := by
  rw [C.contribution]
  exact energy_bound _ _

lemma dir_range (x) (i) : C.dir x i ∈ Icc (0:ℝ) 1 := ratio_bound _ _

lemma dir_mul (x : Fin m → ℝ) (i) :
    C.dir x i * C.rad x = C.a i * (x i)^2 / 2 := by
  rw [C.contribution]
  change energyAt i (Rescale.diagonal C.axis x) / C.rad x * C.rad x = _
  rcases (C.rad_nonneg x).eq_or_lt with h|h
  · have he := C.rad_bound x i
    rw [C.contribution,← h] at he
    rw [← h,mul_zero]
    exact le_antisymm (by unfold energyAt; positivity) he
  exact div_mul_cancel₀ _ h.ne'

lemma coord (x : Fin m → ℝ) (i) :
    (x i)^2 = 2 * C.rad x * C.dir x i / C.a i := by
  rw [mul_assoc,mul_comm (C.rad x),C.dir_mul]
  have := C.pos i
  field_simp

lemma ratio_mul (x : Fin m → ℝ) (i) : direction x i * energy x = energyAt i x := by
  rcases (Rescale.nonneg x).eq_or_lt with h|h
  · rw [← h,mul_zero]
    exact le_antisymm (by unfold energyAt; positivity) ((energy_bound i _).trans h.ge)
  exact div_mul_cancel₀ _ h.ne'

lemma density (x : Fin m → ℝ) :
    (∏ i, Rescale.weight (C.axis i) (x i)) = C.bias (direction x) (energy x) := by
  simp only [Rescale.weight,C.axis_sq,Finset.prod_mul_distrib,← Real.exp_sum,bias,normFactor]
  congr 2
  rw [neg_mul,sub_mul,one_mul,rate,Finset.sum_mul]
  conv_rhs => arg 1; rhs; rw [← sum_at]
  rw [← Finset.sum_sub_distrib,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [div_mul_eq_mul_div,ratio_mul,energyAt,div_eq_mul_inv _ (C.a i)]
  ring

lemma merge (p : Fin m → ℝ) (u : ℝ) :
    GammaLaw.weight ((m:ℝ)/2) u / Gamma ((m:ℝ)/2) * C.bias p u = C.rho p u := by
  rw [GammaLaw.weight,bias,rho,show -(C.rate p)*u = -u + -(C.rate p-1)*u by ring,exp_add]
  ring

end Ellipsoid
end Subthree.Regular
