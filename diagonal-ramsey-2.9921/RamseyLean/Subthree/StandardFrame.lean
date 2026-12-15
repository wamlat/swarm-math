import Subthree.RadiusLaw
import Subthree.MeanCoupling

/-! Gaussian frames exist at every dimension, and the joint law
determines the coordinate moments needed for selection. -/
noncomputable section
namespace Subthree.Regular
open MeasureTheory Real Set Filter
open scoped Topology

open ProbabilityTheory Finset
open scoped ENNReal

namespace Frame

def stdLaw (ι : Type) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 1

instance (ι : Type) [Fintype ι] : IsProbabilityMeasure (stdLaw ι) := by
  unfold stdLaw
  infer_instance

lemma exp_integral {ι : Type} [Fintype ι] (a : ι → ℝ) :
    (∫ w, exp (∑ i, a i * w i) ∂stdLaw ι) = exp ((∑ i, (a i)^2)/2) := by
  have h (i : ι) : (∫ x, exp (a i*x) ∂gaussianReal 0 1) = exp ((a i)^2/2) := by
    have hh := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) (a i)
    simpa only [mgf,id_eq,zero_mul,zero_add,NNReal.coe_one,one_mul] using hh
  simp_rw [Finset.sum_div,Real.exp_sum]
  unfold stdLaw
  rw [integral_fintype_prod_eq_prod (fun i (x : ℝ) => exp (a i*x))]
  simp_rw [h]

theorem standard_coordinates (ι : Type) [Fintype ι] :
    GaussianCoordinates (stdLaw ι) (fun i w => w i) where
  meas i := measurable_pi_apply i
  laplace a := by
    have h := exp_integral a
    rw [← ofReal_integral_eq_lintegral_ofReal
      (Integrable.of_integral_ne_zero (h.trans_ne (exp_pos _).ne'))
      (ae_of_all _ (fun _ => (exp_pos _).le)),h]

def standardFrame (n : ℕ) : Frame n where
  Ω := Option (Fin n) → ℝ
  space := inferInstance
  μ := stdLaw _
  prob := inferInstance
  Z w := w none
  W i w := w (some i)
  measZ := measurable_pi_apply _
  measW _ := measurable_pi_apply _
  law := by
    intro v a
    let u : Option (Fin n) → ℝ := fun i => i.elim v a
    simpa only [Fintype.sum_option,u,Option.elim_none,Option.elim_some] using
      (standard_coordinates _).laplace u

variable {n : ℕ} (G : Frame n)

def vector (w : G.Ω) (i : Fin n) := G.W i w

lemma vector_measurable : Measurable G.vector := Measurable.of_eval G.measW

lemma vector_law : G.μ.map G.vector = stdLaw (Fin n) := by
  unfold vector
  rw [G.independent.map_fun_eq_pi_map (fun i => (G.measW i).aemeasurable)]
  simp only [G.standard,stdLaw]

lemma mean_Z : (∫ w, G.Z w ∂G.μ) = 0 := by
  have h := integral_map G.measZ.aemeasurable (μ := G.μ)
    (f := fun x => x) (by fun_prop)
  rw [G.normal,integral_id_gaussianReal] at h
  exact h.symm

lemma second_Z : (∫ w, (G.Z w)^2 ∂G.μ) = 1 := by
  rw [← integral_map G.measZ.aemeasurable
    (f := fun x => x^2) (by fun_prop),G.normal,Normal.second]

lemma second_W (i : Fin n) : (∫ w, (G.W i w)^2 ∂G.μ) = 1 := by
  rw [← integral_map (G.measW i).aemeasurable
    (f := fun x => x^2) (by fun_prop),G.standard,Normal.second]

def U (i : Fin n) (w : G.Ω) := 1 - (G.W i w)^2

lemma meas_U (i : Fin n) : Measurable (G.U i) :=
  measurable_const.sub ((G.measW i).pow_const 2)

lemma mean_U (i : Fin n) : (∫ w, G.U i w ∂G.μ) = 0 := by
  have h := Integrable.of_integral_ne_zero ((G.second_W i).trans_ne one_ne_zero)
  unfold U
  rw [integral_sub (integrable_const _) h,G.second_W]
  simp

lemma second_U (i : Fin n) : (∫ w, (G.U i w)^2 ∂G.μ) = 2 := by
  have hs : 0 < ({i} : Finset (Fin n)).card := by simp
  have hh := GammaLaw.variance (show 0 < (({i} : Finset (Fin n)).card:ℝ)/2 by positivity)
  rw [← G.radius_law _ hs,integral_map (G.measurable_radius _).aemeasurable
    (by fun_prop)] at hh
  simp only [radius,Finset.card_singleton,Nat.cast_one,Finset.sum_singleton] at hh
  have he (w : G.Ω) : (G.U i w)^2 = 4*(1/2-(G.W i w)^2/2)^2 := by unfold U; ring
  simp_rw [he]
  rw [integral_const_mul,hh]
  norm_num

lemma lp_Z : MemLp G.Z 2 G.μ := (memLp_two_iff_integrable_sq
  G.measZ.aestronglyMeasurable).mpr (Integrable.of_integral_ne_zero (G.second_Z.trans_ne one_ne_zero))

lemma lp_U (i : Fin n) : MemLp (G.U i) 2 G.μ :=
  (memLp_two_iff_integrable_sq (G.meas_U i).aestronglyMeasurable).mpr
    (Integrable.of_integral_ne_zero ((G.second_U i).trans_ne (by norm_num)))

end Frame
end Subthree.Regular
