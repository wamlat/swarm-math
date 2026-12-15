import Subthree.TiltMoments

/-! The differential equation for the mean. The input identity is
integration by parts for the ordinary beta density, tested against
an exponential. -/
noncomputable section
namespace Subthree.Regular.Tilt
open Real MeasureTheory Filter Set
open scoped Topology

def A (n u : ℝ) := 1-(n+1)*u
def P (u : ℝ) := u*(1-u)
def Q (n u : ℝ) := (1-u)^2+n*u^2
def threshold (n u : ℝ) := A n u/(2*P u)+A n u/Q n u
def speed (n u s : ℝ) := P u-A n u/(2*s)

structure Law (ν : Measure ℝ) (n : ℝ) : Prop where
  hn : 1 ≤ n
  support : Supported ν
  ibp : ∀ s : ℝ, 0 ≤ s → 2*s*(M ν 1 s - M ν 2 s) = M ν 0 s - (n+1)*M ν 1 s

structure Range (n u : ℝ) : Prop where
  hn : 1 ≤ n
  lo : 0 < u
  hi : 0 < A n u

variable {n u s : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]

namespace Law
variable (h : Law ν n)

include h in
lemma diff (s : ℝ) :
    HasDerivAt (mean ν)
      ((-M ν 2 s*M ν 0 s-M ν 1 s*(-M ν 1 s))/(M ν 0 s)^2) s :=
  (deriv_M h.support 1 s).fun_div (deriv_M h.support 0 s) (M_pos h.support 0 s).ne'

include h in
lemma identity (hs : 0 ≤ s) :
    A n (mean ν s) = 2*s*(M ν 1 s - M ν 2 s)/M ν 0 s := by
  rw [h.ibp s hs]
  unfold A mean
  have hz := M_pos h.support 0 s
  field_simp

include h in
lemma initial : A n (mean ν 0) = 0 := by simp [h.identity (s := 0) le_rfl]

include h in
lemma range (hs : 0 < s) : Range n (mean ν s) := by
  refine ⟨h.hn,div_pos (M_pos h.support 1 s) (M_pos h.support 0 s),?_⟩
  rw [h.identity hs.le]
  exact div_pos (mul_pos (by positivity) (sub_pos.mpr (M_drop h.support s))) (M_pos h.support 0 s)

include h in
theorem equation (hs : 0 < s) : HasDerivAt (mean ν) (-speed n (mean ν s) s) s := by
  convert h.diff s using 1
  rw [speed,h.identity hs.le]
  unfold P mean
  have hz := M_pos h.support 0 s
  field_simp
  ring

end Law
end Subthree.Regular.Tilt
