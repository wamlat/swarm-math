import Subthree.RestrictHessian
import Subthree.TiltBlock

/-! Adding the constant d to the conditional Hessian matrix
separates groups of unequal coefficients. -/
noncomputable section
namespace Subthree.Regular
open Real MeasureTheory Finset
open scoped Topology

variable {m : ℕ} {w : Fin m → ℝ} {d : ℝ}

structure Rotating (w : Fin m → ℝ) (d : ℝ) extends Curvature w d where
  positive : ∀ i, 0 < w i
  symm : ∀ i j, D i j = D j i
  rotation : ∀ i j, i ≠ j → w i = w j → D i i = 3 * D i j + 2*d

namespace Rotating
variable (h : Rotating w d)

def M (i j : Fin m) := h.D i j + d
def B (i : Fin m) := h.M i i + 2
def L (w : Fin m → ℝ) (d : ℝ) := d * ∑ i, w i

lemma separate {i j : Fin m} (hu : w i ≠ w j) : h.M i j = 0 := by
  rw [M,h.mixed i j hu,neg_add_cancel]

lemma paired {i j : Fin m} (hn : i ≠ j) (he : w i = w j) :
    h.M i j ≤ 0 ∧ h.B i ≤ 2 := by
  have ht := h.toCurvature.pair i j
  have ha := h.rotation i j hn he
  have hb := h.rotation j i hn.symm he.symm
  have hc := h.symm j i
  unfold B M
  constructor <;> linarith only [ht,ha,hb,hc]

lemma off {i j : Fin m} (hn : i ≠ j) : h.M i j ≤ 0 := by
  rcases eq_or_ne (w i) (w j) with he|he
  · exact (h.paired hn he).1
  exact (h.separate he).le

lemma row (i : Fin m) : ∑ j, h.M i j*w j = L w d - 2*w i := by
  simp only [M,add_mul,Finset.sum_add_distrib,h.along,← Finset.mul_sum,L]
  ring

lemma lower (i : Fin m) : L w d ≤ h.B i*w i := by
  have h₀ : ∑ j ∈ univ.erase i, h.M i j*w j ≤ 0 :=
    sum_nonpos fun j hj => mul_nonpos_of_nonpos_of_nonneg
      (h.off (mem_erase.mp hj).1.symm) (h.positive j).le
  have hi := h.row i
  rw [← add_sum_erase _ _ (mem_univ i)] at hi
  unfold B
  linarith only [hi,h₀]

lemma alone {i : Fin m} (hb : 2 < h.B i) : L w d = h.B i*w i := by
  have hi := h.row i
  rw [Finset.sum_eq_single i] at hi
  · unfold B
    linarith only [hi]
  · intro j _ hn
    rw [h.separate (fun he => hb.not_ge (h.paired hn.symm he).2),zero_mul]
  · simp

lemma restricted (v : Fin m → ℝ) :
    (∑ i, v i * ∑ j, h.M i j * v j) ≤ d*(∑ i, v i)^2 := by
  have he (i : Fin m) :
      (∑ j, h.M i j * v j) = (∑ j, h.D i j * v j) + d*(∑ j, v j) := by
    simp only [M,add_mul,Finset.sum_add_distrib,Finset.mul_sum]
  simp_rw [he,mul_add]
  rw [Finset.sum_add_distrib,← Finset.sum_mul]
  linarith only [h.neg v]

end Rotating
end Subthree.Regular
