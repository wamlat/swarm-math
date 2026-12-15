import Subthree.SurfaceMoments

/-! Translate the moment restrictions into the scalar second
moment needed for angular averaging. -/
noncomputable section
namespace Subthree.Regular
open Real MeasureTheory Finset
open scoped Topology

namespace Surface
variable {m : ℕ} {w : Fin m → ℝ} {τ : ℝ} (S : Surface w τ)

structure Conditions : Prop where
  maximum : Negative S.D
  mixed : ∀ i j, w i ≠ w j → S.E i j = τ
  repeated : ∀ i j, i ≠ j → w i = w j → S.E i i = 3*S.E i j

variable {S}

def rotate (h : S.Conditions) : Rotating w (τ-1) where
  D := S.D
  neg := h.maximum
  along := S.along
  positive := S.weights
  mixed := by
    intro i j hij
    have hn : i ≠ j := fun he => hij (congrArg w he)
    simp [D,h.mixed _ _ hij,hn,div_self S.pos.ne']
  symm := by
    intro i j
    rw [D,D,S.symmetry]
    simp only [eq_comm (a := i) (b := j)]
  rotation := by
    intro i j hn he
    simp only [D,h.repeated _ _ hn he,hn,↓reduceIte]
    ring

variable (h : S.Conditions)
lemma original (i j : Fin m) :
    S.E i j = τ*((rotate h).M i j + 1 + if i = j then 2 else 0) := by
  change S.E i j = τ*((S.D i j + (τ-1)) + 1 + if i = j then 2 else 0)
  have := S.pos
  rw [D]
  field_simp
  ring

lemma second_form (v : Fin m → ℝ) :
    (∫ Y, (quadratic v Y)^2 ∂S.μ) =
      τ*((∑ i, v i * ∑ j, (rotate h).M i j * v j) +
        (∑ i, v i)^2 + 2*∑ i, (v i)^2) := by
  have he (i : Fin m) : (∑ j, S.E i j * v j) =
      τ*((∑ j, (rotate h).M i j * v j) + (∑ j, v j) + 2*v i) := by
    simp_rw [original h,mul_assoc τ,← Finset.mul_sum]
    simp only [add_mul,ite_mul,one_mul,zero_mul,Finset.sum_add_distrib,
      Finset.sum_ite_eq,mem_univ,↓reduceIte]
  rw [(S.second v).2]
  simp_rw [he]
  have hf (i : Fin m) :
      v i * (τ*((∑ j, (rotate h).M i j * v j) + (∑ j, v j) + 2*v i)) =
      τ*(v i*(∑ j, (rotate h).M i j * v j) + v i*(∑ j, v j) + 2*(v i)^2) := by ring
  simp_rw [hf]
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,
    ← Finset.sum_mul,← Finset.mul_sum,← sq]

variable {i : Fin m} {y n : ℝ} {s : Finset (Fin m)}

lemma test_sq (hi : i ∉ s) (x y : ℝ) :
    (∑ j, (Rotating.test i s x y j)^2) = x^2 + s.card*y^2 := by
  have he (j) : (Rotating.test i s x y j)^2 = Rotating.test i s (x^2) (y^2) j := by
    by_cases hj : i = j
    · subst j; simp [Rotating.test,hi]
    simp [Rotating.test,hj,ite_pow]
  simp_rw [he]
  rw [Rotating.total,mul_comm (y^2)]

lemma block_second (hs : ∀ j, j ∈ s ↔ w j = y) (hxy : w i < y)
    (hn : (s.card:ℝ) = n) :
    (∫ Y, (quadratic (Rotating.test i s (w i) y) Y)^2 ∂S.μ) =
      (1+Tilt.excess n (w i) y (Rotating.L w (τ-1)) ((rotate h).B i)) *
      (w i + n*y) * (τ*(w i + n*y)) := by
  have hi : i ∉ s := fun hi => hxy.ne ((hs i).mp hi)
  have hx := S.weights i
  have hy := hx.trans hxy
  have h₀ : 0 ≤ n := by rw [← hn]; positivity
  rw [second_form h,(rotate h).test_form hs hy hxy,Rotating.total,test_sq hi,hn,
    Tilt.excess,mul_comm y n]
  field_simp
  ring

end Surface
end Subthree.Regular
