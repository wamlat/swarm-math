import Subthree.MatrixGroup

/-! The moment matrix on a tilted Gaussian level set. Here the
sample coordinates are squares, and the sum of their weighted
values is fixed. -/
noncomputable section
namespace Subthree.Regular
open Real MeasureTheory Finset
open scoped Topology

variable {m : ℕ} {w : Fin m → ℝ} {τ : ℝ}

def quadratic (a Y : Fin m → ℝ) := ∑ i, a i * Y i

structure Surface (w : Fin m → ℝ) (τ : ℝ) where
  weights : ∀ i, 0 < w i
  pos : 0 < τ
  μ : Measure (Fin m → ℝ)
  prob : IsProbabilityMeasure μ
  support : ∀ᵐ Y ∂μ, (∀ i, 0 < Y i) ∧ quadratic w Y = τ*∑ i, w i
  avg : ∀ i, (∫ Y, Y i ∂μ) = τ
  moments : ∀ i j, Integrable (fun Y => Y i * Y j) μ

attribute [instance] Surface.prob

namespace Surface
variable (S : Surface w τ)

def E (i j : Fin m) := ∫ Y, Y i * Y j ∂S.μ

def D (i j : Fin m) := S.E i j / τ - τ - if i = j then 2 else 0

lemma coord (i : Fin m) : Integrable (fun Y => Y i) S.μ :=
  Integrable.of_integral_ne_zero ((S.avg i).trans_ne S.pos.ne')

lemma symmetry (i j : Fin m) : S.E i j = S.E j i := by
  unfold E
  exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)

lemma finite (a : Fin m → ℝ) : Integrable (quadratic a) S.μ :=
  integrable_finsetSum _ (fun i _ => (S.coord i).const_mul _)

lemma first (a : Fin m → ℝ) :
    (∫ Y, quadratic a Y ∂S.μ) = τ*∑ i, a i := by
  unfold quadratic
  rw [integral_finsetSum _ (fun i _ => (S.coord i).const_mul _)]
  simp only [integral_const_mul,S.avg,← Finset.sum_mul]
  ring

lemma weighted (a : Fin m → ℝ) (i : Fin m) :
    Integrable (fun Y => Y i * quadratic a Y) S.μ ∧
    (∫ Y, Y i * quadratic a Y ∂S.μ) = ∑ j, S.E i j * a j := by
  have he (Y : Fin m → ℝ) : Y i * quadratic a Y = ∑ j, a j * (Y i * Y j) := by
    rw [quadratic,Finset.mul_sum]
    exact sum_congr rfl (fun j _ => by ring)
  simp_rw [he]
  have hi (j) (_ : j ∈ Finset.univ) := (S.moments i j).const_mul (a j)
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi]
  apply sum_congr rfl
  intro j _
  rw [integral_const_mul,mul_comm]
  rfl

lemma second (a : Fin m → ℝ) :
    Integrable (fun Y => (quadratic a Y)^2) S.μ ∧
    (∫ Y, (quadratic a Y)^2 ∂S.μ) = ∑ i, a i * ∑ j, S.E i j * a j := by
  have he (Y : Fin m → ℝ) :
      (quadratic a Y)^2 = ∑ i, a i * (Y i * quadratic a Y) := by
    rw [sq]
    conv_lhs => lhs; unfold quadratic
    rw [Finset.sum_mul]
    exact sum_congr rfl (fun i _ => mul_assoc _ _ _)
  simp_rw [he]
  have hi (i) (_ : i ∈ Finset.univ) := (S.weighted a i).1.const_mul (a i)
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi]
  exact sum_congr rfl fun i _ => by rw [integral_const_mul,(S.weighted a i).2]

lemma along (i : Fin m) : ∑ j, S.D i j * w j = -2 * w i := by
  have he : (∑ j, S.E i j * w j) = τ * (τ * ∑ j, w j) := by
    rw [← (S.weighted w i).2]
    calc
      _ = ∫ Y, Y i * (τ * ∑ j, w j) ∂S.μ :=
        integral_congr_ae (S.support.mono fun Y h => congrArg (Y i * ·) h.2)
      _ = _ := by rw [integral_mul_const,S.avg]
  simp only [D,sub_mul,ite_mul,zero_mul,Finset.sum_sub_distrib,Finset.sum_ite_eq,mem_univ,
    ↓reduceIte,div_mul_eq_mul_div,← Finset.sum_div,← Finset.mul_sum,he]
  have := S.pos
  field_simp
  ring

end Surface
end Subthree.Regular
