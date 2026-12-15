import Subthree.LoebSquareMatrix

/-! Evaluate the tested form by the matrix and show that it vanishes on the null space of the covariance. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {J : Type} [Fintype J] {X : Ω → ℝ} {a b t x V : ℝ} {c : ℕ → ℝ}
variable [IsProbabilityMeasure ν] {F : ℕ → Ω → ℝ} {q : ℝ}
variable {Y : Ω → ℝ} {H : J → Ω → ℝ}
open _root_.Matrix
variable {M N : Matrix J J ℝ} {Q : Ω → ℝ}

lemma square_evaluate (h : Family ν H) (hq : MemLp Q 2 ν) (c : J → ℝ) :
    star c ⬝ᵥ squareMatrix ν H Q *ᵥ c =
      (∫ ω, Q ω * linear c id H ω ^ 2 ∂ν) / 2 := by
  have he (ω) : Q ω * linear c id H ω ^ 2 =
      ∑ i, ∑ j, c i * c j * (Q ω * (H i ω * H j ω)) := by
    rw [sq,linear,sum_mul]
    simp only [id_eq,mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have hi (i j) : Integrable (fun ω => c i * c j * (Q ω * (H i ω * H j ω))) ν :=
    (hq.integrable_mul (h.cross_lp i j)).const_mul _
  simp_rw [he]
  rw [integral_finsetSum _ fun i _ =>
    integrable_finsetSum _ (f := fun j ω => c i * c j * (Q ω * (H i ω * H j ω)))
      fun j _ => hi i j,Finset.sum_div]
  simp only [star_trivial,dotProduct,mulVec,squareMatrix,of_apply,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hi i j,Finset.sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_const_mul]
  ring

theorem square_null (h : Family ν H) (hq : MemLp Q 2 ν) (c : J → ℝ)
    (hc : gram ν H *ᵥ c = 0) : star c ⬝ᵥ squareMatrix ν H Q *ᵥ c = 0 := by
  have he := (h.variance_form c).symm
  rw [hc,dotProduct_zero] at he
  have hz := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
    (h.linear_lp c id).integrable_sq).mp he
  rw [square_evaluate h hq,div_eq_zero_iff]
  left
  apply integral_eq_zero_of_ae
  filter_upwards [hz] with ω hω
  rw [show linear c id H ω ^ 2 = 0 from hω,mul_zero,Pi.zero_apply]

end Subthree.Frob.Loeb
