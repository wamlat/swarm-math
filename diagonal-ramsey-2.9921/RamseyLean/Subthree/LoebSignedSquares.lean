import Subthree.LoebSquareExact

/-! Residual orthogonality against finite signed square sums and arbitrary constants on a fibre. -/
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

def signedSquares (H : J → Ω → ℝ) (c : J → ℝ) (b : ℝ) (ω : Ω) : ℝ :=
  (∑ j, c j * H j ω ^ 2) - b

lemma Family.signed_lp (h : Family ν H) (c : J → ℝ) (b : ℝ) :
    MemLp (signedSquares H c b) 2 ν :=
  (memLp_finsetSum univ (f := fun j ω => c j * H j ω ^ 2)
    (fun j _ => (h.sq_lp j).const_mul _)).sub (memLp_const _)

lemma signed_cross (h : Family ν H) (hx : MemLp X 2 ν) (hz : (∫ ω, X ω ∂ν) = 0)
    (ho : ∀ i, (∫ ω, X ω * H i ω ^ 2 ∂ν) = 0) (c : J → ℝ) (b : ℝ) :
    (∫ ω, X ω * signedSquares H c b ω ∂ν) = 0 := by
  have he (ω) : X ω * signedSquares H c b ω =
      (∑ i, c i * (X ω * H i ω ^ 2)) - b * X ω := by
    rw [signedSquares,mul_sub,mul_sum,mul_comm b]
    exact congrArg (· - X ω * b) (sum_congr rfl fun i _ => mul_left_comm _ _ _)
  have hi (i) : Integrable (fun ω => c i * (X ω * H i ω ^ 2)) ν :=
    (hx.integrable_mul (h.sq_lp i)).const_mul _
  simp_rw [he]
  rw [integral_sub (integrable_finsetSum _ (f := fun i ω => c i * (X ω * H i ω ^ 2))
    fun i _ => hi i) ((hx.integrable (by norm_num)).const_mul _),
    integral_finsetSum _ fun i _ => hi i]
  simp only [integral_const_mul,ho,hz,mul_zero,sum_const_zero,sub_zero]

end Subthree.Frob.Loeb
