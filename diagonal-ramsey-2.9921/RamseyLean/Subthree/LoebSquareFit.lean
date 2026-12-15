import Subthree.LoebSquareEvaluate

/-! The square tests give a linear map whose row covariances realize the tested form. -/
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

def SquareTests (ν : Measure Ω) (H : J → Ω → ℝ) (Q : Ω → ℝ) :=
  ∀ c : J → ℝ, 0 ≤ ∫ ω, Q ω * linear c id H ω ^ 2 ∂ν

omit [IsProbabilityMeasure ν] in
lemma rotated_cross (h : Family ν H) (C : Matrix J J ℝ) (c : J → ℝ) (i : J) :
    (∫ ω, rotated H Cᵀ i ω * linear c id H ω ∂ν) = (C *ᵥ gram ν H *ᵥ c) i := by
  rw [rotated,linear_cov h]
  refine sum_congr rfl fun k _ => congrArg (C i k * ·) ?_
  exact sum_congr rfl fun j _ => mul_comm _ _

theorem square_fit (h : Family ν H) (hq : MemLp Q 2 ν) (hp : SquareTests ν H Q) :
    ∃ M : Matrix J J ℝ, ∀ c : J → ℝ,
      (∫ ω, Q ω * linear c id H ω ^ 2 ∂ν) =
        ∑ i, 2 * (∫ ω, rotated H M i ω * linear c id H ω ∂ν)^2 := by
  classical
  have hn : (squareMatrix ν H Q).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (squareMatrix_symm _ _ _) fun c => ?_
    rw [square_evaluate h hq]
    exact div_nonneg (hp c) (by norm_num)
  obtain ⟨C,hc⟩ := kernel_factor (gram_hermitian ν H) hn (square_null h hq)
  refine ⟨Cᵀ,fun c => ?_⟩
  simp_rw [rotated_cross h]
  rw [← mul_sum,← hc,square_evaluate h hq]
  ring

end Subthree.Frob.Loeb
