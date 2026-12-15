import Subthree.RunProjectedConditional

/-! The tested integrals are continuous quadratic forms, so a common full set for rational coefficients suffices for all coefficients. -/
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

theorem rational_squares (h : Family ν H) (hq : MemLp Q 2 ν)
    (hr : ∀ c : J → ℚ, 0 ≤ ∫ ω, Q ω * linear (fun j => (c j : ℝ)) id H ω ^ 2 ∂ν) :
    SquareTests ν H Q := by
  let B := squareMatrix ν H Q
  have hc : Continuous (fun c : J → ℝ => star c ⬝ᵥ B *ᵥ c) := by
    simp only [star_trivial,dotProduct,mulVec]
    fun_prop
  have hd : DenseRange (fun c : J → ℚ => fun j => (c j : ℝ)) :=
    DenseRange.piMap (f := fun _ : J => fun q : ℚ => (q : ℝ)) fun _ => Rat.denseRange_cast
  intro c
  have hn : 0 ≤ star c ⬝ᵥ B *ᵥ c := by
    refine hd.induction_on (p := fun d => 0 ≤ star d ⬝ᵥ B *ᵥ d)
      c (isClosed_le continuous_const hc) (fun a => ?_)
    unfold B
    rw [square_evaluate h hq]
    exact div_nonneg (hr a) (by norm_num)
  unfold B at hn
  rw [square_evaluate h hq] at hn
  linarith

end Subthree.Frob.Loeb
