import Subthree.LoebRadiusTransform

/-! Diagonal rescaling and the determinant interchange identity give the Laplace formula for every nonnegative rate vector. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {J : Type} [Fintype J] {H : J → Ω → ℝ}
  {P : J → ExpSum} {t z : J → ℝ} {s : Finset J}
open _root_.Matrix
variable {M N : Matrix J J ℝ} {p : J → Bool} {u v : ℝ}
variable [DecidableEq J]

lemma change_det (M N : Matrix J J ℝ) :
    (1 + (2:ℝ) • (Mᵀ * N * M)).det = (1 + M * Mᵀ * ((2:ℝ) • N)).det := by
  rw [← Matrix.smul_mul,← Matrix.mul_smul,Matrix.det_one_add_mul_comm,
    ← Matrix.mul_assoc]

theorem gaussian_det : SquareDet := by
  intro Ω _ ν _ J _ _ H h t ht
  let D := Matrix.diagonal (fun i => √(t i))
  have he : D * Dᵀ = Matrix.diagonal t := by
    unfold D
    rw [Matrix.diagonal_transpose,Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    exact Real.mul_self_sqrt (ht i)
  have hl := radius_transform (h.rotated D)
  rw [laplace_rotate ν H he,gram_rotate h,change_det,he] at hl
  exact hl

theorem exponential_correlation : ExpCorrelation := SquareDet.correlation gaussian_det

theorem box_correlation : BoxCorrelation := ExpCorrelation.boxes exponential_correlation

theorem square_correlation : SquareCorrelation := SquareDet.squares gaussian_det

end Subthree.Frob.Loeb
