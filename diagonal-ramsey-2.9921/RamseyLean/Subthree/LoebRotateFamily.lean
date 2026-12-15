import Subthree.LoebDiagonalLaplace

/-! Linear changes of coordinates of a Gaussian family and the resulting congruence of its covariance matrix. -/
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

def rotated (H : J → Ω → ℝ) (M : Matrix J J ℝ) (i : J) :=
  linear (fun j => M j i) id H

lemma Family.rotated (h : Family ν H) (M : Matrix J J ℝ) : Family ν (Loeb.rotated H M) :=
  h.forms fun i => ⟨J,_,fun j => M j i,id,rfl⟩

theorem gram_rotate (h : Family ν H) (M : Matrix J J ℝ) :
    gram ν (rotated H M) = Mᵀ * gram ν H * M := by
  ext i j
  rw [gram,of_apply,rotated,rotated,linear_cov h,Matrix.mul_assoc,
    Matrix.mul_apply]
  refine sum_congr rfl fun k _ => congrArg (M k i * ·) ?_
  rw [Matrix.mul_apply]
  exact sum_congr rfl fun l _ => mul_comm (M l j) _

omit [MeasurableSpace Ω] in
lemma rotated_eq (H : J → Ω → ℝ) (M : Matrix J J ℝ) (ω : Ω) :
    (fun j => rotated H M j ω) = Mᵀ *ᵥ (fun i => H i ω) := rfl

omit [MeasurableSpace Ω] in
lemma rotated_squared (H : J → Ω → ℝ) (M : Matrix J J ℝ) (ω : Ω) :
    ∑ j, squared (rotated H M) ω j =
      (fun j => H j ω) ⬝ᵥ (M * Mᵀ) *ᵥ (fun j => H j ω) := by
  let x (j : J) := H j ω
  rw [← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose]
  change ∑ j, squared (rotated H M) ω j = (Mᵀ *ᵥ x) ⬝ᵥ (Mᵀ *ᵥ x)
  simp only [dotProduct,squared,sq]
  rfl

end Subthree.Frob.Loeb
