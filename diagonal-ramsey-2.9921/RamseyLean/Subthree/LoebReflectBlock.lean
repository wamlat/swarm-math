import Subthree.LoebDetNormalize

/-! Changing the sign of the parameter is conjugation by a diagonal reflection. -/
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

def reflection (p : J → Bool) : Matrix J J ℝ :=
  Matrix.diagonal fun j => if p j then 1 else -1

lemma reflection_orth (p : J → Bool) : Orth (reflection p) := by
  have hh : reflection p * reflection p = 1 := by
    rw [reflection,Matrix.diagonal_mul_diagonal,← Matrix.diagonal_one]
    congr 1
    funext i
    split <;> norm_num
  have he : (reflection p)ᵀ = reflection p := Matrix.diagonal_transpose _
  exact ⟨by rw [he,hh],by rw [he,hh]⟩

lemma reflected (p : J → Bool) (M : Matrix J J ℝ) (u : ℝ) :
    attenuate p (-u) M = (reflection p)ᵀ * attenuate p u M * reflection p := by
  ext i j
  rw [reflection,Matrix.diagonal_transpose,Matrix.mul_diagonal,Matrix.diagonal_mul]
  cases hi : p i <;> cases hj : p j <;> simp [attenuate,hi,hj]

lemma det_reflected (p : J → Bool) (M : Matrix J J ℝ) (u : ℝ) :
    (attenuate p (-u) M).det = (attenuate p u M).det := by
  rw [reflected,det_turn (reflection_orth p)]

lemma positive_reflected (hp : (attenuate p u M).PosSemidef) :
    (attenuate p (-u) M).PosSemidef := by
  rw [reflected]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hp.conjTranspose_mul_mul_same (reflection p)

end Subthree.Frob.Loeb
