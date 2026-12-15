import Subthree.LoebReflectBlock

/-! Every smaller nonnegative cross covariance scale lies between a matrix and its reflection. -/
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

omit [Fintype J] [DecidableEq J] in
lemma on_segment (p : J → Bool) (M : Matrix J J ℝ) (u v : ℝ) :
    attenuate p (u*v) M =
      ((1+v)/2) • attenuate p u M + ((1-v)/2) • attenuate p (-u) M := by
  ext i j
  simp only [attenuate,of_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  split <;> ring

omit [DecidableEq J] in
lemma attenuate_pos (p : J → Bool) (hm : M.PosSemidef) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    (attenuate p u M).PosSemidef := by
  classical
  have hp : (attenuate p 1 M).PosSemidef := by rw [attenuate_one]; exact hm
  rw [← one_mul u,on_segment]
  exact (hp.smul (by linarith [hu.1] : 0 ≤ (1+u)/2)).add
    ((positive_reflected hp).smul (by linarith [hu.2] : 0 ≤ (1-u)/2))

theorem det_decreases (p : J → Bool) (hm : M.PosSemidef) :
    AntitoneOn (fun u => (attenuate p u M).det) (Set.Icc (0:ℝ) 1) := by
  intro u hu v hv huv
  change (attenuate p v M).det ≤ (attenuate p u M).det
  rcases eq_or_lt_of_le hv.1 with hz | h
  · rw [le_antisymm huv (hz.symm.le.trans hu.1)]
  have hn := div_nonneg hu.1 h.le
  have ht := (div_le_one h).mpr huv
  have hp := attenuate_pos p hm hv
  have he := on_segment p M v (u/v)
  rw [mul_div_cancel₀ _ h.ne'] at he
  rw [he]
  exact det_mean hp (positive_reflected hp) (det_reflected p M v).symm
    (by linarith) (by linarith) (by ring)

end Subthree.Frob.Loeb
