import Subthree.LoebBlockMix

/-! The second moment matrix of the centred Gaussian family is positive semidefinite. -/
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

def gram (ν : Measure Ω) (H : J → Ω → ℝ) : Matrix J J ℝ :=
  Matrix.of fun i j => ∫ ω, H i ω * H j ω ∂ν

omit [Fintype J] in
lemma gram_hermitian (ν : Measure Ω) (H : J → Ω → ℝ) : (gram ν H).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  rw [star_trivial]
  exact integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)

lemma Family.variance_form (h : Family ν H) (c : J → ℝ) :
    star c ⬝ᵥ (gram ν H) *ᵥ c = ∫ ω, linear c id H ω ^ 2 ∂ν := by
  simp_rw [sq]
  rw [linear_cov h]
  simp only [dotProduct,mulVec,star_trivial,id_eq,gram,of_apply]
  refine sum_congr rfl fun i _ => congrArg (c i * ·) ?_
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem Family.gram_pos (h : Family ν H) : (gram ν H).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (gram_hermitian _ _)
  intro c
  rw [h.variance_form]
  exact integral_nonneg fun _ => sq_nonneg _

end Subthree.Frob.Loeb
