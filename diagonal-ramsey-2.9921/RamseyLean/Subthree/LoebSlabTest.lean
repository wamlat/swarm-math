import Subthree.LoebRecombine

/-! A Euclidean ball is a countable intersection of slabs, including in dimension zero. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {J K : Type} {H : J → Ω → ℝ} {G : K → Ω → ℝ}
  [Fintype A] [Fintype B] {s : A → J} {t : B → J}

open TopologicalSpace

def directions (A : Type) [Fintype A] := denseSeq (A → ℝ)

omit [MeasurableSpace Ω] in
lemma squares_iff (s : A → J) (ω : Ω) {a : ℝ} (ha : 0 ≤ a) :
    squares H s ω ≤ a ↔ ∀ n, linear (directions A n) s H ω ^ 2 ≤
      (∑ i, directions A n i ^ 2) * a := by
  let x (i : A) := H (s i) ω
  constructor
  · intro h n
    exact (sum_mul_sq_le_sq_mul_sq univ (directions A n) x).trans
      (mul_le_mul_of_nonneg_left h (by positivity))
  intro ht
  have hu : (∑ i, x i * x i)^2 ≤ (∑ i, x i ^ 2) * a := by
    apply (denseRange_denseSeq (A → ℝ)).induction_on
      (p := fun c => (∑ i, c i * x i)^2 ≤ (∑ i, c i ^ 2) * a) x
    · exact isClosed_le (by fun_prop) (by fun_prop)
    · exact ht
  simp only [← sq] at hu
  change (∑ i, x i ^ 2) ≤ a
  nlinarith

end Subthree.Frob.Loeb
