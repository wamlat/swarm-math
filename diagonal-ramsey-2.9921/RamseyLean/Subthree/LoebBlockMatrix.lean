import Subthree.LoebGram

/-! Express the entire covariance path by multiplying the entries across the partition by the same scalar. -/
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

def attenuate (p : J → Bool) (u : ℝ) (M : Matrix J J ℝ) : Matrix J J ℝ :=
  Matrix.of fun i j => (if p i = p j then 1 else u) * M i j

omit [Fintype J] in
theorem gram_sweep [IsProbabilityMeasure ν] {K : Type} {G : K → Ω → ℝ}
    (h : Family ν (Sum.elim H G)) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    gram (ν.prod ν) (sweep H G u) = attenuate (flag J K) u (gram ν (Sum.elim H G)) := by
  rw [sweep_eq]
  ext i j
  rw [gram,of_apply,h.cov_mix,mix_inner _ hu]
  rfl

omit [Fintype J] in
lemma attenuate_sub (p : J → Bool) (u : ℝ) (M : Matrix J J ℝ) (e : A → J) :
    (attenuate p u M).submatrix e e = attenuate (p ∘ e) u (M.submatrix e e) := rfl

omit [Fintype J] in
lemma attenuate_smul (p : J → Bool) (u c : ℝ) (M : Matrix J J ℝ) :
    attenuate p u (c • M) = c • attenuate p u M := by
  ext i j
  simp only [attenuate,of_apply,Matrix.smul_apply,smul_eq_mul]
  exact mul_left_comm _ _ _

omit [Fintype J] in
lemma attenuate_one (p : J → Bool) (M : Matrix J J ℝ) : attenuate p 1 M = M := by
  ext i j
  simp [attenuate]

end Subthree.Frob.Loeb
