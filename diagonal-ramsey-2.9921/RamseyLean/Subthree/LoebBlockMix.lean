import Subthree.LoebMixedCovariance

/-! Within each Gaussian block the covariance is unchanged. Cross block entries acquire the common interpolation parameter. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {J : Type} [Fintype J] {H : J → Ω → ℝ}
  {P : J → ExpSum} {t z : J → ℝ} {s : Finset J}
variable {K : Type} [Fintype K] {G : K → Ω → ℝ} {u : ℝ}

def flag (J K : Type) : J ⊕ K → Bool := Sum.elim (fun _ => true) (fun _ => false)

def mixLeft (p : J → Bool) (u : ℝ) (i : J) := if p i then 1 else u
def mixRight (p : J → Bool) (u : ℝ) (i : J) := if p i then 0 else √(1-u^2)

omit [Fintype J] in
lemma mix_inner (p : J → Bool) (hu : u ∈ Set.Icc (0:ℝ) 1) (i j : J) :
    mixLeft p u i * mixLeft p u j + mixRight p u i * mixRight p u j =
      if p i = p j then 1 else u := by
  have ht : 0 ≤ 1-u^2 := sub_nonneg.mpr (pow_le_one₀ hu.1 hu.2)
  cases hi : p i <;> cases hj : p j <;>
    simp [mixLeft,mixRight,hi,hj,← sq,Real.sq_sqrt ht]

omit [MeasurableSpace Ω] [Fintype J] [Fintype K] in
lemma sweep_eq (H : J → Ω → ℝ) (G : K → Ω → ℝ) (u : ℝ) :
    sweep H G u = mix (Sum.elim H G) (mixLeft (flag J K) u) (mixRight (flag J K) u) := by
  funext i ω
  cases i <;> simp [sweep,mix,mixLeft,mixRight,flag]

omit [Fintype J] [Fintype K] in
theorem family_sweep [IsProbabilityMeasure ν] (h : Family ν (Sum.elim H G)) (u : ℝ) :
    Family (ν.prod ν) (sweep H G u) := by
  rw [sweep_eq]
  exact h.mix _ _

end Subthree.Frob.Loeb
