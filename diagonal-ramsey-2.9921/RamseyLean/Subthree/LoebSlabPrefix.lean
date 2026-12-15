import Subthree.LoebDecreasingEvents

/-! The finite prefixes of the dense sequence define decreasing measurable events. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {J K : Type} {H : J → Ω → ℝ} {G : K → Ω → ℝ}
  [Fintype A] [Fintype B] {s : A → J} {t : B → J}

def slabs {I : Type} (H : I → Ω → ℝ) (a : I → ℝ) :=
  {ω | ∀ i, H i ω ^ 2 ≤ a i}

def axes (H : J → Ω → ℝ) (s : A → J) (n : ℕ) (i : Fin n) :=
  linear (directions A i.val) s H

def radius (A : Type) [Fintype A] (a : ℝ) (n : ℕ) (i : Fin n) :=
  (∑ j, directions A i.val j ^ 2) * a

def ballTests (H : J → Ω → ℝ) (s : A → J) (a : ℝ) (n : ℕ) :=
  slabs (axes H s n) (radius A a n)

lemma slabs_meas {I : Type} [Countable I] {X : I → Ω → ℝ} (h : ∀ i, Measurable (X i))
    (a : I → ℝ) : MeasurableSet (slabs X a) := by
  rw [slabs,Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_le ((h i).pow_const _) measurable_const

lemma Family.balls (h : Family ν H) (s : A → J) (a : ℝ) (n : ℕ) :
    MeasurableSet (ballTests H s a n) :=
  slabs_meas (fun _ => linear_meas h.meas _ s) _

omit [MeasurableSpace Ω] in
lemma balls_decreasing (s : A → J) (a : ℝ) : Antitone (ballTests H s a) :=
  fun _ _ h _ hw i => hw (Fin.castLE h i)

omit [MeasurableSpace Ω] in
lemma balls_inter (s : A → J) {a : ℝ} (ha : 0 ≤ a) :
    (⋂ n, ballTests H s a n) = {ω | squares H s ω ≤ a} := by
  ext ω
  rw [Set.mem_iInter,Set.mem_ofPred_eq,squares_iff s ω ha]
  exact ⟨fun h n => h (n+1) (Fin.last n),fun h n i => h i.val⟩

end Subthree.Frob.Loeb
