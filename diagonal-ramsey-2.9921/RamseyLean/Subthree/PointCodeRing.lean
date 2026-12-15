import Subthree.PointCodeSets

/-! A countable generating algebra of tests is available for each tuple space. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
open Ramsey
variable {M : Type} [MeasurableSpace M] {rate : ℝ}
  {t : Trial Ω M} {κ : Measure (Ω × M)} {ν : Measure M}
open MeasurableSpace
variable [CountablyGenerated M]

lemma stages_ring : IsSetRing (⋃ n, stages M n) := by
  constructor
  · exact Set.mem_iUnion.mpr ⟨0,by rw [stages]; exact Set.mem_insert _ _⟩
  · intro A B ha hb
    obtain ⟨n,hn⟩ := Set.mem_iUnion.mp ha
    obtain ⟨m,hm⟩ := Set.mem_iUnion.mp hb
    apply Set.mem_iUnion.mpr
    refine ⟨max n m + 1,?_⟩
    rw [stages]
    exact Or.inl (Or.inr (Set.mem_image2.mpr ⟨A,stages_increase (le_max_left n m) hn,
      B,stages_increase (le_max_right n m) hm,rfl⟩))
  intro A B ha hb
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp ha
  obtain ⟨m,hm⟩ := Set.mem_iUnion.mp hb
  apply Set.mem_iUnion.mpr
  refine ⟨max n m + 1,?_⟩
  rw [stages]
  exact Or.inr (Set.mem_image2.mpr ⟨A,stages_increase (le_max_left n m) hn,
      B,stages_increase (le_max_right n m) hm,rfl⟩)

def markCodes (M : Type) [MeasurableSpace M] [CountablyGenerated M] : Codes M where
  sets := ⋃ n, stages M n
  ring := stages_ring
  all := Set.mem_iUnion.mpr ⟨0,by rw [stages]; exact Or.inr (Or.inl rfl)⟩
  count := Set.countable_iUnion stages_count
  generates := by
    apply le_antisymm
    · apply generateFrom_countableGeneratingSet.symm.le.trans
      apply generateFrom_mono
      intro A hA
      exact Set.mem_iUnion.mpr ⟨0,by rw [stages]; exact Or.inr (Or.inr hA)⟩
    apply generateFrom_le
    intro A hA
    obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hA
    exact stages_meas n hn

def tupleCodes (k : ℕ) := markCodes (Fin k → Space)

end Subthree.Frob.Prefix
