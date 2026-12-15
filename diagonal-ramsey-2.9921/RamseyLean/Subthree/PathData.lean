import Subthree.PrefixValid

/-! Make consistency hold everywhere by replacing invalid records with an empty history. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}

def blank : History := fun _ => ⟨0,Fin.elim0⟩

lemma blank_valid : Consistent blank := by
  constructor
  · exact fun _ _ h => (Nat.not_lt_zero _ h).elim
  intro r s h
  refine ⟨le_rfl,fun k => ?_⟩
  simp only [blank,Snapshot.entry,Nat.not_lt_zero]
  rfl

structure Paths (Ω : Type) [MeasurableSpace Ω] where
  data : Ω → History
  meas : Measurable data
  valid : ∀ ω, Consistent (data ω)

def clean {H : Ω → History} (hm : Measurable H) : Paths Ω where
  data ω := if Consistent (H ω) then H ω else blank
  meas := Measurable.ite (consistent_meas hm) hm measurable_const
  valid ω := by
    split
    · assumption
    · exact blank_valid

def Paths.comp (D : Paths Ω) {f : Ξ → Ω} (h : Measurable f) : Paths Ξ :=
  ⟨D.data ∘ f,D.meas.comp h,fun _ => D.valid _⟩

lemma clean_same {H : Ω → History} (hm : Measurable H) {ω : Ω} (h : Consistent (H ω)) :
    (clean hm).data ω = H ω := ite_eq_left h

end Subthree.Frob.Prefix
