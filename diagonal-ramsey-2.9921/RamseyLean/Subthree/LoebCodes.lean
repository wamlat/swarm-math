import Subthree.LoebTypes

/-! The finite label cylinders form a countable generating algebra on the row types. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open Tensor.Rooted
variable {p : ℕ → Level W} {n m : ℕ}

instance typesSpace (p : ℕ → Level W) : MeasurableSpace (Types p) :=
  MeasurableSpace.generateFrom (sets p)

lemma sets_ring (hp : Monotone p) : IsSetRing (sets p) := by
  constructor
  · exact cylinder (p := p) (n := 0) ∅
  · intro S T hs ht
    obtain ⟨n,A,B,rfl,rfl⟩ := together hp hs ht
    exact cylinder (A ∪ B)
  intro S T hs ht
  obtain ⟨n,A,B,rfl,rfl⟩ := together hp hs ht
  exact cylinder (A \ B)

def codes (hp : Monotone p) : Ramsey.Codes (Types p) where
  sets := sets p
  ring := sets_ring hp
  all := cylinder (p := p) (n := 0) Set.univ
  count := sets_count p
  generates := rfl

lemma read_meas [MeasurableSpace B] (g : Labels p n → B) : Measurable fun x => g (read p n x) :=
  fun S _ => MeasurableSpace.measurableSet_generateFrom (cylinder (g ⁻¹' S))

def project (p : ℕ → Level W) (x : Point (Pair W)) : Types p := ⟨x⟩

lemma project_meas (p : ℕ → Level W) : Measurable (project p) := by
  apply measurable_generateFrom
  rintro _ ⟨⟨n,S⟩,rfl⟩
  have h := label_set (links (p n)).tag S
  exact h.symm ▸ measurable_lift _

end Subthree.Frob.Loeb
